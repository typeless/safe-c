"""Runs random programs to find an access that the prover proves and that
goes out of bounds.

Each program is checked with static bounds. It is then built with runtime bounds
checks, and each of its functions runs with many inputs. A bounds check that
stops a run on a line where the prover accepted every check is a finding: a
wrong proof. A crash of the compiler is a finding too. The refused accesses are
then taken out, and the rest is tested once more: a run stops at its first bad
access, so the first test seldom reaches the end of a function. A call or a
write that breaks a condition is an error in both builds, so it is taken out
first.

Usage: bounds-fuzz.py [first seed] [last seed] [shape ...]
CLANG names the compiler, JOBS the programs run at once, KEEP a directory that
receives the programs. The exit status is 1 when there is a finding.
"""
import collections
import concurrent.futures
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
CLANG = os.environ.get("CLANG", str(HERE / "../../build.noindex/bin/clang"))
FUNCTIONS = 40
INPUTS = 40
CONTRACTS = 8
ACCESS = re.compile(r"^(if|while|do|_Invariant|for|slide|eat|\{|\*|x \+?=|s =|set|clear|lift|spoil|turn|[pqtbeahzuv]\[|[epqst]->).*;$")

Shape = collections.namedtuple(
    "Shape", "declarations setup rules parameters arguments",
    defaults=("void", ""))
Result = collections.namedtuple("Result", "findings accepted stops timeouts")

FLOW = {
    "body": ["{stmt}\n" * n for n in range(4, 10)],
    "block": ["{stmt}\n" * n for n in range(1, 4)],
    "stmt": ["{assign}"] * 6 + ["{access}"] * 4 + ["{compound}"] * 4,
    "compound": [
        "while ({cond} && ++fuel < 40) {\n{block}{jump}\n{block}}",
        "while (go(0) && ++fuel < 40) {\n{block}{jump}\n{block}}",
        "do {\n{block}{jump}\n} while ({cond} && ++fuel < 40);",
        "if ({cond}) {\n{block}} else {\n{block}}",
        "if ({cond} && {cond}) {\n{block}}",
        "if ({cond}) goto out;",
    ],
    "jump": ["if ({cond}) continue;", "if ({cond}) break;", "{assign}", "{access}"],
}

NUMBER_TYPES = ["int", "int", "long", "unsigned", "__SIZE_TYPE__", "short",
                "signed char", "unsigned char"]

SHAPES = {
    "pointers": Shape("", """char a[8], b[8], d[8];
int z[1] = {0};
char *p = a + {k}, *q = {buf} + {k}, *s = q, *t = p;
int flag = 0;""", {
        "p": ["p", "q", "s", "t"],
        "buf": ["a", "a", "b", "d"],
        "k": ["0", "0", "1", "2", "4", "8"],
        "cond": ["go(0)", "go(0)", "flag == {k}", "{p} != {p}", "{p} == {p}"],
        "assign": ["{p} = {buf} + {k};", "{p} = {p};", "{p} = {p} + 1;",
                   "{p}++;", "{p}--;", "{p} = go(0) ? {p} : {buf};",
                   "{p} = go(0) ? {buf} + {k} : {buf} + {k};",
                   "{ char *old = {p#1}; {p#1} = {p#2}; {p#2} = old; }",
                   "flag = {k};", "flag++;"],
        "access": ["if ({p} != {p}) z[7] = 1;", "if ({p} == {p}) z[7] = 1;",
                   "if ({p} != {p} + {k}) z[7] = 1;", "*{p} = 1;",
                   "if ({p} != {p} && {p} != {p}) z[7] = 1;",
                   "{ int c = {p} != {p}; if (c) z[7] = 1; }"],
    }),
    "ranges": Shape("", """int n = {size};
char *b = resize(n);
if (!b) return;
char *p = b, *q = b, *e = b + n;
{type} x = input(), y = input();
{type} w = 0;""", {
        "size": ["4", "8", "16", "200", "300"],
        "type": NUMBER_TYPES,
        "p": ["p", "q", "e"],
        "x": ["x", "y", "w"],
        "k": ["0", "1", "2", "4", "8", "127", "128", "255", "256", "65536", "-1", "-2"],
        "num": ["{x}", "n", "{k}", "(x + y)", "(n - x)", "(e - p)", "(q - p)",
                "(p - b)", "(x - y)", "(n - {k})", "({x} + {k})",
                "({type}){x}", "({type})(e - p)", "({type})(n - x)"],
        "cond": ["{num} < {num}", "{num} <= {num}", "{x} <= e - p", "{x} < e - p",
                 "{x} <= p - b", "{x} < n - x", "{x} >= 0", "{x} > 0", "p < e",
                 "{p} < {p}", "go(0)", "({type}){x} < 8"],
        "assign": ["{x} = {num};", "{x} = {num};", "{x} += {num};", "{x}++;",
                   "{x}--;", "{x} = input();", "p += {num};", "p -= {num};",
                   "q = p + {num};", "p = q;", "p++;", "p--;", "e -= {num};",
                   "p = b;", "e = b + n;", "q = e - {num};"],
        "site": ["*p = 1;", "p[{x}] = 1;", "b[{x}] = 1;", "b[x + y] = 1;",
                 "p[-{x}] = 1;", "q[-1] = 1;", "p[{x} - 1] = 1;", "e[-{x}] = 1;",
                 "e[-1] = 1;", "b[n - {x}] = 1;", "p[({type}){x}] = 1;"],
        "access": ["if ({cond} && {cond}) {site}", "if ({cond}) {site}"],
    }),
    "extents": Shape("struct S { int a, b, c; };", """enum { n = 8 };
{element#1} zero = {0}, all[n] = {0};
{element#1} *a = all, *e = all + n, *lo = all, *hi = all + n;
{element#1} *p = all, *q = all + n, *t = all + 1;
{type} x = input(), y = input(), w = 0;""", {
        "element": ["int", "long", "struct S", "char", "short"],
        "type": NUMBER_TYPES,
        "p": ["p", "q", "t"],
        "start": ["lo", "a", "p"],
        "end": ["hi", "e", "q"],
        "x": ["x", "y", "w"],
        "k": ["0", "1", "2", "8", "9"],
        "cond": ["{x} <= {end} - {p}", "{x} < {end} - {p}", "{x} <= {p} - {start}",
                 "{x} < {p} - {start}", "{x} >= 0", "{x} > 0", "{x} <= 0",
                 "{p} < {end}", "{p} > {start}", "{p} >= {start}", "go(0)",
                 "{x} < {k}", "{end} - {p} >= {x}", "{end} - {p} > {k}",
                 "{p} - {start} > {k}"],
        "assign": ["{p} = {p} + {x};", "{p} = {p} - {x};", "{p} = {start} + {x};",
                   "{p} = {end} - {x};", "{p} += {x};", "{p} -= {x};",
                   "{x} = {end} - {p};", "{x} = {p} - {start};",
                   "{x} = {x} + {x};", "{x} = input();", "{x}++;", "{x}--;",
                   "{x} = -{x};", "{p}++;", "{p}--;", "{p} = a;", "{p} = e;",
                   "{p} = a + n / 2;", "lo = {p};", "hi = {p};", "e = a + {x};",
                   "e = a + n;"],
        "site": ["*{p} = zero;", "{p}[0] = zero;", "{p}[-1] = zero;",
                 "{p}[{x}] = zero;", "{p}[-{x}] = zero;", "{p}[{x} - 1] = zero;",
                 "{p}[-1 - {x}] = zero;", "{p}[1] = zero;"],
        "access": ["if ({cond} && {cond}) {site}", "if ({cond}) {site}"],
    }),
    "flags": Shape("", """int a[8] = {0};
int i = {k}, j = go(0), k = go(0), n = {k};
int f = 0, g = 0, h = 0;
int *p = a, *q = a + 4, *t = a + 8;""", {
        "v": ["i", "j", "k", "n"],
        "f": ["f", "g", "h"],
        "p": ["p", "q", "t"],
        "k": ["0", "1", "4", "7", "8"],
        "cond": ["{atom}", "{atom}", "{f}", "!{f}", "({cond} && {cond})",
                 "({cond} || {cond})", "!({cond})", "({atom}) == ({atom})",
                 "(({atom}) & ({atom}))", "(({atom}) | ({atom}))"],
        "atom": ["{v} < {v}", "{v} < {k}", "{v} <= {k}", "{v} >= 0", "{v} != {k}",
                 "{v} == {v}", "{p} < a + {k}", "{p} < {p}", "{p} != a + {k}",
                 "{p} >= a", "{p} - a < {v}", "(unsigned){v} < 8u", "go(0)"],
        "assign": ["{f} = {cond};", "{f} = {cond};", "{f} = {cond};", "{f} = {f};",
                   "{f} &= {cond};", "{f} |= {cond};", "{f} = {k};", "{v} = {k};",
                   "{v} = {v};", "{v}++;", "{v}--;", "{v} += {k};",
                   "{v} = go(0) ? {v} : {v};", "{p} = a + {k};", "{p} = {p};",
                   "{p}++;", "{p}--;", "{p} = go(0) ? {p} : a + {k};",
                   "touch(&{v});"],
        "access": ["if ({v#1} >= 0 && {cond}) a[{v#1}] = 1;",
                   "if ({cond}) *{p} = 1;", "if ({cond}) {p}[{v}] = 1;",
                   "if ({cond}) {p}[1] = 1;", "if ({cond}) {p}[-1] = 1;",
                   "if ({f} && {v#1} >= 0) a[{v#1} + 1] = 1;"],
    }),
    "numbers": Shape("", """int a[8] = {0}, z[1] = {0};
{type#1} n = input(), m = input();
{type#1} i = 0, j = 0;
{type} d = 0;""", {
        "type": NUMBER_TYPES,
        "v": ["n", "m", "i", "j", "d", "i", "j"],
        "i": ["i", "j"],
        "k": ["0", "1", "1", "2", "3", "5", "8"],
        "atom": ["{v}", "{v}", "{k}"],
        "op": ["<", "<", "<=", ">", ">=", "==", "!="],
        "cond": ["{v} {op} {atom}", "{v} {op} {atom}", "{v} - {v} {op} {atom}",
                 "{v} + {k} {op} {atom}", "{v} {op} {v} - {k}"],
        "compound": FLOW["compound"] + [
            "for ({i#1} = {atom}; {i#1} < {atom} && ++fuel < 40; {i#1}++) {\n{block}{jump}\n}",
            "for ({i#1} = 0; {i#1} + {k} < {v} && ++fuel < 40; {i#1} += {k}) {\n{block}}",
            "for ({i#1} = {atom}; {i#1} > {atom} && ++fuel < 40; {i#1}--) {\n{block}{jump}\n}",
        ],
        "assign": ["{v} = {atom};", "{v} += {k};", "{v} -= {k};", "{v} = {v} - {v};",
                   "{v} = {v} + {k};", "{v} = {v} - {k};", "if ({cond}) {v} = {atom};",
                   "{v} = input();"],
        "access": ["if ({cond}) z[7] = 1;", "if ({cond} && {cond}) z[7] = 1;",
                   "if ({v#1} >= 0 && {v#1} < 8) a[{v#1}] = 1;",
                   "if ({cond} && {v#1} >= 0) a[{v#1}] = 1;",
                   "if ({v} <= 8 && {cond}) a[{i}] = 1;"],
    }),
    "structs": Shape("""struct N { struct N *_Nullable next; int v; int a[4]; };
static int total(struct N *_Nullable head) {
  int sum = 0, fuel = 0;
  for (struct N *_Nullable p = head; p && ++fuel < 9; p = p->next)
    sum += p->v;
  return sum;
}
static void set(struct N *n, int v) { n->v = v; }""", """struct N h[4] = {0};
struct N *p = h, *q = h + {k}, *t = h + 3;
struct N *_Nullable s = &h[1];
int i = {k}, j = input(), x = 0;""", {
        "p": ["p", "q", "t"],
        "i": ["i", "j", "x"],
        "k": ["0", "1", "2", "3", "4"],
        "node": ["h[{i}]", "h[{k}]", "{p}[{k}]", "{p}[-1]", "*{p}", "{p}[{i}]"],
        "cond": ["{i} < {k}", "{i} >= 0", "{i} < 4", "(unsigned){i} < 4u", "{i} < {i}",
                 "{p} < h + {k}", "{p} != {p}", "{p} > h", "{p} == &h[{k}]",
                 "h + 4 - {p} > {i}", "go(0)", "s"],
        "assign": ["{p} = h + {k};", "{p} = {p};", "{p}++;", "{p}--;",
                   "s = h[{k}].next;", "if (s) s = s->next;",
                   "{i} = {k};", "{i}++;", "{i}--;", "{i} = {i};",
                   "{i} = {p} - h;", "touch(&{i});",
                   "{i} = go(0) ? {i} : {k};"],
        "site": ["{p}->v = {i};", "{p}->a[{i}] = 1;", "{p}->a[{k}] = 1;",
                 "x += {p}->v;", "{ s = &{node}; if (s) x += s->v; }", "h[{i}].next = s;",
                 "set(&{node}, {i});", "x += total(&{node});",
                 "h[{i}].v = 1;", "h[{i}].a[{k}] = 1;", "h[{k}].next = &{node};",
                 "{ struct N *__single one = &{node}; one->v = 1; }",
                 "if (s) x += s->a[{i}];"],
        "access": ["if ({cond} && {cond}) {site}", "if ({cond}) {site}", "{site}"],
    }),
}


SHAPES["steps"] = Shape("", """int n = {size};
char *b = resize(n);
if (!b) return;
int a[24] = {0};
int *v = a, *u = a + {k};
char *p = b, *q = b + n;
{type#1} m = input(), h = input();
{type#1} i = 0, j = 0;
{type} k = 0, d = 0;""", {
    "size": ["4", "8", "16", "24", "200", "300"],
    "type": NUMBER_TYPES,
    "c": ["2", "2", "3", "4", "7", "8", "16", "64", "128"],
    "k": ["0", "0", "1", "2", "3", "7", "8"],
    "one": ["1", "1", "1", "2", "3"],
    "i": ["i", "j"],
    "x": ["i", "j", "k", "d", "m", "h"],
    "limit": ["{k}", "m", "h", "n / {c}", "n >> 1", "24 / {c}", "h / {c}", "m - {k}"],
    "term": ["{c} * {x}", "{x} * {c}", "{c} * {x} + {k}", "{c} * {x} - {k}",
             "{x} * {c} + {x}", "({type})({c} * {x})", "{c} * ({x} + {k})",
             "{x} / {c}", "({x} << 1)", "{x}"],
    "cond": ["{x} < {limit}", "{x} <= {limit}", "{x} >= 0", "{term} < n",
             "{term} <= n", "n >= {c} * {x}", "n >= {term}", "{x} < {k}",
             "q - p >= {c}", "{x} != {k}", "go(0)"],
    "step": ["v += {c};", "p += {c};", "k += {c};", "k += {c};", "u += {k};",
             "p -= {c};", "k -= {c};", "d += {k};"],
    "compound": FLOW["compound"] + [
        "for ({i#1} = {k}; {i#1} < {limit} && ++fuel < 60; {i#1} += {one}) "
        "{\n{access}\n{block}{step}\n}",
        "for ({i#1} = 0; {i#1} < {limit} && ++fuel < 60; {i#1}++) "
        "{\n{access}\n{step}\n{step}\n}",
        "k = {k}; p = b; v = a;\n"
        "for ({i#1} = 0; {i#1} < {limit} && ++fuel < 60; ++{i#1}) "
        "{\n{access}\n{access}\nk += {c}; p += {c}; v += {c};\n}",
        "k = {c}; p = q;\n"
        "for ({i#1} = {limit}; {i#1} > {k} && ++fuel < 60; --{i#1}) "
        "{\n{access}\nk -= {c}; p -= {c};\n{access}\n}",
        "k = {k}; p = b; v = a;\n"
        "for ({i#1} = {limit}; {i#1} > {k} && ++fuel < 60; --{i#1}) "
        "{\n{access}\n{access}\nk += {c}; p += {c}; v += {c};\n}",
        "if (h > 0 && h < 64 && n >= {c#1} * h) {\nk = 0; p = b;\n"
        "for ({i#1} = h - 1; {i#1} >= 0 && ++fuel < 60; --{i#1}) "
        "{\n{site}\np[{k}] = 1;\np += {c#1}; k += {c#1};\n}\n}",
        "if ({cond} && {x} >= 0 && {cond}) {\n{block}}",
    ],
    "assign": ["{x} = {term};", "{x} = {limit};", "{x} = input();", "{x} = {k};",
               "p = b;", "v = a;", "u = v;", "{step}", "if ({cond}) {step}",
               "p = b + {term};", "{x}++;"],
    "site": ["v[0] = 1;", "v[{k}] = 1;", "u[{k}] = 1;", "p[0] = 1;", "p[{k}] = 1;",
             "p[-1] = 1;", "b[k] = 1;", "b[k + {k}] = 1;", "b[{term}] = 1;",
             "a[{term}] = 1;", "b[{term} + {k}] = 1;"],
    "access": ["{site}", "{site}", "if ({cond}) {site}", "if ({cond} && {cond}) {site}",
               "if ({x} >= 0 && {cond}) {site}"],
})
SHAPES["memory"] = Shape("""struct M { int n, m; int a[4]; };
static void put(int *to, int v) { *to = v; }
static void fill(struct M *to, int v) { to->n = v; to->a[1] = v; }""", """struct M h[2] = {0};
struct M *p = &h[0], *q = &h[1];
int i = {k}, j = input(), b[4] = {0};
int *r = &h[0].n, *s = &i;""", {
    "p": ["p", "q"],
    "r": ["r", "s"],
    "k": ["0", "1", "2", "3", "4"],
    "value": ["i", "j", "{k}", "{place}"],
    "place": ["{p}->n", "{p}->m", "h[0].n", "h[1].m", "*{r}", "b[{k}]", "i",
              "{p}->a[{k}]"],
    "cond": ["{place} < {k}", "{place} >= 0", "{place} < 4", "{p} == {p}",
             "{r} == &{p}->n", "{place} < {place}", "go(0)"],
    "assign": ["{place} = {value};", "{place} = {value};", "{place}++;",
               "{p} = {p};", "{p} = go(0) ? &h[0] : &h[1];", "{r} = &{p}->n;",
               "{r} = &{p}->m;", "{r} = &i;", "{r} = &{p}->a[1];", "{r} = b;",
               "touch({r});", "put({r}, {value});", "fill({p}, {value});",
               "h[0] = h[1];", "*{p} = *{p};"],
    "change": ["{assign}", "{assign}", ";"],
    "access": [
        "if ({place#1} >= 0 && {place#1} < 4) { {change} b[{place#1}] = 1; }",
        "if ({place#1} >= 0 && {place#1} < 4) { {change} {p}->a[{place#1}] = 1; }",
        "if ({cond} && {place#1} >= 0) b[{place#1}] = 1;",
    ],
})
SHAPES["arms"] = Shape(
    "static int take(char *__counted_by(n) s, int n) { return input(); }",
    """char b[4] = {0};
int a[3] = {0};
int i = {k}, j = go(0);""", {
        "v": ["i", "j"],
        "k": ["0", "1", "2", "3"],
        "call": ["take(b, 4)", "take(b, {k})", "take(b + 1, 3)", "input()"],
        "value": ["(go(0) && {call})", "(go(0) || {call})", "({v} && {call})",
                  "(go(0) ? {call} : {k})", "(go(0) ? {k} : {call})",
                  "({call} ?: {k})", "(go(0) && ({v} || {call}))", "{v}",
                  "!{value}", "({value} && {value})"],
        "cond": ["{value}", "{v} < {k}", "{v} >= 0", "{v} < 3", "go(0)"],
        "assign": ["{v} = {value};", "{v} = {value};", "{v} = {k};",
                   "{v} += {value};"],
        "access": ["a[{value}] = 1;", "a[{value} + {k}] = 1;",
                   "if ({cond}) a[{v}] = 1;",
                   "if ({v#1} >= 0 && {cond}) a[{v#1}] = 1;"],
    })


SHAPES["strings"] = Shape("""static struct { const char *__counted_by(4) seen; } last = {"abc"};
static int text(const char *__counted_by(4) s) _Writes()
    _Post(return == 0 || _Terminated(s)) {
  if (s[3] == 0) return 1;
  return 0;
}
static const char *__counted_by(4) view(const char *__counted_by(4) s)
    _Writes() { return s; }
static const char *__counted_by(4) other(const char *__counted_by(4) s) {
  const char *was = last.seen;
  last.seen = s;
  return was;
}
static void put(char *__counted_by(4) p _Noescape, char c) _Writes(p) {
  p[3] = c;
}
static void wipe(char *__counted_by(4) p _Noescape) _WritesZero(p) { p[3] = 0; }
static char *__counted_by(4) back(char *__counted_by(4) p) _Writes() { return p; }
static int length(const char *__null_terminated s _Noescape) _Writes() {
  int n = 0;
  while (*s++) ++n;
  return n;
}""", """char a[4] = {1, 1, 1, {c}}, b[4] = {1, 1, 1, {c}};
char *p = a, *q = {start};
const char *v = {start}, *u = {start}, *l = "abc";
int x = 0;""", {
    "c": ["0", "0", "1"],
    "start": ["a", "b", "p"],
    "w": ["a", "b", "p", "q"],
    "r": ["a", "b", "p", "q", "v", "u", "l"],
    "cond": ["go(0)", "go(0)", "text({r})", "{r} == {r}"],
    "assign": ["l = \"abc\";", "l = \"xyz\";", "l = go(0) ? {r} : l;",
               "v = view({r});", "u = view({r});", "v = other({r});", "v = {r};",
               "u = {r};", "p = {w};", "q = back({w});", "p = go(0) ? {w} : {w};",
               "v = go(0) ? {r} : {r};", "{w}[3] = {c};", "{w}[3] = {c};",
               "{w}[0] = 1;", "put({w}, {c});", "put({w}, {c});", "wipe({w});",
               "put({w} + (&b[2] - b) - 2, {c});", "x = text({r});"],
    "change": ["{assign}", "{assign}", ";"],
    "access": ["if (text({r#1})) { {change} x += length({r#1}); }",
               "if (text({r#1})) { {change} {change} x += length({r#1}); }",
               "{w#1}[3] = 0; {change} if ({cond}) x += length({w#1});",
               "x += length({r});", "x += length(l);"],
})


SHAPES["tested"] = Shape("""#include <string.h>
typedef __SIZE_TYPE__ size;
static int some(int c) _Writes() _Post(return == 0 || c != 0) { return c != 0; }
static int large(int c) _Writes() _Post(return == 0 || c > 0) { return c > 32; }
static void poke(char *__counted_by(4) p _Noescape, char c) _Writes(p) { p[1] = c; }
static int end(char *__counted_by(4) p _Noescape, char c) _Writes(p)
    _Post(return == 0 || _Terminated(p)) { p[1] = c; if (c < 0) return 0; p[2] = 0; return 1; }""", """char a[4] = {{v}, {v}, {v}, 0};
const char *__null_terminated s = go(0) ? {text} : {text};
const char *__null_terminated t = s;
char *__bidi_indexable p = a;
const char *__bidi_indexable z = __unsafe_null_terminated_to_indexable(s);
int c = *s, x = 0, y = 0;
unsigned char u = *s;
size n = 0;""", {
    "v": ["1", "0", "-1", "input()"],
    "text": ['""', '"a"', '"a\\377c"', '"-1"'],
    "s": ["s", "s", "t"],
    "to": ["unsigned char", "char", "signed char", "_Bool", "short", "unsigned", "size"],
    "byte": ["*{s}", "({to})*{s}", "c", "u", "({to})c", "({to})x", "{s}[0]"],
    "flag": ["{byte} == 45", "{byte} != 0", "{byte}", "some({byte})", "large({byte})",
             "{byte} == 45 || {byte} == 97", "{byte} > 32", "({to})x",
             "{byte} == ({to})x", "{byte} == 0", "!{byte}",
             "{wide#1} && *{s} == (char){wide#1}", "{wide#1} && {byte} == ({to}){wide#1}"],
    "wide": ["c", "x", "y", "u"],
    "cond": ["go(0)", "x", "y", "u", "c", "n", "({flag})", "x && y", "(x || y)", "({to})y"],
    "assign": ["x = {flag};", "y = {flag};", "x = {flag};", "c = {byte};", "u = {byte};",
               "x = {k};", "y = x;", "n = {flag};", "t = s;", "s = t;", "c = 256;", "x = 512;", "c = input() * 256;",
               "u = c | x;", "n = (char)(c | y);",
               "n = strlen({s});", "if (end(a, {v})) n = strlen(a);", "z = __unsafe_null_terminated_to_indexable({s});",
               "a[{k}] = {v};", "a[3] = 0;", "poke(a, {v});", "end(a, {v});", "p = a;"],
    "k": ["0", "1", "2", "3"],
    "access": ["if ({flag}) {s#1}++;", "if ({cond}) {s#1}++;", "if (x) {s#1}++;",
               "while (({flag}) && ++fuel < 40) {s#1}++;", "x = z[n];", "x = z[{k}];",
               "if (n > 0) x = z[n - 1];", "if (n < 4) x = a[n];", "x = a[n];",
               "if (n) x = a[n - 1];", "x = p[n];",
               "u = c | x; if (!u) y = a[c];", "if (!(unsigned char)(c | y)) x = a[c];"],
})
SHAPES["carried"] = Shape("""struct W { char *__indexable up; char *__bidi_indexable any; };
static char *__indexable from(char *__indexable p) { return p; }
static char *__bidi_indexable around(char *__bidi_indexable p) { return p; }
static int *__indexable ints(int *__indexable p) { return p; }""", """char a[8] = {0}, b[4] = {0};
struct W w = {a, b};
char *__indexable p = from(a), *__indexable q = from({buf} + {k});
char *__bidi_indexable u = around({buf} + {k}), *__bidi_indexable v = around(b - {k});
int e[5] = {0};
char *__bidi_indexable _Nullable z = 0;
int *__indexable t = ints(e + {k});
{type} n = input(), m = {k};
long room = 0;""", {
    "buf": ["a", "b"],
    "k": ["0", "0", "1", "2", "3", "4", "6", "9"],
    "type": NUMBER_TYPES,
    "x": ["n", "m"],
    "up": ["p", "q", "w.up"],
    "any": ["u", "v", "w.any"],
    "r": ["{up}", "{up}", "{any}"],
    "low": ["__ptr_lower_bound({r})"],
    "size": ["__ptr_upper_bound({r#1}) - {r#1}"],
    "within": ["__ptr_upper_bound({r}) - {r} >= {k}",
               "__ptr_upper_bound({r}) - {r} > {x}",
               "(__SIZE_TYPE__)(__ptr_upper_bound({r}) - {r}) >= {k}",
               "(unsigned)(__ptr_upper_bound({r}) - {r}) > {k}",
               "{r} < __ptr_upper_bound({r})", "{r} <= __ptr_upper_bound({r})",
               "{r} != __ptr_upper_bound({r})", "{r} >= __ptr_lower_bound({r})",
               "{r} > __ptr_lower_bound({r})"],
    "part": ["(__ptr_upper_bound({r}) - {r}) / 4", "room / 4", "{x} / 4",
             "__ptr_upper_bound(t) - t", "__ptr_upper_bound(t) - t",
             "room >> 1", "(room - {k}) / 3"],
    "is": [">", ">=", "==", "!="],
    "cond": ["{within}", "{within}", "{part} >= {k}", "{part} > {x}", "{part} == {k}",
             "t < __ptr_upper_bound(t)", "room >= {k}", "{x} >= 0", "{x} < {k}",
             "{r} == {r}", "go(0)"],
    "assign": ["{up} = from({buf} + {k});", "{up} = from({up});", "{up} = {up};",
               "{up} = from({any});", "{up} = {any};", "{up} += {k};",
               "{up} += {x};", "{up}++;", "{any} = around({r});",
               "{any} = around({buf} - {k});", "{any} = {any};", "{any} -= {k};",
               "{any} += {k};", "{any} += {x};", "{any} = around(__ptr_lower_bound({r}));",
               "{any} = around(__ptr_upper_bound({r}));",
               "room = __ptr_upper_bound({r}) - {r};", "{x} = input();",
               "{x} = {k};", "{x} = __ptr_upper_bound({r}) - {r};",
               "z = {r};", "z = {buf};", "z = {buf} + {k};", "z = 0;",
               "if ({cond}) z = {buf};", "t = ints(e + {k});", "t = ints(t);", "t += {k};", "t++;",
               "room = {part};", "{x} = {part};"],
    "change": ["{assign}", ";", ";", ";"],
    "site": ["{r}[0] = 1;", "{r}[{k}] = 1;", "{r}[{x}] = 1;", "{any}[-1] = 1;",
             "t[0] = 1;", "t[{k}] = 1;", "t[{x}] = 1;"],
    "access": [
        "z = 0;\nif ({cond}) z = {buf};\nif ({cond}) z = {buf};\n"
        "if (z && __ptr_upper_bound(z) - z {is} {k}) {site}",
        "if (z && __ptr_upper_bound(z) - z {is} {k#1}) { {change} {site} }",
        "if (z && z >= __ptr_lower_bound(z) && __ptr_upper_bound(z) - z > {k#1}) { z[{k#1}] = 1; }",
        "if (__ptr_upper_bound(t) - t > {k#1}) { {change} t[{k#1}] = 1; }",
        "if ({x#1} >= 0 && __ptr_upper_bound(t) - t > {x#1}) { {change} t[{x#1}] = 1; }",
        "if (__ptr_upper_bound({r#1}) - {r#1} > {k#1}) { {change} {r#1}[{k#1}] = 1; }",
        "if ((__SIZE_TYPE__)(__ptr_upper_bound({r#1}) - {r#1}) > {k#1}) "
        "{ {change} {r#1}[{k#1}] = 1; }",
        "if ({r#1} >= __ptr_lower_bound({r#1}) && {r#1} < __ptr_upper_bound({r#1})) "
        "{ {change} {r#1}[0] = 1; }",
        "if ({x#1} >= 0 && {x#1} < __ptr_upper_bound({r#1}) - {r#1}) "
        "{ {change} {r#1}[{x#1}] = 1; }",
        "if ({cond} && {cond}) {site}", "if ({cond}) {site}",
    ],
})
SHAPES["elements"] = Shape("""struct O { int n, order[4]; } _Invariant(
    0 <= n && n < 4 && 0 <= order[] && order[] < 4);
struct H { struct O o; int v[4]; struct O os[2]; };
static struct O shared = {1, {0, 1, 2, 3}};
static void put(int *to, int v) { *to = v; }
static void fill(struct H *to, int i, int v) {
  if (i >= 0 && i < 4) to->v[i] = v;
}""", """struct H h[2] = {0};
struct H *p = &h[0], *q = &h[1];
struct O *o = &h[0].o;
int b[4] = {0}, v[4] = {{k}, {k}, 9, -1};
int i = {k}, j = input();
unsigned u = {k};
long w = {k};
int *r = &v[1];""", {
    "k": ["0", "1", "2", "3", "4"],
    "p": ["p", "q", "(&h[1])"],
    "o": ["o->", "(*o).", "{p}->o.", "{p}->os[1].", "h[0].o.", "shared.",
          "h[1].os[0].", "h[0].os[{var} & 1].", "{p}->os[{var} & 1]."],
    "body": ["{stmt}\n" * n for n in range(3, 7)],
    "var": ["i", "j", "u", "w"],
    "x": ["{var}", "{var}", "{var}", "{k}"],
    "in": ["{x} >= 0 && {x} < 4", "{x} < 4 && {x} >= 0", "(unsigned long){x} < 4",
           "{x} >= 0 && {x} < 3"],
    "place": ["v[{x}]", "{p}->v[{x}]", "v[1]", "{p}->v[2]", "(*{ref})"],
    "ref": ["r", "&v[2]"],
    "held": ["{o}n", "{o}order[2]", "{o}order[i & 3]"],
    "value": ["i", "j", "{k}", "{k}", "{place}", "{held}"],
    "cond": ["{x} < {k}", "{x} >= 0", "{place} < 4", "{place} >= 0",
             "{x} == {x}", "go(0)"],
    "assign": [
        "{var} = {value};", "{var}++;", "i = j;", "i = u;", "u = i;", "w = i;",
        "if ({in}) {place} = {value};", "if ({in}) {place}++;",
        "{held} = {held};", "{held} = 3;",
        "if (j >= 0 && j < 4) {held} = j;",
        "r = &v[1];", "r = &{p}->v[2];", "o = &{p}->o;", "o = &{p}->os[1];",
        "o = &shared;", "p = q;", "q = &h[0];",
        "put(r, {value});", "fill({p}, i, {value});", "touch(r);", "touch(v);",
        "h[0] = h[1];", "*o = shared;", "{p}->o = *o;",
    ],
    "change": ["{assign}", "{assign}", ";"],
    "access": [
        "b[{held}] = 1;", "b[{held}] = 1;", "{change} v[{held}] = {value};",
        "if ({place#1} >= 0 && {place#1} < 4) { {change} b[{place#1}] = 1; }",
        "if (i >= 0 && i < 4 && {place#1} >= 0 && {place#1} < 4)"
        " { {change} b[{place#1}] = 1; }",
        "if (u < 4 && v[u] >= 0 && v[u] < 4) { {change} b[v[u]] = 1; }",
        "if (w >= 0 && w < 4 && {p#1}->v[w] >= 0 && {p#1}->v[w] < 4)"
        " { {change} b[{p#1}->v[w]] = 1; }",
        "for (i = 0; i < 4 && ++fuel < 40; i++) { if (v[i] >= 0 && v[i] < 4) b[v[i]] = 1; {change} }",
        "for (i = 0; i < 4 && ++fuel < 40; i++) { if (v[i] < 0 || v[i] > 3) continue;"
        " {change} b[v[i]] = 1; }",
    ],
})

SHAPES["nested"] = Shape("", """int b[{size}] = {0};
{type} n = {k}, m = {k}, i = {k};
int c = input(), e = {k}, f = {k}, s = 0;""", {
    "size": ["8", "16", "24"],
    "type": ["int", "int", "int", "long", "unsigned", "short", "signed char"],
    "k": ["0", "0", "1", "2", "3", "5"],
    "limit": ["4", "8", "12", "16", "24", "{limit} - {k}"],
    "x": ["n", "n", "m", "i"],
    "end": ["e", "e", "f"],
    "from": ["{x} + {k}", "{x} + {k}", "{x} + c", "{x} - {k}", "{x}",
             "(go(0) ? {k} : {k}) + {x}", "{end} + {k}", "{limit}"],
    "body": ["{assign}\n{loop}\n{assign}\n{loop}\n{access}\n"],
    "loop": [
        "while ({x#1} < {limit} && ++fuel < 40) {\n{inside}{x#1}{step};\n}",
        "while ({x#1} < {limit} && ++fuel < 40) {\n{inside}}",
        "for (; {x#1} < {limit} && ++fuel < 40; {x#1}{step}) {\n{inside}}",
        "{x#1} = {limit};\nwhile ({x#1} > {k} && ++fuel < 40) {\n{inside}--{x#1};\n}",
    ],
    "inside": ["{inner}\n", "{assign}\n{inner}\n", "{inner}\n{access}\n",
               "{assign}\n{inner}\n{access}\n", "{inner}\n{inner}\n"],
    "inner": [
        "{end#1} = {x#1} + {k};\nwhile ({x#1} < {end#1} && ++fuel < 40) {\n{hit}{x#1}{step};\n}",
        "{end#1} = {from};\nwhile ({x#1} < {end#1} && ++fuel < 40) {\n{hit}{x#1}{step};\n{hit}}",
        "{end#1} = {from};\nif ({x} >= 0 && {end#1} <= {limit})"
        " for (; {x#1} < {end#1} && ++fuel < 40; {x#1}{step}) {\n{hit}}",
        "{end#1} = {from};\nwhile ({x#1} > {end#1} && ++fuel < 40) {\n--{x#1};\n{hit}}",
        "{end#1} = {x#1} + {k};\nwhile ({x#1} < {end#1} && ++fuel < 40) {\n{hit}{inner}\n{x#1}{step};\n}",
        "{end#1} = {from};\ndo {\n{hit}{x#1}{step};\n} while ({x#1} < {end#1} && ++fuel < 40);",
    ],
    "step": ["++", "++", "++", " += {k}"],
    "hit": ["{access}\n", "{access}\n", "{assign}\n{access}\n",
            "if ({cond}) break;\n{access}\n"],
    "cond": ["go(0)", "{x} >= {limit}", "{x} < 0", "{x} < {end}"],
    "assign": ["c &= 7;", "if (c < 0 || c > 5) goto out;", "{x} = {k};", "{end} = {from};",
               "if ({x} < 0) goto out;", "s += {x};", "c = input();"],
    "access": ["b[{x}] = 1;", "b[{x}] = 1;", "b[{x} + {k}] = 1;", "s = b[{end}];",
               "if ({cond}) b[{x}] = 1;"],
})

SHAPES["rows"] = Shape("""static int all(const int *__counted_by(rows * cols) q, unsigned rows, unsigned cols) {
  return 0;
}
static int both(const int *__counted_by(a + c) q, unsigned a, unsigned c) { return 0; }
static int four(const int *__counted_by(4 * a) q, unsigned a) { return 0; }
static int some(const int *__counted_by(n) q, __SIZE_TYPE__ n) { return 0; }
static int sall(const int *__counted_by(rows * cols) q, int rows, int cols) { return 0; }
static int again(const int *__counted_by(rows * cols) q, unsigned rows, unsigned cols) {
  return all(q, rows, cols);
}
static int over(const int *__counted_by(4 * a) q, unsigned a, unsigned c) {
  if (c * 4 <= a * 4) return four(q, c);
  return four(q, a);
}""", """int b[24] = {0}, s = 0;
{type} h = {dim}, w = {dim}, v = {dim}, j = 0, i = 0, x = 0, n = 0;
char *_Nullable __indexable p = 0;""", {
    "type": ["int", "int", "unsigned", "unsigned", "long", "__SIZE_TYPE__",
             "unsigned short", "signed char"],
    "k": ["0", "0", "0", "1", "2", "3"],
    "dim": ["input()", "input()", "(go(0) ? {huge} : {small})",
            "(go(0) ? {huge} : {small})", "(go(0) ? {small} : input())", "{small}"],
    "small": ["1", "2", "3", "4", "5", "8", "0"],
    "huge": ["65536", "65537", "0x40000001", "0x80000000u", "0x7fffffff",
             "0x100000001", "0x8000000000000001", "-1", "-5"],
    "most": ["0x7fffffff", "0x7fffffff", "24", "24", "0x7fff", "0xffffffffu",
             "0xffffffffffffffff"],
    "side": ["h", "w", "w", "v"],
    "body": ["{sign}\n{fit}\n{odd}\n{take}\n{odd}\n{nest}{odd}\n{nest}",
             "{sign}\n{take}\n{odd}\n{nest}{nest}",
             "{sign}\n{fit}\n{take}\n{nest}{nest}",
             "{sign}\n{deep}\n{odd}\n{layers}"],
    "sign": ["if (h <= 0 || w <= 0) goto out;", "if (h <= 0 || w <= 0) goto out;",
             "if (h < 0 || w < 0) goto out;", "if (w <= 0) goto out;", ";"],
    "fit": ["if (h > {most} / w) goto out;", "if (h > {most} / w) goto out;",
            "if (w != 0 && h > {most} / w) goto out;", "if (w > {most} / h) goto out;",
            "if (h > {most} / v) goto out;", "if (h > {k} + 6 || w > 6) goto out;", ";"],
    "take": ["if (h * w > 24) goto out;", "if (w * h > 24) goto out;",
             "n = h * w;\nif (n > 24) goto out;", "if (h * w > 24 + {k}) goto out;",
             "if (h > 24 / w) goto out;", "p = resize(h * w);",
             "n = h * w;\np = resize(n);", "p = resize((__SIZE_TYPE__)h * w);",
             "if ((__SIZE_TYPE__)h * w > 24) goto out;"],
    "deep": ["if (v <= 0 || w > {most} / v || h > {most} / (w * v)) goto out;\n"
             "if (h * (w * v) > 24) goto out;",
             "if (v <= 0 || w > {most} / v || w * v <= 0 || h > 24 / (w * v)) goto out;",
             "if (v <= 0 || h * (w * v) > 24) goto out;"],
    "layers": ["for (j = {k}; j < h && ++fuel < 80; ++j) {\n"
               "for (i = {k}; i < w * v && ++fuel < 80; ++i) {\n{odd}\n"
               "b[j * (w * v) + i] = 1;\n}\n}\n"],
    "nest": ["for (j = {k}; j < h && ++fuel < 80; ++j) {\n{row}}\n",
             "for (j = {k}; j < h && ++fuel < 80; ++j) {\n{row}}\n",
             "for (j = h; j > 0 && ++fuel < 80;) {\n--j;\n{row}}\n",
             "for (j = {k}; j <= h && ++fuel < 80; ++j) {\n{row}}\n",
             "for (j = {k}; j < {side} && ++fuel < 80; ++j) {\n{row}}\n",
             "for (i = {k}; i < w && ++fuel < 80; ++i) {\n"
             "for (j = {k}; j < h && ++fuel < 80; ++j) {\n{odd}\n{access}\n}\n}\n",
             "j = input();\nif (j < h{low}) {\n{row}}\n"],
    "low": [" && j >= 0", " && j >= 0", ""],
    "row": ["{odd}\nfor (i = {k}; i < w && ++fuel < 80; ++i) {\n{access}\n}\n",
            "for (i = {k}; i < w && ++fuel < 80; ++i) {\n{odd}\n{access}\n}\n",
            "for (i = {k}; i < {side} && ++fuel < 80; ++i) {\n{access}\n}\n{odd}\n",
            "i = w - 1 - {k};\nif (i >= 0) {\n{access}\n}\n",
            "x = j * w;\nfor (i = {k}; i < w && ++fuel < 80; ++i) {\nb[x + i] = 1;\n}\n"],
    "call": ["s = all(b, h, w);", "s = all(b, {side}, {side});", "s = four(b, {side});",
             "if ({side#1} * 4 <= 24) s = four(b, {side#1});",
             "if ({side#1} * 4u <= 24) s = four(b, {side#1});",
             "if ({side#1} * 4ul <= 96) s = some(b, {side#1});",
             "if ({side#1} + {side#2} <= 24) s = both(b, {side#1}, {side#2});",
             "if ({side#1} * {side#2} <= 24) s = all(b, {side#1}, {side#2});",
             "if ({side#1} * {side#2} <= 24) s = again(b, {side#1}, {side#2});",
             "if ({side#1} <= 6) s = over(b, {side#1}, {side#2});",
             "if ((int)({side#1} * {side#2}) >= 0 && (int)({side#1} * {side#2}) <= 24) "
             "s = sall(b, (int){side#1}, (int){side#2});"],
    "odd": [";", ";", ";", ";", "{call}", "{call}", "++{side};", "{side} = {side};",
            "{side} = {dim};", "if (go(0)) {side} = {side};", "++j;", "n = i;"],
    "access": ["b[j * w + i] = 1;", "b[j * w + i] = 1;", "b[w * j + i] = 1;",
               "b[(__SIZE_TYPE__)j * w + i] = 1;", "b[j * w + i + {k}] = 1;",
               "b[i * h + j] = 1;", "b[j * {side} + i] = 1;", "{call}",
               "if (p) p[j * w + i] = 1;", "if (p) p[j * w + i] = 1;"],
})

SHAPES["factors"] = Shape("""static int all(const int *__counted_by(a * b * c) q, unsigned a, unsigned b, unsigned c) {
  return 0;
}
static __SIZE_TYPE__ far(__SIZE_TYPE__ x) { return x; }""", """int b[24] = {0}, s = 0;
{type} h = far({dim}), w = far({dim}), c = far({dim}), j = 0, i = 0, k = 0, n = 0;""", {
    "type": ["int", "int", "int", "unsigned", "unsigned", "long", "__SIZE_TYPE__",
             "unsigned short"],
    "k": ["0", "0", "0", "1", "2"],
    "dim": ["input()", "{small}", "{small}", "{small}",
            "(go(0) ? {huge} : {small})"],
    "small": ["1", "2", "3", "4", "6", "0"],
    "huge": ["65536", "65537", "0x40000001", "0x80000001u", "0x7fffffff",
             "0x100000001", "0x8000000000000001", "-1", "-2"],
    "most": ["0x7fffffff", "0x7fffffff", "24", "0xffffffffu", "0xffffffffffffffff"],
    "last": ["c"] * 12 + ["4", "2"],
    "body": ["{sign}\n{fit}\n{take}\n{odd}\n{nest#1}{odd}\n{nest#2}",
             "{sign}\n{fit}\n{odd}\n{take}\n{nest#1}",
             "{sign}\n{take}\n{nest#1}{nest#2}"],
    "sign": ["if (h <= 0 || w <= 0 || c <= 0) goto out;",
             "if (h <= 0 || w <= 0 || c <= 0) goto out;",
             "if (h <= 0 || w <= 0 || c <= 0) goto out;",
             "if (h < 0 || w <= 0 || c <= 0) goto out;",
             "if (h < 0 || w < 0 || c < 0) goto out;", ";"],
    "fit": ["if (w > {most#1} / {last#1} || h > {most#1} / (w * {last#1})) goto out;",
            "if (w > {most#1} / {last#1} || h > {most#1} / (w * {last#1})) goto out;",
            "if (h > {most#1} / w || h * w > {most#1} / {last#1}) goto out;",
            "if (w > {most#1} / c || h > {most#1} / w / c) goto out;",
            "if (h > {most#1} / (w * {last#1})) goto out;",
            "if (h > 6 || w > 6 || c > 4) goto out;"],
    "size": ["h * w * {last}", "h * (w * {last})", "{last} * w * h", "(w * {last}) * h",
             "w * h * {last}", "(__SIZE_TYPE__)h * w * {last}",
             "(__SIZE_TYPE__)(h * w) * {last}"],
    "take": ["if ({size} > 24) goto out;", "if ({size} > 24) goto out;",
             "n = {size};\nif (n > 24) goto out;", "if ({size} > 24 + {k}) goto out;",
             "if (w * {last#1} == 0 || h > 24 / (w * {last#1})) goto out;"],
    "nest": ["for (j = {k}; j < h && ++fuel < 90; ++j) {\n"
             "for (i = {k}; i < w && ++fuel < 90; ++i) {\n{odd}\n"
             "for (k = {k}; k < {last} && ++fuel < 90; ++k) {\n{access}\n}\n}\n}\n",
             "for (j = {k}; j < h && ++fuel < 90; ++j) {\n"
             "for (i = {k}; i < w && ++fuel < 90; ++i) {\n{access}\n}\n{odd}\n}\n",
             "for (j = {k}; j < h && ++fuel < 90; ++j) {\n"
             "for (i = {k}; i < w * {last} && ++fuel < 90; ++i) {\n{odd}\n{access}\n}\n}\n",
             "for (k = {k}; k < {last} && ++fuel < 90; ++k) {\n"
             "for (j = {k}; j < h && ++fuel < 90; ++j) {\n"
             "for (i = {k}; i < w && ++fuel < 90; ++i) {\n{access}\n}\n}\n}\n",
             "j = input();\ni = input();\nk = input();\n"
             "if (j < h && i < w && k < {last}{low}) {\n{access}\n}\n",
             "for (i = {k}; i < {size} && ++fuel < 90; ++i) {\nb[i + {k}] = 1;\n}\n",
             "{whole}\n"],
    "low": [" && j >= 0 && i >= 0 && k >= 0", " && j >= 0 && i >= 0 && k >= 0",
            " && i >= 0 && k >= 0", ""],
    "whole": ["b[{size} - 1] = 1;", "b[(h - 1) * w * {last}] = 1;", "b[w * {last} - 1] = 1;",
              "b[h * w - 1] = 1;", "s = all(b, h, w, c);", "s = all(b, w, h, c);",
              "s = all(b, h, w, {last});"],
    "odd": [";"] * 12 + ["{whole}", "++{side};", "{side} = {side};",
                         "if (go(0)) {side} = {dim};"],
    "side": ["h", "w", "c"],
    "access": ["b[(j * w + i) * {last} + k] = 1;", "b[(j * w + i) * {last} + k] = 1;",
               "b[((__SIZE_TYPE__)j * w + i) * {last} + k] = 1;",
               "b[(j * w + i) * {last} + {k}] = 1;", "b[(j * w + i) * {last}] = 1;",
               "b[j * w * {last} + i] = 1;", "b[j * (w * {last}) + i] = 1;",
               "b[j * w * {last} + i * {last} + k] = 1;", "b[(k * h + j) * w + i] = 1;",
               "b[(k * w + i) * h + j] = 1;", "b[(h - 1 - j) * w * {last} + i] = 1;",
               "b[(j * {last} + k) * w + i] = 1;", "b[j * w + i] = 1;",
               "b[(__SIZE_TYPE__)(j - {k}) * w + i] = 1;"],
})

SHAPES["far"] = Shape("""typedef __SIZE_TYPE__ size;
static size far(size x) { return x; }""", """int b[24] = {0};
size v = far({any}), w = far({any}), a = far({any}), d = far({any});
size e = far({any}), g = far({any}), c = far({any});
size t = 0, ec = 0, gc = 0, aec = 0, dec = 0, p = 0, q = 0;""", {
    "any": ["(go(0) ? {value} : 1)", "(go(0) ? {value} : 0)", "{value}"],
    "value": ["0", "1", "1", "2", "100", "input()", "{huge}"],
    "huge": ["0x8000000000000000", "0xc000000000000000", "0xf000000000000000",
             "0xf000000000000000", "0xf000000000000000", "0xffffffffffffffff"],
    "k": ["0", "0", "1", "23"],
    "body": ["if (w > {least#1} || d > {least#1} || g > {least#1}) goto out;\n"
             "t = w + {huge#1};\nif (v > t) goto out;\n"
             "t = d + {huge#1};\nif (a > t) goto out;\n"
             "t = g + {huge#1};\nif (e > t) goto out;\n{some}\n"
             "if (c == 0) goto out;\n"
             "if (e > {most#1} / c) goto out;\nec = e * c;\n"
             "if (g > {most#1} / c) goto out;\ngc = g * c;\nif (ec == 0) goto out;\n"
             "if (a > {most#1} / ec) goto out;\naec = a * ec;\n"
             "if (d > {most#1} / ec) goto out;\ndec = d * ec;\nif (aec == 0) goto out;\n"
             "if (v > {most#1} / aec) goto out;\np = v * aec;\n"
             "if (w > {most#1} / aec) goto out;\nq = w * aec;\n{some}\n{access}\n{access}\n",
             "if (w > {least#1}) goto out;\nt = w + {huge#1};\nif (v > t) goto out;\n{some}\n"
             "if (a == 0 || e == 0 || c == 0) goto out;\n"
             "if (w > {most#1} / a) goto out;\ngc = w * a;\n"
             "if (gc > {most#1} / e) goto out;\ndec = gc * e;\nif (dec == 0) goto out;\n"
             "if (c > {most#1} / dec) goto out;\nq = dec * c;\n"
             "if (v > {most#1} / a) goto out;\nec = v * a;\n"
             "if (ec > {most#1} / e) goto out;\naec = ec * e;\nif (aec == 0) goto out;\n"
             "if (c > {most#1} / aec) goto out;\np = aec * c;\n{some}\n{access}\n{access}\n"],
    "least": ["0x0fffffffffffffff", "0x3fffffffffffffff", "0x7fffffffffffffff"],
    "most": ["0xffffffffffffffff"] * 6 + ["0x7fffffffffffffff", "24"],
    "part": ["v", "w", "a", "d", "e", "g", "c", "ec", "gc"],
    "some": [";"] * 8 + ["if ({part} > 23) goto out;", "if ({part} > {part}) goto out;",
             "if ({part} == 0) goto out;"],
    "access": ["b[p] = 1;"] * 5 + ["b[q] = 1;", "b[p - {k}] = 1;",
               "if (q < 24) b[p] = 1;", "if (p < 24) b[q] = 1;", "b[aec] = 1;",
               "if (q < 24 && v <= w) b[p] = 1;"],
})


SHAPES["strides"] = Shape("""static char *_Nullable __sized_by_or_null(a * b * c) made(int a, int b, int c) {
  if (a <= 0 || b <= 0 || c <= 0) return 0;
  if (a > 0x7fffffff / b || a * b > 0x7fffffff / c || a * b * c > 100) return 0;
  return resize(a * b * c);
}
static __SIZE_TYPE__ far(__SIZE_TYPE__ x) { return x; }""", """{type} h = far({dim}), w = far({dim}), c = far({count}), s = far({small});
int i = 0, j = 0, k = 0;""", {
    "type": ["int", "int", "int", "unsigned", "unsigned", "long", "short"],
    "dim": ["input()", "{small}", "{small}", "{small}", "(go(0) ? {huge} : {small})"],
    "count": ["{small}", "{small}", "{small}", "input()", "(go(0) ? {huge} : {small})"],
    "small": ["1", "2", "3", "4", "5", "0"],
    "huge": ["65536", "0x40000001", "0x80000001u", "0x7fffffff", "0x100000001", "-1"],
    "k": ["0", "0", "0", "1", "2"],
    "step": ["c", "2", "3", "1", "4"],
    "body": ["{sign}\n{range}\nchar *b = made({sizes});\nif (!b) return;\n{odd}\n{rows}{rows}",
             "{sign}\n{range}\nchar *b = made({sizes});\nif (!b) return;\n{odd}\n{rows}"],
    "sizes": ["h, w, c", "c, w, h", "w, c, h", "2, w, h", "3, h, w", "h, w, 1"],
    "sign": ["if (h < 1 || w < 1 || h > 1000 || w > 1000) return;",
             "if (h < 1 || w < 1 || h > 1000 || w > 1000) return;",
             "if (h <= 0 || w <= 0) return;", "if (h < 0 || w < 0) return;", ";"],
    "range": ["if (c < 1 || c > 4) return;", "if (c < 1 || c > 4) return;", "if (c != 2) return;",
              "if (c * 8 + s != 19 || s < 1 || s > 4) return;", "if (c * 3 > 9 || c * 3 < 6) return;",
              ";"],
    "odd": [";"] * 8 + ["++w;", "--h;", "c = {small};", "w = w - 1;", "if (go(0)) h = {small};"],
    "start": ["j * w * {step#1}", "j * w * {step#1}", "j * (w * {step#1})", "{step#1} * j * w",
              "j * w * c", "(h - 1 - j) * w * {step#1}", "j * w * {step#1} + {k}", "j * w"],
    "rows": ["for (j = {k}; j < (int)h && ++fuel < 90; ++j) {\n"
             "char *p = b + {start};\n{odd}\n{row}\n}\n"] * 4 +
            ["{\nchar *p = b + {k};\n{row}\n}\n",
             "if (s < 0 || s > 100) return;\n{\nchar *p = b + s;\n{row}\n}\n"],
    "row": ["for (i = {k}; i < (int)w && ++fuel < 90; ++i, p += {step#1}) {\n{access}\n}",
            "for (i = w - 1; i >= {k} && ++fuel < 90; --i, p += {step#1}) {\n{access}\n}",
            "for (i = w; i > {k} && ++fuel < 90; --i, p += {step#1}) {\n{access}\n}",
            "for (i = {k}; i < (int)w && ++fuel < 90; ++i) {\n{access}\n{jump}\np += {step#1};\n}",
            "for (i = {k}; i < (int)w && ++fuel < 90; ++i, p += {step#1}, k += {step#1}) {\n"
            "{access}\nb[k] = 1;\n}",
            "k = {start};\nfor (i = {k}; i < (int)w && ++fuel < 90; ++i, k += {step#1}) {\nb[k] = 1;\n}",
            "k = {start};\nfor (i = {k}; i < (int)w && ++fuel < 90; ++i) {\nb[k] = 1;\n{jump}\nk += {step#1};\n}",
            "for (i = {k}; i < (int)w && ++fuel < 90; ++i, p += s) {\n{access}\n{jump}\n}",
            "for (i = {k}; i < (int)w && ++fuel < 90; ++i) {\n{access}\nif (go(0)) {\np += {step#1};\ncontinue;\n}\n"
            "p += {step};\n}",
            "switch (c * 8 + s) {\ncase 17: case 18: for (i = w - 1; i >= 0 && ++fuel < 90; --i, p += 2) {\n"
            "{access}\n} break;\ndefault: break;\n}"],
    "jump": [";"] * 8 + ["if (go(0)) continue;", "if (go(0)) break;", "if (i == {k}) p += {k};",
                         "if (go(0)) c = {small};", "c = c - 1;", "if (go(0)) ++i;", "if (go(0)) --i;"],
    "access": ["p[0] = 1;", "p[0] = 1;", "p[{step#1} - 1] = 1;", "p[1] = 1;", "p[{k}] = 1;",
               "p[-1] = 1;", "b[(j * w + i) * {step#1}] = 1;"],
})

SHAPES["variable"] = Shape("""static char *_Nullable __sized_by_or_null(a * b + c) made(int a, int b, int c) {
  if (a < 0 || b < 0 || c < 0 || a > 40 || b > 40 || c > 40) return 0;
  return resize(a * b + c);
}""", """{type} n = input(), w = input(), s = input(), m = n;
int i = 0, j = 0, k = 0;""", {
    "type": ["int", "int", "int", "unsigned", "long", "short", "unsigned char"],
    "k": ["0", "0", "0", "0", "1", "2", "-1"],
    "v": ["n", "n", "n", "n", "m", "s"],
    "body": ["if ({low} || n > 5 || w > 8) return;\nif (s < 0 || s > 6) return;\n"
             "char *b = made({size});\nif (!b) return;\nchar *p = b;\n{loop}{loop}"],
    "low": ["n < 1 || w < 1", "n < 1 || w < 1", "n < 0 || w < 0", "n <= {k} || w <= {k}"],
    "size": ["n, w, 0", "n, w, 0", "w, n, 0", "n, w, s", "n, w * 2, 0", "n, w, {k} & 3"],
    "from": ["0", "0", "0", "s", "{k} & 3", "n * j", "n * w"],
    "head": ["i = 0; i < (int)w && ++fuel < 90; ++i", "i = 0; i < (int)w && ++fuel < 90; ++i",
             "i = 0; i < (int)w && ++fuel < 90; i++", "i = {k}; i < (int)w && ++fuel < 90; ++i",
             "i = 0; i <= (int)w && ++fuel < 90; ++i", "i = 0; i < (int)w && ++fuel < 90; i += 2",
             "i = 0; i < (int)w - 1 && ++fuel < 90; ++i", "i = 0; i < (int)w && ++fuel < 90; ++i, ++j"],
    "loop": ["{\nchar *p = b + ({from});\nfor ({head}) {\n{odd}\n{at}\n{odd}\np += {v};\n{odd}\n}\n{after}\n}\n",
             "{\nchar *p = b + ({from});\nfor ({head}, p += {v}) {\n{odd}\n{at}\n{odd}\n}\n{after}\n}\n",
             "k = {from};\nfor ({head}) {\n{odd}\nb[k] = 1;\n{odd}\nk += {v};\n}\nb[k] = 1;\n",
             "for (j = 0; j < 2 && ++fuel < 90; ++j) {\nchar *p = b + ({from});\nfor ({head}, p += {v}) {\n"
             "{at}\n{odd}\n}\n}\n",
             "{\nchar *p = b + ({from});\nfor ({head}) {\n{at}\nif (go(0)) {\np += {v};\ncontinue;\n}\n"
             "{odd}\np += {v};\n}\n}\n"],
    "at": ["p[0] = 1;", "p[0] = 1;", "p[n - 1] = 1;", "p[n] = 1;", "p[1] = 1;", "p[{k}] = 1;", "p[s] = 1;",
           "if (i > 0) p[-1] = 1;", "if (n > 2) p[2] = 1;"],
    "odd": [";"] * 16 + ["if (go(0)) n = {k};", "n = m;", "m = n;", "if (go(0)) --i;", "if (go(0)) ++i;",
                         "if (go(0)) continue;", "if (go(0)) break;", "if (go(0)) p = b;", "if (go(0)) k = 0;",
                         "if (go(0)) ++n;", "n = s;", "if (go(0)) --w;", "p += {k};", "if (go(0)) i = 0;"],
    "after": [";", "p[0] = 1;", "p[-1] = 1;"],
})

SHAPES["buffers"] = Shape("""static char *_Nullable __sized_by_or_null(a * b + c) made(int a, int b, int c) {
  if (a < 0 || b < 0 || c < 0 || a > 40 || b > 40 || c > 40) return 0;
  return resize(a * b + c);
}
static char two[2];""", """{type} w = input(), h = input(), r = input();
int j = 0, k = 0, d = input();""", {
    "type": ["int", "int", "unsigned", "unsigned", "long", "short"],
    "k": ["0", "1", "1", "1", "2", "3", "-1"],
    "low": ["w < 1 || h < 1", "w < 1 || h < 1", "w < 0 || h < 0", "w < {k}"],
    "body": ["if ({low} || w > 6 || h > 5) return;\n{range}\nint e = d == {k} ? 2 : {k};\n"
             "char *b = made({size});\nif (!b) return;\nchar *p = b;\n{rows}{rows}"],
    "range": ["if (r < 0 || r > {k}) return;", "if (r < 0 || r > 1) return;", "if (r < 0 || r >= h) return;",
              "if (d < 1) return;\nr = r & 1;", "r = r & {k};"],
    "size": ["2, w, 0", "2, w, 0", "h, w + 1, 0", "h, w + 1, 0", "h, w, {k} & 3", "h, w - 1, 0",
             "e & 3, w, 0", "h, w, h", "12, 1, 0", "4, 3, 0"],
    "row": ["r * w", "(j & 1) * w", "(~j & 1) * w", "(w + 1) * j", "j * (w + 1)", "(w + {k}) * j", "(w - 1) * j",
            "(j & {k}) * w", "j * w + j", "(e & 1) * w", "(1 - (j & 1)) * w",
            "(1 - r) * (w + {far})", "(1 - (j & 1)) * (w + {far})", "r * (w + {far})", "(r + 1) * (w + {k})",
            "(1 - r) * (w - {far})"],
    "far": ["1", "2", "7", "20"],
    "end": ["k < w", "k < w", "k < w", "k <= w", "k < w + {k}", "k < w - 1", "k < {k}"],
    "at": ["p[k] = 1;", "p[k] = 1;", "p[k + 1] = 1;", "p[k + {k}] = 1;", "p[0] = 1;",
           "b[{row} + k] = 1;", "b[{row}] = 1;"],
    "odd": [";"] * 14 + ["if (go(0)) w = {k};", "if (go(0)) ++w;", "if (go(0)) continue;", "if (go(0)) break;",
                         "if (go(0)) ++j;", "if (go(0)) r = {k};", "if (go(0)) --h;", "if (d == {k}) e = {k};",
                         "if (e >= 1) two[e - 1] = 1;"],
    "rows": ["for (j = 0; j < h && ++fuel < 90; ++j) {\n{odd}\np = b + {row};\n{odd}\n"
             "for (k = 0; {end} && ++fuel < 90; ++k) {\n{at}\n{odd}\n}\n{odd}\n}\n",
             "for (j = 0; j < h && ++fuel < 90; ++j) {\n{odd}\nif (d == {k}) {\np = b + {row};\n"
             "for (k = 0; {end} && ++fuel < 90; ++k) {\n{at}\n}\n}\n{odd}\n}\n",
             "p = b + {row};\nfor (k = 0; {end} && ++fuel < 90; ++k) {\n{odd}\n{at}\n}\n"],
})

SHAPES["again"] = Shape("""struct P { int a, n; };
static int get(struct P *p) { return p->a; }
static int sum(const int *p) { return p[0]; }""", """int b[4] = {0};
int c = input();
struct P other = {{k}, {k}}, *q = &other;
int *s = b;""", {
    "k": ["0", "1", "2", "3", "4"],
    "body": ["goto set;\ntop:;\nstruct P t = {t};\nint v[4] = {v};\n"
             "int n = {last};\n{block}set:;\nn = {k};\n{store}\n{store}\n"
             "{block}{fact}\n{fact}\n{access}\n"
             "if ({cond} && ++fuel < 40) goto top;\n"],
    "t": ["{{init}, {init}}", "{{init}, {k}}", "{.n = {init}}", "t", "*q",
          "{{k}, {k}}"],
    "v": ["{{last}, {last}, {k}, {k}}", "{{k}, {last}}", "{[2] = {last}}", "{0}"],
    "init": ["b[{early}]", "b[{early} - {k}]", "{early}", "{k}", "get(q)",
             "sum(s)", "(go(0) ? b[{early}] : {k})", "({ c = {early}; b[c]; })",
             "({ if (go(0) && ++fuel < 40) goto top; b[{early}]; })",
             "({ if (go(0)) goto set; b[{early}]; })",
             "({ for (;;) { c = b[{early}]; break; } c; })",
             "({ __label__ in, again; goto in; again:; int m = b[m - {k}]; in: m = {k};"
             " if (go(0) && ++fuel < 40) goto again; (int)sizeof(t) + m; })"],
    "last": ["b[{late}]", "b[{late} - {k}]", "{late}", "{init}",
             "(go(0) ? b[{late}] : {k})"],
    "early": ["t.a", "t.n", "q->a", "q->n", "s[0]", "c"],
    "late": ["{early}", "v[1]", "v[2]"],
    "held": ["{late}", "{late}", "n"],
    "store": ["t.a = {k}; t.n = {k};", "v[0] = {k}; v[1] = {k}; v[2] = {k};",
              "n = {k};", "q = &t;", "s = v;", "s = &v[1];", "s = &n;"],
    "fact": ["if ({held#1} < 0 || {held#1} > 3) goto out;",
             "if ({held#1} != {k}) goto out;", "{store}"],
    "cond": ["go(0)", "go(0)", "{held} < {k}"],
    "assign": ["{store}", "{store}", "{fact}", "c = {held};", "touch(s);"],
    "access": ["b[{held}] = 1;", "b[{held} - {k}] = 1;",
               "if ({held#1} >= 0 && {held#1} < 4) { {assign} b[{held#1}] = 1; }"],
})

SHAPES["conditions"] = Shape("""typedef __SIZE_TYPE__ size;
struct V { unsigned a, k; };
struct W { unsigned at, left, end; } _Invariant(at + left <= end && end <= 8);
struct X { int lo, by; size top; } _Invariant(2 * lo + by < top && top <= 8 && lo >= 0);
static void set_sum(short *__counted_by(n) p, unsigned n, unsigned i, unsigned k) _Pre(i + k < n) {
  p[i + k] = 1;
  p[i] = 1;
}
static void set_int(short *__counted_by(n) p, int n, int i, int k) _Pre(i + 2 * k < n) _Pre(i >= 0 && k >= -1) {
  p[i] = 1;
  if (k >= 0) p[i + 2 * k] = 1;
}
static void set_less(short *__counted_by(n) p, size n, size i, unsigned k) _Pre(i - k < n) {
  if (i >= k) p[i - k] = 1;
}
static void set_at(short *__counted_by(n) p, unsigned n, const unsigned *i) _Pre(*i < n) {
  p[*i] = 1;
}
static void set_field(short *__counted_by(n) p, unsigned n, struct V *v, unsigned k) _Pre(v->a + k <= n) _Pre(k >= 1)
    _Post(v->a <= n) {
  short x = p[v->a];
  x = p[v->a + k - 1];
  (void)x;
  v->a += k;
}
static void set_zero(struct V *v, unsigned *i) _Post(v->a == 0) { *i = 3; v->a = 0; }
static unsigned get(struct V *v, unsigned n) _Post(return == 0 || v->a + return <= n) {
  if (v->a >= n) return 0;
  v->k = 1;
  return n - v->a;
}
static int fits(const unsigned *i, unsigned k, unsigned n) _Post(return == 0 || *i + k < n) {
  if (k >= n || *i >= n - k) return 0;
  return 1;
}
static void change(unsigned *i) { *i += 1; }""", """short p[8] = {0};
unsigned n = 8, i = {far}, j = {far};
size k = {far};
int c = {far}, d = {far};
struct V v = {0, 1}, o = {1, 2}, *q = {pick};
struct W w = {0, 0, 8}, *t = &w;
struct X x = {0, 0, 8}, *e = &x;
unsigned *r = {place};""", {
    "far": ["input()", "input()", "{small}", "0xffffffffu", "0x80000000u", "0x7fffffff"],
    "small": ["0", "1", "2", "3", "7"],
    "pick": ["&v", "&v", "(go(0) ? &v : &o)", "&o"],
    "place": ["&i", "&i", "&j", "&v.a", "&o.k", "(go(0) ? &i : &j)", "&q->a"],
    "u": ["i", "j", "k", "v.a", "q->a", "q->k", "*r", "t->at", "t->left"],
    "s": ["c", "d", "e->lo", "e->by"],
    "body": ["{stmt}\n" * m for m in (4, 5, 6, 7)],
    "assign": ["{put}", "{put}", "{put}", "{ {guard} }", "change({place});", "touch(&c);", "r = {place};",
               "q = {pick};"],
    "put": ["i = {small};", "j = {u};", "i = {u} + {u};", "i = {u} - {u};", "k = {u};", "v.a = {u};", "q->k = {u};",
            "*r = {small};", "c = {small};", "d = c - 1;", "c += d;", "i++;", "j--;", "*r += {u};", "i = 8 - j;"],
    "cond": ["{u#1} + {u#2} < n", "{u#1} < n && {u#2} < n - {u#1}", "{u#1} <= t->left", "{u} < 8", "{u} == {small}",
             "{s} >= 0 && {s} < 4", "{u} > {u}", "fits({place}, {u}, n)", "c + 2 * d < 8", "c >= 0 && d >= 0",
             "{u#1} >= 1 && {u#1} <= n - q->a && q->a <= n"],
    "guard": ["if ({cond}) { {put} } else { {put} }", "if (!({cond})) goto out;", "if (!({cond})) goto out;",
              "if (!({cond})) goto out;"],
    "access": ["set_sum(p, n, {u}, {u});", "set_sum(p, 8, {u}, {small});", "set_int(p, 8, {s}, {s});",
               "set_less(p, 8, {u}, i);", "set_at(p, 8, {place});", "set_field(p, 8, {pick}, {u});",
               "set_zero({pick}, {place}); p[{u}] = 1;", "set_zero(q, {place});",
               "if (get(q, 8)) p[q->a] = 1;", "{ unsigned m = get(q, 8); {put} if (m) p[q->a + m - 1] = 1; }",
               "if (fits({place}, {u#1}, 8)) p[{u} + {u#1}] = 1;", "p[{u}] = 1;", "p[{u} + {u}] = 1;",
               "p[t->at + t->left - 1] = 1;", "if (t->left) p[t->at] = 1;", "p[2 * e->lo + {small}] = 1;",
               "if (e->by >= 0) p[2 * e->lo + e->by] = 1;", "p[e->lo] = 1;",
               "t->left -= {u};", "t->at += {u};", "{ {guard} t->left = t->left - {u#1}; t->at = t->at + {u#1}; }",
               "if ({u#1} <= t->left) { t->left -= {u#1}; {put} t->at += {u#1}; }", "t->left = t->end - t->at;",
               "t->at = {small};", "e->by = {s};", "e->lo = {s};", "if (e->by >= 2) { e->by -= 2; e->lo++; }",
               "e->by = -3; e->lo = {small};", "e->lo += {small};"],
    "compound": ["{ unsigned a = 0, l = n; while (l && ++fuel < 40) {\n_Invariant(a + l <= n);\n{stmt}\n"
                 "p[a] = 1;\na += {step#1}; l -= {step#1};\n} }",
                 "{ {guard} {access} }", "while ({cond} && ++fuel < 40) {\n{stmt}\n{stmt}\n}",
                 "if ({cond}) {\n{access}\n{stmt}\n}"],
    "step": ["1", "1", "2", "i"],
})

SHAPES["room"] = Shape("""struct G { int used, cap; } _Invariant(0 <= used && 0 <= cap && cap <= 8);
struct H { unsigned used, cap; };
static int more(struct G *g, int n) _Post(return == 0 || g->used + n <= g->cap) {
  if (n < 0 || n > 8 || go(0)) return 0;
  if (g->used > 8 - n) g->used = 8 - n;
  g->cap = 8;
  return 1;
}
static int has(struct G *g, int n) _Post(return == 0 || g->used + n <= g->cap) {
  return n <= g->cap - g->used;
}
static int nearly(struct G *g, int n) _Post(return == 0 || g->used + n <= g->cap + 1) {
  return n <= g->cap - g->used + 1;
}
static int more_of(struct H *h, unsigned n) _Post(return == 0 || h->used + n <= h->cap && h->cap <= 8) {
  if (n > 8 || go(0)) return 0;
  h->used = 0;
  h->cap = n;
  return 1;
}""", """short p[8] = {0};
struct G g = {0, 8}, f = {3, 4}, *q = {pick};
struct H h = {0, 8}, *t = &h;
int at = {far}, n = {far}, m = {far};
unsigned a = {far}, k = {far}, l = {far};
if (n < 1 || at < 0) goto out;""", {
    "far": ["input()", "{small}", "{small}", "0x7fffffff"],
    "small": ["0", "1", "2", "3", "7", "8"],
    "pick": ["&g", "&g", "(go(0) ? &g : &f)"],
    "s": ["at", "at", "n", "m", "q->used", "g.used"],
    "u": ["a", "a", "k", "l", "t->used"],
    "body": ["{stmt}\n" * m for m in (3, 4, 5)],
    "assign": ["{put}", "{put}", "{grow}", "{growu}", "q = {pick};"],
    "put": ["at = q->used;", "n = m;", "m = n;", "m = at;", "at += n;", "if ({s#1} >= 0) q->used = {s#1};", "a = t->used;",
            "t->used = {u};", "l = k;", "k = {small};", "n = {small};", "at--;", "a++;",
            "if ({s#1} >= 0 && {s#1} <= 8) q->cap = {s#1};"],
    "cond": ["go(0)", "go(0)", "{s} < {s}", "{u} < {u}", "at >= 0 && n >= 1", "{s} == {small}", "a <= t->cap && t->cap <= 8"],
    "count": ["n", "n", "n", "m", "{small}"],
    "less": ["{count#1} > q->cap - at", "{count#1} > q->cap - at", "at > q->cap - {count#1}", "{count#1} > q->cap - at + 1",
             "go(0)", "at + 1 > q->cap", "{count#1} > g.cap - at"],
    "sync": ["at = q->used;", "at = q->used;", "at = q->used;", "at = g.used;", ""],
    "fail": ["goto out;", "goto out;", "goto out;", "n = 1;", "{ at = 0; n = 1; }"],
    "grow": ["{ int c = {count#1}; if (c > q->cap - at) { q->used = at; if (!more(q, c)) {fail} {sync} } {put} "
             "if (c >= 1) { {access} p[at + c - 1] = 1; } }",
             "if ({less}) { q->used = at; if (!more(q, {count#1})) {fail} {sync} }",
             "if ({less}) { {put} if (!more({pick}, {count#1})) {fail} {sync} } else { {put} }",
             "if (go(0)) { if (!more(q, n)) goto out; at = q->used; } else if (n > q->cap - at) goto out;",
             "if (go(0)) { if (!more(q, n)) goto out; at = q->used; } else { if (!more(&f, n)) goto out; at = f.used; {put} }"],
    "tell": ["has", "has", "nearly"],
    "ask": ["if (!{tell}(q, {count#1})) if (!more(q, {count#1})) goto out;",
            "if (!{tell}(q, {count#1})) { {put} if (!more(q, {count#1})) goto out; }",
            "if (!{tell}(q, {count#1})) { if (!more(q, {count#1})) goto out; } else { {put} }"],
    "growu": ["if (t->cap > 8 || a > t->cap || k > t->cap - a) { if (!more_of(t, k)) {fail} a = t->used; }",
              "if (t->cap > 8 || k > t->cap - a) { if (!more_of(t, k)) {fail} a = t->used; {put} }",
              "if (a >= t->cap || k > t->cap - a) { if (!more_of(t, k)) {fail} a = t->used; } else if (t->cap > 8) goto out;"],
    "access": ["if (n >= 1) { {ask} p[q->used + n - 1] = 1; }", "if (m >= 1) { {ask} p[q->used + m - 1] = 1; }",
               "{grow} p[at + n - 1] = 1;", "{grow} p[at] = 1;", "{grow} p[at + n] = 1;", "{grow} p[q->used] = 1;",
               "{growu} if (k) p[a + k - 1] = 1;", "{growu} p[a + k] = 1;", "{growu} if (k > 1) p[a + 1] = 1;",
               "p[at + n - 1] = 1;", "if (k) p[a + k - 1] = 1;", "if (m >= 1) p[at + m - 1] = 1;"],
})



SHAPES["callers"] = Shape("""struct V { int a, k; };
static int cells[2];
static struct V pair;
static void put(int *p, int v) _Writes(p) { *p = v; }
static int *same(int *p) _Writes() { return p; }""", """short p[8] = {0};
int x = {small}, y = {small}, n = {small};
struct V o = {0, 1};
struct V *w = {pair};
int *r = {local}, *q = {any};
if (go(0)) *at = {small};
if (go(0)) *to = {small};""", {
    "small": ["0", "1", "3", "7", "8", "input()"],
    "local": ["&x", "&x", "&y", "&o.a", "&o.k"],
    "any": ["at", "to", "{local}", "(go(0) ? at : {local})", "(go(0) ? to : {local})", "&v->a", "&w->a",
            "same({local})", "same({local})"],
    "pair": ["v", "&o", "(go(0) ? v : &o)"],
    "outer": ["*at", "*at", "*to", "v->a", "v->k"],
    "read": ["{outer}", "{outer}", "{outer}", "*q", "w->a", "x", "n"],
    "body": ["{stmt}\n" * m for m in (5, 6, 7, 8)],
    "assign": ["{put}", "{put}", "{put}", "{put}", "if (!({cond})) goto out;", "if (!({cond})) goto out;",
               "q = {any};", "r = {local};", "w = {pair};"],
    "put": ["x = {small};", "y = {read};", "*r = {small};", "*r = {read};", "o.a = {small};", "touch(r);", "put(r, {small});",
            "put(&x, {read});", "*q = {small};", "put({any}, {small});", "*at = {small};", "v->a = {small};", "w->k = {small};",
            "n = {read};", "touch({any});", "o = (struct V){{small}, {small}};", "*w = (struct V){{small}, 1};"],
    "cond": ["{read#1} >= 0 && {read#1} < 8", "{outer#1} >= 0 && {outer#1} < 8", "{read} < {read}", "{read} == {small}"],
    "access": ["p[{outer}] = 1;", "p[{outer}] = 1;", "p[{read}] = 1;", "p[n] = 1;",
               "if ({outer#1} >= 0 && {outer#1} < 8) { {put} p[{outer#1}] = 1; }",
               "if ({read#1} >= 0 && {read#1} < 8) { {put} {put} p[{read#1}] = 1; }"],
}, "int *at, int *to, struct V *v",
    "&cells[0], go(0) ? &cells[0] : go(0) ? &pair.a : &cells[1], &pair")

SHAPES["together"] = Shape("""struct R { int at, left, half, size; char *__counted_by(size) data; } _Invariant(
0 <= at && 0 <= left && at + left <= size && size == 2 * half && size <= 16);
struct T { struct R a, b; int n; };
static char c4[4], c8[8], c16[16];
static struct R all;
static int first(struct R *r) _Writes() { return r->left > 0 ? r->data[r->at + r->left - 1] : 0; }
static int moved(struct R *r) {
  if (r->left > 0) {
    r->at++;
    r->left--;
  }
  return go(0);
}""", """struct R o = {.at = 2, .left = 6, .half = 4, .size = 8, .data = c8};
struct R g = {.at = 3, .left = 1, .half = 2, .size = 4, .data = c4};
struct T two = {.a = o, .b = g, .n = 1}, *t = &two;
struct R *q = {pick}, *e = {pick};
int n = {small}, k = {small}, x = {small};""", {
    "small": ["0", "1", "1", "2", "4", "8", "input()"],
    "pick": ["&o", "&o", "&g", "(go(0) ? &o : &g)", "r", "&two.a", "&all"],
    "body": ["{stmt}\n" * m for m in (3, 4, 5, 6)],
    "stmt": ["{row}"] * 7 + ["{access}"] * 4 + ["{compound}"] * 2 + ["{assign}"],
    "way": ["q->", "q->", "q->", "e->", "t->a.", "t->b."],
    "assign": ["q = {pick};", "e = {pick};", "e = q;", "n = {num};", "k = {num};", "x = {num};", "*e = *q;", "*q = *e;"],
    "num": ["{small}", "{small}", "{way}at", "{way}left", "{way}size", "n", "k", "{way}size - {way}at"],
    "between": [""] * 9 + ["x = n;\n", "k = {num};\n", "t->n = {num};\n", "x = q->data[0];\n", "x = e->data[e->at];\n",
                           "*e = *q;\n", "*q = *e;\n", "x = first(e);\n", "x = moved(e);\n", "q = e;\n", "e = q;\n",
                           "e->at = {small};\n", "q->data[q->at] = 1;\n", "if (go(0)) goto out;\n",
                           "if (q->left) x = q->data[q->at];\n", "x = go(0);\n", "t->a = t->b;\n"],
    "row": [
        "if ({way#1}left >= {step#1}) {\n{way#1}at += {step#1};\n{between}{way#1}left -= {step#1};\n}",
        "if ({way#1}at >= {step#1}) {\n{way#1}at -= {step#1};\n{between}{way#1}left += {step#1};\n}",
        "if (n >= 0 && {way#1}left >= n) {\n{way#1}at += n;\n{between}{way#1}left -= n;\n}",
        "if ({way#1}left >= {step#1}) {\n{way#1}at += {step#1}, {way#1}left -= {step#2};\n}",
        "while ({way#1}left > 0 && ++fuel < 40) {\n{access}\n{way#1}at++, {way#1}left--;\n}",
        "if (n >= 0 && n <= 4) {\n{way#1}at = n;\n{between}{way#1}left = 0;\n{between}{way#1}half = 4;\n"
        "{between}{way#1}data = {buffer}; {way#1}size = {eight};\n}",
        "if (go(0)) {\n{way#1}at = {few};\n{between}{way#1}left = {few};\n{way#1}half = 4;\n"
        "{way#1}data = c8; {way#1}size = 8;\n}",
        "if ({way#1}size - {way#1}at - {way#1}left >= {step#1}) {\n{way#1}left += {step#2};\n}",
        "{way#1}at += {way#1}left;\n{between}{way#1}left = {few};",
        "{way#1}left = 0;\n{between}{way#1}at = {few};\n{between}{way#1}at = {few};",
        "if (q->left >= {step#1}) {\nq->at += {step#1};\n*e = *q;\nq->left -= {step#1};\n}\n"
        "if (e->left > 0) {\nx = e->data[e->at + e->left - 1];\n}",
        "if (t->b.left >= {step#1}) {\nt->b.at += {step#1};\nt->a = t->b;\nt->b.left -= {step#1};\n}\n"
        "if (t->a.left > 0) {\nx = t->a.data[t->a.at + t->a.left - 1];\n}",
        "if (q->left >= {step#1}) {\nq->at += {step#1};\nx = {reads};\nq->left -= {step#1};\n}",
        "while ({way#1}left > 0 && ++fuel < 40) {\n{way#1}left--;\n}\n{end}",
        "while ({way#1}left > 0 && ++fuel < 40) {\n{way#1}at++, {way#1}left--;\n}\n{end}",
        "if ({way#1}left >= {step#1}) {\n{way#1}left -= {step#1};\n}\n{end}",
    ],
    "end": ["x = {way#1}data[{way#1}at + {way#1}left];", "x = {way#1}data[{way#1}at];",
            "if ({way#1}at < {way#1}size) {\nx = {way#1}data[{way#1}at];\n}"],
    "reads": ["first(q)", "first(q)", "moved(q)", "first({pick})"],
    "few": ["0", "0", "1", "2", "4", "n"],
    "eight": ["8", "8", "8", "4", "2 * {way#1}half"],
    "buffer": ["c8", "c8", "c8", "c16", "(go(0) ? c8 : c16)"],
    "step": ["1", "1", "1", "2"],
    "cond": ["go(0)", "go(0)", "{num} < {num}", "{way}left > 0"],
    "access": ["if ({way#1}left > 0) {\nx = {way#1}data[{way#1}at + {way#1}left - 1];\n}",
               "if ({way#1}left > 0) {\nx = {way#1}data[{way#1}at];\n}",
               "if ({way#1}size > 0) {\nx = {way#1}data[2 * {way#1}half - 1];\n}",
               "x = {way#1}data[{way#1}at + {way#1}left];", "if (n >= 0 && n < {way#1}left) {\nx = {way#1}data[{way#1}at + n];\n}",
               "x = first({pick});", "x = moved({pick});"],
}, "struct R *r", "&all")

SHAPES["absent"] = Shape("""struct L { int from, count; };
struct M { struct L in; int cap; };
static void take(char *_Nullable __counted_by_or_null(n) s, int n) {
  if (s && n > 0) s[n - 1] = 1;
}
static char *_Nullable __counted_by_or_null(k) cut(char *__counted_by(n) s, int n, int k) {
  return 0 <= k && k <= n ? s : 0;
}""", """int n = {size};
char *w = resize(n);
if (!w) return;
int i = {small}, j = {small}, k = {small};
struct L s = {i, j}, t = {0, n}, *r = &s, *u = go(0) ? &s : &t;
struct M m = {t, n}, *h = &m;
char *_Nullable p = 0, *_Nullable q = 0;""", {
    "size": ["4", "8", "8", "16"],
    "small": ["0", "1", "2", "3", "7", "8", "input()"],
    "p": ["p", "q"],
    "l": ["s", "t", "*r", "*u", "h->in", "m.in"],
    "v": ["i", "i", "j", "k", "s.from", "s.count", "r->from", "u->count", "t.count", "h->in.from", "m.cap"],
    "e": ["n", "n", "n", "j", "t.count", "u->count", "m.cap"],
    "made": ["w + {v}", "w + {v}", "w", "cut(w, n, {v})"],
    "body": ["{stmt}\n" * m for m in (4, 5, 6, 7)],
    "cond": ["{v} < {e}", "{v} < {small}", "{v} >= 0", "{v} <= {e}", "go(0)", "{p}", "!{p}", "{p#1} && {v} >= 0"],
    "in": ["if ({v#1} < 0 || {v#1} > {e#1}) goto out;", "if ({v#1} < 0 || {v#1} >= {e#1}) goto out;"],
    "assign": ["{put}", "{put}", "{in}", "{in}", "{set}", "{set}"],
    "put": ["i = {v};", "j = {v};", "k = {v};", "i = input();", "k = {e} - {v};", "{l} = {l};", "{l} = {l};",
            "{l} = (struct L){{v}, {e}};", "{l} = (struct L){.count = {v}};", "r->from = {v};", "u->count = {v};",
            "*h = (struct M){{l}, {e}};", "u = r;", "if ({v#1} < {small}) {v#1}++;",
            "k = go(0) ? {small} : {v};", "if (go(0)) i = {small}; else i = {v} + 1;"],
    "set": ["{p} = go(0) ? {made} : 0;", "{p} = {cond} ? {made} : 0;", "{p} = 0;\nif ({cond}) {p} = {made};",
            "if ({cond}) {p} = {made}; else {p} = 0;", "{p} = go(0) ? {made} : {p};", "{p} = {p};",
            "{p} = go(0) ? {made} : go(0) ? {made} : 0;"],
    "compound": ["while ({cond} && ++fuel < 40) {\n{stmt}\n{stmt}\n}", "if ({cond}) {\n{stmt}\n} else {\n{stmt}\n}",
                 "if ({cond}) {\n{stmt}\n}", "{in}\n{p#1} = {cond} ? w + {v#1} : 0;\n{stmt}\n"
                 "if ({p#1} && {v#1} < {e#1}) {p#1}[{e#1} - 1 - {v#1}] = 1;",
                 "for (int c = 0; c < 3 && ++fuel < 40; c++) {\n{access}\n{set}\n{stmt}\n}",
                 "if ({v#1} >= 0 && {v#1} < {e#1} && {v#2} >= 0 && {v#2} < {e#1}) {\nswitch (go(0) + 2 * go(0)) {\n"
                 "case 0: {p#1} = w + {v#1}; break;\ncase 1: {p#1} = w + {v#2}; break;\n"
                 "default: {p#1} = 0;\n}\n{stmt}\nif ({p#1} && {v#1} < {e#1}) {p#1}[{e#1} - 1 - {v#1}] = 1;\n}"],
    "access": ["{ take({cond} ? w + {v#1} : 0, {e} - {v#1}); }", "{ take({v#1} >= 0 ? w + {v#1} : 0, {e} - {v#1}); }",
               "{ take({p}, {e} - {v}); }", "{ take({p}, {v}); }",
               "if ({p#1} && {v} < {e}) {p#1}[0] = 1;", "if ({p#1} && {v#1} < {e#1}) {p#1}[{e#1} - 1 - {v#1}] = 1;",
               "if ({p#1} && {v#1} > 0) {p#1}[{v#1} - 1] = 1;", "if ({p}) w[{v}] = 1;", "if (!{p}) w[{v}] = 1;",
               "if ({v#1} >= 0 && {v#1} < {e}) w[{v#1}] = 1;", "if ({v} >= 0) w[{v}] = 1;"],
})

SHAPES["wraps"] = Shape("""struct D { int w, h; };
static void fill(char *__sized_by(n) p, __SIZE_TYPE__ n) {
  if (n) p[n - 1] = 1;
}
__unsafe __attribute__((alloc_size(1))) static void *_Nullable any(__SIZE_TYPE__ n) {
  return 0 < n && n <= 65536 ? resize(n) : 0;
}""", """int x = {small}, y = {small}, k = {small}, i = {small};
unsigned u = {small}, v = {small};
struct D d = {x, y}, *g = &d;
int c = {small};
short *_Nullable m = 0;
char *_Nullable s = 0;
int n = {size};
char *w = resize(n);
if (!w) return;
char *__indexable p = w, *__indexable q = w;""", {
    "size": ["4", "8", "16", "64", "256"],
    "small": ["1", "2", "3", "4", "8", "200", "255", "input()", "input()"],
    "o": ["x", "y", "k", "i", "u", "v", "g->w", "d.h", "c"],
    "s": ["x", "y", "k", "i", "c", "d.w", "g->h"],
    "one": ["1", "1u", "2u", "255u", "4294967295u", "-1", "65535"],
    "to": ["int", "unsigned", "unsigned char", "signed char", "short", "unsigned short", "long",
           "__SIZE_TYPE__", "_Bool", "unsigned long long"],
    "e": ["({to})({o} - {one})", "({to})({o} + {one})", "({to})(({to})({o} - {one}) + {one})",
          "{o} * {o}", "({to})({o} * {o})", "{o} + {o}", "{o} - {one}", "{o}", "({to})(({to}){o} - {o})"],
    "bytes": ["{o} * {o} * sizeof(short)", "{o} * {o} * 2", "4 * {o} * {o}", "{o} * sizeof(short)", "{e}"],
    "body": ["{stmt}\n" * m for m in (4, 5, 6, 7)],
    "cond": ["{s} < n", "{s} >= 1", "{s} < {o}", "{o} == {small}", "{e} < {o}", "go(0)", "{o} <= 8"],
    "guard": ["if ({s#1} < 1 || {s#1} > 8) goto out;", "if ({o#1} > 8) goto out;", "if ({s#1} < 0 || {s#1} >= n) goto out;"],
    "assign": ["{put}", "{put}", "{guard}", "{guard}"],
    "put": ["x = {e};", "y = {e};", "k = {e};", "i = {e};", "u = {e};", "v = {e};", "g->w = {e};", "d.h = {e};",
            "c = {e};", "p = w;", "q = w;"],
    "compound": ["if ({cond}) {\n{stmt}\n} else {\n{stmt}\n}", "if ({cond}) {\n{stmt}\n}",
                 "{guard}\nm = 0;\nif ({cond}) m = any({bytes#1});\n{change}\nif (m)\n{ fill((char *)m, {bytes#1}); }",
                 "{guard}\ns = 0;\nif ({cond}) s = resize({bytes#1});\n{change}\nif (s)\n{ fill(s, {bytes#1}); }",
                 "s = resize({bytes#1});\nif (!s) goto out;\n{change}\n{ fill(s, {bytes#1}); }",
                 "if ({o#1} <= n && {o#1} <= 64)\nfor (i = {o#1} - 1{suffix}; i >= 0 && ++fuel < 80; --i, p += {a}) {\n"
                 "if (go(0) || 1) p[0] = 1;\n}",
                 "if ({o#1} <= 8 && n >= 16) {\np = w; q = w;\nfor (i = {o#1} - 1{suffix}; i >= 0 && ++fuel < 80; --i, p += {a}, q += {a}) {\n"
                 "if (1) p[{a}] = 1;\nif (1) q[0] = 1;\n}\n}",
                 "if (n == 16) {\nk = 1;\ndo {\nif ({cond}) {\nk += {o} & 7;\nif (1) w[k++] = 1;\n} else {\nk += {b};\n}\n"
                 "} while (k < {b} && ++fuel < 80);\n}"],
    "suffix": ["", "u"], "a": ["1", "1", "2", "0"], "b": ["4", "8", "9", "10"],
    "change": [";", ";", "{put}", "if (go(0)) {put}"],
    "access": ["if ({s#1} >= 0 && {s#1} < n) w[{s#1}] = 1;", "if ({o#1} < n) w[{e#1}] = 1;",
               "if ({o#1} >= 1 && {o#1} <= n) w[({to})({o#1} - 1{suffix})] = 1;",
               "if ({o#1} >= 1 && {o#1} <= n) w[({to})(({to})({o#1} - 2) + 1{suffix})] = 1;",
               "if ({s#1} >= 0 && {s#1} < n) w[({to})({to}){s#1}] = 1;",
               "if ({s#1} >= 0 && {s#1} < n) w[({to})({to}){s#1}] = 1;",
               "if ({e#1} < n) w[{e#1}] = 1;", "if ({e#1} >= 0 && {e#1} < n) w[({to}){e#1}] = 1;"],
})

SHAPES["opposite"] = Shape("""struct B { __SIZE_TYPE__ size, used; };
static void fill(char *__counted_by(n) p, __SIZE_TYPE__ n) {
  if (n) p[n - 1] = 1;
}""", """int n = {size}, c = {small}, r = 0;
__SIZE_TYPE__ i = 0, left = 0, k = 1, m = {small};
unsigned u = {small}, v = {small};
char *w = resize(n);
if (!w || n < 1) return;
struct B b = {n, 0}, *g = &b;
char *__indexable p = w, *__indexable q = w;""", {
    "size": ["4", "8", "16", "64", "input() & 63"],
    "small": ["0", "1", "2", "3", "4", "8", "input()", "input()"],
    "o": ["i", "left", "k", "m", "u", "v", "g->used", "b.size"],
    "body": ["{stmt}\n" * m for m in (3, 4, 5, 6)],
    "cond": ["{o} < {o}", "{o} == {small}", "{o} == {o}", "go(0)", "c"],
    "start": ["n", "n", "n", "n - i", "n - m", "m", "b.size", "n + 1", "n / 2"],
    "at": ["0", "0", "0", "i", "m", "n - left", "1"],
    "most": ["4", "2", "3", "m", "8", "1"],
    "step": ["left < {most#1} ? left : {most#1}", "left < {most#1} ? left : {most#1}", "left > {most#1} ? {most#1} : left",
             "{most}", "m", "left"],
    "take": ["left -= k;", "left -= k;", "left -= k;", "left -= 1;", "left -= k / 2;", "left -= m;",
             "if ({cond}) left -= k; else left -= 1;", "left = left - k;", "left -= k; left -= 1;"],
    "add": ["p += k;", "p += k;", "p += k;", "p += k; p += 1;", "p += m;", "p = p + k;", "if ({cond}) p += k;"],
    "move": ["i += k;", "i += k;", "i += k;", "i += k + 1;", "i += m;", "if ({cond}) i += k;"],
    "use": ["fill(p, k);", "fill(p, k);", "if (k) p[k - 1] = 1;", "fill(p, left);", "fill(p, k + 1);", "p[0] = 1;"],
    "used": ["fill(w + i, k);", "if (k) w[i + k - 1] = 1;", "fill(w + i, left);", "w[i] = 1;", "fill(w + i, k + 1);"],
    "extra": ["", "", "", "{put}", "if ({cond}) continue;", "if ({cond}) {put}"],
    "guard": ["if (m > 8) goto out;", "if (n < 4) goto out;", "if (m > n) goto out;", "if (n < 1) goto out;", "if (i > n) goto out;"],
    "assign": ["{put}", "{guard}", "{guard}"],
    "put": ["i = {o};", "m = {o};", "k = {o};", "u = {o};", "v = {o} & 7;", "g->used = {o};", "left = {o};", "p = w;", "m = {small};",
            "c = input();"],
    "compound": ["if ({cond}) {\n{stmt}\n} else {\n{stmt}\n}",
                 "if ({start#1} <= n && {at#1} <= n) {\np = w + {at#1}; left = {start#1};\nwhile (left && ++fuel < 80) {\nk = {step};\n"
                 "if (go(0) || 1) { {use} }\n{add}\n{extra}\n{take}\n}\n}",
                 "{guard}\nleft = {start}; i = {at};\nwhile (left > 0 && ++fuel < 80) {\nk = {step};\n{used}\n{move}\n{extra}\n{take}\n}",
                 "if (n <= 32) {\nfor (r = 0; r < n / 4 && ++fuel < 80; ++r) {\nq = w + {row}; left = 4;\nwhile (left && ++fuel < 80) {\n"
                 "k = left < {most#1} ? left : {most#1};\nif (1) { fill(q, k); }\nq += k;\n{take}\n}\n}\n}",
                 "{guard}\nif ({x#1} > n) goto out;\nif ({x#1} == n) {\n{x#1} = input();\nif ({x#1} != {small}) goto out;\n}\nw[{x#1}] = 1;",
                 "{guard}\nif ({x#1} > g->size) goto out;\nif ({x#1} == g->size) {\n{x#1} = {o};\nif ({x#1} {not} {small}) goto out;\n}\n"
                 "w[{x#1}] = 1;"],
    "x": ["i", "m", "k", "g->used", "u"], "not": ["!=", "!=", ">"],
    "row": ["r * 4", "(n / 4 - r - 1) * 4", "r * 4 + 1", "(n / 4 - r) * 4"],
    "access": ["if ({o#1} < n) w[{o#1}] = 1;", "if (n >= 4 && {o#1} < 4) w[{o#1}] = 1;"],
})



SHAPES["segments"] = Shape("""struct S { int n, top, a[6], b[6]; } _Invariant(
    0 <= n && n <= 5 && 0 <= top && top <= 5 && 0 <= a[] && a[] <= 9 && 0 <= b[] && b[] <= 9);
static struct S one = {2, 4, {0, 1, 2, 3, 9, 9}, {9, 9}}, two = {5, 1, {9, 8, 1}, {0}};
static void clear(struct S *s, int lo, int hi, int m) _Pre(0 <= lo && hi <= 5 && 1 <= m)
    _Post(s->a[lo ... hi] < m) _Writes(s->a[lo ... hi]) {
  for (int i = lo; i <= hi; i++) {
    _Invariant(lo <= i && s->a[lo ... i - 1] < m);
    s->a[i] = 0;
  }
}
static void lift(struct S *s, int hi, int h) _Pre(hi <= 5 && 0 <= h && h <= 9)
    _Post(s->a[1 ... hi] >= h) _Writes(s->a[1 ... hi]) {
  for (int i = hi; i >= 1; i--) {
    _Invariant(i <= hi && h <= s->a[i + 1 ... hi]);
    s->a[i] = 9;
  }
}
static void spoil(struct S *s, int lo, int hi) _Pre(0 <= lo && hi <= 5) _Writes(s->a[lo ... hi]) {
  for (int i = lo; i <= hi; i++) s->a[i] = 9;
}
static void turn(struct S *s, int m) _Pre(1 <= s->n && s->a[1 ... s->n] < m)
    _Post(s->a[1 ... s->n] < m) _Writes(s->a[1 ... s->n]) {
  int v = s->a[1];
  s->a[1] = s->a[s->n];
  s->a[s->n] = v;
}
static void other(struct S *s) _Writes(s) { s->b[1] = 9; }
static void set(int *p, int v) _Writes(p) { *p = v; }""", """int m = {size}, h = {k}, i = {k}, j = input(), z = 0;
char *t = resize(m);
if (!t || {o}->n < 1) return;
struct S c = {3, 3, {9, 1, 1, 1, 9, 9}, {0}};""", {
    "size": ["2", "4", "7", "9"],
    "k": ["0", "1", "1", "2", "4", "5"],
    "o": ["s", "s", "s", "q"],
    "p": ["s", "s", "q", "(&c)"],
    "x": ["i", "i", "j", "{k}", "{o}->n", "{o}->top", "{o}->n + 1", "i + 1"],
    "end": ["{o}->n", "{o}->n", "{o}->top", "5", "{k}", "i", "i - 1"],
    "v": ["0", "1", "9", "{o}->a[{k}]", "m - 1", "h"],
    "body": ["{fill}\n" + "{stmt}\n" * n for n in (3, 4, 5, 6)],
    "fill": ["clear({p}, {k}, 5, m);", "clear(s, 1, s->n, m);", "clear(s, s->top, 5, m);",
             "clear(s, 1, s->n, m); clear(s, s->top, 5, m);",
             "for (i = 0; i < 5 && ++fuel < 40; i++) { _Invariant(0 <= i && s->a[1 ... i] < m); s->a[i + 1] = i < m ? i : 0; }",
             "for (s->n = 0, i = 0; i < 5 && ++fuel < 40; i++) { _Invariant(s->a[1 ... s->n] < m); "
             "if (((i ^ h) & 1) && s->n < 5) s->a[++s->n] = 0; }",
             "if (h >= 0) lift(s, 5, h);"],
    "assign": ["{put}", "{put}", "{put}", "{put}", "{fill}"],
    "put": ["i = {k};", "i++;", "i--;", "j = {k};", "{o}->n = {k};", "{o}->top = {k};",
            "if ({o#1}->n < 5) {o#1}->n++;", "if ({o#1}->n > 0) {o#1}->n--;",
            "if ({o#1}->n < 5) {o#1}->a[++{o#1}->n] = {small};", "if ({o#1}->top > 0) {o#1}->a[--{o#1}->top] = {small};",
            "if ({x#1} >= 0 && {x#1} <= 5) {o}->a[{x#1}] = {small};", "if ({x#1} >= 0 && {x#1} <= 5) {o}->a[{x#1}]++;",
            "if ({x#1} >= 0 && {x#1} <= 5 && {v#1} >= 0 && {v#1} <= 9) {p}->a[{x#1}] = {v#1};",
            "{o}->a[{k}] = {small};", "{o}->b[{k}] = 9;",
            "spoil({p}, {k}, {o}->n);", "spoil({p}, {k}, {k});", "if ({o#1}->n < 5) spoil({o#1}, {o#1}->n + 1, 5);",
            "if ({o#1}->n >= 1) turn({o#1}, m);", "other({p});", "set(&z, 9);", "touch(&z);", "*{o} = *{o};", "c = *{o};", "*{o} = c;"],
    "small": ["0", "0", "1", "9", "{o}->a[{k}]"],
    "cond": ["go(0)", "(h ^ i) & 1", "(j & 2) == 0", "i < {k}", "{o}->n < {o}->top", "{o}->a[{k}] < m", "{o}->n >= {k}"],
    "access": ["t[{p}->a[{k}]] = 1;", "t[s->a[{k}]] = 1;", "if (s->n >= 1) t[s->a[s->n]] = 1;", "t[s->a[s->top]] = 1;",
               "if ({x#1} >= {k} && {x#1} <= {end}) if ({x#1} >= 0 && {x#1} <= 5) t[{o}->a[{x#1}]] = 1;",
               "if ({x#1} >= {k} && {x#1} <= {end}) if ({x#1} >= 0 && {x#1} <= 5) { {put} t[{o}->a[{x#1}]] = 1; }",
               "for (i = {k}; i <= {o#1}->n && ++fuel < 40; i++) { t[{o#1}->a[i]] = 1; {put} }",
               "for (i = {o#1}->top; i <= 5 && ++fuel < 40; i++) { {put} if (i >= 0 && i <= 5) t[{o#1}->a[i]] = 1; }",
               "for (i = {k}; i <= s->n && ++fuel < 40; i++) { _Invariant(0 <= i && s->a[1 ... s->n] < m); {put} t[s->a[1]] = 1; }",
               "while (s->n >= 2 && s->top > 0 && ++fuel < 40) { _Invariant(s->a[1 ... s->n] < m && s->a[s->top ... 5] < m); "
               "j = s->a[1]; s->a[1] = s->a[s->n--]; {put} t[j] = 1; s->a[--s->top] = j; t[s->a[s->top]] = 1; }",
               "if ({x#1} >= 1 && {x#1} <= {end}) if ({x#1} <= 5 && {o#1}->a[{x#1}] - h < m) t[{o#1}->a[{x#1}] - h] = 1;",
               "if ({x#1} >= 1 && {x#1} <= 5 && s->a[{x#1}] - h < m) { {put} t[s->a[{x#1}] - h] = 1; }"],
}, "struct S *s, struct S *q", "&one, go(0) ? &one : &two")

SHAPES["apart"] = Shape("", """int z = 0, j = input(), c = {k};
unsigned n = (unsigned)(input() & 3);
char *t = resize({size});
char *u = resize((int)n + {size});
if (!t || !u) return;
char *__bidi_indexable p = t{start}, *__bidi_indexable e = t + {end}, *__bidi_indexable f = e;
{other}
{begin}""", {
    "size": ["8", "9", "9", "10", "11", "12", "13", "16"],
    "other": ["", "", "", "if ({cond}) { p = u + n; e = u + n + {end}; f = e; }", "p = u + n; e = p + {end}; f = e;"],
    "start": ["", "", " + 1", " + 2", " + n"],
    "end": ["8", "8", "8", "7", "9", "12", "n"],
    "k": ["1", "2", "2", "3", "4", "4", "6", "8"],
    "begin": ["", "", "p += {k};", "if ({cond}) p += {k};", "p += c;", "p += n;"],
    "body": ["{stmt}\n", "{stmt}\n{stmt}\n", "{stmt}\n{stmt}\n{stmt}\n"],
    "assign": ["p += {k};", "p = e - {end};", "p = f;", "e = p + {end};", "c = {k};", "n++;", "p = t{start};", "touch(&z);", "e--;"],
    "cond": ["go(0)", "j & 1", "(j & 2) == 0", "n > 1", "p < e", "z == 0"],
    "step": ["p += {k};", "p += {k};", "p += c;", "if ({cond}) p += {k};", "if ({cond}) p += {k}; else p += {k};",
             "p += j & {k};", "p++; p++;", "p -= {k};", "{assign} p += {k};", "p += {k}; {assign}", "if ({cond}) continue; p += {k};",
             "p += 2; if ({cond}) break; p += 2;"],
    "test": ["p < e", "p < e", "p < e", "p != e", "p + 1 < e", "p <= e", "e > p"],
    "at": ["0", "1", "1", "2", "3", "3", "4", "7"],
    "access": ["while ({test} && ++fuel < 40) { p[{at}] = 1; {step} }",
               "while ({test} && ++fuel < 40) { p[0] = p[{at}]; {step} }",
               "do { {assign} } while (*++p >= 0 && *++p >= 0 && {test} && ++fuel < 40);",
               "do { } while (*++p >= 0 && *++p >= 0 && *++p >= 0 && *++p >= 0 && {test} && ++fuel < 40);",
               "for (int i = 0; i < 3 && ++fuel < 40; i++) { {begin} while ({test} && ++fuel < 40) { p[{at}] = 1; {step} } {assign} }",
               "for (int i = 0; i < 3 && ++fuel < 40; i++) { if ({cond}) continue; p += 2; do { } while (*++p >= 0 && *++p >= 0 && {test}); p = e - {end}; }",
               "for (unsigned char i = 0; ++fuel < 90; i += 3) if (i < {end}) t[i + 1] = 1;"],
})
SHAPES["kept"] = Shape("""struct F { unsigned w, size, at, look; } _Invariant(size == 2 * w && w <= 16 && 4 <= w && at + look <= size);
static struct F one = {4, 8, 7, 1}, two = {8, 16, 3, 9};
static void slide(struct F *s) _Post(s->at + 4 <= s->size) {
  unsigned w = s->w;
  if (s->at >= w + (w - 4)) { s->look = 0; s->at -= w; }
  for (int i = 0; i < 2; i++) s->look = 0;
}
static void eat(struct F *s, unsigned n) _Pre(n <= s->look) _Writes(s) { s->look -= n; s->at += n; }""", """int k = 0, left = input(), z = 0, j = input();
char *t = resize((int)s->size), *u = resize({size});
if (!t || !u) return;""", {
    "size": ["3", "4", "4", "5"],
    "most": ["8", "12", "16", "16", "20"],
    "body": ["{stmt}\n", "{stmt}\n{stmt}\n", "{stmt}\n{stmt}\n{stmt}\n"],
    "assign": ["slide(s);", "slide(s);", "if (s->look >= {n#1}) eat(s, {n#1});", "touch(&z);", "left = {most};", "k = {n};", "s->look = 0;", "s->look = 0;\ns->at = {n};"],
    "n": ["0", "1", "2", "3"],
    "cond": ["go(0)", "j & 1", "k > 0", "left > 4", "s->at > 2"],
    "by": ["4", "4", "4", "3", "5"],
    "inv": ["0 <= k && 4 * k + left <= {most}", "0 <= k && 4 * k + left <= {most}", "0 <= k", "0 <= k && k + left <= {most}", "0 <= k && k <= {size}"],
    "access": ["slide(s);\nt[s->at + {n}] = 1;", "slide(s);\n{assign}\nt[s->at + {n}] = 1;",
               "k = 0;\nif (left <= {most}) while (left > 0) { _Invariant({inv}); u[k++] = 1; left -= {by}; }",
               "k = 0;\nif (left <= {most}) while (left > 0) { _Invariant({inv}); if ({cond}) { u[k++] = 1; left -= {by}; } else left -= {by}; }",
               "k = 0;\nif (left <= {most}) while (left > 0 && ++fuel < 40) { _Invariant({inv}); u[k++] = 1; left -= {by}; {assign} }",
               "for (k = 0; k < 4 && ++fuel < 40; k++) { slide(s); if ({cond}) t[s->at + {n}] = 1; else {assign} }",
               "do { slide(s); if ({cond}) break; {assign} } while (go(0) && ++fuel < 40);\nt[s->at + {n}] = 1;"],
}, "struct F *s", "go(0) ? &one : &two")
SHAPES["calls"] = Shape("""struct T { int k, v; };
struct Q { int n; struct T t[6]; };
static struct Q kept = {0};
static struct T made(int *p) _Post(0 <= *p && *p < 6) _Writes(p) { *p = *p & 1 ? 5 : 0; struct T t = {1, 2}; return t; }
static struct T same(int k) _Writes() { struct T t = {k, k}; return t; }
static struct T less(int *p) _Pre(0 < *p && *p <= 6) _Post(0 <= *p && *p < 6) _Writes(p) { *p -= 1; struct T t = {1, 2}; return t; }
static int next(int *p) _Post(0 <= return && return < 6) _Post(0 <= *p && *p < 6) _Writes(p) { *p = *p & 1 ? 5 : 1; return 5; }""", """int i = {k}, j = input();
struct T a[6] = {0}, b[6] = {0};
struct Q *q = &kept;
q->n = {k};
unsigned char s[6] = {0};
int x[6] = {0}, y[6] = {0};
int *p0 = x, *p1 = y;""", {
    "k": ["0", "3", "5", "6", "7", "input()"],
    "body": ["{stmt}\n", "{stmt}\n{stmt}\n", "{stmt}\n{stmt}\n{stmt}\n"],
    "place": ["i", "i", "j", "q->n"],
    "to": ["a[{place}]", "a[{place}]", "a[i++]", "a[next(&{place})]", "q->t[{place}]"],
    "from": ["made(&{place})", "made(&{place})", "same({place})", "b[{place}]", "b[next(&{place})]", "(made(&{place}), b[{place}])"],
    "assign": ["i = {k};", "j = {k};", "q->n = {k};", "touch(&{place});", "i++;"],
    "cond": ["go(0)", "0 <= i && i < 6", "0 <= j && j < 6", "0 <= q->n && q->n < 6", "0 < i && i <= 6"],
    "access": ["{to} = {from};", "{to} = {from};", "{to} = {from};",
               "if (0 < i && i <= 6) a[i] = less(&i);",
               "a[next(&{place})].k = b[{place}].k;",
               "a[{place}].k = made(&{place}).k;",
               "a[{place}].k += next(&{place});",
               "a[(i = {k}, 0)] = less(&i);",
               "a[{place}] = ({ if ({cond}) goto out; {from}; });",
               "a[{place}] = {cond} ? {from} : same(1);",
               "b[0].k = *(({ if (!({cond})) goto out; p0; }) + s[{place}]);",
               "*(s[{place}] ? &p0 : &p1) = ({ if (!({cond})) goto out; p1; });",
               "*(s[{place}] ? &p0 : &p1) += ({ if (!({cond})) goto out; 0; });",
               "b[same(a[{place}].k + next(&{place})).k * 0 + {place}] = {from};"],
})

SHAPES["ends"] = Shape("""struct E { int head; char a[6]; char b[6]; short w[3]; union { char c[6]; short h[3]; } u; };
static struct E one, two;
static void set(struct E *s, int i, char c) { if (0 <= i && i < 6) s->a[i] = c; }
static void fill(struct E *s) {
  for (int i = 0; i < 6; i++) { s->a[i] = 1; s->b[i] = 2; s->u.c[i] = 1; }
}""", """struct E own = {0};
fill(s); fill(q); fill(&own);
int i = {k}, k = 0, m = input(), n = input();
if (!(0 <= m && m < 6)) m = {k};
if (!(0 <= n && n < 6)) n = m;
char *__bidi_indexable p = {array};""", {
    "k": ["0", "1", "2", "3", "4", "5"],
    "o": ["s", "s", "s", "s", "s", "s", "q", "(&own)"],
    "array": ["{o}->a", "{o}->a", "{o}->a", "{o}->b", "{o}->u.c"],
    "index": ["{k}", "m", "m", "n", "k", "i", "m + 1", "m - 1", "5 - m"],
    "value": ["0", "1", "1", "2", "-1", "n"],
    "body": ["{zero}\n{stmt}\n{search}\n", "{zero}\n{zero}\n{stmt}\n{stmt}\n{search}\n", "{zero}\n{search}\n{stmt}\n{search}\n"],
    "put": ["{array}[{index}] = {value};", "{array}[{index}] = {value};", "{o}->head = {value};", "{o}->w[{k} % 3] = {value};",
            "{o}->u.h[{k} % 3] = {value};", "*p = {value};", "p[{index}] = {value};", "set({o}, {index}, {value});",
            "if ({cond}) {array}[{index}] = {value};", "if ({index#1} >= 0 && {index#1} < 6) {array}[{index#1}] = {value};"],
    "zero": ["{array}[m] = 0;", "{array}[m] = 0;", "{array}[{k}] = 0;", "{array}[n] = 0;", "p = {array}; p[m] = 0;"],
    "assign": ["{put}", "{put}", "{put}", "k = 0;", "k = {k};", "i = m;", "p = {array};", "m = {k};", "n = m;", "touch(&i);"],
    "cond": ["go(0)", "m < n", "m > 0", "n < m", "{array}[{k}] == 0", "k < m"],
    "access": ["{zero}", "{put}", "{search}"],
    "search": ["{ k = 0; while ({array#1}[k] && ++fuel < 90) { k++; } }",
               "{ k = 0; while ({array#1}[k] == 1) { {put} k++; if (++fuel > 90) break; } }",
               "{ k = 0; while ({array#1}[k]) { {array#1}[k] = {value}; k++; if (++fuel > 90) break; } }",
               "{ k = 0; for (i = 1; i < 4; i++) { {put} if ({array#1}[k] == i) { while ({array#1}[k] == i) { k++; if (++fuel > 90) break; } } } }",
               "{ k = 0; for (i = 1; i < 4; i++) while ({array#1}[k] == i) { {put} k++; if (++fuel > 90) break; } }",
               "{ p = {array}; while (*p) { p++; if (++fuel > 90) break; } }",
               "{ p = {array}; while (*p) { *p = {value}; p++; if (++fuel > 90) break; } }"],
}, "struct E *s, struct E *q", "&one, go(0) ? &one : &two")

SHAPES["moved"] = Shape("""typedef __SIZE_TYPE__ size;
static size line(const char *__bidi_indexable t, size from) _Pre(_Terminated(t + from))
    _Post(from <= return && _Terminated(t + return)) _Writes() {
  size at = from;
  for (; t[at]; at++) if (t[at] == 2) return at + 1;
  return at;
}
static int seek(const char *__bidi_indexable t, int from) _Pre(0 <= from && _Terminated(t + from - 1))
    _Post(0 <= return && _Terminated(t + return)) _Writes() {
  if (from > 0 && from < 9 && t[from - 1]) return from;
  return 0;
}
static size copy(char *__bidi_indexable t, size from, size to) _Pre(to <= from && _Terminated(t + from))
    _Post(from <= return && _Terminated(t + return)) _Writes(t) {
  size at = from;
  while (t[at] && t[at] != 2) { _Invariant(to <= at); t[to] = t[at]; to++; at++; }
  return at;
}
static int back(const char *__bidi_indexable t, int from) _Pre(_Terminated(t + from)) _Writes() {
  int sum = 0;
  for (int i = 0; i < from; i++) sum += t[i];
  return sum + t[0] + t[from];
}
static size ends(char *__bidi_indexable t, size at) _Pre(_Terminated(t + at)) _Post(_Terminated(t + return)) _Writes(t) {
  while (t[at]) at++;
  t[at] = 0;
  return at;
}
static int fill(char *__bidi_indexable t) _Post(_Terminated(t + 0)) _Writes(t) { t[0] = 2; t[1] = 0; return 0; }
static char *__bidi_indexable same(char *__bidi_indexable t) _Writes() { return t; }
static char text[8] = {1, 2, 1, 1, 2, 1, 1, 1};
static const char few[2], some[7];
static void put(char *__counted_by(8) t _Noescape, size i, char c) _Writes(t) { if (i < 8) t[i] = c; }""", """int x = input();
char a[8] = {1, {v}, 2, {v}, 1, {v}, 1, 0}, b[8] = {{v}, 1, {v}, 2, 1, 0, {v}, {v}};
size i = {k}, j = {k}, n = (size)input(), m = 0;
char *__bidi_indexable p = {text}, *__bidi_indexable q = {text};
char *__bidi_indexable y = s;
b[7] = 0;
{view}""", {
    "v": ["0", "1", "1", "2", "x"],
    "k": ["0", "1", "2", "3", "5", "7"],
    "text": ["a", "b", "a", "a + {k}", "s", "s", "s + {k}", "s - 1", "s + r"],
    "t": ["a", "b", "s", "s", "s", "p", "p", "q", "y", "y"],
    "w": ["a", "b", "s", "s", "s", "p", "p", "q", "y", "y"],
    "e": ["a", "b"],
    "l": ["s", "s", "p", "q", "y"],
    "at": ["{k}", "i", "i", "j", "r", "r", "n", "m", "i + 1", "i - 1", "r + {k}", "j + i"],
    "assign": ["i = {at};", "j = {at};", "m = {at};", "{w}[{at}] = {v};", "{w}[{at}] = {v};", "{w}[{at}] = 0;", "put(a, {at}, {v});",
               "i = r;", "r = i;", "p = {text};", "q = p;", "s = p;", "m = i; i += j - m; j = m;", "touch(&x);", "if ({cond}) i++;",
               "{ {e#1}[7] = 0; __unsafe { char *u = __unsafe_null_terminated_from_indexable({e#1}); {l} = __unsafe_null_terminated_to_indexable(u); } }"],
    "cond": ["go(0)", "i < j", "j <= i", "{t}[{at}]", "{t}[{at}] == 0", "i <= r", "x > 0", "m + 1 < i"],
    "call": ["{ i = line({t#1}, {at}); }", "{ j = line({t#1}, {at}); }", "{ r = line({t#1}, {at}); }", "{ i = copy({w#1}, {at}, {at}); }", "{ r = ends({w#1}, {at}); }",
             "if ({t#1}[{at#1}]) i = line({t#1}, {at#1} + 1);", "{ x = seek({t#1}, x); }", "{ i = (size)seek({t#1}, (int)i); }", "{ r = copy({w#1}, r, i); }"],
    "view": ["", "__unsafe { char *u = __unsafe_null_terminated_from_indexable(b); y = __unsafe_null_terminated_to_indexable(u); }"],
    "source": ["same({l})", "same({l})", "{l}"],
    "from": ["s, r", "s, r", "y, 0", "y, 0", "s, i", "y, i", "p, i", "y, j", "s, r + 1", "a, i", "q, 0", "p, {k}"],
    "zero": ["b[{k}] = 0; p = b; i = {k};", "a[7] = 0; i = {k};", "p = s; i = r;", "p = y; i = 0;", "if (r < 9) s[r] = 0;", "{put}"],
    "trip": ["{ {zero} i = line({from}); {put} if ({t#1}[i]) x = {t#1}[i + 1]; }",
             "{ {zero} i = line({from}); {put} j = line({l}, i); {put} x = {l}[{at}]; }",
             "{ {zero} i = copy({from}, {small}); {put} x = {l}[{at}]; }",
             "{ {zero} if ({t#1}[{at#1}]) { {put} i = line({t#1}, {at#1} + 1); {put} x = {t#1}[i]; } }",
             "{ {zero} if ({t#1}[{at#1}] && {t#1}[{at#1} + 1] == 2) { i = line({t#1}, {at#1} + 2); x = {t#1}[i]; } }",
             "{ {zero} x = {l#1}[i] ? 1 : 0; x = seek({l#1}, x); x = {l#1}[x]; }",
             "{ {zero} i = 0; j = 0; while ({l#1}[i] && ++fuel < 40) { _Invariant(j <= i); if ({l#1}[i] == 2) { m = copy({l#1}, i + 1, j); j += m - i; i = m; } else { {l#1}[j] = {l#1}[i]; i++; j++; } {put} } {l#1}[j] = 0; }",
             "{ {zero} i = 0; while ({l#1}[i] && ++fuel < 40) { if ({l#1}[i] == 2 && {l#1}[i + 1]) i = line({l#1}, i + 2); else i++; {put} } x = {l#1}[i]; }",
             "{ a[7] = 0; n = (size)x; if (-3 < x && x < 9) { p = {edge}; x = back(p, {near}); } }",
             "{ {zero} if ({t#1}[{at#1}]) { p = {edge}; x = back(p, {near}); } }",
             "{ {zero} i = line({from}); {put} x = {l}[i + {step}]; }",
             "{ i = line({from}); x = few[i]; }", "{ i = line({from}); x = some[i]; }",
             "{ i = line(s, r); x = s[i + {step}]; }", "{ i = line(y, 0); x = {few}[i]; }",
             "{ {zero} x = {l#1}[r + {step}]; if (x) x = {l#1}[r + 1]; }",
             "{ b[7] = 0; i = line(b, 7); x = {buf}[i + {step}]; }",
             "{ {zero} i = ends({from}); {put} x = {l}[{at}]; }",
             "{ char *__bidi_indexable z = {source} + {step}; fill(z); {put} i = 0; while (z[i]) i++; }",
             "{ p = {text}; p += {step}; fill(p); {put} x = p[0]; }",
             "{ char *__bidi_indexable z = {source} + {step}; fill(z); {put} x = z[{step}]; }"],
    "edge": ["a", "a - 1", "a + {k}", "s - 1", "y", "y - 1", "p - 1", "p"],
    "near": ["0", "1", "-1", "2", "x", "x + 1", "(int)i", "(int)i - 1", "(int)r + 1", "6", "7", "8"],
    "few": ["few", "some"],
    "step": ["0", "1", "1", "2"],
    "buf": ["a", "b", "y", "s"],
    "small": ["0", "0", "i", "j", "r"],
    "body": ["{trip}\n{trip}\n", "{trip}\n{trip}\n{trip}\n", "{trip}\n{stmt}\n{trip}\n", "{trip}\n{call}\n{scan}\n", "{stmt}\n{trip}\n{scan}\n"],
    "put": ["", "", "{assign}", "{assign} {assign}"],
    "scan": ["{ while ({t#1}[{i#1}] && ++fuel < 40) { {i#1}++; } }", "{ while ({t#1}[{i#1}] && ++fuel < 40) { {put} {i#1}++; } }",
             "{ while ({t#1}[r] && ++fuel < 40) { if ({t#1}[r] == 2) r = line({t#1}, r + 1); else r++; {put} } }",
             "{ j = i; while ({w#1}[i] && ++fuel < 40) { m = copy({w#1}, i, j); j += m - i; i = m; if ({w#1}[i]) i++; } {w#1}[j] = 0; }",
             "{ j = i; while ({l#1}[i] && ++fuel < 40) { _Invariant(j <= i && _Terminated({l#1} + i)); {l#1}[j] = {l#1}[i]; {put} i++; j++; } {l#1}[j] = 0; }"],
    "i": ["i", "j", "r", "m"],
    "access": ["{call}", "{scan}", "{scan}", "{call} {put} {scan}", "x = {t}[{at}];", "{w}[{at}] = {v};",
               "if ({t#1}[{at#1}]) { {put} x = {t#1}[{at#1} + 1]; }"],
}, "char *__bidi_indexable s, size r) _Pre(_Terminated(s + r)", "(text[7] = 0, text), 7")


def expand(text, rules, rng, depth=0):
    chosen = {}

    def replace(match):
        name, tag = match.groups()
        if (name, tag) in chosen:
            return chosen[name, tag]
        if name == "compound" and depth > 7:
            name = "assign"
        elif name == "cond" and depth > 12:
            return "go(0)"
        result = expand(rng.choice(rules[name]), rules, rng, depth + 1)
        if tag:
            chosen[name, tag] = result
        return result

    return re.sub(r"\{([a-z]+)(#\d)?\}", replace, text)


def program(shape, seed):
    rng = random.Random(f"{shape} {seed}")
    declarations, setup, rules, parameters, arguments = SHAPES[shape]
    rules = {**FLOW, **rules}
    functions = [
        f"static void f{i}({parameters}) {{\n{expand(setup, rules, rng)}\nint fuel = 0;\n"
        f"{expand('{body}', rules, rng)}goto out;\nout:;\n}}"
        for i in range(FUNCTIONS)
    ]
    return "\n".join([
        "int go(int);", "int input(void);", "void touch(int *p);",
        "char *_Nullable __sized_by_or_null(n) resize(__SIZE_TYPE__ n);",
        declarations, *functions,
        "void run(int function);", "void run(int function) {",
        "switch (function) {",
        *[f"case {i}: f{i}({arguments}); break;" for i in range(FUNCTIONS)], "}", "}", ""])


def run(command, seconds):
    return subprocess.run(command, capture_output=True, text=True,
                          errors="replace", timeout=seconds,
                          stdin=subprocess.DEVNULL)


def rejected_lines(output, source):
    return {int(n) for n in
            re.findall(re.escape(source) + r":(\d+):\d+: error: ", output)}


def without(text, lines):
    return "\n".join(";" if n in lines and ACCESS.search(line + ";")
                     and line.count("{") == line.count("}") else line
                     for n, line in enumerate(text.split("\n"), 1))


def test(name, text, work, sdk, contracts=CONTRACTS):
    source = str(work / f"{name}.c")
    pathlib.Path(source).write_text(text)
    common = [CLANG, "-isysroot", sdk, "-w", "-fsafe-c",
              "-mllvm", "-safe-c-ownership=false"]
    checked = run(common + ["-fsafe-c-bounds=proven", "-fsyntax-only", "-ferror-limit=0", source], 300)
    if checked.returncode not in (0, 1):
        return Result([f"{name}: the compiler crashed"], 0, 0, 0), text
    rejected = rejected_lines(checked.stderr, source)
    binary = str(work / name)
    built = run(common + ["-ferror-limit=0", "-g", source,
                          str(work / "runtime.o"), "-o", binary], 300)
    errors = [e for e in built.stderr.split("\n") if " error: " in e]
    if errors and all(e.endswith("[SC0053]") or "requires of every caller" in e for e in errors):
        less = without(text, rejected_lines(built.stderr, source))
        if contracts == 0 or less == text:
            return Result([], 0, 0, 0), text
        return test(name, less, work, sdk, contracts - 1)
    if built.returncode:
        raise RuntimeError(f"{name} does not build:\n{built.stderr[:2000]}")
    ran = run([binary, str(FUNCTIONS), str(INPUTS)], 600)
    if not ran.stdout.endswith("complete\n"):
        raise RuntimeError(f"{name} did not run to its end")
    lines = text.split("\n")
    stops, panic, bounds = {}, None, False
    for line in ran.stdout.splitlines():
        if line.startswith("panicked "):
            at = re.search(re.escape(name) + r"\.c:(\d+):", line)
            if not at:
                raise RuntimeError(f"{name} stopped outside the program: {line}")
            panic, bounds = int(at.group(1)), False
        elif line.startswith("Bounds check failed"):
            bounds = True
        elif line.startswith("stopped "):
            if not panic:
                raise RuntimeError(f"{name} {line} with no check that failed")
            if bounds:
                stops.setdefault(panic, line.removeprefix("stopped "))
            panic = None
    findings = [
        f"{name}: {where} goes out of bounds at line {n}, which is proved: "
        f"{lines[n - 1]}" for n, where in sorted(stops.items())
        if n not in rejected]
    accepted = sum(bool(ACCESS.search(line)) and n not in rejected
                   for n, line in enumerate(lines, 1))
    return Result(findings, accepted, len(stops),
                  ran.stdout.count("timeout f")), without(text, rejected)


def test_twice(shape, seed, work, sdk):
    first, kept = test(f"{shape}-{seed}", program(shape, seed), work, sdk)
    second, _ = test(f"{shape}-{seed}-kept", kept, work, sdk)
    return [first, second]


def main():
    first, last = (int(a) for a in (sys.argv[1:3] + ["1", "10"][len(sys.argv[1:3]):]))
    shapes = sys.argv[3:] or list(SHAPES)
    sdk = run(["xcrun", "--show-sdk-path"], 60).stdout.strip()
    with tempfile.TemporaryDirectory() as scratch:
        work = pathlib.Path(os.environ.get("KEEP", scratch))
        work.mkdir(parents=True, exist_ok=True)
        subprocess.run([CLANG, "-isysroot", sdk, "-w", "-fsafe-c",
                        "-mllvm",
                        "-safe-c-ownership=false", "-g", "-c",
                        str(HERE / "bounds-fuzz-runtime.c"), "-o",
                        str(work / "runtime.o")], check=True)
        jobs = int(os.environ.get("JOBS", "6"))
        failed = False
        with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
            tests = {shape: [pool.submit(test_twice, shape, seed, work, sdk)
                             for seed in range(first, last + 1)]
                     for shape in shapes}
            for shape, pending in tests.items():
                results = [r for p in pending for r in p.result()]
                findings = [f for r in results for f in r.findings]
                print(f"{shape}: programs {len(results)}, accepted lines "
                      f"{sum(r.accepted for r in results)}, lines that went out "
                      f"of bounds {sum(r.stops for r in results)}, timeouts "
                      f"{sum(r.timeouts for r in results)}, findings {len(findings)}",
                      *findings, sep="\n  ", flush=True)
                failed |= bool(findings) or not any(r.accepted for r in results)
    sys.exit(failed)


main()
