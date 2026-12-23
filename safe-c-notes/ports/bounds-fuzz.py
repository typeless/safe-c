"""Runs random programs to find an access that the prover proves and that
goes out of bounds.

Each program is checked with static bounds. It is then built with runtime bounds
checks, and each of its functions runs with many inputs. A bounds check that
stops a run on a line where the prover accepted every check is a finding: a
wrong proof. A crash of the compiler is a finding too. The refused accesses are
then taken out, and the rest is tested once more: a run stops at its first bad
access, so the first test seldom reaches the end of a function.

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
ACCESS = re.compile(r"^(if|for|\{|\*|x \+=|s =|set|[pqtbeahz]\[|[pqt]->).*;$")

Shape = collections.namedtuple("Shape", "declarations setup rules")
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
                 "x += {p}->v;", "s = &{node};", "h[{i}].next = s;",
                 "set(&{node}, {i});", "x += total(&{node});",
                 "h[{i}].v = 1;", "h[{i}].a[{k}] = 1;", "h[{k}].next = &{node};",
                 "{ struct N *__single one = &{node}; one->v = 1; }",
                 "if (s) x += s->a[{i}];"],
        "access": ["if ({cond} && {cond}) {site}", "if ({cond}) {site}", "{site}"],
    }),
}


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
const char *v = {start}, *u = {start};
int x = 0;""", {
    "c": ["0", "0", "1"],
    "start": ["a", "b", "p"],
    "w": ["a", "b", "p", "q"],
    "r": ["a", "b", "p", "q", "v", "u"],
    "cond": ["go(0)", "go(0)", "text({r})", "{r} == {r}"],
    "assign": ["v = view({r});", "u = view({r});", "v = other({r});", "v = {r};",
               "u = {r};", "p = {w};", "q = back({w});", "p = go(0) ? {w} : {w};",
               "v = go(0) ? {r} : {r};", "{w}[3] = {c};", "{w}[3] = {c};",
               "{w}[0] = 1;", "put({w}, {c});", "put({w}, {c});", "wipe({w});",
               "put({w} + (&b[2] - b) - 2, {c});", "x = text({r});"],
    "change": ["{assign}", "{assign}", ";"],
    "access": ["if (text({r#1})) { {change} x += length({r#1}); }",
               "if (text({r#1})) { {change} {change} x += length({r#1}); }",
               "{w#1}[3] = 0; {change} if ({cond}) x += length({w#1});",
               "x += length({r});"],
})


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
    declarations, setup, rules = SHAPES[shape]
    rules = {**FLOW, **rules}
    functions = [
        f"static void f{i}(void) {{\n{expand(setup, rules, rng)}\nint fuel = 0;\n"
        f"{expand('{body}', rules, rng)}goto out;\nout:;\n}}"
        for i in range(FUNCTIONS)
    ]
    return "\n".join([
        "int go(int);", "int input(void);", "void touch(int *p);",
        "char *_Nullable __sized_by_or_null(n) resize(__SIZE_TYPE__ n);",
        declarations, *functions,
        "void run(int function);", "void run(int function) {",
        "switch (function) {",
        *[f"case {i}: f{i}(); break;" for i in range(FUNCTIONS)], "}", "}", ""])


def run(command, seconds):
    return subprocess.run(command, capture_output=True, text=True,
                          errors="replace", timeout=seconds,
                          stdin=subprocess.DEVNULL)


def rejected_lines(output, source):
    return {int(n) for n in
            re.findall(re.escape(source) + r":(\d+):\d+: error: ", output)}


def test(name, text, work, sdk):
    source = str(work / f"{name}.c")
    pathlib.Path(source).write_text(text)
    common = [CLANG, "-isysroot", sdk, "-w", "-fsafe-c",
              "-mllvm", "-safe-c-ownership=false"]
    checked = run(common + ["-fsafe-c-bounds=proven", "-fsyntax-only", "-ferror-limit=0", source], 300)
    if checked.returncode not in (0, 1):
        return Result([f"{name}: the compiler crashed"], 0, 0, 0), text
    rejected = rejected_lines(checked.stderr, source)
    binary = str(work / name)
    built = run(common + ["-g", source,
                          str(work / "runtime.o"), "-o", binary], 300)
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
    kept = "\n".join(";" if n in rejected and ACCESS.search(line) else line
                     for n, line in enumerate(lines, 1))
    return Result(findings, accepted, len(stops),
                  ran.stdout.count("timeout f")), kept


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
                failed |= bool(findings)
    sys.exit(failed)


main()
