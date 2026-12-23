// Two files that disagree about a function's contract, or about one reached
// from its signature, a struct's invariant included, do not link; parameter and enumerator names do not
// count, the values of enumerators, of sizeof and of _Alignof do, and an unnamed struct or enum
// counts by what it holds, wherever it is written.
// RUN: split-file %s %t
// RUN: %clang_cc1 -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -include safec.h -triple arm64-apple-macosx13 -emit-llvm %t/def.c -o - | grep -o 'type_differs[^" ]*' | grep -v '\.use\.' | sort -u > %t/def
// RUN: %clang_cc1 -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -include safec.h -triple arm64-apple-macosx13 -emit-llvm %t/same.c -o - | grep -o 'type_differs[^" ]*' | grep -v '\.use\.' | sort -u > %t/same
// RUN: %clang_cc1 -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -include safec.h -triple arm64-apple-macosx13 -emit-llvm %t/plain.c -o - | grep -o 'type_differs[^" ]*' | grep -v '\.use\.' | sort -u > %t/plain
// RUN: diff %t/def %t/same
// RUN: not diff %t/def %t/plain > %t/d
// RUN: FileCheck %s < %t/d
// CHECK-DAG: ! {{.*}}_safe_c.f.
// CHECK-DAG: ! {{.*}}_safe_c.g.
// CHECK-DAG: ! {{.*}}_safe_c.e.
// CHECK-DAG: ! {{.*}}_safe_c.big.
// CHECK-DAG: ! {{.*}}_safe_c.arr.struct.ops.
// CHECK-DAG: ! {{.*}}_safe_c.deep.
// CHECK-DAG: ! {{.*}}_safe_c.sz.
// CHECK-DAG: ! {{.*}}_safe_c.str.
// CHECK-DAG: ! {{.*}}_safe_c.lit.
// CHECK-DAG: ! {{.*}}_safe_c.rec.
// CHECK-DAG: ! {{.*}}_safe_c.inv.struct.I.
// CHECK-DAG: ! {{.*}}_safe_c.invel.struct.J.
// CHECK-DAG: ! {{.*}}_safe_c.esz.
// CHECK-DAG: ! {{.*}}_safe_c.al.
// CHECK-DAG: ! {{.*}}_safe_c.atz.
// CHECK-DAG: ! {{.*}}_safe_c.anp.struct.an.
// CHECK-DAG: ! {{.*}}_safe_c.anon.
// CHECK-DAG: ! {{.*}}_safe_c.atn.struct.atin.
// CHECK-DAG: ! {{.*}}_safe_c.atu.struct.au.
// CHECK-DAG: ! {{.*}}_safe_c.uef.struct.ue.
//--- def.c
int f(int n) _Pre(n >= 1) { return n; }
int g(int (*cb)(int n) _Pre(n >= 1)) { return 0; }
enum { K = 5 };
int e(int n) _Pre(n >= K) { return n; }
enum { U = 4294967295 };
int big(long n) _Pre(n >= U) { return 0; }
typedef int (*pre_t)(int n) _Pre(n >= 1);
struct ops { pre_t h[1]; };
int arr(struct ops *o) { return 0; }
struct s8 { pre_t h; };
struct s7 { struct s8 x; }; struct s6 { struct s7 x; }; struct s5 { struct s6 x; };
struct s4 { struct s5 x; }; struct s3 { struct s4 x; }; struct s2 { struct s3 x; };
struct s1 { struct s2 x; }; struct s0 { struct s1 x; };
int deep(struct s0 s) { return 0; }
struct S { char c[11]; };
int sz(unsigned long n) _Pre(n >= sizeof(struct S)) { return 0; }
int str(unsigned long n) _Pre(n >= sizeof("abcdefghij")) { return 0; }
int lit(int n) _Pre(n >= 1) { return 0; }
struct R { int (*cb)(struct R r, int n) _Pre(n >= 1); };
int rec(struct R r) { return 0; }
struct I { int len; } _Invariant(len >= 1);
int inv(const struct I *p) { return 0; }
struct J { int o[2]; } _Invariant(0 <= o[] && o[] < 4);
int invel(const struct J *p) { return 0; }
enum E : long { EA };
int esz(unsigned long n) _Pre(n >= sizeof(enum E)) { return 0; }
struct A { long a; };
int al(unsigned long n) _Pre(n >= _Alignof(struct A)) { return 0; }
struct Z { char c[32]; };
int atz(unsigned long n) _Pre(n >= sizeof(_Atomic(struct Z))) { return 0; }
struct an { struct { int (*cb)(int n) _Pre(n >= 1); } *_Owned _Nullable inner; };
int anp(const struct an *a) { return 0; }
int anon(unsigned long n) _Pre(n >= sizeof(struct { int x; int y; })) { return 0; }
struct at { struct atin { int (*cb)(int n) _Pre(n >= 1); } *_Atomic inner; };
int atn(const struct at *a) { return 0; }
struct au { struct { int (*cb)(int n) _Pre(n >= 1); } *_Atomic inner; };
int atu(const struct au *a) { return 0; }
struct ue { enum : char { UA } *_Owned _Nullable e; };
int uef(const struct ue *u) { return 0; }
//--- same.c
int f(int m) _Pre(m >= 1);
int g(int (*cb)(int k) _Pre(k >= 1));
enum { L = 5 };
int e(int m) _Pre(m >= L);
enum { V = 4294967295 };
int big(long m) _Pre(m >= V);
typedef int (*pre_t)(int k) _Pre(k >= 1);
struct ops { pre_t h[1]; };
int arr(struct ops *o);
struct s8 { pre_t h; };
struct s7 { struct s8 x; }; struct s6 { struct s7 x; }; struct s5 { struct s6 x; };
struct s4 { struct s5 x; }; struct s3 { struct s4 x; }; struct s2 { struct s3 x; };
struct s1 { struct s2 x; }; struct s0 { struct s1 x; };
int deep(struct s0 s);
struct S { char c[11]; };
int sz(unsigned long m) _Pre(m >= sizeof(struct S));
int str(unsigned long m) _Pre(m >= sizeof("0123456789"));
int lit(int m) _Pre(m >= 1);
struct R { int (*cb)(struct R q, int k) _Pre(k >= 1); };
int rec(struct R r);
struct I { int len; } _Invariant(len >= 1);
int inv(const struct I *p);
struct J { int o[2]; } _Invariant(0 <= o[] && o[] < 4);
int invel(const struct J *p);
enum E : long { EA };
int esz(unsigned long m) _Pre(m >= sizeof(enum E));

struct A { long a; };
int al(unsigned long m) _Pre(m >= _Alignof(struct A));
struct Z { char c[32]; };
int atz(unsigned long m) _Pre(m >= sizeof(_Atomic(struct Z)));
struct an { struct { int (*cb)(int k) _Pre(k >= 1); } *_Owned _Nullable inner; };
int anp(const struct an *a);
int anon(unsigned long m)
    _Pre(m >= sizeof(struct { int x; int y; }));
struct at { struct atin { int (*cb)(int k) _Pre(k >= 1); } *_Atomic inner; };
int atn(const struct at *a);
struct au { struct { int (*cb)(int k) _Pre(k >= 1); } *_Atomic inner; };
int atu(const struct au *a);
struct ue {
  enum : char { UA } *_Owned _Nullable e;
};
int uef(const struct ue *u);
int use(struct ops *o, struct s0 s, struct R r, const struct I *i, const struct an *a,
        const struct at *t, const struct au *u, const struct ue *ue,
        const struct J *j) {
  return esz(8) + inv(i) + rec(r) + f(1) + g(0) + e(5) + big(4294967295) + arr(o) + deep(s) + sz(11) +
         str(11) + lit(1) + al(8) + atz(32) + anp(a) + anon(8) + atn(t) + atu(u) + uef(ue) +
         invel(j);
}
//--- plain.c
int f(int n);
int g(int (*cb)(int n));
enum { K = 1 };
int e(int n) _Pre(n >= K);
enum { U = -1 };
int big(long n) _Pre(n >= U);
typedef int (*plain_t)(int n);
struct ops { plain_t h[1]; };
int arr(struct ops *o);
struct s8 { plain_t h; };
struct s7 { struct s8 x; }; struct s6 { struct s7 x; }; struct s5 { struct s6 x; };
struct s4 { struct s5 x; }; struct s3 { struct s4 x; }; struct s2 { struct s3 x; };
struct s1 { struct s2 x; }; struct s0 { struct s1 x; };
int deep(struct s0 s);
struct S { char c[3]; };
int sz(unsigned long n) _Pre(n >= sizeof(struct S));
int str(unsigned long n) _Pre(n >= sizeof("ab"));
int lit(int n) _Pre(n >= 1u);
struct R { int (*cb)(struct R r, int n); };
int rec(struct R r);
struct I { int len; } _Invariant(len >= 0);
int inv(const struct I *p);
struct J { int o[2]; } _Invariant(0 <= o[] && o[] < 3);
int invel(const struct J *p);
enum E : char { EA };
int esz(unsigned long n) _Pre(n >= sizeof(enum E));
struct A { char a[8]; };
int al(unsigned long n) _Pre(n >= _Alignof(struct A));
struct Z { char c; };
int atz(unsigned long n) _Pre(n >= sizeof(_Atomic(struct Z)));
struct an { struct { int (*cb)(int n); } *_Owned _Nullable inner; };
int anp(const struct an *a);
int anon(unsigned long n) _Pre(n >= sizeof(struct { int x; }));
struct at { struct atin { int (*cb)(int n); } *_Atomic inner; };
int atn(const struct at *a);
struct au { struct { int (*cb)(int n); } *_Atomic inner; };
int atu(const struct au *a);
struct ue { enum : long { UA } *_Owned _Nullable e; };
int uef(const struct ue *u);
int use(struct ops *o, struct s0 s, struct R r, const struct I *i, const struct an *a,
        const struct at *t, const struct au *u, const struct ue *ue,
        const struct J *j) {
  return esz(8) + inv(i) + rec(r) + f(1) + g(0) + e(1) + big(0) + arr(o) + deep(s) + sz(3) + str(3) +
         lit(1) + al(1) + atz(1) + anp(a) + anon(4) + atn(t) + atu(u) + uef(ue) +
         invel(j);
}
