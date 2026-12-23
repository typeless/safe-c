// A contract is part of the function type: C compatibility, redeclarations,
// _Generic and casts see it, and the function's own body and direct calls read
// it from the type.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -isystem %S/Inputs -verify %s

#include <safe-c-static-bounds-libc.h>

typedef int (*pre_t)(char *__counted_by(n) s, int n) _Pre(n >= 1);
typedef int (*pre_again_t)(char *__counted_by(k) b, int k) _Pre(k >= 1);
typedef int (*post_t)(char *__counted_by(n) s, int n) _Post(return >= 0);
typedef int (*plain_t)(char *__counted_by(n) s, int n);

static int pre_fn(char *__counted_by(n) s, int n) _Pre(n >= 1) { return 0; }
static int post_fn(char *__counted_by(n) s, int n) _Post(return >= 0) { return 0; }

_Static_assert(!__builtin_types_compatible_p(pre_t, plain_t), "a contract is part of the type");
_Static_assert(__builtin_types_compatible_p(pre_t, pre_again_t), "parameter names do not count");
_Static_assert(!__builtin_types_compatible_p(pre_t, post_t), "different contracts");
_Static_assert(!__builtin_types_compatible_p(int (*)(pre_t), int (*)(plain_t)), "a contract one level down");
typedef int (*post_void_t)(void) _Post(return >= 0);
_Static_assert(!__builtin_types_compatible_p(int (*)(), post_void_t), "no prototype against a contract");
_Static_assert(__builtin_types_compatible_p(int (*)(), int (*)(void)), "without contracts, as C says");

int pick(pre_t r) { return _Generic(r, pre_t: 1, plain_t: 2); }

int compare(pre_t r, plain_t q) { return r == q; } // expected-warning {{comparison of distinct pointer types}} \
    // expected-error {{can treat memory as the wrong type}} expected-note {{a pointer cast is allowed to 'void *'}}

plain_t keeps_nothing = post_fn;
plain_t loses_pre = pre_fn; // expected-error {{this function has a _Pre, which a call through the converted pointer would not prove}}

pre_t give_pre(void);
plain_t (*nested_result)(void) = give_pre; // expected-error {{incompatible function pointer types}} \
    // expected-error {{can treat memory as the wrong type}} expected-note {{a pointer cast is allowed to 'void *'}}

void cast_to_pre(plain_t q) {
  pre_t r = (pre_t)q; // expected-error {{can treat memory as the wrong type}} expected-note {{a pointer cast is allowed to 'void *'}}
  (void)r;
}

pre_t shared = pre_fn;
extern plain_t shared; // expected-error {{redeclaration of 'shared' with a different type}} \
                       // expected-note@-1 {{previous definition is here}}

void take(pre_t p);
void take(plain_t p); // expected-error {{conflicting types for 'take'}} \
                      // expected-note@-1 {{previous declaration is here}}

int differs(int n) _Pre(n >= 1);
int differs(int n) _Pre(n > 1); // expected-error {{conflicting types for 'differs'}} \
                                // expected-note@-1 {{previous declaration is here}}

enum { LIMIT = 4 };
int same(int n, int m) _Pre(n >= 1 && m < LIMIT) _Post(return < n);
int same(int n, int m) _Pre(n > 0) _Pre(3 >= m) _Post(return + 1 <= n);
int swapped(int n, int m) _Pre(n < m); // expected-note {{previous declaration is here}}
int swapped(int n, int m) _Pre(m < n); // expected-error {{conflicting types for 'swapped'}}
// A constant is what C says it is, whatever its spelling.
void wide(long c) _Pre(c > 4294967295); // expected-note {{previous declaration is here}}
void wide(long c) _Pre(c > '\xff'); // expected-error {{conflicting types for 'wide'}}
void letter(int c) _Pre(c >= 'a' && c != 0);
void letter(int c) _Pre(c > 96 && 0 != c);
enum big : unsigned long { BIG = 0xFFFFFFFFFFFFFFFF, HIGH = 0x8000000000000000 };
void big(long n) _Pre(n >= BIG); // expected-error {{'BIG' is too large for a contract}}
void high(long n) _Pre(n >= HIGH); // expected-error {{'HIGH' is too large for a contract}}
int moved(int n) _Pre(n > 0); // expected-note {{previous declaration is here}}
int moved(int n) _Post(n > 0); // expected-error {{conflicting types for 'moved'}} expected-error 0+ {{}}

int used_first(int n);
int uses(int m) { return used_first(m); }
int used_first(int n) _Pre(n >= 1); // expected-error {{'used_first' gets a contract after it is used or defined}}

int taken_first(int n);
static int (*early)(int) = taken_first;
int taken_first(int n) _Pre(n >= 1); // expected-error {{'taken_first' gets a contract after it is used or defined}}

int defined_first(int n) { return n; }
int defined_first(int n) _Post(return >= 0); // expected-error {{'defined_first' gets a contract after it is used or defined}} \
    // expected-warning {{attribute declaration must precede definition}} expected-note@-1 {{previous definition is here}}
