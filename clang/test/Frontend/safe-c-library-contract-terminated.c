// A types file gives a library function a guarded post: where its result is
// not null, the buffer it filled is terminated. The declaration repeats the
// header's type, so it adds only the contract; one that changes a bound is
// still an error. A use or definition in a system header comes before the
// contract without making it late: Safe C does not check that code.
// RUN: rm -rf %t && split-file %s %t
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/a.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/bounds.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/late.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/global.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/fragment.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/inline.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -fsyntax-only -Xclang -verify %t/legacy.c
// RUN: %clang -fsafe-c -fsafe-c-bounds=proven -isystem %t/sys -I %t -include io_types.h -fsyntax-only -Xclang -verify %t/included.c

//--- sys/io.h
typedef struct FILE FILE;
char *__null_terminated _Nullable fgets(char *__restrict __counted_by(n) s, int n,
                              FILE *f);
__SIZE_TYPE__ strlen(const char *__null_terminated s);

//--- io_types.h
#include <io.h>
#pragma clang safe_c types
char *__null_terminated _Nullable fgets(char *__restrict __counted_by(n) s, int n,
                              FILE *f)
    _Pre(n >= 1) _Post(return == 0 || _Terminated(s));

//--- a.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include "io_types.h"
__SIZE_TYPE__ checked(FILE *f) {
  char line[16];
  if (fgets(line, sizeof line, f) != 0)
    return strlen(line);
  return 0;
}
__SIZE_TYPE__ truth(FILE *f) {
  char line[16];
  if (fgets(line, sizeof line, f))
    return strlen(line);
  return 0;
}
__SIZE_TYPE__ counted(FILE *f, char *__counted_by(n) s, int n) {
  if (n < 1)
    return 0;
  if (fgets(s, n, f) != 0)
    return strlen(s);
  return 0;
}
int forwarded(FILE *f, char *__counted_by(n) s, int n) _Pre(n >= 1)
    _Post(return == 0 || _Terminated(s)) {
  return f && fgets(s, n, f) != 0;
}
int unchecked_size(FILE *f, char *__counted_by(n) s, int n) {
  return fgets(s, n, f) != 0; // expected-error {{Safe C cannot prove 'n >= 1', which 'fgets' requires of every caller}} \
                              // expected-note {{check it before the call, for example: if (n < 1) return -1;}} \
                              // expected-note@io_types.h:5 {{the '_Pre' is here}}
}
__SIZE_TYPE__ unchecked(FILE *f) {
  char line[16];
  fgets(line, sizeof line, f);
  return strlen(line); // expected-error {{Safe C cannot prove a terminator lies within the pointer's bounds; finding one would be a search at run time}}
}

//--- bounds_types.h
#include <io.h>
#pragma clang safe_c types
char *__null_terminated _Nullable fgets(char *__restrict __counted_by(n + 1) s, int n, // expected-error {{'fgets' is a library function; include its header, whose declaration says what it accesses}} \
    // expected-error {{conflicting '__counted_by' attribute with the previous function declaration}} \
    // expected-note@io.h:2 {{previous declaration is here}}
                              FILE *f) _Post(return == 0 || _Terminated(s));

//--- bounds.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include "bounds_types.h"

//--- late.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <io.h>
int before(FILE *f, char *__counted_by(n) s, int n) {
  return fgets(s, n, f) != 0;
}
#include "io_types.h" // expected-error@io_types.h:3 {{'fgets' gets a contract after it is used or defined}}

//--- sys/inline.h
static inline int peek(int n) { return n; }
static inline int twice(int n) { return peek(n) + peek(n); }

//--- inline_types.h
#include <inline.h>
#pragma clang safe_c types
int peek(int n) _Pre(n >= 1);

//--- inline.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include "inline_types.h"
int ok(void) { return peek(2); }
int unproved(int n) { return peek(n); } // expected-error {{Safe C cannot prove 'n >= 1', which 'peek' requires of every caller}} \
    // expected-note@inline_types.h:3 {{the '_Pre' is here}} \
    // expected-note {{check it before the call}}

//--- global.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <level.h>
static int (*early)(int) = level; // expected-error {{no types file describes 'level'}}
#include "level_types.h" // expected-error@level_types.h:3 {{'level' gets a contract after it is used or defined}}

//--- sys/level.h
int level(int n);

//--- sys/level_name.h
level

//--- fragment.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include <level.h>
int use(void) {
  return (
#include <level_name.h>
  )(2); // expected-error@* {{no types file describes 'level'}}
}
#include "level_types.h" // expected-error@level_types.h:3 {{'level' gets a contract after it is used or defined}}

//--- level_types.h
#include <level.h>
#pragma clang safe_c types
int level(int n) _Pre(n >= 1);

//--- sys/legacy.h
int legacy();

//--- legacy_types.h
#include <legacy.h>
#pragma clang safe_c types
int legacy(int n) _Pre(n >= 1); // expected-error {{conflicting types for 'legacy'}} \
    // expected-note@legacy.h:1 {{previous declaration is here}}

//--- legacy.c
// expected-note@* 0+ {{above stopped the ownership check}}
#include "legacy_types.h"

//--- included.c
// expected-no-diagnostics
__SIZE_TYPE__ read_line(FILE *f) {
  char line[16];
  if (fgets(line, sizeof line, f))
    return strlen(line);
  return 0;
}
