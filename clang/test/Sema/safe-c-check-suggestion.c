// The check a message suggests is C that compiles as meant and proves the
// access: an operand looser than '<' gets parentheses, and a value the prover
// does not recognize when it is computed again is stored first.
// RUN: %clang_cc1 -triple x86_64-linux-gnu -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s

int mask(const int *__counted_by(n) p, int n, int x, int m) {
  return p[x & m]; // expected-error {{Safe C cannot prove '0 <= (x & m) && (x & m) < n' for 'p[x & m]' ('p' holds 'n' elements)}} \
                   // expected-note {{check it first, for example: int checked = x & m; if (checked < 0 || checked >= n) return -1; and use 'checked' in place of 'x & m'}}
}
int mask_checked(const int *__counted_by(n) p, int n, int x, int m) {
  int held = x & m;
  if (held < 0 || held >= n)
    return -1;
  return p[held];
}
int shift(const int *__counted_by(n) p, int n, unsigned x, unsigned s) {
  return s < 32 ? p[x >> s] : 0; // expected-error {{Safe C cannot prove 'x >> s < n' for 'p[x >> s]' ('p' holds 'n' elements)}} \
                                 // expected-note {{check it first, for example: unsigned int checked = x >> s; if (checked >= n) return -1; and use 'checked' in place of 'x >> s'}}
}
int choice(const int *__counted_by(n) p, int n, int x, int c) {
  return p[c ? x : 1]; // expected-error {{Safe C cannot prove '0 <= (c ? x : 1) && (c ? x : 1) < n'}} \
                       // expected-note {{int checked = c ? x : 1; if (checked < 0 || checked >= n) return -1; and use 'checked' in place of 'c ? x : 1'}}
}
int step(const int *__counted_by(n) p, int n, int i) {
  return p[i++]; // expected-error {{Safe C cannot prove '0 <= i++ && i++ < n'}} \
                 // expected-note {{int checked = i++; if (checked < 0 || checked >= n) return -1; and use 'checked' in place of 'i++'}}
}
int next(const int *__counted_by(n) p, int n, int i) {
  return p[i + 1]; // expected-error {{Safe C cannot prove '0 <= i + 1 && i + 1 < n'}} \
                   // expected-note {{check it first, for example: int checked = i + 1; if (checked < 0 || checked >= n) return -1; and use 'checked' in place of 'i + 1'}}
}
int find(int x);
int called(const int *__counted_by(n) p, int n, int x) {
  return p[find(x)]; // expected-error {{Safe C cannot prove '0 <= find(x) && find(x) < n'}} \
                     // expected-note {{check it before the access, for example: int checked = find(x); if (checked < 0 || checked >= n) return -1; and use 'checked' in place of 'find(x)' or have 'find' promise a bound}}
}

int small(int i) _Pre(0 <= i && i < 8); // expected-note 2 {{the '_Pre' is here}}
int call_mask(int x, int m) {
  return small(x & m); // expected-error {{Safe C cannot prove '0 <= (x & m)', which 'small' requires of every caller}} \
                       // expected-note {{check it before the call, for example: int checked = x & m; if (0 > checked) return -1; and use 'checked' in place of 'x & m'}}
}
int call_step(int x) {
  return small(x++); // expected-error {{Safe C cannot prove '0 <= (x++)', which 'small' requires of every caller}} \
                     // expected-note {{int checked = x++; if (0 > checked) return -1; and use 'checked' in place of 'x++'}}
}
int ordered(int a, int b) _Pre(a < b); // expected-note {{the '_Pre' is here}}
int call_both(int x, int y) {
  return ordered(x & 7, y / 2); // expected-error {{Safe C cannot prove '(x & 7) < (y / 2)', which 'ordered' requires of every caller}} \
                                // expected-note {{int checked = x & 7; int checked2 = y / 2; if (checked >= checked2) return -1; and use 'checked' in place of 'x & 7' and 'checked2' in place of 'y / 2'}}
}

struct ring { int at; } _Invariant(at < 8); // expected-note 4 {{the invariant is written here}}
void set(struct ring *r, int x, int m) {
  r->at = x & m; // expected-error {{Safe C cannot prove '(x & m) < 8' after this write to 'r->at'}} \
                 // expected-note {{check the new value first, for example: int checked = x & m; if (checked >= 8) return -1; and use 'checked' in place of 'x & m'}}
}
void merge(struct ring *r, int x) {
  r->at |= x; // expected-error {{Safe C cannot prove '(r->at | x) < 8' after this write to 'r->at'}} \
              // expected-note {{int checked = r->at | x; if (checked >= 8) return -1; and write 'r->at = checked'}}
}
void merge_checked(struct ring *r, int x) {
  int merged = r->at | x;
  if (merged >= 8)
    return;
  r->at = merged;
}
void bump(struct ring *r) {
  r->at++; // expected-error {{Safe C cannot prove '(r->at + 1) < 8' after this write to 'r->at'}} \
           // expected-note {{int checked = r->at + 1; if (checked >= 8) return -1; and write 'r->at = checked'}}
}
struct ring *next_ring(void);
void merge_once(int x) {
  next_ring()->at |= x; // expected-error {{Safe C cannot prove '(next_ring()->at | x) < 8' after this write to 'next_ring()->at'}}
}

int result(int x) _Post(return < 8) { // expected-note {{the function promises it here}}
  return x | 1; // expected-error {{Safe C cannot prove '(x | 1) < 8' at this return from 'result'}} \
                // expected-note {{return here only after a check that rules out '(x | 1) >= 8', of a variable that holds 'x | 1' and is returned in its place}}
}

// A counted pointer's call holds its arguments apart; a name is still a name.
int at(const int *__counted_by(n) p, int n, int i) _Pre(i < n); // expected-note {{the '_Pre' is here}}
int call_counted(const int *__counted_by(n) p, int n, int i, int m) {
  return at(p, n, i & m); // expected-error {{Safe C cannot prove '(i & m) < n', which 'at' requires of every caller}} \
                          // expected-note {{for example: int checked = i & m; if (checked >= n) return -1; and use 'checked' in place of 'i & m'}}
}
int sized(const int *__counted_by(8) p, unsigned m) {
  return p[sizeof(int[9]) & m]; // expected-error {{Safe C cannot prove '(sizeof(int[9]) & m) < 8'}} \
                                // expected-note {{for example: unsigned long checked = sizeof(int[9]) & m; if (checked >= 8) return -1;}}
}

static _Thread_local int position _Thread_variable;
int thread_read(const int *__counted_by(8) p) {
  return p[position]; // expected-error {{Safe C cannot prove '0 <= position && position < 8'}} \
                      // expected-note {{for example: int checked = position; if (checked < 0 || checked >= 8) return -1; and use 'checked' in place of 'position'}}
}
int volatile_read(const int *__counted_by(8) p, const volatile int *at) {
  return p[*at]; // expected-error {{Safe C cannot prove '0 <= *at && *at < 8'}} \
                 // expected-note {{int checked = *at; if (checked < 0 || checked >= 8) return -1; and use 'checked' in place of '*at'}}
}

// The variable has the parameter's type: a test of the operand before its
// conversion says nothing about the value the callee gets.
int wide(unsigned long i) _Pre(i < 8); // expected-note 2 {{the '_Pre' is here}}
int converted(int x) {
  return wide(x); // expected-error {{Safe C cannot prove 'x < 8', which 'wide' requires of every caller}} \
                  // expected-note {{for example: unsigned long checked = x; if (checked >= 8) return -1; and use 'checked' in place of 'x'}}
}
int widened(unsigned x) {
  return wide(x); // expected-error {{Safe C cannot prove 'x < 8', which 'wide' requires of every caller}} \
                  // expected-note {{for example: if (x >= 8) return -1;}}
}

struct packed {
  int narrow : 5;
  enum { off, on = 50 } mode;
};
int bit_field(const int *__counted_by(8) p, const struct packed *s) {
  return p[s->narrow]; // expected-error {{Safe C cannot prove '0 <= s->narrow && s->narrow < 8'}} \
                       // expected-note {{int checked = s->narrow; if (checked < 0 || checked >= 8) return -1; and use 'checked' in place of 's->narrow'}}
}
int unnamed_enum(const int *__counted_by(8) p, const volatile struct packed *s) {
  return p[s->mode]; // expected-error {{Safe C cannot prove 's->mode < 8'}} \
                     // expected-note {{unsigned int checked = s->mode; if (checked >= 8) return -1; and use 'checked' in place of 's->mode'}}
}
int atomic_read(const int *__counted_by(8) p, _Atomic(int) *at) {
  return p[*at]; // expected-error {{Safe C cannot prove '0 <= *at && *at < 8'}} \
                 // expected-note {{int checked = *at; if (checked < 0 || checked >= 8) return -1; and use 'checked' in place of '*at'}}
}
