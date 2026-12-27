// Loop invariants Safe C refuses: one it cannot prove on each arrival, one
// written where a pass can miss it, and one that names what it keeps no facts on.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h -verify %s
// expected-note@* 0+ {{1 function body with errors was not checked}}

struct ring { int slots[16]; unsigned head; };
int next_step(void);

int store_past_bound(struct ring *r, unsigned n) {
  int sum = 0;
  r->head = 0;
  while (n--) {
    _Invariant(r->head <= 15); // expected-error {{Safe C cannot prove 'r->head <= 15' on each arrival at this _Invariant}}
    sum += r->slots[r->head];
    r->head = (unsigned)(next_step() & 7) + 9;
  }
  return sum;
}

int false_on_entry(unsigned n) {
  int a[16] = {0};
  unsigned i = 16;
  while (n--) {
    _Invariant(i <= 15); // expected-error {{Safe C cannot prove 'i <= 15' on each arrival}}
    a[i] = 1;
    i = 0;
  }
  return a[0];
}

int nested_block(unsigned n) {
  unsigned i = 0;
  while (n--) {
    {
      _Invariant(i <= 15); // expected-error {{'_Invariant(cond);' goes at the top level of a loop body, in braces}}
    }
    i = 0;
  }
  return (int)i;
}

int in_if(unsigned n) {
  unsigned i = 0;
  while (n--) {
    if (n == 3) {
      _Invariant(i <= 15); // expected-error {{goes at the top level of a loop body}}
    }
  }
  return (int)i;
}

int outside_loop(unsigned i) {
  _Invariant(i <= 15); // expected-error {{goes at the top level of a loop body}} expected-error {{cannot prove 'i <= 15'}}
  return (int)i;
}

int unbraced(unsigned n, unsigned i) {
  while (n--)
    _Invariant(i <= 15); // expected-error {{goes at the top level of a loop body}} expected-error {{cannot prove 'i <= 15'}}
  return (int)i;
}

int continue_before(unsigned n) {
  unsigned i = 0;
  while (n--) {
    if (n == 3)
      continue; // expected-error {{every pass of a loop goes through its _Invariant: this 'continue' skips it}}
    _Invariant(i <= 15);
    i = 0;
  }
  return (int)i;
}

int label_in_body(unsigned n) {
  unsigned i = 0;
  if (n == 7)
    goto inside;
  while (n--) {
    _Invariant(i <= 15);
  inside: // expected-error {{every pass of a loop goes through its _Invariant: a 'goto' to this label could skip it}}
    i = 0;
  }
  return (int)i;
}

int continue_in_inner_loop(unsigned n) {
  unsigned i = 0;
  while (n--) {
    for (unsigned k = 0; k < 4; k++)
      if (k == 2)
        continue;
    _Invariant(i <= 15);
    i = 0;
  }
  return (int)i;
}

unsigned global_count;
int names_global(unsigned n) {
  while (n--) {
    _Invariant(global_count <= 15); // expected-error {{'global_count' cannot be in a loop's '_Invariant': it compares integer locals, parameters and fields reached from them, and constants}}
  }
  return 0;
}

int address_taken(unsigned n) {
  unsigned i = 0;
  unsigned *p = &i;
  while (n--) {
    _Invariant(i <= 15); // expected-error {{Safe C cannot prove 'i <= 15' on each arrival at this _Invariant}}
    *p = 0;
  }
  return (int)i;
}

int three_values(unsigned n, unsigned a, unsigned b) {
  while (n--) {
    _Invariant(n < a - b); // expected-error {{Safe C cannot prove 'n < a - b' on each arrival at this _Invariant}}
  }
  return 0;
}

struct flags { unsigned on : 1; };
int bit_field(struct flags *f, unsigned n) {
  while (n--) {
    _Invariant(f->on <= 1); // expected-error {{'f->on' cannot be in an '_Invariant': it is a bit-field}}
  }
  return 0;
}

int do_while_step(unsigned k) {
  int a[4] = {0};
  unsigned i = 0;
  int s = 0;
  do {
    _Invariant(i <= 3); // expected-error {{Safe C cannot prove 'i <= 3' on each arrival}}
    s += a[i];
    i = i + 1;
  } while (k--);
  return s;
}

int case_store(unsigned k) {
  int a[4] = {0};
  unsigned i = 0;
  int s = 0;
  while (k--) {
    switch (k & 3) {
    case 1:
      i = 9;
      break;
    default:
      break;
    }
    _Invariant(i <= 3); // expected-error {{Safe C cannot prove 'i <= 3' on each arrival}}
    s += a[i];
  }
  return s;
}

int narrow_wrap(unsigned k) {
  int a[4] = {0};
  unsigned char c = 0;
  int s = 0;
  while (k--) {
    _Invariant(c <= 3); // expected-error {{Safe C cannot prove 'c <= 3' on each arrival}}
    s += a[c];
    c++;
  }
  return s;
}

int goto_out_and_back(unsigned k) {
  int a[4] = {0};
  unsigned i = 0;
  int s = 0;
again:
  while (k--) {
    _Invariant(i <= 3); // expected-error {{Safe C cannot prove 'i <= 3' on each arrival}}
    s += a[i];
    if (k == 5)
      goto out;
  }
  return s;
out:
  i = 9;
  goto again;
}

int names_no_operand(unsigned k) {
  while (k--) {
    _Invariant(1 <= 2); // expected-error {{this comparison names no local or parameter, so it says nothing about the loop}}
  }
  return 0;
}

int volatile_operand(unsigned k) {
  volatile unsigned v = 0;
  while (k--) {
    _Invariant(v <= 4); // expected-error {{'v' cannot be in an '_Invariant': it is volatile or atomic}}
  }
  return 0;
}

int on_declaration(unsigned n) {
  while (n--) {
    _Invariant(n <= 15) int j = 0; // expected-error {{'_Invariant' attribute only applies to structs and empty statements}}
    (void)j;
  }
  return 0;
}
