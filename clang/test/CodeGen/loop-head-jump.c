// RUN: %clang_cc1 -triple x86_64-linux-gnu -emit-llvm -o - %s | FileCheck %s

// A break or a continue in the head of a loop leaves the enclosing loop, as
// GCC documents, and not the loop whose head holds it.

int stop(void);
void inner(void);

// CHECK-LABEL: define{{.*}} void @while_break(
// CHECK: for.cond:
// CHECK: while.cond:
// CHECK: if.then:
// CHECK-NEXT: br label %for.end
void while_break(int n) {
  for (int i = 0; i < n; i++) {
    while (({ if (stop()) break; 1; }))
      inner();
    inner();
  }
}

// CHECK-LABEL: define{{.*}} void @while_continue(
// CHECK: while.cond:
// CHECK: if.then:
// CHECK-NEXT: br label %for.inc
void while_continue(int n) {
  for (int i = 0; i < n; i++) {
    while (({ if (stop()) continue; 1; }))
      inner();
    inner();
  }
}

// CHECK-LABEL: define{{.*}} void @do_break(
// CHECK: do.cond:
// CHECK: if.then:
// CHECK-NEXT: br label %for.end
void do_break(int n) {
  for (int i = 0; i < n; i++) {
    do
      inner();
    while (({ if (stop()) break; 1; }));
    inner();
  }
}

// CHECK-LABEL: define{{.*}} void @do_continue(
// CHECK: do.cond:
// CHECK: if.then:
// CHECK-NEXT: br label %for.inc
void do_continue(int n) {
  for (int i = 0; i < n; i++) {
    do
      inner();
    while (({ if (stop()) continue; 1; }));
    inner();
  }
}

// CHECK-LABEL: define{{.*}} void @for_condition_break(
// CHECK: while.cond:
// CHECK: for.cond:
// CHECK: if.then:
// CHECK-NEXT: br label %while.end
void for_condition_break(int n) {
  while (n--) {
    for (; ({ if (stop()) break; 1; });)
      inner();
    inner();
  }
}

// CHECK-LABEL: define{{.*}} void @for_increment_break(
// CHECK: while.cond:
// CHECK: for.inc:
// CHECK: if.then:
// CHECK-NEXT: br label %while.end
void for_increment_break(int n) {
  while (n--) {
    for (;; ({ if (stop()) break; 1; }))
      inner();
    inner();
  }
}

// CHECK-LABEL: define{{.*}} void @for_increment_continue(
// CHECK: while.cond:
// CHECK: for.inc:
// CHECK: if.then:
// CHECK-NEXT: br label %while.cond
void for_increment_continue(int n) {
  while (n--) {
    for (;; ({ if (stop()) continue; 1; }))
      inner();
    inner();
  }
}

// CHECK-LABEL: define{{.*}} void @bodies(
// CHECK: for.cond:
// CHECK: if.then:
// CHECK-NEXT: br label %for.end
// CHECK: if.then{{[0-9]+}}:
// CHECK-NEXT: br label %for.inc
void bodies(int n) {
  while (n--) {
    for (;; inner()) {
      if (stop())
        break;
      if (stop())
        continue;
      inner();
    }
  }
}

// A switch on a constant is emitted as the statements of its case only where
// none of them breaks out of it.
// CHECK-LABEL: define{{.*}} void @constant_switch(
// CHECK: while.cond:
// CHECK: if.then:
// CHECK-NEXT: br label %sw.epilog
void constant_switch(void) {
  switch (1) {
  case 1:
    while (({ if (stop()) break; 1; }))
      inner();
    inner();
  }
}

// CHECK-LABEL: define{{.*}} void @constant_switch_in_loop(
// CHECK: do.cond:
// CHECK: if.then:
// CHECK-NEXT: br label %sw.epilog
void constant_switch_in_loop(int n) {
  for (int i = 0; i < n; i++) {
    switch (1) {
    case 1:
      do
        inner();
      while (({ if (stop()) break; 1; }));
      inner();
    }
    inner();
  }
}

// CHECK-LABEL: define{{.*}} void @constant_switch_nested(
// CHECK: if.then:
// CHECK-NEXT: br label %sw.epilog
void constant_switch_nested(void) {
  switch (1) {
  case 1:
    switch (({ if (stop()) break; stop(); })) {
    case 2:
      inner();
    }
    inner();
  }
}

// CHECK-LABEL: define{{.*}} void @constant_switch_body(
// CHECK-NOT: sw.epilog
// CHECK: ret void
void constant_switch_body(void) {
  switch (1) {
  case 1:
    while (1)
      if (stop())
        break;
    inner();
  }
}
