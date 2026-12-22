// A pointer that differs between a join's arms keeps its offset and its size
// as counts of what it points to, related to the function's integers.
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -include safec.h \
// RUN:   -mllvm -safe-c-core-compare -mllvm -safe-c-ownership=false %s 2>&1 \
// RUN:   | FileCheck %s --implicit-check-not='compare lost' \
// RUN:   --implicit-check-not='compare gained' --implicit-check-not=error:

typedef __SIZE_TYPE__ size_t;
char *_Nullable __sized_by_or_null(size) resize(size_t size);
int read_into(char *__counted_by(n) p, int n);
int more(void);

void each_column(void) {
  int block[64], *column = block;
  for (int i = 0; i < 8; ++i, ++column) {
    column[0] = 1;
    column[56] = 2;
  }
}

void step_with_the_count(int *__counted_by(n) all, int n) {
  int *p = all;
  for (int i = 0; i < n; i++)
    *p++ = 1;
}

void step_on_some_turns(int c) {
  int all[8], *p = all;
  for (int i = 0; i < 8; i++)
    if (c)
      *p++ = 1;
}

void start_part_way(int k) {
  int all[16];
  if (k < 0 || k > 7)
    return;
  int *p = all + k;
  for (int i = k; i < 16; i++)
    *p++ = 1;
}

int kept_size(int *__counted_by(n) all, int n, int c) {
  int *p = all;
  if (n < 2)
    return 0;
  if (c)
    p = all + 1;
  return *p;
}

int grow(void) {
  size_t room = 200;
  char *_Nullable line = resize(room);
  if (!line)
    return 0;
  while (read_into(line, (int)room))
    if (room < 2000) {
      room *= 2;
      if (room > 2000)
        room = 2000;
      char *_Nullable more = resize(room);
      if (!more)
        return 0;
      line = more;
    }
  return 1;
}

int larger_on_one_arm(int c) {
  size_t room = 200;
  char *_Nullable line = resize(200);
  if (!line)
    return 0;
  if (c) {
    room = 400;
    char *_Nullable more = resize(500);
    if (!more)
      return 0;
    line = more;
  }
  return read_into(line, (int)room);
}

void one_column_too_many(void) {
  int block[64], *column = block;
  for (int i = 0; i < 9; ++i, ++column)
    // CHECK: [[@LINE+1]]:5: error: Safe C cannot prove
    column[56] = 1;
}

void one_turn_too_many(int *__counted_by(n) all, int n) {
  int *p = all;
  for (int i = 0; i <= n; i++)
    // CHECK: [[@LINE+1]]:5: error: Safe C cannot prove
    *p++ = 1;
}

void two_steps_a_turn(int c) {
  int all[8], *p = all;
  for (int i = 0; i < 8; i++) {
    // CHECK: [[@LINE+1]]:5: error: Safe C cannot prove
    *p++ = 1;
    if (c)
      p++;
  }
}

int room_without_resize(int c) {
  size_t room = 200;
  char *_Nullable line = resize(200);
  if (!line)
    return 0;
  while (read_into(line, 1))
    if (c)
      room = 400;
  // CHECK: [[@LINE+1]]:10: error: Safe C cannot prove
  return read_into(line, (int)room);
}

int shrunk_on_one_arm(int c) {
  size_t room = 200;
  char *_Nullable line = resize(200);
  if (!line)
    return 0;
  if (c) {
    char *_Nullable less = resize(100);
    if (!less)
      return 0;
    line = less;
  }
  // CHECK: [[@LINE+1]]:10: error: Safe C cannot prove
  return read_into(line, (int)room);
}

int size_from_a_turn_before(void) {
  size_t room = 10;
  char *_Nullable line = 0;
  while (more()) {
    while (more())
      if (room < 1000)
        room++;
    if (line)
      // CHECK: [[@LINE+1]]:7: error: Safe C cannot prove
      read_into(line, (int)room);
    line = resize(room);
  }
  return 0;
}
