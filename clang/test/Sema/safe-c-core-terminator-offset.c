// '_Terminated(p + i)' says that the bytes from 'p + i' on hold a 0: a '_Pre'
// asks it of the caller, a '_Post' gives it with the value returned, and a
// loop's '_Invariant' keeps it from one turn to the next.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -Wno-everything -verify=ok %s
// RUN: not %clang_cc1 -fsyntax-only -fsafe-c -fsafe-c-bounds=proven -fbounds-safety -fnullability-safety \
// RUN:   -fnullability-default=nonnull -Wno-everything -ferror-limit 0 \
// RUN:   -DREJECT %s 2>&1 | FileCheck %s
// ok-no-diagnostics
#include <safec.h>
typedef __SIZE_TYPE__ size;

static size line(const char *__bidi_indexable text, size from)
    _Pre(_Terminated(text + from))
    _Post(from <= return && _Terminated(text + return)) _Writes() {
  size at = from;
  for (; text[at] != 0; at++)
    if (text[at] == '\n')
      return at + 1;
  return at;
}

static size two(const char *__bidi_indexable text, size from)
    _Pre(_Terminated(text + from + 2)) _Post(_Terminated(text + return))
    _Writes() {
  return from + 2;
}

static size copied(char *__bidi_indexable text, size from, size out)
    _Pre(out <= from && _Terminated(text + from))
    _Post(from <= return && _Terminated(text + return)) _Writes(text) {
  size in = from;
  while (text[in] != 0 && text[in] != '"') {
    _Invariant(out <= in && _Terminated(text + in));
    text[out] = text[in];
    in++;
    out++;
  }
  return in;
}

#ifndef REJECT
size comments(const char *__bidi_indexable text) _Pre(_Terminated(text)) {
  size at = 0;
  while (text[at] != 0) {
    if (text[at] == '/' && text[at + 1] == '/')
      at = line(text, at + 2);
    else if (text[at] == '/' && text[at + 1] == '*')
      at = two(text, at);
    else
      at++;
  }
  return at;
}

void squeezed(char *__bidi_indexable text) _Pre(_Terminated(text)) {
  size in = 0;
  while (text[in] != 0) {
    in = copied(text, in, in);
    if (text[in] != 0)
      in++;
  }
  text[in] = 0;
}

void known(void) {
  char word[6] = {1, 1, 1, 1, 1, 1};
  word[4] = 0;
  word[line(word, 4)] = 1;
}

void called(const char *__bidi_indexable text, size i,
            int (*over)(const char *__bidi_indexable p, size from)
                _Pre(_Terminated(p + from)) _Writes())
    _Pre(_Terminated(text + i)) {
  over(text, i);
  if (text[i])
    over(text, i + 1);
}

// What a string is converted to ends with the 0, wherever a scan got to. Two
// indexes that move on by one distance keep their order.
void minified(char *__null_terminated string) {
  char *text;
  size in = 0, out = 0, next;
  __unsafe { text = __unsafe_null_terminated_to_indexable(string); }
  while (text[in] != 0) {
    _Invariant(out <= in);
    if (text[in] == '/' && text[in + 1] == '/') {
      in = line(text, in + 2);
    } else if (text[in] == '"') {
      text[out] = text[in];
      next = copied(text, in + 1, out + 1);
      out += next - in;
      in = next;
    } else {
      text[out++] = text[in++];
    }
  }
  text[out] = 0;
}

#else
// CHECK: [[@LINE+3]]:10: error: Safe C cannot prove '_Terminated(text + (from + 3))', which 'line' requires of every caller
size past(const char *__bidi_indexable text, size from)
    _Pre(_Terminated(text + from + 2)) {
  return line(text, from + 3);
}

// CHECK: [[@LINE+3]]:3: error: Safe C cannot prove '_Terminated(text + (from + 1))' at this return from 'after'
static size after(const char *__bidi_indexable text, size from)
    _Pre(_Terminated(text + from)) _Post(_Terminated(text + return)) _Writes() {
  return from + 1;
}

// CHECK: [[@LINE+4]]:16: error: Safe C cannot prove '_Terminated(text + in)' on each arrival at this _Invariant
void over_the_end(char *__bidi_indexable text, size in)
    _Pre(_Terminated(text + in)) {
  while (text[in] != 0) {
    _Invariant(_Terminated(text + in));
    text[in + 1] = text[in];
    in++;
  }
}

// CHECK: [[@LINE+3]]:10: error: Safe C cannot prove 'text[in - 1]' is in bounds: it may be before the start
char below(const char *__bidi_indexable text, int in)
    _Pre(_Terminated(text + in)) {
  return text[in - 1];
}

// CHECK: [[@LINE+5]]:10: error: Safe C cannot prove '_Terminated(text + in)', which 'line' requires of every caller
size before_the_start(const char *__bidi_indexable text, int in)
    _Pre(_Terminated(text)) {
  if (in > 0)
    return 0;
  return line(text, in);
}

// CHECK: [[@LINE+5]]:3: error: Safe C cannot prove 'at < 6' for 'word[at]'
void ends_later(char *__bidi_indexable text, size at)
    _Pre(_Terminated(text + at)) {
  char word[6] = {0};
  at = line(text, at);
  word[at] = 1;
}
#endif
