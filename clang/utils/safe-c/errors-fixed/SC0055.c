// why: `restrict` promises that the two buffers are separate, so the copy needs one of its own.
static void copy(int *__counted_by(n) restrict to, const int *__counted_by(n) restrict from, int n) {
  for (int i = 0; i < n; i++) to[i] = from[i];
}
void f(void) { int a[4] = {0}, b[4]; copy(b, a, 4); }
