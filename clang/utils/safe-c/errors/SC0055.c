static void copy(int *__counted_by(n) restrict to, const int *__counted_by(n) restrict from, int n) {
  for (int i = 0; i < n; i++) to[i] = from[i];
}
void f(void) { int a[4] = {0}; copy(a, a, 4); }
