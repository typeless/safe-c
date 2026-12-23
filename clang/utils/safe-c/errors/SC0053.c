static int at(const int *__counted_by(n) a, int n, int i) _Pre(0 <= i && i < n) { return a[i]; }
int f(int i) { int a[3] = {1, 2, 3}; return at(a, 3, i); }
