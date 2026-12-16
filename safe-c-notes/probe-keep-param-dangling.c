int *_Nullable g;
static void keep(int *p) { g = p; }
static int f(int k) {
  int a[4] = {0, 0, 0, 0};
  int i = 0;
  if (k < 0 || k > 3) return 0;
  i = k;
  keep(&i);
  return a[0];
}
static int use(int k) {
  int a[4] = {0, 0, 0, 0};
  int i = 0;
  if (k < 0 || k > 3) return 0;
  i = k;
  if (g) *g = 1000000;
  return a[i];
}
int main(void) {
  f(1);
  return use(2);
}
