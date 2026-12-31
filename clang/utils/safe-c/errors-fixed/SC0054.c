// why: A contract compares sums of variables; the compiler does not take a product of two of them.
int half(int n) _Pre(-10 < n && n < 10) { return n / 2; }
