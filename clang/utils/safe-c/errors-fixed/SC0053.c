// why: `low` promises callers a result below 10, so it must not return 10 or more.
int low(int n) _Post(return < 10) { return n < 10 ? n : 9; }
int f(int n) { return low(n); }
