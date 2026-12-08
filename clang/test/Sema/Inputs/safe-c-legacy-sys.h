int legacy();
int both();
int both(int);
int later();
struct sysops { int (*cb)(); };
int reg(int (*cb)());
