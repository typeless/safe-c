#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/wait.h>
#include <unistd.h>

void run(int function);

static unsigned long long state;
static int choices;

unsigned pick(void) {
  state ^= state << 13;
  state ^= state >> 7;
  state ^= state << 17;
  return (unsigned)(state >> 16);
}

int go(int unused) {
  if (++choices > 400)
    return 0;
  unsigned bias = 2 + pick() % 9;
  return pick() % 11 < bias;
}

int input(void) {
  static const int values[] = {
      0,  1,  2,  3,   4,   5,   7,   8,   9,     15,    16,    -1,
      -2, -3, -8, 100, 127, 128, 255, 256, 32767, 65535, 65536, 1 << 30};
  return values[pick() % (sizeof values / sizeof *values)];
}

void touch(int *p) {
  if (go(0))
    *p = input();
}

char *_Nullable __sized_by_or_null(n) resize(size_t n) {
  __unsafe { return n > 100000 ? 0 : calloc(n ? n : 1, 1); }
}

static void stop(int signal) {
  __unsafe { _exit(1); }
}

int main(int argc, char **argv) {
  __unsafe {
    static const int stops[] = {SIGABRT, SIGTRAP, SIGILL, SIGSEGV, SIGBUS};
    for (int i = 0; i < 5; ++i)
      signal(stops[i], stop);
    int functions = atoi(argv[1]);
    int inputs = atoi(argv[2]);
    setvbuf(stdout, 0, _IONBF, 0);
    dup2(STDOUT_FILENO, STDERR_FILENO);
    for (int f = 0; f < functions; ++f)
      for (int i = 1; i <= inputs; ++i) {
        pid_t child = fork();
        if (child < 0)
          return 2;
        if (child == 0) {
          state = i * 2654435761ull + f;
          choices = 0;
          alarm(2);
          run(f);
          _exit(0);
        }
        int status;
        waitpid(child, &status, 0);
        if (WIFSIGNALED(status) && WTERMSIG(status) == SIGALRM)
          printf("timeout f%d input %d\n", f, i);
        else if (status)
          printf("stopped f%d input %d\n", f, i);
      }
    printf("complete\n");
    return 0;
  }
}
