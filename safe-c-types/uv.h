// Safe C types for libuv: errors, the default loop, buffers and the system
// queries that fill a caller's buffer. Citations are libuv's docs
// (docs/src/errors.rst, loop.rst, misc.rst, v1.x).
//
// Handles (timers, streams, ...) are left out: uv_timer_init and the rest
// register a caller's struct in the loop, which keeps that pointer until the
// uv_close callback runs, a lifetime no annotation can state. So are
// uv_loop_init and uv_loop_close: the loop is the caller's struct, and
// nothing can say that it is initialized before uv_run or not used after
// uv_loop_close ("Releases all internal loop resources"). The default loop
// below is initialized by libuv and never closed from here.
#pragma once
#include_next <uv.h>
#pragma clang safe_c types
/* libuv is not thread-safe ("This function is not thread safe", loop.rst):
   two threads on the default loop race inside libuv (contract review
   2026-11-30). Every call on the loop needs uv_lock, which the program defines
   once:
     struct mutex uv_lock = MUTEX_INIT; */
#include "mutex.h"
extern struct mutex uv_lock;

/* errors.rst: uv_strerror and uv_err_name "Leaks a few bytes of memory when
   you call it with an unknown error code": the result is never freed. */
const char *__null_terminated _Static uv_strerror(int err);
const char *__null_terminated _Static uv_err_name(int err);
/* "The zero-terminated message is stored in the user-supplied buffer buf of
   at most buflen bytes"; the result is buf. */
char *uv_strerror_r(int err, char *__counted_by(buflen) buf, size_t buflen);
char *uv_err_name_r(int err, char *__counted_by(buflen) buf, size_t buflen);

unsigned int uv_version(void);
/* The docs do not say how long it lives. */
const char *__null_terminated uv_version_string(void) _Until_next_call;

/* loop.rst "Returns the initialized default loop. It may return NULL in case
   of allocation failure." libuv keeps it for the program (it is its
   global), and only uv_loop_close, left out, would release it. uv_run "is
   not reentrant. It must not be called from a callback", which no
   annotation states; callbacks only exist through handles, which are
   registered outside this file. */
uv_loop_t *_Static _Nullable uv_default_loop(void) _Requires(&uv_lock);
int uv_run(uv_loop_t *loop, uv_run_mode mode) _Requires(&uv_lock);
void uv_stop(uv_loop_t *loop) _Requires(&uv_lock);
int uv_loop_alive(const uv_loop_t *loop) _Requires(&uv_lock);
uint64_t uv_now(const uv_loop_t *loop) _Requires(&uv_lock);
void uv_update_time(uv_loop_t *loop) _Requires(&uv_lock);

/* uv_buf_t, field for field: base holds len bytes. It is a borrow of the
   caller's memory (misc.rst "The user is responsible for freeing base after
   the uv_buf_t is done"), so it is a '_View'. */
struct _View uv_buf_t {
  char *_Nullable __counted_by(len) base;
  size_t len;
};
uv_buf_t uv_buf_init(char *__counted_by(len) base, unsigned int len);

/* misc.rst: each stores a string in buffer, *size bytes on input; on
   UV_ENOBUFS "size is set to the required length for buffer, including the
   null byte" and nothing is written past it. */
int uv_cwd(char *__counted_by(*size) buffer, size_t *size);
int uv_os_homedir(char *__counted_by(*size) buffer, size_t *size);
int uv_os_tmpdir(char *__counted_by(*size) buffer, size_t *size);
int uv_os_getenv(const char *__null_terminated name,
                 char *__counted_by(*size) buffer, size_t *size);
int uv_os_gethostname(char *__counted_by(*size) buffer, size_t *size);

uv_pid_t uv_os_getpid(void);
uv_pid_t uv_os_getppid(void);
void uv_loadavg(double *__counted_by(3) avg);
int uv_uptime(double *uptime);
uint64_t uv_get_free_memory(void);
uint64_t uv_get_total_memory(void);
uint64_t uv_hrtime(void);
void uv_sleep(unsigned int msec);

/* No pointers, and any thread may call them. Sizes, constants and system calls that keep nothing in the library.
   Left out: uv_library_shutdown, uv_disable_stdio_inheritance and the
   uv_tty modes, which change state every thread uses. */
size_t uv_loop_size(void);
size_t uv_handle_size(uv_handle_type);
size_t uv_req_size(uv_req_type);
int uv_cpumask_size(void);
int uv_translate_sys_error(int);
uv_handle_type uv_guess_handle(uv_file);
int uv_kill(int, int);
int uv_os_setpriority(uv_pid_t, int);
unsigned int uv_available_parallelism(void);
uint64_t uv_get_constrained_memory(void);
uint64_t uv_get_available_memory(void);
int uv_thread_getcpu(void);
