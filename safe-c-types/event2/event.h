// Safe C types for libevent's event_base: made by event_base_new, freed by
// event_base_free. Line numbers are libevent 2.1.12's event2/event.h.
//
// event_new, event_free, event_add and event_del are left out: an event
// points at its base (event_free calls event_del, which reaches the base),
// so it must be freed before the base, and an owned result cannot also be a
// borrow of the base. Its callback argument is a 'void *' the base keeps
// until the event is freed, which no annotation here can tie to the event.
// event_base_loopexit is left out too: :838 does not say whether tv is
// copied or kept.
#pragma once
#include_next <event2/event.h>
#pragma clang safe_c types

/* :681 "Deallocate all memory associated with an event_base, and free the
   base." Not _Nullable: the comment does not say NULL is accepted. */
void event_base_free(struct event_base *_Owned eb);
/* :339 "a new event_base on success, or NULL on failure". */
struct event_base *_Owned _Nullable event_base_new(void)
    __attribute__((malloc(event_base_free, 1)));

int event_base_dispatch(struct event_base *eb);
int event_base_loop(struct event_base *eb, int flags);
int event_base_loopbreak(struct event_base *eb);
int event_base_got_break(struct event_base *eb);
int event_base_got_exit(struct event_base *eb);

/* :379 "a string identifying the kernel event mechanism": a borrow of the
   base, since the comment does not say it outlives it. */
const char *__null_terminated event_base_get_method(const struct event_base *eb);

/* :1414 "a string containing the version number of Libevent"; how long it
   lives is not said. */
const char *__null_terminated event_get_version(void) _Until_next_call;
ev_uint32_t event_get_version_number(void);

/* No pointers, and any thread may call them. These act only on the descriptor they are given, or return a constant.
   Left out: event_enable_debug_mode, event_enable_debug_logging and
   libevent_global_shutdown, which change state every thread uses. */
int evutil_make_socket_nonblocking(int);
int evutil_make_listen_socket_reuseable(int);
int evutil_make_listen_socket_reuseable_port(int);
int evutil_make_listen_socket_ipv6only(int);
int evutil_make_socket_closeonexec(int);
int evutil_closesocket(int);
int evutil_make_tcp_listen_socket_deferred(int);
size_t event_get_struct_event_size(void);
