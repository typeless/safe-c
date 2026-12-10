// Safe C types for libevent's evbuffer: made by evbuffer_new, freed by
// evbuffer_free; data goes in and out by copy. Line numbers are libevent
// 2.1.12's event2/buffer.h.
//
// Left out: evbuffer_readln (its 'char *' result is a string the caller
// frees, but a types file cannot add '__null_terminated' to a result the
// header declares without it), evbuffer_pullup (its length is -1 or a
// count), evbuffer_add_buffer (the comment does not say what passing one
// buffer as both does), and evbuffer_add_reference and the other calls that
// keep the caller's memory. evbuffer_add_printf is left out: Safe C gives a
// function with '...' no ownership rule unless it is '__unsafe'.
#pragma once
#include_next <event2/buffer.h>
#pragma clang safe_c types

/* :154 "Deallocate storage for an evbuffer." Not _Nullable: NULL is not
   said to be accepted. */
void evbuffer_free(struct evbuffer *_Owned buf);
/* :148 "a pointer to a newly allocated evbuffer struct, or NULL". */
struct evbuffer *_Owned _Nullable evbuffer_new(void)
    __attribute__((malloc(evbuffer_free, 1)));

size_t evbuffer_get_length(const struct evbuffer *buf);
int evbuffer_expand(struct evbuffer *buf, size_t datlen);

/* :332 datlen is "the number of bytes to be copied from the data buffer". */
int evbuffer_add(struct evbuffer *buf, const void *__sized_by(datlen) data,
                 size_t datlen);
/* :1001 "the number of bytes to prepend". */
int evbuffer_prepend(struct evbuffer *buf, const void *__sized_by(size) data,
                     size_t size);
/* :347 and :361 datlen is "the maximum size of the destination buffer". */
int evbuffer_remove(struct evbuffer *buf, void *__sized_by(datlen) data,
                    size_t datlen);
ev_ssize_t evbuffer_copyout(struct evbuffer *buf,
                            void *__sized_by(datlen) data_out, size_t datlen);
int evbuffer_drain(struct evbuffer *buf, size_t len);
