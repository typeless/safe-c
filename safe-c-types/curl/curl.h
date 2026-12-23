// Safe C types for libcurl's easy handles and string lists. Citations are the
// macOS SDK's libcurl 8.7 man pages (usr/share/man/man3).
//
// curl_easy_setopt and curl_easy_getinfo are left out: what each reads or
// writes through '...' depends on the option, so passing a number where an
// option takes a pointer would compile. Set options in an '__unsafe' wrapper
// of your own, one per option, with the lifetime that option's page gives
// (CURLOPT_URL copies its string; CURLOPT_HTTPHEADER keeps the list).
// curl_easy_duphandle is left out for the same reason: its man page says the
// copy points at whatever the original was told to point to, which only
// those wrappers know.

/* curl.h makes CURL a 'void' unless CURL_STRICTER is defined, and a 'void *'
   handle says nothing of what it points to. With it, CURL is an opaque
   'struct Curl_easy', which a program passes and frees as the same pointer. */
#pragma once
#ifndef CURL_STRICTER
#define CURL_STRICTER
#endif
#include_next <curl/curl.h>
#pragma clang safe_c types

/* The list's nodes and strings belong to the list (curl_slist_append.3
   "copies the string"); a program reads them, and only
   curl_slist_free_all frees them. */
struct curl_slist {
  char *__null_terminated data;
  struct curl_slist *_Nullable next;
};

/* curl_slist_free_all.3 "Passing in a NULL pointer in list makes this
   function return immediately with no action." */
void curl_slist_free_all(struct curl_slist *_Owned _Nullable list);
/* curl_slist_append.3: the list is passed in (NULL for a new one) and "the
   new list is returned"; "A null pointer is returned if anything went
   wrong". On failure the old list is not freed: taking it here can only
   leak it, never free it twice. */
struct curl_slist *_Owned _Nullable curl_slist_append(
    struct curl_slist *_Owned _Nullable list,
    const char *__null_terminated string)
    __attribute__((malloc(curl_slist_free_all, 1)));

/* curl_easy_cleanup.3 "Passing in a NULL pointer in handle makes this
   function return immediately". */
void curl_easy_cleanup(CURL *_Owned _Nullable curl);
/* curl_easy_init.3 "If this function returns NULL, something went wrong". */
CURL *_Owned _Nullable curl_easy_init(void)
    __attribute__((malloc(curl_easy_cleanup, 1)));
CURLcode curl_easy_perform(CURL *curl);
void curl_easy_reset(CURL *curl);

/* curl_easy_strerror.3 says only "A pointer to a null-terminated string",
   not how long it lives. */
const char *__null_terminated curl_easy_strerror(CURLcode errornum)
    _Until_next_call;
/* curl_version is left out: it returns a plain 'char *', and a types file
   cannot add '__null_terminated' to a result the header declares without
   it, so the string could not be printed. */

CURLcode curl_global_init(long flags);
void curl_global_cleanup(void);

/* curl_getdate.3 "The now parameter is not used, pass a NULL there." */
time_t curl_getdate(const char *__null_terminated datestring,
                    const time_t *_Nullable now);
