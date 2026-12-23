// A program that includes no declaration of 'abort' may define its own; the
// compiler knows only that it never returns, which the definition must keep.
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety -fnullability-default=nonnull -include safec.h -verify=own %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety -fnullability-default=nonnull -include safec.h -verify=returns -DRETURNS %s
// RUN: %clang_cc1 -fsyntax-only -fsafe-c -fbounds-safety -fnullability-safety -fnullability-default=nonnull -include safec.h -verify=length -DLENGTH %s
// own-no-diagnostics
#if defined(LENGTH)
unsigned long strlen(const char *__null_terminated s) { return 0; } // length-error {{'strlen' is declared by a system or legacy header or a types file}} length-error 0+ {{}} length-note@* 0+ {{}}
#elif defined(RETURNS)
void abort(void) {} // returns-error {{function declared 'noreturn' should not return}}
#else
void abort(void) {
  while (1) {
  }
}
void on_exit_call(void (*callback)(void));
void set(void) { on_exit_call(abort); }
#endif
