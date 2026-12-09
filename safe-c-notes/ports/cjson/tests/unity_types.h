#ifndef UNITY_TYPES_H
#define UNITY_TYPES_H
#include "unity/src/unity.h"
#pragma clang safe_c types
void UnityBegin(const char *__null_terminated filename);
void UnityDefaultTestRun(UnityTestFunction Func, const char *__null_terminated FuncName, const int FuncLineNum);
void UnityAssertEqualNumber(const UNITY_INT expected,
                            const UNITY_INT actual,
                            const char *_Nullable __null_terminated msg,
                            const UNITY_LINE_TYPE lineNumber,
                            const UNITY_DISPLAY_STYLE_T style);
void UnityAssertBits(const UNITY_INT mask,
                     const UNITY_INT expected,
                     const UNITY_INT actual,
                     const char *_Nullable __null_terminated msg,
                     const UNITY_LINE_TYPE lineNumber);
void UnityAssertEqualString(const char *_Nullable __null_terminated expected _Noescape,
                            const char *_Nullable __null_terminated actual _Noescape,
                            const char *_Nullable __null_terminated msg,
                            const UNITY_LINE_TYPE lineNumber);
void UnityFail(const char *_Nullable __null_terminated message, const UNITY_LINE_TYPE line);
void UnityIgnore(const char *_Nullable __null_terminated message, const UNITY_LINE_TYPE line);
int UnityEnd(void);
void UnityAssertDoublesWithin(const UNITY_DOUBLE delta,
                              const UNITY_DOUBLE expected,
                              const UNITY_DOUBLE actual,
                              const char *_Nullable __null_terminated msg,
                              const UNITY_LINE_TYPE lineNumber);
void UnityAssertDoubleSpecial(const UNITY_DOUBLE actual,
                              const char *_Nullable __null_terminated msg,
                              const UNITY_LINE_TYPE lineNumber,
                              const UNITY_FLOAT_TRAIT_T style);
#endif
