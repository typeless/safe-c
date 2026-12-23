// Safe C types for SQLite: connections made by sqlite3_open and closed by
// sqlite3_close_v2, statements made by sqlite3_prepare_v2 and freed by
// sqlite3_finalize. Line numbers are the macOS SDK's sqlite3.h (3.51).
#pragma once
#include_next <sqlite3.h>
#pragma clang safe_c types

/* The out parameters below are '__counted_by(1)': a header under /usr/include
   is held to saying how much memory each pointer reaches, and a pointer to
   an owner says nothing otherwise. */

/* :3767 "A database connection handle is usually returned in *ppDb, even if
   an error occurs", :3770 "a NULL will be written into *ppDb" if it cannot be
   allocated, :3781 "Whether or not an error occurs ... released by passing it
   to sqlite3_close()". sqlite3_open_v2 is left out: :3866 a flags value that
   is not one of the listed combinations is undefined behavior. */
int sqlite3_open(const char *__null_terminated filename,
                 sqlite3 *_Owned _Nullable *__counted_by(1) ppDb);

/* :344 with statements still open sqlite3_close_v2 "returns SQLITE_OK
   regardless" and frees the connection once the last one is finalized, so
   it always takes the connection, and a statement outlives it safely.
   :362 "with a NULL pointer argument is a harmless no-op". sqlite3_close is
   left out: :343 it "will leave the database connection open and return
   SQLITE_BUSY" when statements are open, so whether it frees depends on its
   result. */
int sqlite3_close_v2(sqlite3 *_Owned _Nullable db);

/* :4591 nByte bounds the read, and the text is read "up to the first zero
   terminator or until the nByte bytes have been read, whichever comes
   first", so a terminated string is enough for any nByte.
   :4608 *ppStmt is a new statement or NULL. pzTail points into zSql, which
   is not described: it is _Unchecked, so a program passes NULL. */
int sqlite3_prepare_v2(sqlite3 *db, const char *__null_terminated zSql,
                       int nByte,
                       sqlite3_stmt *_Owned _Nullable *__counted_by(1) ppStmt,
                       const char *_Unchecked _Nullable *_Nullable pzTail);

/* :5680 "called to delete a prepared statement" whatever it returns;
   :5694 "on a NULL pointer is a harmless no-op". */
int sqlite3_finalize(sqlite3_stmt *_Owned _Nullable pStmt);
int sqlite3_step(sqlite3_stmt *pStmt);
int sqlite3_reset(sqlite3_stmt *pStmt);
int sqlite3_clear_bindings(sqlite3_stmt *pStmt);

/* sqlite3_bind_text and sqlite3_bind_blob are left out: the destructor that
   makes SQLite copy the buffer, SQLITE_TRANSIENT, is an integer cast to a
   function pointer, which Safe C rejects, and with SQLITE_STATIC SQLite
   keeps the caller's pointer past the call. */
int sqlite3_bind_int(sqlite3_stmt *pStmt, int i, int v);
int sqlite3_bind_int64(sqlite3_stmt *pStmt, int i, sqlite3_int64 v);
int sqlite3_bind_double(sqlite3_stmt *pStmt, int i, double v);
int sqlite3_bind_null(sqlite3_stmt *pStmt, int i);
int sqlite3_bind_parameter_count(sqlite3_stmt *pStmt);
int sqlite3_bind_parameter_index(sqlite3_stmt *pStmt,
                                 const char *__null_terminated zName);

int sqlite3_column_count(sqlite3_stmt *pStmt);
int sqlite3_data_count(sqlite3_stmt *pStmt);
/* sqlite3_column_type, _int, _int64, _double, _bytes, _text and _blob are
   left out: :5488 "If the SQL statement does not currently point to a valid
   row, or if the column index is out of range, the result is undefined", and
   no contract can require that the last sqlite3_step returned SQLITE_ROW
   (contract review 2026-11-30). An '__unsafe' function that steps and reads
   the row in one place can. */

/* :5215 valid until the statement is finalized or reprepared by
   sqlite3_step, or the next sqlite3_column_name on that column; :5222
   NULL if an allocation fails. */
const char *__null_terminated _Nullable
sqlite3_column_name(sqlite3_stmt *pStmt, int N) _Until_next_call;

/* :4745 "managed by SQLite and are automatically freed when the prepared
   statement is finalized": a borrow of the statement. */
const char *__null_terminated _Nullable sqlite3_sql(sqlite3_stmt *pStmt);

/* :4274 "or NULL if no error message is available", and :4278 "might be
   overwritten or deallocated by subsequent calls to other SQLite interface
   functions". */
const char *__null_terminated _Nullable sqlite3_errmsg(sqlite3 *db)
    _Until_next_call;
/* :4283 NULL for an unknown code; :4284 "managed internally": nothing
   promises it outlives the next call. */
const char *__null_terminated _Nullable sqlite3_errstr(int rc)
    _Until_next_call;
int sqlite3_errcode(sqlite3 *db);
int sqlite3_extended_errcode(sqlite3 *db);

/* sqlite3_exec is left out: its callback takes the row as char **argv,
   and Safe C has no rule for a function pointer whose parameters are
   pointers to pointers. Use sqlite3_prepare_v2 and sqlite3_step. */

int sqlite3_changes(sqlite3 *db);
sqlite3_int64 sqlite3_last_insert_rowid(sqlite3 *db);
int sqlite3_busy_timeout(sqlite3 *db, int ms);

/* :179 "a pointer to the sqlite3_version[] string constant", :184 "a
   pointer to a string constant". */
const char *__null_terminated _Static sqlite3_libversion(void);
const char *__null_terminated _Static sqlite3_sourceid(void);
int sqlite3_libversion_number(void);
