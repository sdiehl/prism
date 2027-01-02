/* One synchronous call owns the database, its transaction and all row copies.
 * No SQLite or request pointers survive the call. Link this unit with -lsqlite3. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <locale.h>
#include <math.h>
#include <prism_foreign.h>
#include <sqlite3.h>
#include <stdlib.h>
#include <string.h>
#ifdef __APPLE__
#include <xlocale.h>
#endif

static const char operation[] = "sqlite.transaction";
static const char once[] = "sqlite.once";
#define RECEIPTS "prism_receipts_v1"
#ifndef PRISM_SQL_BOUNDARY
#define PRISM_SQL_BOUNDARY(point) ((void)0)
#endif
static const char digits[] = "0123456789abcdef";
enum {
    MAX_REQUEST = 1024 * 1024, MAX_REPLY = 8 * MAX_REQUEST,
    MAX_STATEMENTS = 256, MAX_PARAMETERS = 256, MAX_COLUMNS = 256,
    MAX_ROWS = 65536, PROGRESS_INTERVAL = 1000, MAX_INTERVALS = 4000
};

typedef struct {
    sqlite3 *db;
    sqlite3_str *rows;
    locale_t numeric;
    unsigned intervals, count;
    const char *key, *batch;
    int batch_len, cached, conflict;
} Transaction;

/* SQLite TEXT can contain arbitrary bytes after a CAST. Reject non-scalar
 * encodings instead of replacing bytes when converting to a Prism String. */
static int utf8(const unsigned char *s, size_t n) {
    while (n) {
        unsigned c = *s++;
        --n;
        if (c < 0x80) continue;
        if (c < 0xc2 || c > 0xf4) return 0;
        unsigned extra = c < 0xe0 ? 1 : c < 0xf0 ? 2 : 3;
        if (n < extra || (c == 0xe0 && *s < 0xa0) || (c == 0xed && *s >= 0xa0) ||
            (c == 0xf0 && *s < 0x90) || (c == 0xf4 && *s >= 0x90)) return 0;
        n -= extra;
        while (extra--) if ((*s++ & 0xc0) != 0x80) return 0;
    }
    return 1;
}

static int nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

/* Decode in place, retaining a spare terminator for SQL. Lengths are
 * bounded by MAX_REQUEST before any conversion to SQLite's int lengths. */
static int decode(char *p, int text) {
    int n = 0;
    for (char *src = p; *src; src += 2) {
        int hi = nibble(src[0]), lo = nibble(src[1]);
        if (hi < 0 || lo < 0) return -1;
        p[n++] = (char)((hi << 4) | lo);
    }
    p[n] = 0;
    return text && !utf8((unsigned char *)p, n) ? -1 : n;
}

static void append_hex(sqlite3_str *out, const unsigned char *data, size_t n) {
    char buf[1024];
    while (n && sqlite3_str_errcode(out) == SQLITE_OK) {
        size_t chunk = n < sizeof(buf) / 2 ? n : sizeof(buf) / 2;
        for (size_t i = 0; i < chunk; ++i) {
            buf[2*i] = digits[data[i] >> 4];
            buf[2*i+1] = digits[data[i] & 15];
        }
        sqlite3_str_append(out, buf, (int)(2 * chunk));
        data += chunk;
        n -= chunk;
    }
}

static char *take(char **rest, char separator) {
    char *start = *rest;
    *rest = strchr(start, separator);
    if (*rest) {
        **rest = 0;
        ++*rest;
    }
    return start;
}

static int bind_value(Transaction *tx, sqlite3_stmt *stmt, int index, char *field) {
    char tag = *field, *value = field + 1, *end;
    if (tag == 'N' && !*value) return sqlite3_bind_null(stmt, index);
    if (tag == 'T' || tag == 'B') {
        int n = decode(value, tag == 'T');
        if (n < 0) return SQLITE_MISMATCH;
        /* The request copy is stable until after sqlite3_finalize. */
        if (tag == 'T') return sqlite3_bind_text(stmt, index, value, n, SQLITE_STATIC);
        return sqlite3_bind_blob(stmt, index, value, n, SQLITE_STATIC);
    }
    if (tag != 'I' && tag != 'R') return SQLITE_MISMATCH;
    errno = 0;
    if (tag == 'I') {
        if (value[strspn(value, "+-0123456789")]) return SQLITE_MISMATCH;
        long long i = strtoll(value, &end, 10);
        if (end == value || *end) return SQLITE_MISMATCH;
        if (errno == ERANGE) return SQLITE_RANGE;
        return sqlite3_bind_int64(stmt, index, i);
    }
    if (value[strspn(value, "+-0123456789.eE")]) return SQLITE_MISMATCH;
    double r = strtod_l(value, &end, tx->numeric);
    if (end == value || *end) return SQLITE_MISMATCH;
    if (!isfinite(r) || (errno == ERANGE && r == 0)) return SQLITE_RANGE;
    return sqlite3_bind_double(stmt, index, r);
}

static int copy_row(Transaction *tx, sqlite3_stmt *stmt) {
    if (++tx->count > MAX_ROWS) return SQLITE_TOOBIG;
    sqlite3_str *out = tx->rows;
    for (int i = 0; i < sqlite3_column_count(stmt); ++i) {
        sqlite3_str_appendchar(out, 1, i ? '\t' : '\n');
        int type = sqlite3_column_type(stmt, i);
        switch (type) {
        case SQLITE_NULL:
            sqlite3_str_appendall(out, "N");
            break;
        case SQLITE_INTEGER:
            sqlite3_str_appendf(out, "I%lld", sqlite3_column_int64(stmt, i));
            break;
        case SQLITE_FLOAT: {
            double r = sqlite3_column_double(stmt, i);
            if (!isfinite(r)) return SQLITE_RANGE;
            sqlite3_str_appendf(out, "R%!.17g", r);
            break;
        }
        default: {
            int text = type == SQLITE_TEXT;
            const unsigned char *bytes = text ? sqlite3_column_text(stmt, i)
                                              : sqlite3_column_blob(stmt, i);
            int n = sqlite3_column_bytes(stmt, i);
            /* A zero-length blob can legitimately have a null pointer. */
            if (!bytes && (text || n || sqlite3_errcode(tx->db) == SQLITE_NOMEM))
                return SQLITE_NOMEM;
            if (text && !utf8(bytes, n)) return SQLITE_MISMATCH;
            sqlite3_str_appendchar(out, 1, text ? 'T' : 'B');
            append_hex(out, bytes, n);
            break;
        }
        }
        int rc = sqlite3_str_errcode(out);
        if (rc != SQLITE_OK) return rc;
    }
    return SQLITE_OK;
}

static int statement(Transaction *tx, char *line) {
    char *sql = take(&line, '\t');
    int n = decode(sql, 1);
    if (n <= 0 || memchr(sql, 0, (size_t)n)) return SQLITE_MISMATCH;
    const char *tail;
    sqlite3_stmt *stmt = NULL;
    int rc = sqlite3_prepare_v2(tx->db, sql, n + 1, &stmt, &tail);
    if (rc != SQLITE_OK) return rc;
    if (!stmt) return SQLITE_MISMATCH;

    /* Let SQLite distinguish trailing comments from another statement. */
    if (*tail) {
        sqlite3_stmt *extra = NULL;
        rc = sqlite3_prepare_v2(tx->db, tail, -1, &extra, NULL);
        if (extra) {
            sqlite3_finalize(extra);
            rc = SQLITE_MISMATCH;
        }
    }
    int bound = 0;
    while (line && rc == SQLITE_OK)
        rc = bind_value(tx, stmt, ++bound, take(&line, '\t'));
    if (rc == SQLITE_OK && bound != sqlite3_bind_parameter_count(stmt)) rc = SQLITE_RANGE;
    while (rc == SQLITE_OK) {
        rc = sqlite3_step(stmt);
        if (rc == SQLITE_ROW) rc = copy_row(tx, stmt);
    }
    int final = sqlite3_finalize(stmt);
    return rc == SQLITE_DONE ? final : rc;
}

/* The caller owns neither transaction boundaries nor additional databases. */
static int authorize(void *context, int action, const char *a, const char *b,
                     const char *db, const char *trigger) {
    (void)db; (void)trigger;
    Transaction *tx = context;
    if (tx->key && ((a && !sqlite3_stricmp(a, RECEIPTS)) ||
                    (b && !sqlite3_stricmp(b, RECEIPTS)) ||
                    action == SQLITE_ALTER_TABLE))
        return SQLITE_DENY;
    switch (action) {
    case SQLITE_TRANSACTION: case SQLITE_SAVEPOINT:
    case SQLITE_ATTACH: case SQLITE_DETACH: case SQLITE_PRAGMA:
    case SQLITE_CREATE_VTABLE: case SQLITE_DROP_VTABLE:
        return SQLITE_DENY;
    case SQLITE_FUNCTION:
        if (b && sqlite3_stricmp(b, "load_extension") == 0) return SQLITE_DENY;
        break;
    }
    return SQLITE_OK;
}

static int exhausted(void *context) {
    Transaction *tx = context;
    return ++tx->intervals >= MAX_INTERVALS;
}

/* The key identifies a workflow position. Compare the exact typed input
 * separately so a changed request can never consume a prior response. */
static int receipt(Transaction *tx, const char *answer) {
    const char *sql = answer ?
        "INSERT INTO main." RECEIPTS "(id,batch,reply) VALUES(?1,?2,?3)" :
        "SELECT batch,reply FROM main." RECEIPTS " WHERE id=?1";
    sqlite3_stmt *stmt = NULL;
    int rc = sqlite3_prepare_v2(tx->db, sql, -1, &stmt, NULL);
    if (rc == SQLITE_OK) rc = sqlite3_bind_text(stmt, 1, tx->key, -1, SQLITE_STATIC);
    if (answer && rc == SQLITE_OK)
        rc = sqlite3_bind_blob(stmt, 2, tx->batch, tx->batch_len, SQLITE_STATIC);
    if (answer && rc == SQLITE_OK)
        rc = sqlite3_bind_blob(stmt, 3, answer, (int)strlen(answer), SQLITE_STATIC);
    if (rc == SQLITE_OK) rc = sqlite3_step(stmt);
    if (rc == SQLITE_ROW && !answer) {
        const void *batch = sqlite3_column_blob(stmt, 0);
        const char *rows = sqlite3_column_blob(stmt, 1);
        int n = sqlite3_column_bytes(stmt, 1);
        if (sqlite3_errcode(tx->db) == SQLITE_NOMEM) rc = SQLITE_NOMEM;
        else if (sqlite3_column_bytes(stmt, 0) != tx->batch_len ||
                 (tx->batch_len && (!batch || memcmp(batch, tx->batch, tx->batch_len)))) {
            tx->conflict = 1;
            rc = SQLITE_CONSTRAINT;
        } else if (!rows || n < 2 || n > MAX_REPLY || memchr(rows, 0, n) ||
                   memcmp(rows, "OK", 2) || !utf8((const unsigned char *)rows, n)) {
            rc = SQLITE_CORRUPT;
        } else {
            sqlite3_str_reset(tx->rows);
            sqlite3_str_append(tx->rows, rows, n);
            tx->cached = 1;
            rc = sqlite3_str_errcode(tx->rows);
        }
    }
    int final = sqlite3_finalize(stmt);
    return rc == SQLITE_DONE || rc == SQLITE_OK ? final : rc;
}

static int execute(Transaction *tx, char *request, const char *original) {
    const char *path = ":memory:";
    if (original) {
        if (!request) return SQLITE_MISMATCH;
        char *header = take(&request, '\n');
        char *filename = take(&header, '\t');
        int n = decode(filename, 1);
        if (n <= 1 || filename[0] != '/' || memchr(filename, 0, (size_t)n) ||
            !header || strlen(header) != 64 || strspn(header, digits) != 64 || !request)
            return SQLITE_MISMATCH;
        path = filename;
        tx->key = header;
        tx->batch = original + (request - filename);
        tx->batch_len = (int)strlen(request);
        if (!*request) request = NULL;
    }
    int rc = sqlite3_open_v2(path, &tx->db, SQLITE_OPEN_READWRITE | SQLITE_OPEN_CREATE, NULL);
    if (rc != SQLITE_OK) return rc;
    sqlite3 *db = tx->db;
    sqlite3_limit(db, SQLITE_LIMIT_LENGTH, MAX_REPLY);
    sqlite3_limit(db, SQLITE_LIMIT_VARIABLE_NUMBER, MAX_PARAMETERS);
    sqlite3_limit(db, SQLITE_LIMIT_COLUMN, MAX_COLUMNS);
    sqlite3_limit(db, SQLITE_LIMIT_ATTACHED, 0);
    tx->rows = sqlite3_str_new(db);
    sqlite3_str_appendall(tx->rows, "OK");
    if (tx->key) {
        rc = sqlite3_exec(db, "PRAGMA temp_store=MEMORY; PRAGMA synchronous=FULL;"
                          "PRAGMA fullfsync=ON; BEGIN IMMEDIATE;"
                          "CREATE TABLE IF NOT EXISTS main." RECEIPTS
                          "(id TEXT PRIMARY KEY,batch BLOB NOT NULL,reply BLOB NOT NULL) WITHOUT ROWID",
                          NULL, NULL, NULL);
        if (rc == SQLITE_OK) rc = receipt(tx, NULL);
        if (rc != SQLITE_OK || tx->cached) return rc;
        PRISM_SQL_BOUNDARY("before-batch");
    } else {
        rc = sqlite3_exec(db, "PRAGMA temp_store=MEMORY; PRAGMA max_page_count=2048; BEGIN",
                          NULL, NULL, NULL);
    }
    if (rc != SQLITE_OK) return rc;
    rc = sqlite3_set_authorizer(db, authorize, tx);
    sqlite3_progress_handler(db, PROGRESS_INTERVAL, exhausted, tx);
    unsigned statements = 0;
    while (request && rc == SQLITE_OK) {
        if (++statements > MAX_STATEMENTS) return SQLITE_TOOBIG;
        rc = statement(tx, take(&request, '\n'));
    }
    return rc == SQLITE_OK ? sqlite3_str_errcode(tx->rows) : rc;
}

static char *error_message(sqlite3 *db, int rc) {
    const char *message = db && sqlite3_errcode(db) == rc ? sqlite3_errmsg(db) : sqlite3_errstr(rc);
    if (!utf8((const unsigned char *)message, strlen(message))) message = sqlite3_errstr(rc);
    sqlite3_str *out = sqlite3_str_new(NULL);
    sqlite3_str_appendf(out, "ERR\t%d\t", rc);
    append_hex(out, (const unsigned char *)message, strlen(message));
    return sqlite3_str_finish(out);
}

void prism_foreign_v1(const char *op, size_t op_len, const char *request, size_t request_len,
                      void *context, prism_foreign_reply reply) {
    Transaction tx = {0};
    char *copy = NULL;
    int rc = SQLITE_OK;
    int keyed = op && op_len == sizeof(once)-1 && !memcmp(op, once, op_len);
    if (!keyed && (!op || op_len != sizeof(operation)-1 || memcmp(op, operation, op_len)))
        rc = SQLITE_MISUSE;
    else if (request_len > MAX_REQUEST)
        rc = SQLITE_TOOBIG;
    else if (request_len && (!request || memchr(request, 0, request_len)))
        rc = SQLITE_MISMATCH;
    else {
        tx.numeric = newlocale(LC_NUMERIC_MASK, "C", NULL);
        copy = malloc(request_len + 1);
        if (!copy || !tx.numeric) rc = SQLITE_NOMEM;
        else {
            if (request_len) memcpy(copy, request, request_len);
            copy[request_len] = 0;
            rc = execute(&tx, request_len ? copy : NULL, keyed ? request : NULL);
        }
    }

    int opened = tx.rows != NULL;
    char *result = opened ? sqlite3_str_finish(tx.rows) : NULL;
    if (opened) {
        sqlite3_progress_handler(tx.db, 0, NULL, NULL);
        sqlite3_set_authorizer(tx.db, NULL, NULL);
        if (rc == SQLITE_OK && !result) rc = SQLITE_NOMEM;
        if (rc == SQLITE_OK && tx.key && !tx.cached) {
            PRISM_SQL_BOUNDARY("before-receipt");
            rc = receipt(&tx, result);
            PRISM_SQL_BOUNDARY("after-receipt");
        }
        if (rc == SQLITE_OK) {
            PRISM_SQL_BOUNDARY("before-commit");
            rc = sqlite3_exec(tx.db, "COMMIT", NULL, NULL, NULL);
            if (rc == SQLITE_OK) PRISM_SQL_BOUNDARY("after-commit");
        }
    }
    if (rc != SQLITE_OK) {
        sqlite3_free(result);
        result = error_message(tx.db, rc);
        if (opened && !sqlite3_get_autocommit(tx.db))
            sqlite3_exec(tx.db, "ROLLBACK", NULL, NULL, NULL);
    }
    if (tx.db) sqlite3_close(tx.db);
    free(copy);
    if (tx.numeric) freelocale(tx.numeric);

    /* Even if constructing the error failed, deliver one allocation-free reply. */
    const char *wire = tx.conflict ? "CONFLICT" : result ? result : "ERR\t7\t6f7574206f66206d656d6f7279";
    reply(context, wire, strlen(wire));
    sqlite3_free(result);
}
