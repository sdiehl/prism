/* From the repository root:
 * cc -std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined \
 *    -Icompiler/src/Runtime packages/sqlite/c/sqlite.c packages/sqlite/c/tests/transaction.c \
 *    -lsqlite3 -o /tmp/sqlite-test && /tmp/sqlite-test
 */
#include <prism_foreign.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sqlite3.h>

static const char op[] = "sqlite.transaction";
typedef struct {
    int calls;
    char data[1024];
} Reply;

#define CHECK(expr) do { if (!(expr)) { \
    fprintf(stderr, "line %d: %s\n", __LINE__, #expr); exit(1); \
} } while (0)

static void collect(void *context, const char *bytes, size_t len) {
    Reply *r = context;
    CHECK(++r->calls == 1);
    CHECK(len > 0 && len < sizeof(r->data));
    CHECK(bytes[len-1] != '\n');
    for (size_t i = 0; i < len; ++i) CHECK(bytes[i] > 0 && (unsigned char)bytes[i] < 128);
    memcpy(r->data, bytes, len);
    r->data[len] = 0;
}

static void check_reply(const char *name, size_t n, const char *bytes, size_t len,
                        const char *expected, int error) {
    Reply r = {0};
    prism_foreign_v1(name, n, bytes, len, &r, collect);
    CHECK(r.calls == 1);
    if (expected) {
        if (strcmp(r.data, expected)) fprintf(stderr, "expected %s, got %s\n", expected, r.data);
        CHECK(!strcmp(r.data, expected));
    } else {
        char prefix[32];
        int offset = snprintf(prefix, sizeof(prefix), "ERR\t%d\t", error);
        if (strncmp(r.data, prefix, offset))
            fprintf(stderr, "expected %s..., got %s\n", prefix, r.data);
        CHECK(!strncmp(r.data, prefix, offset));
        const char *message = r.data + offset;
        CHECK(*message && strlen(message) % 2 == 0);
        CHECK(strspn(message, "0123456789abcdef") == strlen(message));
    }
}

/* Keep the SQL readable. Encode up to the first tab of each line. */
static void query(const char *lines, const char *expected, int error) {
    char *request = malloc(2*strlen(lines) + 1);
    CHECK(request);
    size_t len = 0;
    int sql = 1;
    for (const unsigned char *p = (const unsigned char *)lines; *p; ++p) {
        if (*p == '\t' || *p == '\n') {
            sql = *p == '\n';
            request[len++] = *p;
        } else if (sql) {
            len += (size_t)snprintf(request + len, 3, "%02X", (unsigned)*p);
        } else {
            request[len++] = (char)*p;
        }
    }
    check_reply(op, sizeof(op)-1, request, len, expected, error);
    free(request);
}

static void values(void) {
    query("", "OK", 0);
    query("CREATE TABLE entries (k INTEGER PRIMARY KEY, v TEXT, data BLOB)\n"
          "INSERT INTO entries VALUES (?, ?, ?)\tI2\tTcebb00E29883\tB00FF\n"
          "INSERT INTO entries VALUES (?, ?, ?)\tI1\tT\tB\n"
          "SELECT * FROM entries ORDER BY k; -- comment\n"
          "SELECT ?, ?, ?, ?, ?\tI-9223372036854775808\tI9223372036854775807\tN\tR-1.25\tR2e1",
          "OK\nI1\tT\tB\nI2\tTcebb00e29883\tB00ff\n"
          "I-9223372036854775808\tI9223372036854775807\tN\tR-1.25\tR20.0", 0);
    query("SELECT * FROM entries", NULL, SQLITE_ERROR);
    query("SELECT ?, ?1, ';'\tT273b", "OK\nT273b\tT273b\tT3b", 0);
    query("SELECT 'λ', X'CeBB'", "OK\nTcebb\tBcebb", 0);
    query("SELECT 42\nCREATE TABLE t(x UNIQUE)\nINSERT INTO t VALUES (1)\n"
          "INSERT INTO t VALUES (1)\nSELECT * FROM missing", NULL, SQLITE_CONSTRAINT);
    query("SELECT 42\nSELECT * FROM missing", NULL, SQLITE_ERROR);
}

static void refusals(void) {
    check_reply(op, sizeof(op)-2, NULL, 0, NULL, SQLITE_MISUSE);
    check_reply(op, sizeof(op), NULL, 0, NULL, SQLITE_MISUSE);
    check_reply(op, sizeof(op)-1, "00\0AB", 5, NULL, SQLITE_MISMATCH);
    check_reply(op, sizeof(op)-1, "0", 1, NULL, SQLITE_MISMATCH);
    check_reply(op, sizeof(op)-1, "gg", 2, NULL, SQLITE_MISMATCH);
    check_reply(op, sizeof(op)-1, "ff", 2, NULL, SQLITE_MISMATCH);
    check_reply(op, sizeof(op)-1, "53454c454354203100", 18, NULL, SQLITE_MISMATCH);
    const char *bad[] = {
        "SELECT 1; SELECT 2", "-- empty", "SELECT 1\n", "SELECT ?\t", "SELECT ?\tN1",
        "SELECT ?\tB1", "SELECT ?\tTFF", "SELECT ?\tTf0808080", "SELECT ?\tTeda080",
        "SELECT ?\tTfffe", "SELECT ?\tRNaN", "SELECT ?\tR0xff", "SELECT ?\tR1e",
        "SELECT ?\tI 2", "SELECT ?\tI", "SELECT ?\tI12x", "SELECT CAST(X'80' AS TEXT)"
    };
    for (size_t i = 0; i < sizeof(bad)/sizeof(*bad); ++i) query(bad[i], NULL, SQLITE_MISMATCH);
    query("SELECT ?", NULL, SQLITE_RANGE);
    query("SELECT 1\tN", NULL, SQLITE_RANGE);
    query("SELECT ?\tI9223372036854775808", NULL, SQLITE_RANGE);
    query("SELECT ?\tR1e999", NULL, SQLITE_RANGE);
    const char *denied[] = {"BEGIN", "COMMIT", "END", "ROLLBACK", "SAVEPOINT p",
                            "RELEASE p", "ATTACH ':memory:' AS other", "PRAGMA user_version=5",
                            "SELECT 1; /* trailing */ COMMIT"};
    for (size_t i = 0; i < sizeof(denied)/sizeof(*denied); ++i) query(denied[i], NULL, SQLITE_AUTH);
}

static void limits(void) {
    query("WITH RECURSIVE r(i) AS (SELECT 0 UNION ALL SELECT i+1 FROM r) "
          "SELECT sum(i) FROM r", NULL, SQLITE_INTERRUPT);
    query("SELECT zeroblob(4194304)", NULL, SQLITE_TOOBIG);
    query("WITH RECURSIVE r(i) AS (SELECT 0 UNION ALL SELECT i+1 FROM r) "
          "SELECT i FROM r LIMIT 65537", NULL, SQLITE_TOOBIG);
    char batch[4096] = "SELECT 1";
    for (int i = 0; i < 256; ++i) strcat(batch, "\nSELECT 1");
    query(batch, NULL, SQLITE_TOOBIG);
    size_t size = 1024*1024 + 1;
    char *oversized = calloc(size, 1);
    CHECK(oversized);
    check_reply(op, sizeof(op)-1, oversized, size, NULL, SQLITE_TOOBIG);
    free(oversized);
}

int main(void) {
    values();
    refusals();
    limits();
    sqlite3_int64 baseline = sqlite3_memory_used();
    for (int i = 0; i < 32; ++i) {
        values();
        refusals();
    }
    CHECK(sqlite3_memory_used() == baseline);
    puts("SQLite transactions passed");
    return 0;
}
