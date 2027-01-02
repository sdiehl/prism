/* Exercise internal-only conversions without sleeping or fabricating a ticket. */
#include <stdio.h>
#include <string.h>

extern long prism_str_lit(const char *, long);
extern long prism_big_lit(long);
extern long prism_index_word(long);
extern long prism_precision_word(long);
extern long prism_deadline_word(long);
extern long prism_immediate_word(long);
extern long prism_array_new(long, long);
extern long prism_string_of_bytes(long);
extern long prism_byte_at(long, long);

long prismfn_main(void) {
    char mode[32], decimal[128];
    if (scanf("%31s %127s", mode, decimal) != 2) return 1;
    long value = prism_big_lit(prism_str_lit(decimal, (long)strlen(decimal)));
    long result;
    if (!strcmp(mode, "deadline")) result = prism_deadline_word(value);
    else if (!strcmp(mode, "immediate")) result = prism_immediate_word(value);
    else if (!strcmp(mode, "index")) result = prism_index_word(value);
    else if (!strcmp(mode, "precision")) result = prism_precision_word(value);
    else if (!strcmp(mode, "bytes")) result = prism_byte_at(prism_string_of_bytes(prism_array_new(1, value)), 0);
    else return 1;
    printf("%ld\n", result);
    return 1;
}
