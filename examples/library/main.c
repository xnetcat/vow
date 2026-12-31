// cc main.c libseries.a -o main       (on Linux also: -lc -lpthread)
// cl /MD main.c series.lib            (on Windows)
#include "series.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int main(void) {
    const char *name = "speed";
    series_Series *s = series_new(name, strlen(name));
    for (int i = 1; i <= 4; i++) s = series_add(s, 2.5 * i);
    char *report = series_report(s, NULL);
    printf("%s\nmean %.2f\n", report, series_mean(s));
    free(report);
    series_drop(s);
}
