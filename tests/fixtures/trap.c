// main hands argc/argv straight to a helper that looks just like main from the outside.
#include <stdio.h>
#include <stdlib.h>
__declspec(noinline) int parse_options(int argc, char **argv, void *ctx) {
    int n = 0; for (int i = 1; i < argc; i++) { n += argv[i][0] == '-'; printf("option %s %p\n", argv[i], ctx); }
    return n;
}
int main(int argc, char **argv) {
    void *ctx = malloc(16);
    if (!ctx) return 1;
    int r = parse_options(argc, argv, ctx);
    if (r < 0) exit(r);
    printf("%d options\n", r);
    free(ctx);
    return r;
}
