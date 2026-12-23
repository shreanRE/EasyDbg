extern volatile int sink;
void global_ctors(void);
__declspec(noinline) int parse_options(int argc, char **argv, void *ctx) { for (int i = 0; i < argc; i++) sink += argv[i][0] + (ctx != 0); return sink; }
__declspec(noinline) void *get_ctx(void) { sink++; return (void *)&sink; }
int main(int argc, char **argv, char **envp) {
    global_ctors();
    void *c = get_ctx(); if (!c) return 1;
    int r = parse_options(argc, argv, c); if (r < 0) return 2;
    sink += r; if (sink > 5) global_ctors();
    return r;
}
