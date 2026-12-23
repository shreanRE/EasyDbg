#include <stdio.h>
__declspec(dllimport) int check_key(const char *key);
int main(int argc, char **argv) {
    int r = check_key(argc > 1 ? argv[1] : "banana");
    puts(r ? "Key accepted" : "Key refused");
    return r;
}
