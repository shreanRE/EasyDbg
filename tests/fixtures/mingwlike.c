// Same shape as mingw-w64's crtexe.c (written from its structure; no MinGW compiler needed).
#include <windows.h>
#pragma comment(lib, "kernel32.lib")
static int argc_; static char **argv_, **envp_; static char **initenv_;
volatile int managedapp, has_cctor, app_type, startup_state; volatile LONG_PTR lock_;
void (*volatile tls_callback)(void *, DWORD, void *); volatile int sink;
__declspec(noinline) char ***p_initenv(void) { sink++; return &initenv_; }
__declspec(noinline) void setargv(void) { static char *v[2] = {"prog", 0}; argc_ = 1 + sink; argv_ = v; envp_ = v + 1; }
__declspec(noinline) void global_ctors(void) { sink++; }
__declspec(noinline) void do_exit(int c) { ExitProcess(c); }
__declspec(noinline) void do_cexit(void) { sink++; }
int main(int argc, char **argv, char **envp); // in mingwlike_main.c, compiled separately like in real programs
static __declspec(noinline) int tmainCRTStartup(void) {
    int nested = 0; void *fiber = ((NT_TIB *)NtCurrentTeb())->StackBase; int mainret;
    while (InterlockedCompareExchangePointer((void *volatile *)&lock_, fiber, 0)) { Sleep(1000); }
    if (startup_state == 0) { startup_state = 1; setargv(); }
    if (!nested) InterlockedExchangePointer((void *volatile *)&lock_, 0);
    if (tls_callback) tls_callback(0, 2, 0);
    global_ctors();
    *p_initenv() = (char **)envp_;
    mainret = main(argc_, argv_, envp_);
    if (!managedapp) do_exit(mainret);
    if (!has_cctor) do_cexit();
    return mainret;
}
int start_here(void) { app_type = 0; return tmainCRTStartup(); }
