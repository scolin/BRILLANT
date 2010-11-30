/* 
http://www.opengroup.org/onlinepubs/9699919799/basedefs/signal.h.html

 */


MACHINE signal

SEES
types, time

OPERATIONS

/*
The following shall be declared as functions and may also be defined as macros. Function prototypes shall be provided.


[CX]
int    kill(pid_t, int);
*/

ii <-- kill (pid_t, int) = 
   PRE pid_t : T_pid_t & int : INT  THEN
   ANY xx WHERE xx : INT THEN ii := xx END
END    ;

ii <-- killpg (pid_t, int) = 
   PRE pid_t : T_pid_t & int : INT  THEN
   ANY xx WHERE xx : INT THEN ii := xx END
END    

/*

[XSI]
int    killpg(pid_t, int);

[CX]
void   psiginfo(const siginfo_t *, const char *);
void   psignal(int, const char *);
int    pthread_kill(pthread_t, int);
int    pthread_sigmask(int, const sigset_t *restrict,
           sigset_t *restrict);

int    raise(int);
[CX]
int    sigaction(int, const struct sigaction *restrict,
           struct sigaction *restrict);
int    sigaddset(sigset_t *, int);

[XSI]
int    sigaltstack(const stack_t *restrict, stack_t *restrict);

[CX]
int    sigdelset(sigset_t *, int);
int    sigemptyset(sigset_t *);
int    sigfillset(sigset_t *);

[OB XSI]
int    sighold(int);
int    sigignore(int);
int    siginterrupt(int, int);

[CX]
int    sigismember(const sigset_t *, int);

void (*signal(int, void (*)(int)))(int);
[OB XSI]
int    sigpause(int);

[CX]
int    sigpending(sigset_t *);
int    sigprocmask(int, const sigset_t *restrict, sigset_t *restrict);
int    sigqueue(pid_t, int, const union sigval);

[OB XSI]
int    sigrelse(int);
void (*sigset(int, void (*)(int)))(int);

[CX]
int    sigsuspend(const sigset_t *);
int    sigtimedwait(const sigset_t *restrict, siginfo_t *restrict,
           const struct timespec *restrict);
int    sigwait(const sigset_t *restrict, int *restrict);
int    sigwaitinfo(const sigset_t *restrict, siginfo_t *restrict);



*/
END
