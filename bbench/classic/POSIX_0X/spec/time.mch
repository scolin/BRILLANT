
/*
http://www.opengroup.org/onlinepubs/9699919799/basedefs/time.h.html
time.h - time types

*/

MACHINE time

CONSTANTS
	CLOCKS_PER_SEC
/*
A number used to convert the value returned by the clock() function into seconds. The value shall be an expression with type clock_t. [XSI]   The value of CLOCKS_PER_SEC shall be 1 million on XSI-conformant systems. However, it may be variable on other systems, and it should not be assumed that CLOCKS_PER_SEC is a compile-time constant.
*/
PROPERTIES
	CLOCKS_PER_SEC = 1000000


SETS
	CLOCK_NAMES= {
		
	CLOCK_MONOTONIC, 
	/* The identifier for the system-wide monotonic clock, which is defined as a clock measuring real time, whose value cannot be set via clock_settime() and which cannot have negative clock jumps. The maximum possible clock jump shall be implementation-defined.  */
	CLOCK_PROCESS_CPUTIME_ID,  
	/*The identifier of the CPU-time clock associated with the process making a clock() or timer*() function call. */
	CLOCK_REALTIME, 
	/*  The identifier of the system-wide clock measuring real time.  */
	CLOCK_THREAD_CPUTIME_ID 
	/* The identifier of the CPU-time clock associated with the thread making a clock() or timer*() function call.  */
}


ABSTRACT_VARIABLES
	 tm_hour

INVARIANT
	 tm_hour : 0..23
/*
The <time.h> header shall declare the tm structure, which shall include at least the following members:

int    tm_sec   Seconds [0,60]. 
int    tm_min   Minutes [0,59]. 
int    tm_hour  Hour [0,23]. 
int    tm_mday  Day of month [1,31]. 
int    tm_mon   Month of year [0,11]. 
int    tm_year  Years since 1900. 
int    tm_wday  Day of week [0,6] (Sunday =0). 
int    tm_yday  Day of year [0,365]. 
int    tm_isdst Daylight Savings flag. 
*/

INITIALISATION
  tm_hour := 0 

/*
char      *asctime(const struct tm *);

[OB CX]
char      *asctime_r(const struct tm *restrict, char *restrict);

clock_t    clock(void);
[CPT]
int        clock_getcpuclockid(pid_t, clockid_t *);

[CX]
int        clock_getres(clockid_t, struct timespec *);
int        clock_gettime(clockid_t, struct timespec *);
int        clock_nanosleep(clockid_t, int, const struct timespec *,
               struct timespec *);
int        clock_settime(clockid_t, const struct timespec *);

[OB]
char      *ctime(const time_t *);

[OB CX]
char      *ctime_r(const time_t *, char *);

double     difftime(time_t, time_t);
[XSI]
struct tm *getdate(const char *);

struct tm *gmtime(const time_t *);
[CX]
struct tm *gmtime_r(const time_t *restrict, struct tm *restrict);

struct tm *localtime(const time_t *);
[CX]
struct tm *localtime_r(const time_t *restrict, struct tm *restrict);

time_t     mktime(struct tm *);
[CX]
int        nanosleep(const struct timespec *, struct timespec *);

size_t     strftime(char *restrict, size_t, const char *restrict,
           const struct tm *restrict);
[CX]
size_t     strftime_l(char *restrict, size_t, const char *restrict,
               const struct tm *restrict, locale_t);

[XSI]
char      *strptime(const char *restrict, const char *restrict,
               struct tm *restrict);

time_t     time(time_t *);
[CX]
int        timer_create(clockid_t, struct sigevent *restrict,
               timer_t *restrict);
int        timer_delete(timer_t);
int        timer_getoverrun(timer_t);
int        timer_gettime(timer_t, struct itimerspec *);
int        timer_settime(timer_t, int, const struct itimerspec *restrict,
               struct itimerspec *restrict);
void       tzset(void);

*/

END