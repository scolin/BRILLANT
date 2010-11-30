/*
http://www.opengroup.org/onlinepubs/9699919799/basedefs/sys_types.h.html
sys/types.h - data types
*/


MACHINE types

SETS
			/* T_...  as Type for ...				*/

	T_blkcnt_t	/* Used for file block counts.				*/
;	T_blksize_t   	/* Used for block sizes.				*/
;	T_mode_t 	/* Used for some file attributes.			*/

;	T_pid_t

/*

.
.
.

*/

/*
Additionally:

mode_t shall be an integer type.

nlink_t, uid_t, gid_t, and id_t shall be integer types.

blkcnt_t and off_t shall be signed integer types.

[XSI]  fsblkcnt_t, fsfilcnt_t,   and ino_t shall be defined as unsigned integer types.

size_t shall be an unsigned integer type.

blksize_t, pid_t, and ssize_t shall be signed integer types.

time_t and clock_t shall be integer or real-floating types.

The type ssize_t shall be capable of storing values at least in the range [-1, {SSIZE_MAX}].

[XSI]  The type suseconds_t shall be a signed integer type capable of storing values at least in the range [-1, 1000000]. 

*/

END