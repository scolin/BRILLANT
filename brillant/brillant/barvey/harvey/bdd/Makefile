TOPLEVEL = ..

CC = gcc

DISTLIBRARY = libbdd.a
DISTINCLUDE = bdduser.h
PRIVINCLUDE = bddint.h
DISTMAN = bdd.1
SRCFILES = \
  bdd.c \
  bddapply.c \
  bddassoc.c \
  bddblk.c \
  bddcache.c \
  bddcomp.c \
  bddhash.c \
  bddmisc.c \
  bddprimes.c \
  bddprint.c \
  bddqnt.c \
  bddreduce.c \
  bddreorder.c \
  bddresize.c \
  bddsat.c \
  bddsize.c \
  bddsupport.c \
  bddswap.c \
  bddunique.c \
  bddwarn.c \
  mtbdd.c
INCLUDES=${DISTINCLUDE} ${PRIVINCLUDE}
OBJFILES = $(patsubst %.c,%.o,${SRCFILES})

INCLUDEDIRS=${TOPLEVEL}/include

INCFLAGS=$(foreach DIR,${INCLUDEDIRS},-I${DIR})
CFLAGS=-Wall -O0 -ggdb
#CFLAGS=-O2

all: install

install: ${DISTLIBRARY} ${DISTINCLUDE}
	install ${DISTLIBRARY} ${TOPLEVEL}/lib
	install ${DISTINCLUDE} ${TOPLEVEL}/include

${DISTLIBRARY}: ${OBJFILES}
	ar r $@ $^
	-ranlib $@

dependencies: ${SRCFILES} ${INCLUDES} 
	$(CC) -MM ${INCFLAGS} ${SRCFILES} > $@

%.o:%.c
	${CC} ${INCFLAGS} ${CFLAGS} -c $^

clean:
	rm -fr *.o *~ *.out *.a *.bb *.da *.bbg

