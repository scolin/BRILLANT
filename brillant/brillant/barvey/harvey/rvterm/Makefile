TOPLEVEL = ..

CC = gcc

DISTLIBRARY = librvterm.a
DISTINCLUDE = rvt.h rvterm.h rvterm_dict.h
PRIVINCLUDE = 
SRCFILES = \
  rvterm.c \
  rvterm_dict.c \
  rvterm_extra.c \
  rvterm_protect.c
INCLUDES=${DISTINCLUDE} ${PRIVINCLUDE}
OBJFILES = $(patsubst %.c,%.o,${SRCFILES})

INCLUDEDIRS = . ${TOPLEVEL}/include

INCFLAGS=$(foreach DIR,${INCLUDEDIRS},-I${DIR})
#CFLAGS=-Wall -O0 -ggdb
CFLAGS=-O2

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
	rm -fr *.o *~ *.out *.a *.da *.bb *.bbg

