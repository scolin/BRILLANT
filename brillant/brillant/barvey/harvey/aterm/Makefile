TOPLEVEL = ..

CC = gcc

DISTLIBRARY = libATerm.a
DISTINCLUDE = abool.h \
	      afun.h \
              aterm1.h \
              aterm2.h \
              atypes.h \
              deprecated.h \
              encoding.h
PRIVINCLUDE = 
SRCFILES    = afun.c \
              aterm.c \
              bafio.c \
              byteio.c \
              gc.c \
              hash.c \
              list.c \
              make.c \
              md5c.c \
              memory.c \
              tafio.c \
              version.c
INCLUDES=${DISTINCLUDE} ${PRIVINCLUDE}
OBJFILES = $(patsubst %.c,%.o,${SRCFILES})

INCLUDEDIRS=${TOPLEVEL}/include .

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
	rm -fr *.o *~ *.out *.a *.bb *.da *.bbg

