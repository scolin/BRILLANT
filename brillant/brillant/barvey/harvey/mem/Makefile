TOPLEVEL = ..

CC = gcc

DISTLIBRARY = libmem.a
DISTINCLUDE = memuser.h
PRIVINCLUDE = memint.h
SRCFILES = memblock.c memrec.c
INCLUDES=${DISTINCLUDE} ${PRIVINCLUDE}
OBJFILES = $(patsubst %.c,%.o,${SRCFILES})

INCLUDEDIRS=${TOPLEVEL}/include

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
	rm -fr ${OBJFILES} ${DISTLIBRARY} *.da *.bb *.bbg

# include dependencies

