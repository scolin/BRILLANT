CC          = gcc

TOPLEVEL    = ..

TARGET      = rvc

INCLUDEDIRS = ${TOPLEVEL}/include
LIBRARYDIRS = ${TOPLEVEL}/lib
LIBRARIES   = rvterm ATerm
SRCFILES    = main.c \
	      def.c \
	      rvc.tab.c \
	      lex.yy.c

INCFLAGS    = $(foreach DIR,${INCLUDEDIRS},-I${DIR})
LIBDIRFLAGS = $(foreach DIR,${LIBRARYDIRS},-L${DIR})
LIBFLAGS    = $(foreach LIB,${LIBRARIES},-l${LIB})
OBJFILES    = $(patsubst %.c,%.o,${SRCFILES})

#CFLAGS      = -ggdb -O0 -Wall
CFLAGS=-O2
LDFLAGS     = ${LIBDIRFLAGS} ${LIBFLAGS}

all: ${TARGET}

install: target
	install ${TARGET} ${INSTALL_BIN_DIR}

${TARGET}: ${OBJFILES}
	${CC} ${CFLAGS} ${OBJFILES} ${LDFLAGS} -o ${TARGET}

INCLUDEDIRS=${TOPLEVEL}/include

dependencies: ${SRCFILES} ${INCLUDES} 
	$(CC) -MM ${INCFLAGS} ${SRCFILES} > $@

rvc.tab.c rvc.tab.h: rvc.y
	bison -v -d rvc.y

lex.yy.c: rvc.flex rvc.tab.h
	flex rvc.flex

%.o:%.c
	${CC} ${INCFLAGS} ${CFLAGS} -c $^

clean:
	rm -fr *.o *~ ${TARGET} *.da *.bb *.bbg

