CC          = gcc

TOPLEVEL    = ..

TARGET      = rv

INCLUDEDIRS = ${TOPLEVEL}/include ${ATERM_INCLUDE_DIR}
LIBRARYDIRS = ${TOPLEVEL}/lib
LIBRARIES   = pcl rvterm ATerm bdd mem
SRCFILES    = rv_bdd.c \
	      rv_debug.c \
              rv_dfg.c \
              rv_main.c \
              rv_opt.c \
              rv_proof.c \
              rv_prover.c \
              rv_rvt.c \
              rv_sat.c \
              rv_stat.c \
	      rv_theory.c \
              rv_util.c

INCFLAGS    = $(foreach DIR,${INCLUDEDIRS},-I${DIR})
LIBDIRFLAGS = $(foreach DIR,${LIBRARYDIRS},-L${DIR})
LIBFLAGS    = $(foreach LIB,${LIBRARIES},-l${LIB})
OBJFILES    = $(patsubst %.c,%.o,${SRCFILES})
LIBFILES    = $(foreach LIB,${LIBRARIES},${LIBRARYDIRS}/lib${LIB}.a)

CFLAGS      = -ggdb -O0 -Wall
LDFLAGS     = ${LIBDIRFLAGS} ${LIBFLAGS}

all: ${TARGET}

install: target
	install ${TARGET} ${INSTALL_BIN_DIR}

${TARGET}: ${OBJFILES} ${LIBFILES}
	${CC} ${CFLAGS} ${OBJFILES} ${LDFLAGS} -o ${TARGET}

INCLUDEDIRS=${TOPLEVEL}/include

dependencies: ${SRCFILES} ${INCLUDES} 
	$(CC) -MM ${INCFLAGS} ${SRCFILES} > $@

%.o:%.c
	${CC} ${INCFLAGS} ${CFLAGS} -c $^

clean:
	rm -fr *.o *~ ${TARGET} *.da *.bb *.bbg

