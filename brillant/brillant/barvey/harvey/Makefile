# Makefile for haRVey: 
#
# The make process assumes that the ATerm library has been installed 
# on your system.
#
# You should set variable INSTALL_BIN_DIR to an existing directory 
# where you want haRVey's programs to reside
# 
# When the installation completes, an email is sent automatically to
# the maintainer of the package. If do not want to have this message
# sent to us, please set option SNITCH to no.
INSTALL_BIN_DIR  = ${HOME}/bin
REPORT           = no


# do not change below
#
CFLAGS    = -ggdb -Wall

RMDIR     = rm -fr
MKDIR     = mkdir
INSTALL   = install

all:
	@echo ${MAKEFLAGS}
	${RMDIR} lib include bin
	${MKDIR} lib
	${MKDIR} include
	${MKDIR} bin
	(cd mem; make CFLAGS='${CFLAGS}' INSTALL_BIN_DIR='${INSTALL_BIN_DIR}')
	(cd bdd; make CFLAGS='${CFLAGS}' INSTALL_BIN_DIR='${INSTALL_BIN_DIR}')
	(cd aterm; make CFLAGS='${CFLAGS}' INSTALL_BIN_DIR='${INSTALL_BIN_DIR}')
	(cd rvterm; make CFLAGS='${CFLAGS}' INSTALL_BIN_DIR='${INSTALL_BIN_DIR}')
	(cd pcl; make CFLAGS='${CFLAGS}' INSTALL_BIN_DIR='${INSTALL_BIN_DIR}')
	(cd rvc; make CFLAGS='${CFLAGS}' INSTALL_BIN_DIR='${INSTALL_BIN_DIR}')
	(cd rv; make CFLAGS='${CFLAGS}' INSTALL_BIN_DIR='${INSTALL_BIN_DIR}')

install: all
	${INSTALL} rvc/rvc ${INSTALL_BIN_DIR}
	${INSTALL} rv/rv ${INSTALL_BIN_DIR}
	if [ ${REPORT} = yes ]; then \
	  (echo "haRVey" installed by ${USER}"@"${HOSTNAME} | mail -s "haRVey install" David.Deharbe@loria.fr) \
	fi

check: all
	(cd check; ./certify.sh)

clean:
	cd mem; make clean
	(cd bdd; make clean)
	(cd aterm; make clean)
	(cd rvterm; make clean)
	(cd pcl; make clean)
	(cd rvc; make clean)
	(cd rv; make clean)
	(cd check; make clean)
	${RMDIR} lib include bin
