bindir = ./bin
srcdir = ./src
exec = atelierB
CC = g++

comp:
	@ cd $(srcdir);	make; echo "Compilation done."

install:
	@ if test -d $(bindir) ; then echo ; else mkdir $(bindir) ; fi ;
	@ if test -e $(srcdir)/$(exec) ; then echo ; else cd $(srcdir); make ; cd .. ; fi ;\
		cp $(srcdir)/$(exec) $(bindir)/ ; \
		echo "Installation done."

clean:
	@ cd $(srcdir); make clean; echo "Clean done."
