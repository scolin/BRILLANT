#$Id$
#!/usr/bin/make -f

BINDIR = $(DESTDIR)/usr/bin

# A spécifier en appel, en mode natif par défaut
ARCH=native

# Nom du fichier source 
SOURCES=process.ml chronos.ml

# Nom de l'exécutable
RESULT=chronos

# Librairies importées
LIBS=unix str

build: OSselection $(ARCH)-code

install:
	mkdir -p $(BINDIR) 
	cp $(RESULT) $(BINDIR)

OSselection:
	-rm process.ml
	ln -s process_$(shell uname -s).ml process.ml

-include OCamlMakefile


