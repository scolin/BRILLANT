FILE = B-Bibliography

include $(HOME)/texmf/Makefile.source


HEVEA_OPTS = -v
HEVEA_OPTS+= $(HOME)/HVA/bug.hva 
HEVEA_OPTS+= $(HOME)/HVA/trouble.hva 

AUTHORS =
AUTHORS+= Legeard
AUTHORS+= Laleau
AUTHORS+= Marcano
AUTHORS+= Bert
AUTHORS+= Petit
AUTHORS+= Boulanger
AUTHORS+= Mariano


HTMLDIR=html

BIB2BIB = bib2bib -q

bib:
	cp /sphinx/mariano/texmf/bibtex/Bmethod.bib .

all: latex latex-all hevea  bibtex2html all-clean
	gzip -f $(FILE).ps


authors:
	-@for author in $(AUTHORS); do \
	echo $$author ;\
	make -f make.author AUTHOR=$$author ;\
	done

bibtex2html:
	-bib2bib -d -ob Bmethod-protocol.bib -oc protocol -c 'title : "protocol"' Bmethod.bib

	-bib2bib -ob Bmethod-online.bib -oc online -c 'url : "://"' Bmethod.bib
	-bibtex2html -t "B-Method online" Bmethod-online.bib

#AUTHORS
# Régine LALEAU
	-bib2bib -ob Bmethod-Laleau.bib -oc Laleau -c 'author : "Laleau"' Bmethod.bib
	-bibtex2html -t "B-Method Régine Laleau" Bmethod-Laleau.bib
# Jean-Raymond ABRIAL
	-bib2bib -ob Bmethod-Abrial.bib -oc Abrial -c 'author : "Abrial"' Bmethod.bib
	-bibtex2html -t "B-Method Jean-Raymond Abrial" Bmethod-Abrial.bib
# Jean-Louis LANET
	-bib2bib -ob Bmethod-GEMPLUS.bib -oc GEMPLUS -c 'source : "GEMPLUS"' Bmethod.bib
	-bibtex2html -t "B-Method / GEMPLUS" Bmethod-GEMPLUS.bib

#DOMAINS

#Hardware
	-bib2bib -ob Bmethod-hardware.bib -oc Hardware -c 'keywords : "Hardware"' Bmethod.bib
	-bibtex2html -t "B-Method / Hardware" Bmethod-hardware.bib

#Protocols
	-bib2bib -ob Bmethod-protocols.bib -oc Protocols -c 'keywords : "protocol"' Bmethod.bib
	-bibtex2html -t "B-Method / Protocols" Bmethod-protocols.bib

#UML
	-bib2bib -ob Bmethod-UML.bib -oc UML -c 'keywords : "UML"' Bmethod.bib
	-bibtex2html -t "B-Method / Protocols" Bmethod-UML.bib

#Distributed systems
	-bib2bib -ob Bmethod-distributed.bib -oc Distributed -c 'keywords : "distributed"' Bmethod.bib
	-bibtex2html -t "B-Method / Distributed systems&problems" Bmethod-distributed.bib

	-bib2bib -d -ob Bmethod-ZB2002.bib -oc ZB2002 -c 'key : "ZB02"' Bmethod.bib

	-bibtex2html -t "B-Method @ ZB'2002 (Grenoble)" Bmethod-ZB2002.bib

	-bib2bib -d -ob Bmethod-ZB2000.bib -oc ZB2000 -c 'crossref : "ZB00"' Bmethod.bib

	-bibtex2html -t "B-Method @ ZB'2000 (Oxford)" Bmethod-ZB2000.bib

	-bib2bib -d -ob Bmethod-FM99.bib -oc FM99 -c 'crossref : "FM99"' Bmethod.bib

	-bibtex2html -t "B-Method @ FM'1999 (Toulouse)" Bmethod-FM99.bib

	@echo "@@@@@@@@@@@@@@@@@@@@@@@ AFADL'2000"
	-bib2bib -d -ob Bmethod-AFADL2000.bib -oc AFADL2000 -c 'crossref : "AFADL2000"' Bmethod.bib
	-bibtex2html -t "B-Method @ AFADL'2000 (Grenoble)" Bmethod-AFADL2000.bib

	@echo "@@@@@@@@@@@@@@@@@@@@@@@ AFADL'2001"
	-bib2bib -d -ob Bmethod-AFADL2001.bib -oc AFADL2001 -c 'crossref : "AFADL2001"' Bmethod.bib
	-bibtex2html -t "B-Method @ AFADL'2001 (Grenoble)" Bmethod-AFADL2001.bib

	@echo "@@@@@@@@@@@@@@@@@@@@@@@ AFADL'2003"
	-bib2bib -d -ob Bmethod-AFADL2003.bib -oc AFADL2003 -c 'crossref : "AFADL2003"' Bmethod.bib
	-bibtex2html -t "B-Method @ AFADL'2003 (Rennes)" Bmethod-AFADL2000.bib

	@echo "@@@@@@@@@@@@@@@@@@@@@@@ Bmethod'1997"
	-bib2bib -d -ob Bmethod-1997.bib -oc B1997.oc -c 'year : "1997"' Bmethod.bib
	-bibtex2html -t "B-Method @ 1997" Bmethod-1997.bib

	-bib2bib -d -ob Bmethod-local.bib -oc Blocal -c 'local : "yes"' Bmethod.bib

	-bib2bib -d -ob Bmethod-local-2000.bib -oc Blocal2000 -c 'local : "yes" & year : "2000"' Bmethod.bib
	-bibtex2html -t "/estas/methodeb/Biblio/local" Bmethod-local.bib




