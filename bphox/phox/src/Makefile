# $State: Exp $ $Date$ $Revision$

# You should not need to modify anything in this file. If you need to
# do so, report a bug so that I can modify my installation procedure.

#path 
CONFIGFILE=config
VERSFILE=version
FILESEP=/
SHELL=sh


ZFLAGS = $(CAMLPREPRO)

# you should know what you are doing if you modify anything beyond this line

TARGET = phoxslow$(EXE)
TARGETO = phoxopt$(EXE)

include ../$(CONFIGFILE)
include ../$(VERSFILE)

FILES = version.cmo restart.cmo lang.cmo basic.cmo myhashtbl.cmo undo.cmo \
	flags.cmo data_base.cmo cache.cmo data.cmo types.cmo  \
        local.cmo files.cmo option.cmo lexer.cmo typunif.cmo lambda_util.cmo \
        print.cmo typing.cmo parser.cmo safe_add.cmo data_info.cmo \
        af2_basic.cmo hilbert.cmo pattern.cmo module.cmo \
	bindlib.cmo lambda.cmo parse_lambda.cmo \
        type_check.cmo compile.cmo interact.cmo rewrite.cmo \
        inductive.cmo poids.cmo tex.cmo logic.cmo new_cmd.cmo \
	proof_general.cmo parse_cmd.cmo main.cmo 

FILESO = $(FILES:.cmo=.cmx)

FILESML = $(FILES:.cmo=.ml)

FILESMLI = $(FILES:.cmo=.mli)

############


$(TARGET) : $(FILES)
	$(CAMLC) $(ZFLAGS) -o $@ unix.cma nums.cma $(FILES)

$(TARGETO) : $(FILESO)
	$(CAMLO) $(ZFLAGS) -o $@ unix.cmxa nums.cmxa $(FILESO)

clean:
	- rm -f *.cmo *.cmx *.cmi *.o $(TARGET) $(TARGETO)

veryclean: clean
	- rm -f version.ml .depend

.SUFFIXES :
.SUFFIXES : .mli .ml .cmi .cmx .cmo .o

hilbert.cmi:basic.cmi data_base.cmi types.cmi hilbert.mli
	$(CAMLC) -c -rectypes hilbert.mli

hilbert.cmo:basic.cmi data_base.cmi types.cmi hilbert.cmi hilbert.ml
	$(CAMLC) $(ZFLAGS) -c -rectypes hilbert.ml

hilbert.cmx:  basic.cmx data_base.cmx types.cmx hilbert.cmi hilbert.ml
	$(CAMLO) $(ZFLAGS) -c -rectypes hilbert.ml

rewrite.cmo:basic.cmi data_base.cmi types.cmi rewrite.cmi rewrite.ml
	$(CAMLC) $(ZFLAGS) -c -rectypes rewrite.ml

rewrite.cmx:  basic.cmx data_base.cmx types.cmx rewrite.cmi rewrite.ml
	$(CAMLO) $(ZFLAGS) -c -rectypes rewrite.ml

.mli.cmi:
	$(CAMLC) -c $<

.ml.cmo:
	$(CAMLC) $(ZFLAGS) -c $<

.ml.cmx: 
	$(CAMLO) $(ZFLAGS) -c $<

version.ml: ../version ../config Makefile
	if [ -f version.ml ]; then rm -f version.ml; fi;\
	echo 'let version = "$(VERSNUM) "^$(VERSDAT)' > version.ml;\
	echo 'let default_path = "$(DEFAULT_PATH)"' >> version.ml;\
	echo "let delim = '$(DELIM)'" >> version.ml;\

.depend: version.ml
	$(CAMLDEP) $(CAMLPREPRO) $(FILESML) $(FILESMLI) > .depend

install: $(PHOXVERS)
	cp $(PHOXVERS) $(BINDIR)/phox$(EXE)

#dependencies
include .depend




