#
# AUTHOR	:	Boulanger jean-Louis
# EMAIL		:	jl.boulanger@wanadoo.fr
#
# FILE		:	Makefile
# DESCRIPTION	:	Fichier de compilation et d'installation des
#			outils de la famille ABTools	
#

# RELEASES
#	January  	2000	Ceation 						V 0.0
#
#	February 	2000	First distribution					V 0.1
#	June	 	2000	Add Typing compilation  				V 0.2
#	October	 	2000	Add Jar 						V 0.3
#				Add Compiler variables
#	April	 	2001	Add the switch "help"					V 0.4
#				and some new variabes
#	July	 	2001	Add the -extdir argument 				V 0.5
#       August   	2001   	Use the include file ../make/make.inc   		V 0.6
#	September	2001	Add BSystem Grammar					V 0.7
#				and Bsystem treeWalker
#	May		2002	Add BEvent Grammar					V 0.8
#				and BEvent Treewalker
#
#	December	2002	Pretty Printing						V 0.8.1
#
#	May		2003	Add all_clean that destroy all antlr temporary file	V 0.9
#
#	July		2003	Add the Expression Grammar				V 0.10.
#				Change grammar errors redirection from > to 2> 

# ABTools is free software; you can redistribute it and/or modify it
# under the terms of the GNU Lesser General Public License as published
# by the Free Software Foundation; either version 2.1, or (at your
# option) any later version.
 
# ABTools is distributed in the hope that it will be useful, but WITHOUT
# ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or
# FITNESS FOR A PARTICULAR PURPOSE.  See the GNU Lesser General Public
# License for more details.
 
# You should have received a copy of the GNU Lesser General Public
# License along with ABTOOLS; see the file COPYING.  If not, write to
# the Free Software Foundation, Inc., 59 Temple Place - Suite 330,
# Boston, MA 02111-1307, USA.


# make help


######################### User configurable options ##########################

# This Module Name
MODULE          = ABTools
 
# Jar file name
JARNAME         = ABTOOLS.jar
 
###################### End of user configurable options ######################



################### Do not change anything below this line ###################


javafiles =  	LExpressionLexer.java		LExpressionParser.java	LExpressionTokenTypes.java	\
		BLexer.java  			BParser.java 		BTokenTypes.java		\
		BPrimeLexer.java   		BPrimeParser.java	BPrimeTokenTypes.java		\
		BEventLexer.java 		BEventParser.java 	BEventTokenTypes.java 		\
		TreeWalker.java    					TreeWalkerTokenTypes.java 	\
		Typing.java 						TypingTokenTypes.java 		\
		generic.java			POTokenTypes.java 	Substitution.java		\
		PO_GSLTokenTypes.java 		GSL.java 		GSLTokenTypes.java		\
		BSystemLexer.java 		BSystemParser.java 	BSystemTokenTypes.java		\
		BEventLexer.java 		BEventParser.java 	BEventTokenTypes.java 		\
		EventTreeWalker.java  					EventTreeWalkerTokenTypes.java	\
		NormalizeTokenTypes.java 	Normalize.java 						\
		SystemTreeWalker.java 		SystemTreeWalkerTokenTypes.java                         \
		CodeGenerator.java 		CodeGeneratorTokenTypes.java	

classfiles =  	LExpressionLexer.class		LExpressionParser.class	LExpressionTokenTypes.class	\
		BLexer.class                    BParser.class		BTokenTypes.class 		\
		BPrimeLexer.class		BPrimeParser.class	BPrimeTokenTypes.class   	\
		BEventLexer.class       	BEventParser.class	BEventTokenTypes.class 		\
		generic.class              								\
		Substitution.class       								\
		BSystemLexer.class       	BSystemParser.class	BSystemTokenTypes.class 	\
		GSL.class                  	GSLTokenTypes.class					\
		POTokenTypes.class  		PO_GSLTokenTypes.class   				\
		SystemTreeWalker.class          SystemTreeWalkerTokenTypes.class 	                \
		Normalize.class            	NormalizeTokenTypes.class 				\
		TreeWalker.class                TreeWalkerTokenTypes.class 		                \
		EventTreeWalker.class           EventTreeWalkerTokenTypes.class  			\
		Typing.class                    TypingTokenTypes.class					\
		CodeGenerator.class 		CodeGeneratorTokenTypes.class	

include ../make/make.inc

# when using antlr/java

ANTLR = $(JAVA)  antlr.Tool

# if static binary available it becomes
# ANTLR = cantlr

# in the following $(JAVA)  antlr.Tool 
# may be replace by $(ANTLR)

all_clean:
	$(RM)	expanded*.*
	$(RM)	*.java
	$(RM)	*.err
	$(RM)	*.txt

html : 
	$(JAVA) antlr.Tool -html B.g 
	$(MV)   BLexer.txt 		../../HTML/BLexer.html
	$(MV)	BParser.html		../../HTML/BParser.html
	$(JAVA) antlr.Tool -html -glib "B.g" BPrime.g 
	$(MV)   BPrimeLexer.txt 	../../HTML/BPrimeLexer.html
	$(MV)	BPrimeParser.html	../../HTML/BPrimeParser.html
	$(JAVA) antlr.Tool -html -glib "B.g" BSystem.g 
	$(MV)   BSystemLexer.txt 	../../HTML/BSystemLexer.html
	$(MV)	BSystemParser.html	../../HTML/BSystemParser.html
	$(JAVA) antlr.Tool -html -glib "B.g" BEvent.g 
	$(MV)   BEventLexer.txt 	../../HTML/BEventLexer.html
	$(MV)	BEventParser.html	../../HTML/BEventParser.html

# Sans DEBUG
# ----------
LExpressionLexer.java LExpressionTokenTypes.java LExpressionParser.java: Expression.g
	@echo "Generation du langage des Expressions"
	$(JAVA) antlr.Tool Expression.g 2> Expression.g.err

BLexer.java BTokenTypes.java BParser.java: B.g Expression.g
	@echo "Generation du langage B"
	$(JAVA) antlr.Tool  -glib "Expression.g" B.g 2> B.g.err


# Les TRACES et le DEBUG
# ----------------------

grammar_debug : B.g
	$(JAVA) antlr.Tool -debug B.g 
	@touch TreeWalker.g
	@touch Typing.g

parserTrace : B.g
	$(JAVA) antlr.Tool -traceParser B.g 
	@touch TreeWalker.g
	@touch Typing.g

lexerTrace : B.g
	$(JAVA) antlr.Tool -traceLexer B.g 
	@touch TreeWalker.g
	@touch Typing.g

typingTrace : B.g
	$(JAVA) antlr.Tool -debug Typing.g

# Generation du BPRIME
# --------------------
BPrimeLexer.java BPrimeParser.java BPrimeTokenTypes.java : B.g BPrime.g
	@echo "Generation du langage BPrime"
	$(JAVA) antlr.Tool -glib "B.g" BPrime.g 2> BPrime.g.err


# Generation du BSystem
# ---------------------
BSystemLexer.java BSystemParser.java BSystemTokenTypes.java : B.g BSystem.g
	@echo "Generation du langage BSystem"
	$(JAVA) antlr.Tool -glib "B.g" BSystem.g 2> BSystem.g.err
#	$(JAVA) antlr.Tool -trace -glib "B.g" BSystem.g 2> BSystem.g.err

SystemTreeWalker.java SystemTreeWalkerTokenTypes.java : TreeWalker.g SystemTreeWalker.g
	@echo "Generation du TreeWalker pour le BSystem"
	$(JAVA) antlr.Tool -glib "TreeWalker.g" SystemTreeWalker.g 2> SystemTreeWalker.g.err
#	$(JAVA) antlr.Tool -trace -glib "TreeWalker.g" SystemTreeWalker.g 2> SystemTreeWalker.g.err

# Generation du BEvent 
# ---------------------
BEventLexer.java BEventParser.java BEventTokenTypes.java : B.g BEvent.g
	@echo "Generation du langage BEvent "
	$(JAVA) antlr.Tool -glib "B.g" BEvent.g 2> BEvent.g.err
#	$(JAVA) antlr.Tool -trace -glib "B.g" BEvent.g

EventTreeWalker.java EventTreeWalkerTokenTypes.java : TreeWalker.g EventTreeWalker.g
	@echo "Generation du TreeWalker pour le B Event"
	$(JAVA) antlr.Tool -glib "TreeWalker.g" EventTreeWalker.g 2> EventTreeWalker.g.err 
#	$(JAVA) antlr.Tool -trace -glib "TreeWalker.g" EventTreeWalker.g 2> EventTreeWalker.g.err 

# Generation des parcoureurs d'arbre 
# ----------------------------------

# Normalizateur
NormalizeTokenTypes.java Normalize.java : BTokenTypes.java Normalize.g
	@echo "Generation du Normalisateur"
	$(JAVA) antlr.Tool  Normalize.g 2> Normalize.g.err
#	$(JAVA) antlr.Tool -trace Normalize.g 2> Normalize.g.err


# Normalizateur
normTrace: Normalize.g
	$(JAVA) antlr.Tool -debug Normalize.g


# Imprimeur
TreeWalkerTokenTypes.java TreeWalker.java : BTokenTypes.java TreeWalker.g
	@echo "Generation du TreeWalker pour le langage B"
#	$(JAVA) antlr.Tool TreeWalker.g 2> TreeWalker.g.err
	$(JAVA) antlr.Tool -trace TreeWalker.g 2> TreeWalker.g.err

# Imprimeur
#BXMLTokenTypes.java BXML.java : BSystemTokenTypes.java BXML.g
BXML: BSystemTokenTypes.java BXML.g
	$(JAVA) antlr.Tool BXML.g 2> BXML.g.err

# Typage 
Typing.java TypingTokenTypes.java : BTokenTypes.java Typing.g
	@echo "Generation du Typeur pour le langage B"
	$(JAVA) antlr.Tool Typing.g 2> Typing.g.err
#	$(JAVA) antlr.Tool -trace Typing.g 2> Typing.g.err

# Generation du GOP
# -----------------
generic.java POTokenTypes.java : B.g generic.g
	@echo "Generation du GOP pour le langage B"
	$(JAVA) antlr.Tool -glib "B.g"  generic.g 2> generic.g.err

# Transformateur
PO_GSLTokenTypes.java Substitution.java : BTokenTypes.java  POTokenTypes.java Substitution.g
	$(JAVA) antlr.Tool Substitution.g 2> Substitution.g.err

GSLTokenTypes.java GSL.java : PO_GSLTokenTypes.java GSL.g
	$(JAVA) antlr.Tool GSL.g 2> GSL.g.err

# Generation du CodeGenerator
# ----------------------------

CodeGenerator.java CodeGeneratorTokenTypes.java : BTokenTypes.java CodeGenerator.g
	@echo "Generation du Generateur de code pour le langage B"
	$(JAVA) antlr.Tool CodeGenerator.g 2> CodeGenerator.g.err
#	$(JAVA) antlr.Tool -trace CodeGenerator.g 2> CodeGenerator.g.err

# End of file Makefile
