#
# AUTHOR	:	Boulanger jean-Louis
# EMAIL		:	jean.louis.boulanger@wanadoo.fr
#
# FILE		:	Makefile
# DESCRIPTION	:	Fichier de compilation et d'installation des
#			outils de la famille ABTools	
#	
#	Copyright 1999-2008 Boulanger Jean-Louis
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
#
#	April		2004	Use static antlr (cantlr)				V 0.11
#				and add a new variable ANTLR
#
#       June            2004    Change CodeGenerator to BCodeGenerator			V 0.12

#       September       2004    Change LExpression in Expression                        V 0.13
#	November	2004    Introduce PO						V 0.14
#                               separate Treewalker in Two part
#       February        2006    Introduce somes little correction                       V 0.15
#	September	2007	Introduce deletion of .smap file                        V 0.16
#                               Introduce link between predicat and Expression 
#	January		2008	Correct somes errors in dependance                      V 0.17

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

include ../../make/make.inc

######################### User configurable options ##########################
#
#ANTLR		= cantlr
#ANTLR 		= $(JAVA) $(JAVACARG) antlr.Tool

# This Module Name
MODULE          = GRAMMAR
 
# Jar file name
JARNAME         = GRAMMAR.jar
 
###################### End of user configurable options ######################



################### Do not change anything below this line ###################


javafiles =  	PredicatTokenTypes.java			PredicatLexerTokenTypes.java\
		PredicatLexer.java			PredicatParser.java 		\
		ExpressionTokenTypes.java		ExpressionLexerTokenTypes.java					\
		ExpressionLexer.java			ExpressionParser.java	\
		BTokenTypes.java			BLexerTokenTypes.java						\
		BLexer.java  				BParser.java							\
		BPrimeTokenTypes.java			BPrimeLexer.java   			BPrimeParser.java	\
		BEventTokenTypes.java 			BEventLexer.java 			BEventParser.java 	\
		BSystemTokenTypes.java			BSystemLexer.java 			BSystemParser.java 	\
		ExpressionTreeWalkerTokenTypes.java	ExpressionTreeWalker.java    					\
		TreeWalkerTokenTypes.java		TreeWalker.java    						\
		BXML.java 				BXMLTokenTypes.java						\
		BTypingTokenTypes.java 			BTyping.java 							\
		POTokenTypes.java 			generic.java							\
		PO_GSLTokenTypes.java			Substitution.java						\
		POWalker.java				POWalkerTokenTypes.java						\
		GSLTokenTypes.java			GSL.java 		\
		BEventTokenTypes.java 			BEventLexer.java 			BEventParser.java 	\
		EventTreeWalkerTokenTypes.java		EventTreeWalker.java  					\
		NormalizeTokenTypes.java 		Normalize.java 						\
		SystemTreeWalkerTokenTypes.java 	SystemTreeWalker.java 		                       \
		BCodeGeneratorTokenTypes.java		BCodeGenerator.java 					\
		GeneralisedSubstitutionLanguageTokenTypes.java 	GeneralisedSubstitutionLanguageLexer.java	\
		GeneralisedSubstitutionLanguageParser.java							

classfiles =  	PredicatTokenTypes.class		PredicatLexerTokenTypes.class				\
		PredicatLexer.class			PredicatParser.class 					\
		ExpressionTokenTypes.class		ExpressionLexerTokenTypes.class				\
		ExpressionLexer.class			ExpressionParser.class					\
		BTokenTypes.class			BLexerTokenTypes.class	 				\
		BLexer.class                    	BParser.class						\
		ExpressionTreeWalkerTokenTypes.class	ExpressionTreeWalker.class    				\
		BSystemTokenTypes.class			BSystemLexer.class       	BSystemParser.class	\
		BPrimeTokenTypes.class   		BPrimeLexer.class		BPrimeParser.class	\
		BEventTokenTypes.class 			BEventLexer.class       	BEventParser.class	\
		TreeWalkerTokenTypes.class		TreeWalker.class                 			\
		BXML.class 				BXMLTokenTypes.class						\
		POTokenTypes.class  			generic.class		\
		PO_GSLTokenTypes.class			Substitution.class      				\
		GSLTokenTypes.class		GSL.class		\
		POWalker.class				POWalkerTokenTypes.class				\
		SystemTreeWalkerTokenTypes.class	SystemTreeWalker.class           	                \
		NormalizeTokenTypes.class		Normalize.class            	 			\
		EventTreeWalkerTokenTypes.class		EventTreeWalker.class           			\
		BTypingTokenTypes.class			BTyping.class						\
		BCodeGeneratorTokenTypes.class		BCodeGenerator.class 			\
		GeneralisedSubstitutionLanguageTokenTypes.class		GeneralisedSubstitutionLanguageLexer.class 	\
		GeneralisedSubstitutionLanguageParser.class	


#include ../../make/make.inc

all: 

all_clean:
	$(RM)	expanded*.*
	$(RM)	*.java
	$(RM)	*.err
	$(RM)	*.txt
	$(RM)	*.smap

html : 
#	$(JAVA) antlr.Tool -html B.g 
	$(ANTLR) -html B.g 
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
PredicatLexerTokenTypes.java PredicatTokenTypes.java PredicatLexer.java PredicatParser.java: Predicat.g
	@echo "Generation du langage des Predicats"
	$(ANTLR) Predicat.g 2> Predicat.g.err

ExpressionLexer.java ExpressionTokenTypes.java ExpressionLexerTokenTypes.java ExpressionParser.java: Predicat.g Expression.g
	@echo "Generation du langage des Expressions"
	$(ANTLR) -glib "Predicat.g" Expression.g 2> Expression.g.err

GeneralisedSubstitutionLanguageLexer.java GeneralisedSubstitutionLanguageTokenTypes.java GeneralisedSubstitutionLanguageParser.java: Predicat.g Expression.g GeneralisedSubstitutionLanguage.g
	@echo "Generation du langage des substitutions generalisees"
	$(ANTLR) -glib "expandedExpression.g" GeneralisedSubstitutionLanguage.g  2> GeneralisedSubstitutionLanguage.g.err

BTokenTypes.java BLexer.java BLexerTokenTypes.java BParser.java: Predicat.g Expression.g B.g
	@echo "Generation du langage B"
#	$(ANTLR) -glib "expandedExpression.g" B.g 2> B.g.err
	$(ANTLR) -traceParser -glib "expandedExpression.g" B.g 2> B.g.err


# Les TRACES et le DEBUG
# ----------------------

grammar_debug : B.g
	$(ANTLR) -debug B.g 
	@touch TreeWalker.g
	@touch BTyping.g

parserTrace : B.g
	$(ANTLR) -traceParser B.g 
	@touch TreeWalker.g
	@touch BTyping.g

lexerTrace : B.g
	$(ANTLR) -traceLexer B.g 
	@touch TreeWalker.g
	@touch BTyping.g

typingTrace : B.g
	$(ANTLR) -debug BTyping.g

# Generation du BPRIME
# --------------------
BPrimeLexer.java BPrimeParser.java BPrimeTokenTypes.java : Predicat.g Expression.g B.g BPrime.g
	@echo "Generation du langage BPrime"
	$(ANTLR) -glib "expandedB.g" BPrime.g 2> BPrime.g.err


# Generation du BSystem
# ---------------------
BSystemLexer.java BSystemParser.java BSystemTokenTypes.java : B.g BSystem.g
	@echo "Generation du langage BSystem"
	$(ANTLR) -glib "expandedB.g" BSystem.g 2> BSystem.g.err
#	$(ANTLR) -trace -glib "expandedB.g" BSystem.g 2> BSystem.g.err

SystemTreeWalker.java SystemTreeWalkerTokenTypes.java : ExpressionTreeWalker.g TreeWalker.g SystemTreeWalker.g
	@echo "Generation du TreeWalker pour le BSystem"
	$(ANTLR) -glib "expandedTreeWalker.g" SystemTreeWalker.g 2> SystemTreeWalker.g.err
#	$(ANTLR) -trace -glib "expandedTreeWalker.g" SystemTreeWalker.g 2> SystemTreeWalker.g.err

# Generation du BEvent 
# ---------------------
BEventLexer.java BEventParser.java BEventTokenTypes.java : B.g BEvent.g
	@echo "Generation du langage BEvent "
	$(ANTLR) -glib "expandedB.g" BEvent.g 2> BEvent.g.err
#	$(ANTLR) -trace -glib "expandedB.g" BEvent.g


# Generation des parcoureurs d'arbre 
# ----------------------------------

# Normalizateur
NormalizeTokenTypes.java Normalize.java : BTokenTypes.java Normalize.g
	@echo "Generation du Normalisateur"
	$(ANTLR)  Normalize.g 2> Normalize.g.err
#	$(ANTLR) -trace Normalize.g 2> Normalize.g.err


# Normalizateur
normTrace: Normalize.g
	$(ANTLR) -debug Normalize.g

# Imprimeurs
# ----------
ExpressionTreeWalkerTokenTypes.java ExpressionTreeWalker.java : BPrimeTokenTypes.java ExpressionTreeWalker.g
	@echo "Generation du TreeWalker pour le langage d'expression"
	$(ANTLR) ExpressionTreeWalker.g 2> ExpressionTreeWalker.g.err
#	$(ANTLR) -trace ExpressionTreeWalker.g 2> ExpressionTreeWalker.g.err

TreeWalkerTokenTypes.java TreeWalker.java : EventTreeWalker.g TreeWalker.g
	@echo "Generation du TreeWalker pour le langage B"
	$(ANTLR) -glib "ExpressionTreeWalker.g" TreeWalker.g 2> TreeWalker.g.err
#	$(ANTLR) -trace -glib "ExpressionTreeWalker.g" TreeWalker.g 2> TreeWalker.g.err

EventTreeWalker.java EventTreeWalkerTokenTypes.java : TreeWalker.g EventTreeWalker.g
	@echo "Generation du TreeWalker pour le B Event"
	$(ANTLR) -glib "expandedTreeWalker.g" EventTreeWalker.g 2> EventTreeWalker.g.err 
#	$(ANTLR) -trace -glib "expandedTreeWalker.g" EventTreeWalker.g 2> EventTreeWalker.g.err 

# Imprimeur 
BXML.java BXMLTokenTypes.java : POWalker.g BXML.g
	@echo "Generation du generateur de XML pour les machines B"
#	$(ANTLR) -glib "POWalker.g" BXML.g 2> BXML.g.err
	$(ANTLR) -trace -glib "POWalker.g" BXML.g 2> BXML.g.err

# Typage 
BTyping.java BTypingTokenTypes.java : BTokenTypes.java BTyping.g
	@echo "Generation du Typeur pour le langage B"
#	$(ANTLR) BTyping.g 2> BTyping.g.err
	$(ANTLR) -trace BTyping.g 2> BTyping.g.err

# Generation du GOP
# -----------------
generic.java POTokenTypes.java : B.g generic.g
	@echo "Generation du GOP pour le langage B"
	$(ANTLR) -glib "expandedExpression.g" generic.g 2> generic.g.err

# Transformateur
PO_GSLTokenTypes.java Substitution.java : BTokenTypes.java  POTokenTypes.java Substitution.g
	$(ANTLR) -glib "expandedExpression.g"  Substitution.g 2> Substitution.g.err

GSLTokenTypes.java GSL.java : PO_GSLTokenTypes.java GSL.g
	$(ANTLR) GSL.g 2> GSL.g.err

# Impression de PO
# -----------------
POWalker.java POWalkerTokenTypes.java : POWalker.g
	@echo "Generateur d'imprimeur de PO"
#	$(ANTLR) POWalker.g 2> POWalker.g.err
	$(ANTLR) -trace POWalker.g 2> POWalker.g.err

# Generation du BCodeGenerator
# ----------------------------

BCodeGenerator.java BCodeGeneratorTokenTypes.java : BTokenTypes.java BCodeGenerator.g
	@echo "Generation du Generateur de code pour le langage B"
	$(ANTLR) BCodeGenerator.g 2> BCodeGenerator.g.err
#	$(ANTLR) -trace BCodeGenerator.g 2> BCodeGenerator.g.err

# End of file Makefile
