#
# AUTHOR        :       Boulanger jean-Louis
# EMAIL         :       jean.louis.boulanger@wanadoo.fr
#
# FILE          :       Makefile
# DESCRIPTION   :       Fichier de compilation et d'installation des
#                       outils de la famille ABTools
#

# This is a general makefile for ABTools.
# It may depend on features of GNU make.  If other makes fail, please send
# a bug report (and, better yet, a fix) to the ABTools project maintainer:
# Boulanger Jean-Louis <jean.louis.boulanger@wanadoo.fr>.
 
# ABTools is free software; you can redistribute it and/or modify it
# under the terms of the GNU Lesser General Public License as published
# by the Free Software Foundation; either version 2.1, or (at your
# option) any later version.
 
# ABTools is distributed in the hope that it will be useful, but WITHOUT
# ANY WARRANTY; without even the implied warranty of MERCHANTABILITY or
# FITNESS FOR A PARTICULAR PURPOSE.  See the GNU Lesser General Public
# License for more details.
 
# You should have received a copy of the GNU Lesser General Public
# License along with ABTools; see the file COPYING.  If not, write to
# the Free Software Foundation, Inc., 59 Temple Place - Suite 330,
# Boston, MA 02111-1307, USA.

# make help 
# make all       to build all                                   
# make clean     to remove backup and autosave files

 
# RELEASES
#       October     	2000   	Creation  							V 0.1
#	April	    	2001   	Add a switch and some variables					V 0.2
#			   	Add a link for new component "interface_graphic"
#	August	    	2001   	Used the make.inc file						V 0.3
#	September   	2002   	Add some information such system				V 0.4
#	February	2003	Add switch distribution						V 0.5
#	May		2003	Add all_clean that destroy antlr temporary file in ANTLR dir 	V 0.6
#       April           2004    Restructuring and Packaging                                     V 0.6.5
#       July            2004    Stabilized                                                      V 0.7
#       September	2004	Add CodeGenerator Class						V 0.8
#       August          2005    Active install switch that generat the abtools jar              V 1.4
#       February        2007    Correct distribution item
#
ANTLR_RUN_TIME_CLASSES = \
	antlr/DefineGrammarSymbols.class \
	antlr/CharStreamException.class \
	antlr/CharStreamIOException.class \
	antlr/ANTLRException.class \
	antlr/FileCopyException.class \
	antlr/FileLineFormatter.class \
	antlr/DefaultFileLineFormatter.class \
	antlr/MismatchedCharException.class \
	antlr/MismatchedTokenException.class \
	antlr/NoViableAltException.class \
	antlr/NoViableAltForCharException.class \
	antlr/RecognitionException.class \
	antlr/SemanticException.class \
	antlr/TokenStreamException.class \
	antlr/TokenStreamIOException.class \
	antlr/TokenStreamRecognitionException.class \
	antlr/TokenStreamRetryException.class      \
	antlr/ANTLRHashString.class \
	antlr/ANTLRStringBuffer.class \
	antlr/ASTFactory.class \
	antlr/ASTNULLType.class \
	antlr/ASTPair.class \
	antlr/BaseAST.class \
	antlr/ByteBuffer.class \
	antlr/CharBuffer.class \
	antlr/InputBuffer.class \
	antlr/CharQueue.class \
	antlr/CharScanner.class \
	antlr/CommonAST.class \
	antlr/CommonASTWithHiddenTokens.class \
	antlr/CommonToken.class \
	antlr/CommonHiddenStreamToken.class \
	antlr/LLkParser.class \
	antlr/Parser.class \
	antlr/Token.class \
	antlr/TokenBuffer.class \
	antlr/TokenQueue.class \
	antlr/TokenStream.class \
	antlr/TokenStreamHiddenTokenFilter.class \
	antlr/TokenStreamBasicFilter.class \
	antlr/TokenStreamSelector.class \
	antlr/Tool.class \
	antlr/TreeParser.class \
	antlr/collections/AST.class \
	antlr/collections/ASTEnumeration.class \
	antlr/collections/impl/ASTArray.class \
	antlr/collections/impl/BitSet.class \
	antlr/collections/impl/ASTEnumerator.class \
	antlr/collections/List.class \
	antlr/collections/Stack.class \
	antlr/collections/impl/LList.class \
	antlr/collections/impl/LLCell.class \
	antlr/collections/impl/Vector.class \
	antlr/collections/impl/VectorEnumerator.class \
	antlr/LexerSharedInputState.class \
	antlr/ParserSharedInputState.class \
	antlr/TreeParserSharedInputState.class \
	antlr/debug/misc/*.class

APPLET_JAR_FILES = \
	abtools/DEBUGGING/*.class \
	abtools/PRINTING/*.class \
	abtools/TYPING/*.class \
	abtools/ANTLR_TOOLS/*.class \
	abtools/GRAMMAR/*.class \
	abtools/AppletEdition/*.class \
	$(ANTLR_RUN_TIME_CLASSES)

Distribution_FILES = \
	abtools/DEBUGGING/*.class \
	abtools/PRINTING/*.class \
	abtools/TYPING/*.class \
	abtools/ANTLR_TOOLS/*.class \
	abtools/GRAMMAR/*.class \
	abtools/CODEG/*.class \
	abtools/Interface_Texte/*.class

0help:
	@echo "Targets				Builds"
	@echo "-------				------"
	@grep '^[a-z]*\:' Makefile

include make/make.inc

help:						# Some Help
	@echo "Usage: make [ install | all | clean | clean_all]"


ABDIRS+=
ABDIRS+=DEBUGGING
ABDIRS+=PRINTING
ABDIRS+=TYPING
ABDIRS+=ANTLR_TOOLS
ABDIRS+=CODEG
ABDIRS+=PO
ABDIRS+=GRAMMAR
ABDIRS+=Interface_Texte
#ABDIRS+=Interface_Graphique

all:
	for i in $(ABDIRS); do \
	($(MAKE) -C abtools/$$i install);\
	done

clean:
 	for i in $(ABDIRS); do \
	($(MAKE) -C abtools/$$i clean);\
	done
	$(RM) *~
	$(RM) core
	$(RM) ../bin/*.class ../bin/*.jar

all2:						# Build all 
	$(CD) abtools/DEBUGGING;       		make install
	$(CD) abtools/PRINTING;    		make install
	$(CD) abtools/TYPING;      		make install
	$(CD) abtools/ANTLR_TOOLS; 		make install
	$(CD) abtools/CODEG   ;                 make install 
	$(CD) abtools/PO ;      		make install
	$(CD) abtools/GRAMMAR ;      		make install
	$(CD) abtools/Interface_Texte ;        	make install
#	$(CD) abtools/Interface_Graphique ;	make install

clean2:						# Destroy all produced files
	$(CD) abtools/DEBUGGING;       		make clean
	$(CD) abtools/PRINTING;    		make clean
	$(CD) abtools/TYPING;      		make clean
	$(CD) abtools/ANTLR_TOOLS; 		make clean
	$(CD) abtools/CODEG;			make clean
	$(CD) abtools/PO;			make clean
	$(CD) abtools/GRAMMAR;      		make clean
	$(CD) abtools/Interface_Texte ;     	make clean 
#	$(CD) abtools/Interface_Graphique ; 	make clean
	$(RM) *~
	$(RM) core
	$(RM) ../bin/*.class ../bin/*.jar

all_clean:					# Destroy specific file in ANTLR dir
	$(CD) abtools/GRAMMAR;			make all_clean

install:					# Install
#	ifeq ($(OSTYPE),Linux)
#		@echo "Install linux"
#	else
#		@echo "Sorry, only Linux install are now supported"
#	endif
	jar -cf ../bin/abtools.jar $(Distribution_FILES) 

javaApplet:
	#
	# Generate Expresso.jar   (Java only version)
	#
	$(CD) AppletEdition ;			make install
	$(JAR) fvc eWeb/ABTools.jar $(APPLET_JAR_FILES)

	#
	# Generate documentation.
	#
	#($(CD) eWeb; $(JAR) fvc Expresso_Doc.jar doc)



dump:						# Some usefull informations
	: OSTYPE    is ......... "$(OSTYPE)"
	: JDK       is ......... "$(JDK)"
	: JAVA_HOME is ......... "$(JAVA_HOME)"

# End of file Makefile
