#
# AUTHOR	:	Boulanger Jean-Louis
# EMAIL		:	jean.louis.boulanger@wanadoo.fr
#
# FILE		:	Makefile
# DESCRIPTION	:	Fichier de compilation et d'installation des
#			outils de la famille ABTools	
#

# RELEASES
#	June	 	2000	Creation  				V 0.1
#       April    	2001   	Add the switch "help"   		V 0.4
#                	       	and some new variabes
#	July 	 	2001	Add th -extdir argument			V 0.5
#	August	 	2001   	Use the include file ../make/make.inc	V 0.6
#	September	2001	Add Definition List treatement		V 0.7
#	April		2004    Change compilation order 		V 0.8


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
 
######################### User configurable options ##########################
 
 
# This Module Name
MODULE          = ANTLR_TOOLS
 
# Jar file name
JARNAME         = ANTLR_TOOLS.jar
 
###################### End of user configurable options ######################
 
 
 
################### Do not change anything below this line ###################


javafiles = ASTterme.java  AbstractMachine.java  Defaults.java  LinkedAM.java  ListAM.java  MyNode.java  MySymbolTable.java  MyToken.java  PO.java  Project.java  info.java ADefinition.java ListDefinition.java MyStack.java

classfiles = 	MyToken.class		MyNode.class	MyStack.class	\
		ASTterme.class  	                \
		MySymbolTable.class	LinkedAM.class	ListAM.class	AbstractMachine.class	\
		PO.class        ADefinition.class         ListDefinition.class            Project.class \
		Defaults.class		info.class		Version.class

include ../../make/make.inc

all: $(JARNAME)
 
# End of file Makefile
