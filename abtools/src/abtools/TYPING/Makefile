#
# AUTHOR	:	Boulanger jean-Louis
# EMAIL		:	jl.boulanger@wanadoo.fr
#
# FILE		:	Makefile
# DESCRIPTION	:	Fichier de compilation et d'installation des
#			outils de la famille ABTools	
#

# RELEASES
#	June	 2000	Creation  			V 0.1
#       April    2001   Add the switch "help"   	V 0.4
#                       and some new variabes
#	July	 2001	Add the -extdirs argument	V 0.5
#	August	 2001	Used the file make.inc		V 0.6
#       July     2004   Packaging and restructuring     V 0.7
 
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
JARNAME         = TYPING.jar
 
###################### End of user configurable options ######################
 
 
 
################### Do not change anything below this line ################### 


javafiles = 	BOOL.java 	EMPTYSET.java 		FUNC_DEF.java 	INT.java 	\
		INTEGER1.java 	NAT1.java 		POW.java 	SET.java 	\
		ABType.java 	CONSTANT.java 		ENUM.java 	ID.java 	\
		INT1.java 	LIST.java 		NATURAL.java 	PROD.java	\
		STRING.java  	Typing_ERROR.java 	EMPTYSEQ.java  	EQUAL.java	\
		INFIXE.java    	INTEGER.java  		NAT.java	NATURAL1.java	\
		RANGE.java  	STRUCT.java  		UNARY.java 	JOKER.java

classfiles = 	ABType.class	Typing_ERROR.class	UNARY.class 	INFIXE.class 	\
		POW.class 	JOKER.class		ENUM.class	PROD.class  	\
		STRUCT.class 	CONSTANT.class 		BOOL.class	EQUAL.class    	\
		SET.class	EMPTYSET.class 		EMPTYSEQ.class 			\
		INTEGER.class	INTEGER1.class		INT.class  	INT1.class  	\
		NATURAL.class	NAT.class		NAT1.class 	NATURAL1.class	\
		LIST.class	RANGE.class		FUNC_DEF.class	ID.class	\
		STRING.class

include ../../make/make.inc

all: $(JARNAME)

# End of file Makefile
