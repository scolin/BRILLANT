#
# AUTHOR	:	Boulanger jean-Louis
# EMAIL		:	jean.louis.boulanger@wanadoo.fr
#
# FILE		:	Makefile
# DESCRIPTION	:	Fichier de compilation et d'installation des
#			outils de la famille ABTools	
#

# RELEASES
#	June	 2000	Creation  			V 0.1
#       April    2001   Add the switch "help"   	V 0.4
#                       and some new variabes
#	July 	 2001	Add the -extdirs argument	V 0.5
#	August	 2001	Used the make.inc file		V 0.6
#       April    2004   Restructuring and Packaging     V 0.7
#       July     2004   Stabilized                      V 0.8
 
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
MODULE          = abtools.PRINTING
 
# Jar file name
JARNAME         = abtools.PRINTING.jar
 
###################### End of user configurable options ######################
 
 
 
################### Do not change anything below this line ################### 

javafiles 	= INDEX.java  OUT.java  OutASCII.java  OutTEX.java   XML.java
classfiles 	= INDEX.class OUT.class OutASCII.class OutTEX.class  XML.class 

include ../../make/make.inc 

all: $(JARNAME)

# End of file Makefile
