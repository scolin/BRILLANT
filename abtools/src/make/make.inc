#
# AUTHOR        :       Boulanger Jean-Louis
# EMAIL         :       jean.louis.boulanger@wanadoo.fr
#
# FILE          :       make.inc
# DESCRIPTION   :       This file introduce some reused command
#
 
# RELEASES
#       July   		2001   	Ceation                 	V 0.1
#	August 		2001   	Completion			V 0.2
#	February	2003	Add switch for distribution	V 0.3	
#	February	200R73	Add ANTLR_PATH variable 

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

######################### User configurable options ##########################

# Programs (with common options):
SHELL           = /bin/sh
RM              = @rm -f
MV              = @mv -f
CD		= @cd
CP		= @cp
XARGS           = xargs
GREP            = grep
FIND            = find


# What system is installed ?
#
OSTYPE  =       $(shell uname -s)
#OSTYPE =       WIN32


# What JAVA is installed ?
#
JDK     := $(filter-out java version, $(shell java -version 2>&1))
JDK     := $(subst ",,$(JDK))

ifeq ($(origin JAVA_HOME), undefined)
        JAVA_HOME := $(patsubst %/bin/java,%,$(shell which java))
endif


 
# Build programs
 
# The Java runtime to use (e.g., java, kaffe)
JAVA            = @java

# The Java compiler to use (e.g., javac, jikes, pizza)
#JAVAC           = gcj -g -O -c 
JAVAC           = @javac
ANTLR_PATH      = /Users/jean-louisboulanger/MyWORLD/antlr-2.7.7/
JAVACARG        = -classpath .:..:../..:../../..:$(ANTLR_PATH)/antlr.jar

JAR             = @jar
JARSIGNER       = jarsigner
JAVADOC         = javadoc
 
# Build flags
JAVADOC_FLAG    = -version -author
JAR_FLAG        = cfv

#
#MODULE		=
#JARNAME	=
#classfiles     =
#javafiles      =

###################### End of user configurable options ###################### 


# compilation des fichiers JAVA
# ------------------------------

.SUFFIXES: .java .class 
 
.java.class :
	$(JAVAC) $(JAVACARG) $<

# Basics Commands
# ----------------
help:
	@echo "Usage: make [ all | install | clean]"

clean:
	$(RM) *.class
	$(RM) core
	$(RM) *~
	$(RM) *.jar
	$(RM) *.o

# Generation du fichier jar
# --------------------------
 
$(JARNAME) : $(classfiles)
	$(JAR) $(JAR_FLAG) $(JARNAME)  $(classfiles)
 
install : $(classfiles)

my_install: 
	$(JAR) $(JAR_FLAG) ABTOOLS.jar abtools/*/*.class

# End of file Makefile         
