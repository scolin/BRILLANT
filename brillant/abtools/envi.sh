#
# AUTHOR	:	Boulanger Jean-Louis
# FILE		:	envi.sh 
# DESCRIPTION	:	Fichier d'environnement pour l'IDE ABTOOLS
#
# USING		:	sh envi.sh
# 
ABPARSER=/usr/home/boulange/S_T/abtools/bin
export ABPARSER

CLASSPATH=.:..:$CLASSPATH:$ABPARSER/ABTOOLS.jar:$ABPARSER/Bout.jar:$ABPARSER/Btypage.jar:$ABPARSER/Bdebug.jar:$ABPARSER/BTools.jar:$ABPARSER
#CLASSPATH=.:$CLASSPATH:$ABPARSER
export CLASSPATH

PATH=$ABPARSER:$PATH
export PATH

