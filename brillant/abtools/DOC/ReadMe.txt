//
//	AUTHOR	:	Boulanger Jean-Louis
//	DATE	:	March 2000
//	File	:	ReadMe.txt
//	Version	:	0.3
//

La version actuelle de l'outil ABParser est 0.3.1


Et d'un fichier "Makefile" qui permet de generer et de compiler
l'application en une seule commande "make":
	make all

Ce fichier contient aussi des commades tel que "compil", je vous laisse
regarder le source du fichier.

La commande d'exécution du parser est réalisé au travers de la commande
	java ABParser switch file

(dans un evironnement JAVA + ANTLR 2.7.1 correct)

Le switch -help vous permettra d'avoir la liste des commandes de ce parser, 
seule les commandes: 

	-info
	-xml		Impression de l'arbre sous forme XML
	-decompile	Impression de l'arbre sous forme d'un texte B non indenté 
	-target <rep>	Permet de definir le repertoire ou l'on trouvera les resultats de la decompilation
			ce repertoire contiendra aussi un sous repertoire intitulé <ERRORS> qui contient 
			les messages d'erreurs produits lors des phases d'analyse (Typing, ...)
	-showtree	Permet d'afficher l'arbre syntaxique de la machine analysee
	......
 

Evolution par rapport a la version precedente:
==============================================
	1. lors de l'impression le texte "a.b" etais imprime "a . b" cela est maintnant regle
	au travers de l'utilisation d'un "treewalker"
	2. Ajout d'un switch de decompilation LATEX


PB connu:
=========
	1. une meme clause peut apparaitre plusieurs fois dans une machine,
	2. Il existe des specification B (qui proviennent surement du BToolkit)
	   ou on a "ran f" au lieu d "ran(f)". Il n'y a pas obligation de parentheser
	   les operateurs definit au niveau langage B
        3. Il existe des specifications ou les definitions sont de la forme
	                aa <-- tt(xx) == body_def    



Autre differences:
==================
	- Certain sources BCORE) on des expressions de la forme "ran f"au lieu de "ran(f)"
	ABParser ne supporte pas ces formes.

	- Certains industriels utilisent des definitions de la forme
		variable  = (xx,yy,zz)
		invariant = (xx : NAT & yy : NAT & zz : NAT)
	et l'initalisation a la forme
		variable : invariant
    	dans le cas d'expansion l'expression devient (xx,yy,zz) : ( ...) et c'est correct

	Mais dans le cas d'ABParser il faut ecrire variable : (invariant)

	- Certains versions de l'AB accepte
		(tt := ff)
	Je nai pas pris en compte le parenthesage de substitution qui est en dehors de B

	

Historique
==========

Version 0.2
	1. Première mise a disposition

Version 0.2.1
	1. Prise en compte des fichiers vides
	2. Prise en compte des commentaires C++ du style // ttt 

Version 0.3
	1. Introduction d'un Treewalker

Version 0.3.1
	1. Nouvelle mise a disposition
	
// End of file ReadMe.txt
