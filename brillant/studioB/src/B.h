//
// B.h
//	connexion avec l'atelierB distant
//


#ifndef _B_H
#define _B_H

//#define _GNU_SOURCE 500

#include <gtkmm.h>

#include <fcntl.h>
#include <limits.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <termios.h>
#include <unistd.h>
#include <iostream.h>

#include <arpa/inet.h>
#include <netdb.h>
#include <netinet/in.h>
#include <sys/types.h>
#include <sys/socket.h>

#include "annexes.h"

class B
{

private:
	// descriteur de socket pour la connexion avec l'atelierB
	int   fd_maitre;
	// tampon de lecture des reponses de l'atelierB
	Glib::ustring tampon ;
	// Fonction : lecture de la reponse a une fonction executee sur l'atelierB distant
	void litReponseB(char);
	// Fonction : recherche d'une eventuelle marque d'erreur dans une chaine
	bool erreurTrouve( Glib::ustring );
	// Fonction : recherche s'il existe des erreurs dans une liste de chaines
	int erreurTrouve( Glib::ustring , SVector );
	// Fonction : envoie une commande a l'atelierB distant
	char* execCmd(const char*);
	// Fonction : envoie une commande a l'atelierB distant
	void execCmd (Glib::ustring);

public :

	// Constructeur
	B() ;
	// Fonction : initialise la connexion avec l'atelierB distant
	int initB();
	// Fonction : ferme la connexion avec l'atelierB distant
	char* q();
	// Fonction : lance la connexion avec l'atelierB distant
	char* lance();

  /************************** Gestion des projets ********************************/
	// Fonction : retourne un nombre > 1 si la liste de chaines contient des erreurs
	int contientErreurs(SVector v);
	// Fonction : retourne la liste des projets
	SVector showProjectsList ();
	// Fonction : ouvre un projet
	void openProject( Glib::ustring );
	// Fonction : ferme un projet
	void closeProject( void );
	// Fonction : donne les infos sur un projet
	SVector infosProject( Glib::ustring);
	// Fonction : execute une commande en passant par l'atelierB et renvoie son resultat
	SVector executeCommandeB ( Glib::ustring);
	// Fonction : cree un projet
	SVector createProject( Glib::ustring );
	// Fonction : supprime un projet
	SVector removeProject( Glib::ustring );
	// Fonction : ajoute une librairie a un projet
	SVector addLibraries( Glib::ustring nProject, Glib::ustring nLib);
	// Fonction : supprime une librairie d'un projet
	SVector removeLibraries( Glib::ustring nProject, Glib::ustring nLib);
	// Fonction : renvoie toutes les librairies du projet
	SVector showAllLibraries( Glib::ustring nProjet );
	// Fonction : ajoute un composant a un projet
	SVector addComponent( Glib::ustring nD, Glib::ustring nF );
	// Fonction : supprime un composant d'un projet
	SVector removeComponent( Glib::ustring nC );
	// Fonction : renvoie le liste des machines d'un projet
	SVector showAllMachines( Glib::ustring nProjet );
	// Fonction : renvoie le liste des implementation d'un projet
	SVector showAllImplementations( Glib::ustring nProjet );
	// Fonction : renovoie la liste des rafinements d'un projet
	SVector showAllRafinements( Glib::ustring nProjet );
	// Fonction : typecheck un composant
	SVector typeChecking( Glib::ustring cO );
	// Fonction : renvoie les obligations de preuve d'un composant
	SVector showObligationsPreuve ( Glib::ustring cO );
	// Fonction : prouve un composant (full/differential)
	SVector prove( Glib::ustring cO, Glib::ustring force );
	// Fonction : controle de BO
	SVector bOCheck( Glib::ustring nomC );
	// Fonction : genere les obligations de preuve
	SVector pOGenerate( Glib::ustring nomC, Glib::ustring way );
	// Fonction : renvoie les infos sur un composant
	SVector infosComposant( Glib::ustring nomC);
	// Fonction : trouve le chemin absolu d'un composant
	Glib::ustring findLocation( Glib::ustring nomC);
	// Fonction : active la gestion des dependances
	SVector enableDependence();
	// Fonction : desactive la gestion des dependances
	SVector disableDependence();
	// Fonction : donne les droits d'utilisation du projet a une personne
	SVector addProjectUser( Glib::ustring nomP, Glib::ustring nomU );
	// Fonction : donne des droits de lecture du projet a une personne
	SVector addProjectReader ( Glib::ustring nomP, Glib::ustring nomR );
	// Fonction : supprime les droits d'une personne
	SVector removeProjectUser( Glib::ustring nomP, Glib::ustring nomR );
	// Fonction : renvoie la liste des personnes ayant des droits d'utilisation sur le projet
	SVector showAllProjectUsers( Glib::ustring nomP );
	// Fonction : renvoie la liste des personnes ayant des droits de lecture sur le projet
	SVector showAllProjectReaders( Glib::ustring nomP );
	// Fonction : renvoie la liste des informations sur un composant
	SVector showComposantStatut( Glib::ustring nomC );
} ;

#endif

