//
// annexes.h
//	fichier contenant les fonctions utiles au projet
//

#include <stdlib.h>
#include <gtkmm.h>
// Structure de vecteur de chaines de caracteres
typedef std::vector<Glib::ustring> SVector;

// Fonction : decoupage d'une chaine en plusieurs chaines suivant les 
// caracteres de fin de ligne
SVector split(Glib::ustring sInit);
// Fonction : concatenation de chaines
const char* append(char* ch1, char* ch2);
// Fonction : concatenation de chaines
const char* append(char* ch1, const char* ch2);
// Fonction : suppression des caracteres blancs dans une chaine
Glib::ustring stripWhiteSpace(Glib::ustring s);

