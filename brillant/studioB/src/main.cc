/****************************************************
 *			Projet d'IHM
 *							du 3/10/2003 au 31/10/2003
 *
 *			par Thomas Boibessot
 *
 *****************************************************/
 
//
// Main.cc
//	fichier principal responsable du lancement de l'application
//

// exemple
// /home/smith0/profs/tatibouet/GuiToolKit/gtkmm-2.0.2/demos/gtk-demo>./demo

#include "gtkmm/main.h"
#include "fenetre.h"

int main (int argc, char *argv[])
{
  Gtk::Main kit(argc, argv);

  Fenetre fenetre;

  kit.run(fenetre);
  return 0;
}

