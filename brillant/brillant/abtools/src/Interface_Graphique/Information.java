//
// AUTHOR     : BOULANGER Jean-Louis
// EMAIL      : jl.boulanger@wanadoo.fr
//
// FILE       : Information.java
// CREATION   : 11/02/2000
//

// RELEASES
//     v 0.0  11/02/2000        Creation
//     v 0.1  03/05/2000        Add Frame creation


// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
package Interface_Graphique;

import javax.swing.*;
import javax.swing.event.*;
import javax.swing.filechooser.*;
import javax.swing.text.*;
import javax.swing.undo.*;
import javax.swing.event.*;

import java.awt.event.*;
import java.awt.*;
import java.beans.*;

import java.applet.*;
import Interface_Graphique.*;

// Quelques informations sur le systeme

class Information {

//  Properties p = new Properties();

    public static void print_info_system() 
    {
	Runtime jvm = Runtime.getRuntime();

	Frame f = new CloseableFrame("Some System Informations");
	TextArea t = new TextArea(10, 80);
	t.setFont(new Font("MonoSpaced", Font.PLAIN, 10));
	f.add(t, "Center");
	f.pack();
	f.show();

        t.append("java.version : " + System.getProperty("java.version"));
        t.append("\n");
        t.append("os.arch    : " + System.getProperty("os.arch"   ));
        t.append("\n");
        t.append("os.name    : " + System.getProperty("os.name"   ));
        t.append("\n");
        t.append("os.version : " + System.getProperty("os.version"));
        t.append("user.dir   : " + System.getProperty("user.dir"  ));
        t.append("\n");
        t.append("user.home  : " + System.getProperty("user.home" ));
        t.append("\n");
        t.append("user.name  : " + System.getProperty("user.name" ));
        t.append("\n");
	t.append("Free Memory  : " + new Long(jvm.freeMemory()));
        t.append("\n");
	t.append("Total Memory : " + new Long(jvm.totalMemory()));
	f.setTitle("Informations");

    }

    // a mettre a jour des qu'on aura le lien avec la version texte ....

    public static void usage()
    {
	System.err.println("Usage:");
	System.err.println("jre -cp <installer JAR> abtools  (Java 1.1)");
	System.err.println("java -jar abtools (Java 2)");
    }

}   // end of file <<Information.java>>
