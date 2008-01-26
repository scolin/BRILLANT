//
// Author          Boulanger Jean-Louis
//                 jean.louis.boulanger@wanadoo.fr
//
// File            LinkedAM.java
// Description     A collection of Abstract Machine.
//
 
 
// April 2001      v 0.1
//       Creation
// April 2004      v 0.2
//       Packaging and Restructuring
// July  2004      v 0.3
//       Finalized Packaging
 
 
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.

/**
 * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

package abtools.ANTLR_TOOLS;

import abtools.DEBUGGING.*;

public class LinkedAM
{
    /** 
     * Debugging object
     **/
    private DEBUG     debugging;

    /**
     * Data structure
     **/
    String AMname;
    String AMlink;

    public LinkedAM()
    {
	debugging = new DEBUG();
    }

    public LinkedAM(String name, String link)
    {
	AMname    = name;
	AMlink    = link;
	debugging = new DEBUG();
    }

    public LinkedAM(String name, String link, DEBUG debug)
    {
	AMname    = name;
	AMlink    = link;
	debugging = debug;
    }

    // Access to internal Data

    public String getName ()
    {
	debugging.println("CLASS AbstractMachine, OP getName");

	return AMname;
    }

    public String getLink ()
    {
	debugging.println("CLASS AbstractMachine, OP getLink");

	return AMlink;
    }

    public boolean isLink (String link)
    {
	debugging.println("CLASS AbstractMachine, OP isLink, Param "+link);

	return (AMlink.compareTo(link)==0);
    }

    public String toString()
    {
	return "AM Name "+AMname+" AM link"+AMlink;
    }

} // end of class LinkedAM
