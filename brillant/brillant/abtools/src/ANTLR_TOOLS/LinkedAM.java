//
// Author          Boulanger Jean-Louis
//                 jl.boulanger@wanadoo.fr
//
// File            LinkedAM.java
// Description     
//
 
 
// April 2001      v 0.1
//       Creation
//

 
 
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.

/**
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

//
//import DEBUG;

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


    public String toString()
    {
	return "AM Name "+AMname+" AM link"+AMlink;
    }

} // end of class LinkedAM
