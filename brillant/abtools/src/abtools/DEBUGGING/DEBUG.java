//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : DEBUG.java
// Description    :
//
 
//
// RELASES
//
// December 2000  v 0.1       Creation ofthis new file. 
// April    2001  v 0.2       Add the notion of out file for debug.
//                            and Print, Open and Close method
// April    2004  v 0.3       Restructuring and Packaging
// July     2004  v 0.4       Stabilized

 
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.

/**
 * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

package abtools.DEBUGGING;

// Java Paquetage
import java.io.*;


public class DEBUG
{                                          
    // DEBUG or not ...
    protected boolean debugging = false;

    // where I print debug information ...
    protected int     type      = 0;

    // Create Out File and it's writer
    static File       out;
    static FileWriter outwriter;
  
    public DEBUG()
    {
	debugging = false;
    }
    

    // Debug enable or disabled
    public void Disable_Debugging ()
    {
	debugging = false;
    }
    
    public void Enable_Debugging ()
    {
	debugging = true;
    }
    
    public boolean Debug ()
    {
	return debugging;
    }

    // File Management
    public void open (String target, String name)
    {
	 try 
	 {
	     type      = 1;
	     out       = new File(target+"/"+name) ;
	     outwriter = new FileWriter(out); 
	 }
	 catch (Exception e) 
	 {
	     System.err.println("Exception: "+e);
	     e.printStackTrace();              // so we can get stack trace 
	     type = 2;
	 }
    }

    public void print (String debugTrace)
    {
	if (debugging)
	{
	    if (type == 0)   // Print on cureent screen
	    {
		System.out.println(debugTrace);
	    }
	    else             // Print in file 
	    {
		try 
		{
		    outwriter.write(debugTrace);
		}
		catch (Exception e) 
		{
		    System.err.println("Exception: "+e);
		    e.printStackTrace();              // so we can get stack trace 
		}
	    }
	}
    }

    public void println (String debugTrace)
    {
	if (debugging)
	{
	    if (type == 0)   // Print on cureent screen
	    {
		System.out.println(debugTrace+"\n");
	    }
	    else             // Print in file 
	    {
		try 
		{
		    outwriter.write(debugTrace);
		}
		catch (Exception e) 
		{
		    System.err.println("Exception: "+e);
		    e.printStackTrace();              // so we can get stack trace 
		}
	    }
	}
    }

    public void close ()
    {
	try 
	{
	    outwriter.close();
	}
	catch (Exception e) 
	{
	    System.err.println("Exception: "+e);
	    e.printStackTrace();              // so we can get stack trace 
	}
    }

}	// End of file "DEBUG.java"
