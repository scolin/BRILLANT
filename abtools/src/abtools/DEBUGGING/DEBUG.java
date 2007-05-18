//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : DEBUG.java
// Description    : Management of debug and debug information (to screen, to file, ...)
//
 
//
// RELASES
//
// December  2000  v 0.1       Creation ofthis new file. 
// April     2001  v 0.2       Add the notion of out file for debug.
//                             and Print, Open and Close method
// April     2004  v 0.3       Restructuring and Packaging
// July      2004  v 0.4       Stabilized
// September 2004  v 0.5
//                            - Change name of Enable/Disable method
//                            - Add toString 
//                            - Pretty Printing
//                            - Introduce module variable and errors management
 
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

// Module
    String module = "DEBUG.java";

// DEBUG or not ...
    protected boolean debugging = false;

// where I print debug information ...
    protected int     type      = 0;

// Create Out File and it's writer
    static File       out;
    static FileWriter outwriter;

// Error Management
    ErrorMessage errors;
  
    public DEBUG()
    {
	debugging = false;
    }

    public DEBUG(ErrorMessage err)
    {
	debugging = false;
	errors    = err;
    }

    public void setErrors(ErrorMessage err)
    {
	errors    = err;
    }

// Debug enable or disabled
    public void Disable()
    {
	debugging = false;
    }
    
    public void Enable()
    {
	debugging = true;
    }
    
    public void EnabletoFile()
    {
	debugging = true;
	type = 1;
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
	     System.err.println(errors.Internal(module,"Exception: "+e));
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
		    System.err.println(errors.Internal(module,"Exception: "+e));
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
		    System.err.println(errors.Internal(module,"Exception: "+e));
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
	    System.err.println(errors.Internal(module,"Exception: "+e));
	    e.printStackTrace();              // so we can get stack trace 
	}
    }

}	// End of file "DEBUG.java"
