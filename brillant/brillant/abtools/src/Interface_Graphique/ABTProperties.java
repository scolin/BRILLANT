//
// AUTHOR      : Boulanger Jean-Louis
// EMAIL       : jl.boulanger@wanadoo.fr
// FILE        : ABTProperties.java
// DESCRIPTION : A Class for properties manipulation
 
// RELEASES:
//
//   April    2001   Creation                      V 0.1

// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.


/**
 * The ABTools
 *
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 *
 **/
package Interface_Graphique;

import java.io.*;
import java.util.*;


public class ABTProperties
{
    // Le fichier de configuration
    public static String PROPERTIES = "abtools.props"; 
    public Properties props;

    ABTProperties(String s) 
    {
	try 
	{
	    String properties = "";
	    properties = getProperties(s);
	    //props = InstallProperties();
	}
	catch (Throwable t) 
	{
	    System.out.println("uncaught exception: " + t);
	    t.printStackTrace();
	    System.exit(-1);
	}
    }

    /**
     *
     * Cette fonction permet de verifier la presence du fichier de configuration
     *
     **/
    private static String getProperties(String file) throws Exception 
    {        
        File f;
         
        // look for the indicated file 
        if (file != null) 
	{
            f = new File(file);
            if (f.canRead()) 
	    { 
		PROPERTIES = file; 
		return f.toString();
	    }
        }
        
        // look in the current working directory
        f = new File(PROPERTIES);
        if (f.canRead()) return f.toString();

        // then in the user directory
        f = new File(System.getProperty("user.dir") + File.separator + PROPERTIES);
        if (f.canRead()) 
	{
	    PROPERTIES =System.getProperty("user.dir") + File.separator + PROPERTIES;
	    return f.toString();
	}

        // finally in the /usr/local/etc/ directory (for Unix systems).
        f = new File("/usr/local/etc/" + PROPERTIES);
        if (f.canRead()) 
	{
	    PROPERTIES = "/usr/local/etc/" + PROPERTIES;
	    return f.toString();
	}
        
        throw new Exception("ERROR : The property file could not be found.");
    }

    /**
     * La lecture du fichier des properties
     **/
    public Properties InstallProperties()
    {
	Properties propes = new Properties();
	try
	{
	    InputStream in = getClass().getResourceAsStream(PROPERTIES);
	    propes.load(in);
	    in.close();
	    return propes;
	}
	catch(IOException io)
	{
	    System.err.println("Error loading"+PROPERTIES+":");
	    io.printStackTrace();
	    return null;
	}
    }


    /**
     * Cette operations permet de récuperer la valeur associée à une properties particulières
     **/
    public String getProperty(String name)
    {
	return props.getProperty(name);
    }
    
    public int getIntProperty(String name)
    {
	try
	    {
		return Integer.parseInt(props.getProperty(name));
	    }
	catch(Exception e)
	    {
		return -1;
	    }
    }


} // end of Class ABTProperties 
