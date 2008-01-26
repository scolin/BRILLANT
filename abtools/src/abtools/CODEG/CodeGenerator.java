//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : CodeGenerator.java
// Description    : Generic class for Code generator from B to X
//


// September 2004  v 0.1
//   - Creation


// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.

/**
 * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

package abtools.CODEG;

// Java Package
import java.io.*;

// our package
import abtools.DEBUGGING.*;

public class CodeGenerator
{

// Module
    String module = "CodeGenerator.java";

// Create Out File and it's writer
    static File       out;
    static FileWriter outwriter;

// name of current B component
    String         current = "ToBeDefined";

// extension du to specific generation
    static String  extension ="ToBeDefined";

    ErrorMessage   errors;
    DEBUG          debug;

// Manage Errors
    public void setErrors ( ErrorMessage err)
    {
	errors = err;
    }

    public String getErrors ()
    {
	return errors.toString();
    }

// Manage debugging
    public void setDebug ( DEBUG newdebug)
    {
	debug = newdebug;
    }

    public void EnableDebug ()
    {
	debug.Enable();
    }

    public void DisableDebug ()
    {
	debug.Disable();
    }

// Intitiate the generation process

    static String path = "To Be Defined";

    public void setPath(String newpath)
    {
	path = newpath;
    }

    public void setExt(String newext)
    {
	extension = newext;
    }

    public void setModule(String newmodule)
    {
	current = newmodule;
    }

    public void BeginGen ( String module)
    {
	current = module;
    }

    public void DecVar (String svar, String stype)
    {
    }

    public String constructDecVar (String svar, String stype)
    {
	return (stype + " " + svar);
    }

    public String concatParam (String p1, String p2)
    {
	return (p1 + "," + p2);
    }

// Operation treatment
    public void Constructor()
    {
    }

    public void Constructor(String name)
    {
    }

    public void BeginOp()
    {
    }

    public void EndOp()
    {
    }

    public String constructOPHeader(String name, String param)
    {
	return ( name + "(" + param +")");
    }

// generate the header
    public void Header ()
    {
    }

// Comment
    public void Comment (String msg)
    {
    }


// Data
    public String genereTrue ()
    {
	return ("true");
    }
	
    public String genereFalse ()
    {
	return ("false");
    }

    /**
     * Code instruction generation
     **/

// Affectation
    public void Affectation (String var, String exp)
    {
    }

// Sequential
    public void Sequential ()
    {
    }

    // Generate IF structure without else
    public void IF (String condition, String b_then)
    {
    }

    // Generate IF structure with else
    public void IF (String condition, String b_then, String b_else)
    {
    }

    // Finalize the generation process
    public void EndGen()
    {
    }


    public String GiveCompleteName ()
    {
	return(path + "/" + current + "." + extension);
    }

// Predicate
    public String And (String p1, String p2)
    {
	return(p1 + "&&" + p2);
    }
    public String Or (String p1, String p2)
    {
	return(p1 + "||" + p2);
    }
    public String Mult (String p1, String p2)
    {
	return(p1 + "*" + p2);
    }
    public String Plus (String p1, String p2)
    {
	return(p1 + "+" + p2);
    }
    public String Minus (String p1, String p2)
    {
	return(p1 + "-" + p2);
    }
    public String Power (String p1, String p2)
    {
	return(p1 + "^" + p2);
    }
    public String Div (String p1, String p2)
    {
	return(p1 + "/" + p2);
    }
    public String Mod (String p1, String p2)
    {
	return(p1 + "%" + p2);
    }
    public String Equal (String p1, String p2)
    {
	return(p1 + "==" + p2);
    }
    public String NotEqual (String p1, String p2)
    {
	return(p1 + "!=" + p2);
    }
    public String Less (String p1, String p2)
    {
	return(p1 + "<" + p2);
    }
    public String LessEqual (String p1, String p2)
    {
	return(p1 + "<=" + p2);
    }
    public String Greater (String p1, String p2)
    {
	return(p1 + ">" + p2);
    }
    public String GreaterEqual (String p1, String p2)
    {
	return(p1 + ">=" + p2);
    }

// Manage File
    public void open ()
    {
	try 
	{
	    out       = new File(GiveCompleteName()) ;
	    outwriter = new FileWriter(out); 
	}
	catch (Exception e) 
	{
	    System.err.println(errors.Internal(module,"Exception: "+e));
	    e.printStackTrace();              // so we can get stack trace 
	}
    }

    public void write (String str)
    {
	try 
	{
	    outwriter.write(str);
	}
	catch (Exception e) 
	{
	    System.err.println(errors.Internal(module,"Exception: "+e));
	    e.printStackTrace();              // so we can get stack trace 
	}
    }

    public void writeln (String str)
    {
	try 
	{
	    outwriter.write(str+"\n");
	}
	catch (Exception e) 
	{
	    System.err.println(errors.Internal(module,"Exception: "+e));
	    e.printStackTrace();              // so we can get stack trace 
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

}

// End of Class CodeGenerator
