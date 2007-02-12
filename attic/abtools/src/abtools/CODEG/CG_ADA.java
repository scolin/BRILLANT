//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : CG_JAVA.java
// Description    : Generic class for Code generator from B to ADA
//


// September 2004  v 0.1
//   - Creation


// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.

/**
 * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

package abtools.CODEG;

import abtools.DEBUGGING.*;

public class CG_ADA extends CodeGenerator
{
    static String extension = "ada";

    // Intitiate the generation process
    public void BeginGen ( String module)
    {
	current = module;
	errors  = new ErrorMessage();
    }

    // Intitiate the generation process
    public void BeginGen ( String module, ErrorMessage err)
    {
	current = module;
	errors  = err;
    }

    // generate the header
    public void Header ()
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

}

// End of Class CG_ADA
