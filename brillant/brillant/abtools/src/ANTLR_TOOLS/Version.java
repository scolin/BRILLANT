// 
// AUTHOR     : Boulanger Jean-Louis
// EMAIL      : jl.boulanger@wanadoo.fr
// FILE       : Version.java
//
// DESCRIPTION: An information interface
//

// RELEASES
//   June 	2002	Creation V 0.1
//
//   August     2003    V 0.2
//

// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.


/**
 * The ABtools Version.
 *
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 * 
 */

public interface Version 
{
    public static final String version         = "0";
    public static final String subversion      = "4";
    public static final String patchlevel      = "0";
    public static final String datestamp       = "20031508";
    public static final String project_version = version+"."+subversion+"."+patchlevel+" ("+datestamp+")";
}

// End of file Version.Java
