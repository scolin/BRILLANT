//
// Author          Boulanger Jean-Louis
//                 jean.louis.boulanger@wanadoo.fr
//
// File            MyToken.java
// Description     A particular class which extends the CommonToken
//


// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  


 
// January 2000
//       Creation 
//       Introduction de l'information de numero de colonne qui n'est pas
//        gere en standard par ANTLR
// March 2000
//       Version 0.2
//       Introduction de l'information du nombre de token
//       Ajout d'operation de manipulation
// April 2004
//       Version 0.3
//       Restructuring and Packaging
// July  2004
//       Version 0.4
//       Stabilized

package abtools.ANTLR_TOOLS;

public class MyToken extends antlr.CommonToken
{
    protected int    column;
    protected int    tokenNumber;
    protected String type;

    public MyToken ()
    {
	column = 0;
	tokenNumber = 0;
    }

    public int getColumn() 
    {
	return column;
    }

    public void setColumn(int c) 
    {
	column = c;
    }

    public String getNameType() 
    {
	return type;
    }

    public void setNameType(String tt) 
    {
	type = tt;
    }

    public int getTokenNumber() 
    { 
	return tokenNumber;
    }

    public void setTokenNumber(int i) 
    {
	tokenNumber = i;
    }

    public String toString() 
    {
        return "MyToken:" +"(" + hashCode() + ")" 
	                 + "[" + getType() + "] "
	                 + getText() 
	                 + " line:" + getLine() 
	    //                 + " source:" + source 
	    ;
    }

} // End of MyToken.java
