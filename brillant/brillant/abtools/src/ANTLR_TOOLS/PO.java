//
// Author          Boulanger Jean-Louis
//                 jl.boulanger@wanadoo.fr
//
// File            MyNode.java
// Description     A particular class which extends the CommonAST
//

// March 2000      v 0.0   
//       Creation
//
// April 2000      v 0.1     
//       Introduction de l'information de numero de colonne qui n'est pas
//       gere en standard par ANTLR
//       Introduction de l'information du nombre de token
//       Ajout d'operation de manipulation
//
// August 2000     v 0.2
//       Add Xmlserialisation for node
//
// December 2000   v 0.3
//       Add a field for initialisation memorisation
//
// April 2001      v 0.4
//       Add a particular field for memorize the operation name 

// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.



import antlr.collections.AST;
import antlr.CommonAST;
import antlr.Token;

// Java Paquetage
import java.io.*;        

import java.lang.reflect.*;
import java.util.Hashtable;
import java.util.Enumeration;

// Ours packages
//import Type;
//import MyNode;

/** 
  Class TNode is an implementation of the AST interface
  and adds many useful features:
*/


public class PO extends MyNode 
{

    // Basic data
    protected String  comment = "";

    /**
     *  Get the COMMENT for this node 
     **/

    public String getComment() 
    {
	return comment; 
    }
  
    /**
     * Set the token type for this node 
     **/
    public void setComment(String cc) 
    { 
	comment = cc; 
    }



} // End of File PO.java
