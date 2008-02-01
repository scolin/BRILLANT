// 
// Author          : Boulanger Jean-Louis
// Email           : jean.louis.boulanger@wanadoo.fr
//
// File            : Predicate.java
// Description     : Main class of this "Another B Tool" part that manage predicate
//
//	
//	Copyright 1999-2008 Boulanger Jean-Louis
//
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  


// February  2004     Version 0.1
//    Creation
//

// Java Paquetage
import java.io.*;

// ANTLR Paquetages for AST
import antlr.collections.AST;
import antlr.collections.impl.*;
import antlr.debug.misc.*;
import antlr.*;

// Java graphic librarie
import java.awt.event.*;

// Some personnal usefull paquetages
import abtools.DEBUGGING.*;
import abtools.PRINTING.*;
import abtools.TYPING.*;
import abtools.ANTLR_TOOLS.*;
import abtools.CODEG.*;
import abtools.GRAMMAR.*;

class Predicate 
{

    public static void main(String[] args) 
    {
	try
	{
	    BLexer  lexer  = new BLexer(new BufferedInputStream(new FileInputStream(args[0])));
	    lexer.setTokenObjectClass("MyToken");

	    BParser parser = new BParser(lexer);
	    parser.setASTNodeType(MyNode.class.getName());

	    MyNode.setTokenVocabulary("BTokenTypes");

	    try 
	    {
			parser.predicate();
			//parser.substitution_mch();
	    } 
	    catch (ANTLRException ex) 
	    {
			System.err.println(ex.getMessage());
	    }
                        
	    CommonAST ast = (CommonAST)parser.getAST();
	
	    if (ast == null)
			System.err.println("Cannot create AST");
	    else
			System.out.println(ast.toStringList());
	} 
	catch (FileNotFoundException ex) 
	{
	    System.err.println(ex.toString());
	}
    }

}
