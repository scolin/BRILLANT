// 
// 	Author		:	Boulanger Jean-Louis	(jl.boulanger@wanadoo.fr)
// 	File		:	BPrime.g
//	Date		:	Creation 01/01/2001
//	Descripton	:	Another B Parser written in ANTLR
//	Version		:	0.1
//	
//	Copyright 2001-2002 Boulanger Jean-Louis
//

//	0.1	1/01/2001	Creation de cette version pour BPRIME
//
//	0.2	7/08/2001
//	- Add the pssibility to use , for separate the sets in SETS clause.
//
//	0.3	04/2002
//	- We introduce semantics controls RU1 RA1 (see technical documentation)
//
//	0.3.1   May     2002
//	- Modify for use JAVA 2 (1.4) and ANTLR 2.7.2a
//
//  0.3.2   July    2003
//  - Pretty Printing
//  - module variable

//
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
//

/**
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

header 
{
    package abtools.GRAMMAR;
}

// Import the necessary classes 
//-----------------------------------------------------------------------------

{
	import java.io.*;

	import antlr.debug.misc.*;
	import antlr.DumpASTVisitor;

// our Packages
    import abtools.ANTLR_TOOLS.*;
    import abtools.DEBUGGING.*;

}


// Define a Parser, calling it BParser
//-----------------------------------------------------------------------------

class BPrimeParser extends BParser;
options 
{
    importVocab                 = B;
    exportVocab                 = BPrime;				// Call its vocabulary "BPRIME" 

    k                           = 10 ;						// k tokens lookahead

    codeGenMakeSwitchThreshold  = 2;  		// Some optimizations
    codeGenBitsetTestThreshold  = 3;

//defaultErrorHandler = false;     // Don't generate parser error handlers

    buildAST 	                = true;
    ASTLabelType 	            = "MyNode";
} 

// Indtroduce some behaviours....

{
	String module = "BPrime.g";


// Error Management
	ErrorMessage errors = new ErrorMessage();

	public void setErrors (ErrorMessage err)
	{
		errors = err;
	}

	public String getErrors ()
	{
		return errors.toString();
	}

// Debug enable or disabled
	protected DEBUG debug = new DEBUG();

	public void setDebug (DEBUG newdebug)
	{
		debug = newdebug;
	}


// Switch de lecture des machine abstraites liees
	protected boolean LoadLinked = false;

	public ListAM listAM = new ListAM();

	public ListAM getListAM()
	{
		return listAM;
	}

	public void add_AM (MyNode t1, String type)
	{
		if ( type.compareTo("PROMOTES") != 0 )
		{
			listAM.Add_AM(new LinkedAM(#t1.getText(), type)); 
		}
	}


// July 2001
// We prepare the PO generation by memorization of principals terms

	public ASTterme previous_gop = new ASTterme(debug);

	public ASTterme getPreviousGOP()
	{
		return previous_gop;
	}

// April 2002
// Semantic Control
	public void RU1 (MyNode node)
	{
	}

	public void RA1 (MyNode node)
	{
	}
}



// For all Name with parameters
protected
paramName	:
		        B_IDENTIFIER 
				(
					B_LPAREN^
						listTypedIdentifier
					B_RPAREN!
				)?
		;

protected
paramRename	:
		        nameRenamed 
				(
					B_LPAREN^
						listTypedIdentifier
					B_RPAREN!
				)?
		;

protected	
listTypedIdentifier:
		        typedIdentifier ( B_COMMA^ typedIdentifier  )*
		;

// An extension due to B'
protected
typedIdentifier :
                nameRenamed (B_INSET^ cbases)?
		;

// Extension B', on autorise soit le caractere ; ou le caractere , 
// cela permet de rendre uniforme la notation B
protected
sets_declaration:
		        set_declaration 
				( 
					(	B_SEMICOLON^ 
					 | 	B_COMMA^
					) 
					set_declaration
				)*
		;

// He oui il y a trois valeurs pour la clause CONSTANTS
protected
constants	:
		        (
					"CONSTANTS"^
				| 	"CONCRETE_CONSTANTS"^
				|	"VISIBLE_CONSTANTS"^
				)
				listTypedIdentifier
		;

protected
aconstants	:
		        (
					"ABSTRACT_CONSTANTS"^
				| 	"HIDDEN_CONSTANTS"^
				)
			 	listTypedIdentifier
		;

protected
variables	:
		        (
					"VARIABLES"^
				|	"ABSTRACT_VARIABLES"^
				|	"VISIBLE_VARIABLES"^
				) 
					listTypedIdentifier
		;


protected
operationHeader :
		        paramName
			|	listTypedIdentifier B_OUT^ paramName
		;

protected
any_mch		:
		        "ANY"^ listTypedIdentifier 
				"WHERE"! expression 
				"THEN"!  substitution_mch
				"END"!
		;

protected
any_ref		:
		        "ANY"^ listTypedIdentifier 
				"WHERE"! expression 
				"THEN"!  parallele_ref
				"END"!
		;

// extension B'
// 	VAR x,y,z IN ...
//	VAR x:P, y:Q, z:R IN ...

protected
var_ref		:
		        "VAR"^
					listTypedIdentifier
				"IN"!
					parallele_ref
				"END"!
		;

protected
var_imp		:
		        "VAR"^
					listTypedIdentifier
				"IN"!
					sequential
				"END"!
		;

// WHILE xx:INT DO 

protected
while_loop	:
		        "WHILE"^	
					expression
				"DO"!
					sequential
				variant_or_no
				"END"!
		;

// My B lexer
//--------------
{
	import java.io.*;

	import antlr.debug.misc.*;
	import antlr.DumpASTVisitor;

// Our Packages
	import abtools.DEBUGGING.*;
    import abtools.ANTLR_TOOLS.*;
}

class BPrimeLexer extends BLexer;
options 
{
    importVocab             =   B;
    exportVocab		        =	BPrime	;		// Call its vocabulary "BPrime" 

	caseSensitive		    =	true	;		// In B, the case is signifiant
	caseSensitiveLiterals	=	true	;		// In B, the case is signifiant

	testLiterals		    =	true	;		// automatically test for literals
    k			            =	5	;               // k characters of lookahead
}


CPPComment
options {
  	paraphrase = "a comment";
}           :
                "//" 
		( ~('\n') )* 
        	{ $setType(Token.SKIP); newline(); }		// avant a virer des que possible         {_ttype = Token.SKIP;}
        ;

