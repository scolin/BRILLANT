
// 
// 	Author		:	Boulanger Jean-Louis	(jean.louis.boulanger@wanadoo.fr)
// 	File		:	B.g
//	Date		:	Creation 11/10/1999
//	Descripton	:	Another B Parser written in ANTLR 2.7.0 and more
//
//	
//	Copyright 1999-2004 Boulanger Jean-Louis
//

// Releases
//	October 11 1999	v 0.0 	Creation
//
//	January 10 2000 v 0.1.0	
//		First Stabilisation (90 % of componants are parsed)
//
// 	January 15 2000
//		Introduce some AST construction
//		Add record to grammar
//		Add expression of form ( predicate) (x) [y ]
//		Add Set valuation of form { x |-> y }
//		Add Def file in def clause "toto.def"
//		Add f(x;y)
//		Simplify somes rules
//		Add Clause properties in IMP
//
//	February 2000
//		Ajoute le fait qu'on puisse mettre n'importe ou chaque clause
//
//	March	2000
//		First distributed version v 0.2.0
//
//		Ajoute la prise en compte de fichier vide
//		Ajoute la prise en compte d'une nouvelle extension les commentaires a la C++ "// toto "
//
//	April	2000
//		Correct the ListInstanciation in composition clause, func_call is not correct
//		but list_New_Predicate is correct parameter
//		Second Distributed version v 0.2.1 (Bug correction)			
//
//	May	2000
//		For a more usefull TREE, I change somes rule (func_call and similar)
//		Add some documentations
//		Add some imaginary token
//	es tokens imaginaires permettent de regler les pb d'ambiguites
//		F; G peut etre une suite d'operation, une substitution Sequentiel 
//		et/ou une composition de fonction
//
//	June 	2000
//		Add Record in predicate and expression
//		Replace the token B_FBOOL by "bool"
//		Introduce B_QUOTEDIDENT in func_call
//		we can now parse : vv(ss)'L1 <-- TOTO(xx)
//
//	July	2000		v 0.3
//		Correct a_set_value clause for introduction of negative number
//		Add parsing of DEFINITION file and include this in AST
//
//	August  2000		v 0.4
//		Introdue distinction between expression and predicate
//
//	September 2000		v 0.5
//		On passe enfin a un fichier 
//			- pour le B compatible Atelier B
//			- pour le B Prime
//			- pour le B Systeme
//
//	December 2000		v 0.5.1
//		Correct rule presentation.
//
//	January	 2001  		v 0.5.2	
//		Add "Struct"
//
//	February 2001		v 0.5.2.1
//		Test with ANTLR 2.7.1
//
//      April    2001		v 0.5.3
//              Add a switch that indicate if we load all linked abstract machine
//              Add a Table for manipulate a couple (AM, link).
//
//	May	2001		v 0.5.4
//		Correct some BUG (PROMOTES isn't a list of linked machine)
//		Change the behavior, the Error File is externe to this application
//
//	July 	2001		v 0.5.5 
//		- We have a bug on the treatement of Tabe (AM, link) in case of nameRenamed.
//		- We add the memorization of principal terme for PO generation in previous_gop variable
//		- We purify this grammar, all BPRIME extesion are introduce in BPrime.g
//
//	August	2001		v 0.5.6
//		- We correct some conflict in rule. 
//		- The separation between B and B' is complete
//
//	September 2001		v 0.5.7
//		- We correct the ANY_REF Rule, we can use || in this substitution
//
//	April	  2002		v 0.5.8
//		- We introduce the "not" operator
//		- We introduce semantics controls RU1  (see technical documentation)
//		- We replace string Keyword by id Keyword
//
//	May	  2002		    v 0.5.9
//		- Modify for use JAVA 2 (1.4) and ANTLR 2.7.2a
//
//  December 2002       v 0.5.9.1
//      - Retry THEN in SELECT structure
//
//  March       2003    v 0.5.9.2
//      - Pretty Printing
//
//  July        2003    v 0.6
//      - Pretty Printing
//      - export Expression and Predicate in another grammar
//
//  August      2003    v 0.6.1
//      - Pretty Print this file.
//      - Introduce SUBST_DEF and EXP_DEF Tolen for help treewalking.
//
//  October     2003    v 0.6.2
//      - Add comments
//
//  February    2004    v 0.6.3
//      - introduce errors handling in all step.
//
//  April       2004    v 0.6.4
//      - Add package structure
//
//  July        2004    v 0.6.5
//      - Restructuring and finalize

//
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
//


header 
{
    package abtools.GRAMMAR;
}

/**
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/


// Import the necessary classes 
//-----------------------------------------------------------------------------

{

	import java.io.*;

	import antlr.debug.misc.*;
	import antlr.DumpASTVisitor;

// Our Packages
	import abtools.DEBUGGING.*;
    import abtools.ANTLR_TOOLS.*;
}

/**
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

// Define a Parser, calling it BParser
//-----------------------------------------------------------------------------
class BParser extends LExpressionParser;
options 
{
    importVocab                 =   LExpression;
    exportVocab                 =   BLexer;		// Call its vocabulary "B" 

    //tokenVocabulary=B;	    			// Call its vocabulary "B" 
    //vtpLanguage = "exp";

    k                           =   2 ;		// k tokens lookahead


    codeGenMakeSwitchThreshold  =   2;      // Some optimizations
    codeGenBitsetTestThreshold  =   3;

    //defaultErrorHandler = false;          // Don't generate parser error handlers

    buildAST 	                = true;
    ASTLabelType 	            = "MyNode";
} 


// Indtroduce some behaviours....

{
	String module = "B.g";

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
// Unicity of each variable in the list node
	}


}	

// Grammar begin  HERE
// -------------------

/**
 *	La regle de base permettant de realiser le parsing
 **/	

// Root Rule
// Le booleen LoadLinked permet d'indiquer qu'on est authorise 
// ou non a lire les machines abstraites liees a cette machine.
composant [boolean loadLinked] 	:
{
	// We memorise the global decision
	LoadLinked = loadLinked;
}
		  		machine
			|	refinement
			|	implementation       
			|	/* Empty source files are *not* allowed.  */
{
            System.err.println ( "ABParser Warning : Empty source file!" );
            errors.WSyntaxic   ( module, "The file is empty" );
}
    ;

/**
 * THREE type of B composants
 * simple name or with one or more parameters
 **/

// On a ajoute une seconde decalaration de la clause DEFINITION
// car il existe des exemples ou elle se trouve en fin de fichier

machine		:
                "MACHINE"^ 
					paramName
					(	constraints
					 |	mchlink
					 |	sets
					 |	constants
					 |	aconstants
					 |	properties
					 |	variables
					 |	cvariables
					 |	invariant
					 |	assertions
					 |	definitions_mch
					 |	initialisation_mch
					)*
					(	operations_mch  (definitions_mch )? )?
				"END"! 
				EOF!
    ;

refinement	:
                "REFINEMENT"^
					paramName 
					(	refines
					 |	constraints
					 |	reflink
					 |	sets 
					 |	aconstants
					 |	constants
					 |	properties
					 |	variables
					 |	cvariables
					 |	invariant
					 |	assertions
					 |	definitions_ref
					 |	initialisation_ref
                    )*
					(	operations_ref  (definitions_ref )? )?
				"END"!
				EOF!
    ;

implementation	:
		        "IMPLEMENTATION"^
					paramName
					(	refines 
					 |	implink
					 |	values
					 |	sets			// Et oui il y a des ensembles
					 |	constants
					 |	properties
					 |	variables
					 |	cvariables
					 |	invariant
					 |	assertions
					 |	definitions_imp
					 |	initialisation_imp
					)*
					(	operations_imp  (definitions_imp )? )?
				"END"!
				EOF! 	
    ;


// For all Name with parameters
protected
paramName	:
		        aa:B_IDENTIFIER 
{ 
	#aa.memorizeOpname(#aa.getText());
}
				(
					bb:B_LPAREN^
						listIdentifier
{ 
	#bb.memorizeOpname(#aa.getText());
}
					B_RPAREN!
				)?
;

protected
paramRename	:
                nameRenamed 
				(
					B_LPAREN^
						listIdentifier
					B_RPAREN!
				)?
;

protected	
listIdentifier	:
                nameRenamed 
                ( 
                    B_COMMA^ 
                    nameRenamed  
                )*
;

protected
constraints	:
        "CONSTRAINTS"^	
            t1:expression
{
	previous_gop.putC(#t1);
}
    ;

protected
mchlink		:
		        uses
			|	includes
			|	sees
			|	extendeds
			|	promotes
    ;

protected
reflink		:
// pas de clause USES dans les REFINEMENTS d'apres Manuel de REF B
// a verifier
//				uses
//			|
				includes
			|	sees
			|	extendeds
			|	promotes
    ;

protected
implink		:
		        sees
			|	imports
			|	extendeds
			|	promotes
    ;

protected
extendeds	:
		    "EXTENDS"^ 	
                listInstanciation["EXTENDS"]
    ;

protected
uses		:
		    "USES"^
		        listNames["USES"]
    ;

protected
includes	:
		    "INCLUDES"^
                listInstanciation ["INCLUDES"]
    ;

protected
sees		:
		    "SEES"^
		        listNames["SEES"]
    ;


/**
 * We control the clause name for verify if it's an access 
 **/
protected
listNames[String type]	:
		    nameRenamedWithSave[type] 
            (
                B_COMMA^ 
                nameRenamedWithSave[type]
            )*
    ;

// Dans cette regle, nous introduisons la gestion de la table des machines
protected
nameRenamedWithSave[String type]	:
				(B_IDENTIFIER B_POINT) => B_IDENTIFIER (B_POINT^ nameRenamedWithSave[type] )
			|
				t1:B_IDENTIFIER
{
		add_AM((MyNode)#t1,type);
}
    ;

protected
listParamNames	:
		    paramName 	
            (
                B_COMMA^ 
                paramName
            )*
    ;

protected
listInstanciation [String type]:
		    paramRenameValuation[type] 
            (
                B_COMMA^
                paramRenameValuation[type]
            )*	
    ;

protected
paramRenameValuation[String type] :
		    nameRenamedWithSave[type] 
            (
                B_LPAREN^ 
                list_New_Predicate 
                B_RPAREN!
            )* 
    ;

protected
imports		:
		    "IMPORTS"^
                listInstanciation ["IMPORTS"]
    ;

protected
promotes	:
		    "PROMOTES"^
                listNames["PROMOTES"]
    ;

protected
refines		:
		    "REFINES"^ 
                t1:B_IDENTIFIER
{
		add_AM((MyNode)#t1,"REFINES");
}
    ;

// He oui il y a trois valeurs pour la clause CONSTANTS
protected
constants	:
		(
            "CONSTANTS"^
        | 	"CONCRETE_CONSTANTS"^
        |	"VISIBLE_CONSTANTS"^
        )
            listIdentifier
    ;

protected
aconstants	:
		(
            "ABSTRACT_CONSTANTS"^
        | 	"HIDDEN_CONSTANTS"^
        )
            listIdentifier
    ;

protected
sets		:
		    "SETS"^ 
                sets_declaration
    ;

// Extension B', on autorise soit le caractere ; ou le caractere , 
// cela permet de rendre uniforme la notation B
protected
sets_declaration:
        set_declaration 
        ( 
            B_SEMICOLON^ 
            set_declaration
        )*
    ;

protected
set_declaration :
        B_IDENTIFIER 
        (
            B_EQUAL^ 
            set_construction
        )?
    ;

protected
set_construction:
        valuation_set 
        ( 
            (	
                B_MULT^ 
            | 	B_ADD^ 
            | 	B_MINUS^
            )
            valuation_set 
        )*
    ;

protected
valuation_set	:
		        B_CURLYOPEN^ list_couple B_CURLYCLOSE!
			|	is_record
			|	basic_sets
			|	B_IDENTIFIER
    ;



protected
list_couple	:
        couple_parent	
        (
            B_COMMA^ 
            couple_parent 
        )*
    ;

protected
couple_parent	:
        B_LPAREN^ extended_couple B_RPAREN!
    |	couple
    ;

extended_couple :
        a_set_value 
        ( 
            (
                B_MAPLET^ 
            | 	B_COMMA^
            ) 
            a_set_value
        )*
    ;

protected
couple	:
        a_set_value 
        (
            B_MAPLET^ 
            a_set_value
        )*
    ;

protected
a_set_value	:
        B_IDENTIFIER
    |	b:B_MINUS^ 
        // declarations are ambiguous with "- a"

{
	#b.setType(UNARY_MINUS);
}
        B_NUMBER		// Il faut penser au -x
    |	B_NUMBER
    |	"TRUE"^
    |	"FALSE"^ 
    ;



protected
values	:
		"VALUES"^ 
            list_valuation
    ;

protected
list_valuation	:
		set_valuation 
        (
            B_SEMICOLON^ 
            set_valuation
        )*
    ;

protected
set_valuation	:
		B_IDENTIFIER B_EQUAL^ 
            new_set_or_constant_valuation
    ;

// On prend en compte le fait qu'on ait 
//	un ensemble de base
//	un ensemble de valeur
//	un intervalle avec ou sans parenthese		=> (1..5) est surement du B'
protected
new_set_or_constant_valuation	:
        basic_sets
    |	(B_CURLYOPEN^ list_couple) => B_CURLYOPEN^ list_couple B_CURLYCLOSE!

// J'ai ajoute le fait qu'on puisse construire un tableau
    |	(bases B_MULT ) => bases B_MULT^ bases
    |	basic_value ( B_RANGE^ basic_value )?
    ;

protected
set_interval_value:
        B_IDENTIFIER B_EQUAL^ interval_declaration
    ;

protected
interval_declaration:
        basic_value B_RANGE^ basic_value
    ;

protected
set_rename_value:
        B_IDENTIFIER B_EQUAL^ B_IDENTIFIER
    ;

protected
properties	:
        "PROPERTIES"^ 
            t1:expression
{
	previous_gop.putP(#t1);
}
    ;

/** 
 * Declaration of a variable.
 **/
protected
variables	:
        (
            "VARIABLES"^
        |	"ABSTRACT_VARIABLES"^
        |	"VISIBLE_VARIABLES"^
        ) 
        listIdentifier
    ;

protected
invariant	:
        "INVARIANT"^ 
        t1:expression
{
	previous_gop.putI(#t1);	// We memorize the node Invariant for GOP
}
    ;

protected
cvariables	:
        (
            "HIDDEN_VARIABLES"^
        |	"CONCRETE_VARIABLES"^
        )
        listIdentifier
    ;

// Cette regle complementaire est utilisee pour la lectures des fichiers 
// annexes de definitions introduit par STERIA dans l'atelier B
// On ne guarde pas le mot cles DEFINITION car on est deja dans la clause DEFINITION

protected
definitions_mch_bis:
		"DEFINITIONS"! 
            list_def_mch
    ;

protected
definitions_mch	:
		"DEFINITIONS"^ 
            list_def_mch
    ;

protected
list_def_mch	:
		definition_mch 
        (
            c:B_SEMICOLON^
// declarations are ambiguous with "a;b"
{
	#c.setType(LIST_DEF);
} 
            definition_mch
        )*
;

// Attention deux cas
//	- Une definition
//	- un acces a un fichier de definition
//	deux cas:
//		-- " too "	pris en charge 
//		-- < too >	a faire

definition_mch	:
                paramName B_DOUBLE_EQUAL^ formalText_mch
			|	f:B_ASTRING!
    {
                	// create lexer to handle include
                	String name = f.getText();

			try {
				BLexer lexer = new BLexer(new FileInputStream(new File(name)));

				// Pour mettre en place notre definition des noeuds....
				lexer.setTokenObjectClass("MyToken");

				BParser parser = new BParser(lexer);

				// Pour mettre en place notre definition des noeuds....
			      	parser.setASTNodeType(MyNode.class.getName());
			        MyNode.setTokenVocabulary("BTokenTypes");
 
				// On appel la lecture d'un fichier de definition de type MACHINE
				parser.definitions_mch_bis();

				// On recupere l'arbre syntaxique 
				AST aa = parser.getAST();

				// On contruit le nouvel arbre syntaxique
				#definition_mch = (MyNode) #aa;

			}                                   
 			catch (FileNotFoundException fnf) 
			{
        		      	System.err.println("Exception : cannot find file "+name);
				#definition_mch = (MyNode) #f ;
            }
    }
;

// L'ordre suivant est preferable car TOTO == f(x) peut etre soit un predicate soit un func_call (substitution)
// et si on a TOTO = f(x)~ avec en premier la reconnaissance de substitution on a une erreur de parsing 
protected
formalText_mch	:
				expression
{
	## = #( #[EXP_DEF, "EXP_DEF"], ##);
} 
			|	substitution_mch
{
	## = #( #[SUBST_DEF, "SUBST_DEF"], ##);	
} 
//			|	operationMch
;



// Cette regle complementaire est utilisee pour a lectures des fichiers 
// annexes de definitions introduit par STERIA dans l'atelier B
// On ne guarde pas le mot cles DEFINITION car on est deja dans la clause DEFINITION
protected
definitions_ref_bis:
		"DEFINITIONS"! 
            list_def_ref
;

protected
definitions_ref	:
		"DEFINITIONS"^
	        list_def_ref
;

protected
list_def_ref	:
                definition_ref 
				(
					c:B_SEMICOLON^  {#c.setType(LIST_DEF);} 
					definition_ref
				)*
;

// Attention deux cas
//	- Une definition
//	- un acces a un fichier de definition
protected
definition_ref	:
                paramName B_DOUBLE_EQUAL^ formalText_ref
			|	f:B_ASTRING!
    {
                	// create lexer to handle include
                	String name = f.getText();

			try {
				BLexer lexer = new BLexer(new FileInputStream(new File(name)));

				// Pour mettre en place notre definition des noeuds....
				lexer.setTokenObjectClass("MyToken");

				BParser parser = new BParser(lexer);

				// Pour mettre en place notre definition des noeuds....
			      	parser.setASTNodeType(MyNode.class.getName());
			        MyNode.setTokenVocabulary("BTokenTypes");
 
				// On appel la lecture d'un fichier de definition de type MACHINE
				parser.definitions_ref_bis();

				// On recupere l'arbre syntaxique 
				AST aa = parser.getAST();

				// On contruit le nouvel arbre syntaxique
				#definition_ref = (MyNode) #aa;

			}                                   
 			catch (FileNotFoundException fnf) 
			{
                System.err.println("Exception : cannot find file "+name);
				#definition_ref = (MyNode) #f ;
            }
    }
;

protected
formalText_ref	:
                expression
{
	## = #( #[EXP_DEF, "EXP_DEF"], ##);	
} 
			|	substitution_ref
{
   ## = #( #[SUBST_DEF, "SUBST_DEF"], ##);	   
} 
//			|	operationRef
;

// Cette regle complementaire est utilisee pour a lectures des fichiers 
// annexes de definitions introduit par STERIA dans l'atelier B
// On ne guarde pas le mot cles DEFINITION car on est deja dans la clause DEFINITION

protected
definitions_imp_bis:
		"DEFINITIONS"! 
            list_def_imp
;

protected
definitions_imp	:
        "DEFINITIONS"^ 
            list_def_imp
;

protected
list_def_imp	:
                definition_imp 
				(
					c:B_SEMICOLON^  
{
	#c.setType(LIST_DEF);
} 
					definition_imp
				)*
;

// Attention deux cas
//	- Une definition
//	- un acces a un fichier de definition
protected
definition_imp	:
                paramName B_DOUBLE_EQUAL^ formalText_imp
			|	f:B_ASTRING!
    {
                	// create lexer to handle include
                	String name = f.getText();

			try {
				BLexer lexer = new BLexer(new FileInputStream(new File(name)));

				// Pour mettre en place notre definition des noeuds....
				lexer.setTokenObjectClass("MyToken");

				BParser parser = new BParser(lexer);

				// Pour mettre en place notre definition des noeuds....
			      	parser.setASTNodeType(MyNode.class.getName());
			        MyNode.setTokenVocabulary("BTokenTypes");
 
				// On appel la lecture d'un fichier de definition de type MACHINE
				parser.definitions_imp_bis();

				// On recupere l'arbre syntaxique 
				AST aa = parser.getAST();

				// On contruit le nouvel arbre syntaxique
				#definition_imp = (MyNode) #aa;

			}                                   
 			catch (FileNotFoundException fnf) 
			{
                System.err.println("cannot find file "+name);
                #definition_imp = (MyNode) #f ;
            }       
    }
;

protected
formalText_imp	:
            expression
{
	## = #( #[EXP_DEF, "EXP_DEF"], ##);	
} 
    |       substitution_imp
{
    ## = #( #[SUBST_DEF, "SUBST_DEF"], ##);
} 
//			|	operationImp
;

protected
assertions	:
        "ASSERTIONS"^ 
            list_assertions
;

list_assertions	:
		expression 
        (
            B_SEMICOLON^ 
            expression
        )*
;

protected
initialisation_mch:
        "INITIALISATION"^ 
            t1:substitution_mch
{
	previous_gop.putINIT(#t1);	// We memorize the node Invariant for GOP
}
    ;

protected
initialisation_ref:
		"INITIALISATION"^ 
            t1:parallele_ref
{
	previous_gop.putINIT(#t1);	// We memorize the node Invariant for GOP
}
    ;

protected
initialisation_imp:
		"INITIALISATION"^ 
            t1:sequential
{
	previous_gop.putINIT(#t1);	// We memorize the node Invariant for GOP
}
    ;

protected
operations_mch	:
		"OPERATIONS"^ 
            listOperationMch
    ;


protected
listOperationMch:
		operationMch 
        (
            B_SEMICOLON^  
            operationMch
        )*				
    ;

protected
operationMch	:
        operationHeader 
            c:B_EQUAL^ 
// declarations are ambiguous with "a=b"
{
	#c.setType(OP_DEF);
} 
        substitution_mch
    ;

protected
operations_ref	:
		"OPERATIONS"^ 
            listOperationRef
    ;

protected
listOperationRef:
		operationRef 
        (
            B_SEMICOLON^ 
            operationRef
        )*
    ;

protected
operationRef	:
		operationHeader 
        c:B_EQUAL^ 
// declarations are ambiguous with "a=b"
{
	#c.setType(OP_DEF);
} 
        substitution_ref
		;

protected
operations_imp	:
		"OPERATIONS"^ 
            listOperationImp
    ;

protected
listOperationImp:
		operationImp 
        (
            B_SEMICOLON^ 
            operationImp
        )*
    ;

protected
operationImp	:
		operationHeader 
        c:B_EQUAL^ 
// declarations are ambiguous with "a=b"
{
	#c.setType(OP_DEF);
} 
        substitution_imp
    ;

protected
operationHeader :
		        paramName
			|	listIdentifier bb:B_OUT^ pp:paramName 
{
	// Memorization pour introduction dans la table des symboles
	// ce n'est pas simple car les parametres de sortie sont introduit 
	// avant le nom de l'operation
 	#bb.memorizeOpname( #pp.getOpname() ); 
}
    ;

// The Generalised Substitution Language
protected
substitution_mch:
		parallele_mch
    ;

protected
parallele_mch	:
		        subst_mch 
				(	c:B_PARALLEL^ 
// declarations are ambiguous with "a || b" in predicate
{
	#c.setType(PARALLEL);
} 
					subst_mch
				)*
;

protected
subst_mch	:
                identite
			|	substitution_block_mch
			|	substitution_precondition_mch
			|	assert_mch
			|	anif_mch
			|	choice_mch
			|	substitution_unbounded_choice_mch
			|	substitution_selection_mch
			|	let_mch
			|	case_mch
			|	simple_affect_ref
		;

// the Generalised Substitution Language
protected
substitution_ref:
    subst_ref
;

protected
parallele_ref	:
                subst_ref 
				(
					(	c:B_PARALLEL^ 	{#c.setType(PARALLEL  );}  // declarations are ambiguous with "a||b" in predicate
					|	d:B_SEMICOLON^	{#d.setType(SEQUENTIAL);}  // declarations are ambiguous with "a;b" in predicate
					) 
					subst_ref
				)*
;

protected
subst_ref	:
                identite
			|	substitution_block_ref
			|	substitution_precondition_ref
			|	assert_ref
			|	anif_ref
			|	choice_ref
			|	substitution_unbounded_choice_ref
			|	substitution_selection_ref
			|	case_ref
			|	let_ref
			|	simple_affect_ref
			|	var_ref
;

protected
substitution_imp:
    subst_imp
;

protected
sequential	:
    subst_imp 
    (
        d:B_SEMICOLON^ 
// declarations are ambiguous with "a;b" in predicate
{
    #d.setType(SEQUENTIAL);
}
        subst_imp
    )*
;	

protected
subst_imp	:
                identite
			|	substitution_block_imp
			|	assert_imp
			|	anif_imp
			|	case_imp
			|	var_imp
			|	while_loop
			|	simple_affect
		;

protected
identite	:
    "skip"^
;

protected
substitution_block_mch	:
    "BEGIN"^
        substitution_mch
    "END"!
;

protected
substitution_block_ref	:
    "BEGIN"^
        parallele_ref
    "END"!
;

protected
substitution_block_imp	:
    "BEGIN"^
        sequential
    "END"!
;

protected
substitution_precondition_mch	:
    "PRE"^
        expression
    "THEN"!
        substitution_mch
    "END"!
;

protected
substitution_precondition_ref	:
    "PRE"^
        expression
    "THEN"!
        parallele_ref
    "END"!
;

protected
assert_mch	:
	"ASSERT"^ 
        expression
    "THEN"! 
        substitution_mch 
    "END"!
;

protected
assert_ref	:
	"ASSERT"^ 
        expression
    "THEN"! 
        parallele_ref 
    "END"!
;

protected
assert_imp	:
	"ASSERT"^ 
        expression
    "THEN"! 
        sequential 
    "END"!
;

protected
anif_mch	:
	"IF"^ 
        expression
    then_branch_mch 
    (elsif_branch_mch)*
    (e_branch_mch)?
    "END"!
;

protected
then_branch_mch	:
    "THEN"^ 
        substitution_mch 
;

protected
elsif_branch_mch:	
    "ELSIF"^ 
        expression 
    "THEN"! 
    substitution_mch
;

protected
anif_ref	:
	"IF"^ expression
        then_branch_ref
        (elsif_branch_ref)*
        (e_branch_ref)?
    "END"!
;

protected
then_branch_ref	:
    "THEN"^
        parallele_ref
		;

protected
elsif_branch_ref:
                "ELSIF"^ 
					expression  
				"THEN"! 
					parallele_ref
		;

protected
anif_imp	:
                "IF"^ expression
				then_branch_imp
				(elsif_branch_imp)*
				(e_branch_imp)?
				"END"!
		;

protected
then_branch_imp	:
    "THEN"^ 
        sequential 
;

protected
elsif_branch_imp:
    "ELSIF"^ 
        expression 
    "THEN"! 
        sequential 
;

protected
choice_mch	:
    "CHOICE"^ 
        list_or_mch 
    "END"!
;

protected
list_or_mch	:
    substitution_mch  
    (
        "OR"^ 
        substitution_mch
    )*
;

protected
choice_ref	:
    "CHOICE"^ 
        list_or_ref
    "END"!
;

protected
list_or_ref	:
    parallele_ref 
    (
        "OR"^ 
        parallele_ref
    )*
;

protected
case_mch	:
                "CASE"^	predicate "OF"!
					branche_either_mch
					(branche_or_mch)*
					(branche_else_mch)?
				"END"!
				"END"!
;

branche_either_mch:
    "EITHER"^
 	    predicate
 	"THEN"!
        substitution_mch 
;

branche_or_mch	:
    "OR"^
        predicate
 	"THEN"!
        substitution_mch
;

branche_else_mch:
    "ELSE"^
        substitution_mch
;

protected
case_ref	:
    "CASE"^	
        predicate 
    "OF"!
        branche_either_ref
        (branche_or_ref)*
        (branche_else_ref)?
        "END"!
    "END"!
;

protected
branche_either_ref:
    "EITHER"^
 	    predicate
 	"THEN"!
	    parallele_ref
;

protected
branche_or_ref	:
    "OR"^
        predicate
 	"THEN"!
        parallele_ref
;

protected
branche_else_ref:
    "ELSE"^
        parallele_ref
;

protected
case_imp	:
    "CASE"^	
        predicate 
    "OF"!
        branche_either_imp
        (branche_or_imp)*
        (branche_else_imp)?
        "END"!
    "END"!
;

protected
branche_either_imp:
    "EITHER"^
 	    predicate
 	"THEN"!
	    sequential
;

protected
branche_or_imp	:
    "OR"^
        predicate
 	"THEN"!
        sequential
;

protected
branche_else_imp:
    "ELSE"^
        sequential
;

protected
substitution_unbounded_choice_mch		:
    "ANY"^ 
        listIdentifier 
    "WHERE"! 
        expression 
    "THEN"!  
        substitution_mch
    "END"!
;

protected
substitution_unbounded_choice_ref:
    "ANY"^ 
        listIdentifier 
    "WHERE"! 
        expression
    "THEN"!  
        parallele_ref
    "END"!
;

protected
substitution_selection_mch:	
    "SELECT"^ 
        expression
    "THEN"!
        substitution_mch
        (when_branch_mch )*
        (e_branch_mch)?
    "END"!
;

protected
when_branch_mch:
    "WHEN"^ 
        expression 
    "THEN"! 
        substitution_mch
;

protected
e_branch_mch	:
    "ELSE"^ 
        substitution_mch
;

protected
substitution_selection_ref:	
    "SELECT"^ 
        expression
    "THEN"!
        parallele_ref
        (when_branch_ref)*
        (e_branch_ref)?
    "END"!
;

protected
when_branch_ref	:
    "WHEN"^ 
        expression 
    "THEN"! 
        parallele_ref
;

protected
e_branch_ref	:
    "ELSE"^ 
        parallele_ref
;

protected
e_branch_imp	:
    "ELSE"^ 
        sequential
;

protected
let_ref		:
    "LET"^
        list_identifier 
    "BE"!
        list_equal 
    "IN"!
        parallele_ref
    "END"!
;

protected
let_mch		:
    "LET"^
        list_identifier 
    "BE"!
        list_equal 
    "IN"!
        substitution_mch
    "END"!
;

protected
variant_or_no	:
    "VARIANT"^ 	    
        predicate 	
    "INVARIANT"^
 	    expression
|	"INVARIANT"^
 	    expression
 	"VARIANT"^
  	    predicate 
;

protected
while_loop	:
    "WHILE"^	
        predicate
    "DO"!
        sequential
        variant_or_no
    "END"!
;

protected
list_equal	:
    an_equal 
    (
        B_AND^ 
        an_equal
    )*
;

protected
an_equal	:
    B_IDENTIFIER
        B_EQUAL^ 
    predicate
		;

// afin de prendre en compte 
//	soit f (x,y,z)
//	soit f(x) [z]
//	soit f(x)~
//	soit f(x)~[z]
//	soit f~(xx)
protected
func_call	: 		nameRenameDecoratedInvertedParamInverted 
				(
					c:B_BRACKOPEN^ 
// declarations are ambiguous with "[b]" in sequence definition
{
	#c.setType(APPLY_TO);
} 
						expression
					B_BRACKCLOSE!
				)?
		;


protected
nameRenameDecoratedInvertedParamInverted:
				nameRenameDecoratedInvertedParam (B_TILDE^)?
		;

protected
nameRenameDecoratedInvertedParam: 
				nameRenameDecoratedInverted 
				(	B_LPAREN^ 
						list_New_Predicate 
					B_RPAREN!
				)* 
		;

protected
nameRenameDecoratedInverted:	nameRenamedDecorated (B_TILDE^)?
		;


// il peut y avoir d'autre parametre 
// parse the formal parameter declarations.
protected
applyto		:		B_BRACKOPEN^ predicate B_BRACKCLOSE!
		;


// A (possibly-qualified) B identifier.  
// We start with the first B_IDENTIFIER 
// and expand its name by adding dots and following B_IDENTIFIER

// Dans cette regle, nous introduisons la gestion de la table des symboles 
protected
nameRenamed	:
    B_IDENTIFIER 
    (
        B_POINT^ 
        B_IDENTIFIER
    )*
;

protected
nameRenamedDecorated:
    nameRenamed 
    (
        B_CPRED^
    )?
;

protected
a_func_call_quoted:
    a_func_call 
    (
        B_QUOTEIDENT^ 
        a_func_call
    )*		// D'apres STERIA ce serait un identificateur
//{
// 	## = #( #[A_FUNC_CALL, "a_func_call"], ##);
//}
    ;

protected
a_func_call	:
                nameRenamed 
				(	c:B_LPAREN^ 
// parse the formal parameter declarations.
{
	#c.setType(FUNC_CALL_PARAM);
} 
						listPredicate 
					B_RPAREN! 
				)*
		;

protected
list_func_call	:
    a_func_call_quoted 
    (
        B_COMMA^ 
        a_func_call_quoted
    )*
;

// Deux cas 
//	soit 	a,b,c := f(), g(), h()
//	soit	a,b,c <-- f(x)
//	soit	a'b
// il y avait list predicate et comme predicate contient l'operateur , ce n'est plus la peine ...
protected
simple_affect	:		
        (list_func_call B_SIMPLESUBST) 	=> l1:list_func_call 	B_SIMPLESUBST^ 	predicate
{
	RU1(#l1);
}
    |	(list_func_call B_OUT) 		=> list_func_call	B_OUT^	 	func_call
    |	a_func_call_quoted
    ;

// Quatre cas 
//	soit 	a,b,c := f(), g(), h()
//	soit	a,b,c <-- f(x)
//	soit	a,b,c :( P )
//	soit	a,b,c :: P
//	soit	a'b'c
protected
simple_affect_ref:
		(list_func_call B_SIMPLESUBST) 	=> l1:list_func_call 	B_SIMPLESUBST^ 			predicate 
{
	RU1(#l1);
}
	|	(list_func_call B_OUT) 		=> list_func_call	B_OUT^	 			func_call
	|	(list_func_call B_INSET) 	=> l3:list_func_call	d:B_INSET^ {#d.setType(INSET);}	B_LPAREN! expression  B_RPAREN!
{
	RU1(#l3);
}
//	|	(list_func_call B_BECOME) 	=> list_func_call	B_BECOME			expression  B_RPAREN!
	|	(list_func_call B_BECOME_ELEM)	=> l4:list_func_call	B_BECOME_ELEM^ 			expression
{
	RU1(#l4);
}
	|	a_func_call_quoted
		;

// extension B'
// 	VAR x,y,z IN ...
//	VAR x:P, y:Q, z:R IN ...

protected
var_ref		:
		"VAR"^
            listIdentifier
        "IN"!
            parallele_ref
        "END"!
		;

protected
var_imp		:
		"VAR"^
            listIdentifier
        "IN"!
            sequential
        "END"!
		;

/**
 *
 * Attention a ne pas mettre n'importe quoi ....
 *	- ne pas oublie que ca peut etre un autre record (01/2001)
 *
 * On change le : en SELECTOR pour retirer les conflits dans les treewalker
 **/
protected
a_record	:
        (B_IDENTIFIER B_INSET^) => B_IDENTIFIER a:B_INSET^ {#a.setType(B_SELECTOR);} cfunctional_set
    |	cfunctional_set
    |	is_struct
    ;




// Some usefull list of specific objects

/**
 * Is_rec 	is applicable for no typing predicate
 * Is_record    is applicable for    typing predicate (expression)
 **/
protected
is_struct	:
		        "struct"^ B_LPAREN! listRecord B_RPAREN!
    ;

protected
is_rec		:
		        "rec"^    B_LPAREN! listRecord B_RPAREN!
    ;

protected
is_record	:
        is_rec
    |	is_struct
    ;

protected
listRecord	:
        a_record 
        (
            B_COMMA^ 
            a_record
        )*
    ;


protected
list_identifier	:
 		B_IDENTIFIER  
        (
            B_COMMA^ 
            B_IDENTIFIER 
        )*
    ;

protected
listPredicate:
		predicate 
        ( 
            B_COMMA^ 
            predicate 
        )*
    ;

protected
list_New_Predicate:	
        new_predicate
        (
            B_COMMA^ 
            new_predicate
        )*
    ;

protected
new_predicate:
        expression
        (
            (
                B_SEMICOLON^
            |	B_PARALLEL^
            ) 
            predicate
        )* 
    ;







// Expressions OR Predicate
//
// Note that most of these expressions follow the pattern
//   thisLevelExpression : nextHigherPrecedenceExpression (OPERATOR nextHigherPrecedenceExpression)*
// which is a standard recursive definition for a parsing an expression.
//
//
//	A COMPLETER
//
// The operators in B have the following precedences:
// (Sees the Reference Manual of Steria Mediterrane)
//
//    highest (250)  ! # % '
//	      (230)  ~
//	      (220)  .
//	      (210)  - unary
//            (200)  **
//            (190)  * / mod 
//            (180)  + -
//	      (170)  ..
//            (160)  -> /: /= /\  /|\  < <+  <<| <= <| > >< >= \/ \|/ ^ |-> |> |>> 
//            (125)  +-> +->> --> -->> <-> >+> >-> >+>> >->> 
// * 	      (115)  ,
// * 	      (110)  /<:  /<<: <: <<: 
// *          ( 60)  : <=> = 
// *          ( 40)  & or
// *          ( 30)  =>
//            ( 20)  ; || 
//    lowest  ( 10)  | 
//
//
// 
// Note that the above precedence levels map to the rules below...
//
// Once you have a precedence chart, writing the appropriate rules as below
// is usually very straightfoward


// PREDICATE => No typing
predicate	:
		        clogical_1 		
				( 	B_IMPLIES^
					clogical_1
				)*
    ;

protected
clogical_1	:
		        clogical_2 
				( 
					(	"or"^  
					| 	B_AND^ 
					)
			 		clogical_2
				)*
    ;

// On inhibe juste le typing
protected
clogical_2	:
		        csubset_description
			 	( 
					( 	B_EQUIV^ 
				    	|	B_EQUAL^  
					) 
					csubset_description
				)*
    ;

protected
csubset_description:
		        cextended_pair
				(
					( 
						B_SUBSET^
					|	B_NOTSUBSET^
					|	B_STRICTSUBSET^
					|	B_NOTSTRICTSBSET^
					)
					carithmetic_3
				)*
    ;

// declarations are ambiguous with "a,b" in predicate list
protected
cextended_pair	:
		        carithmetic_3	
				( 
					a:B_COMMA^ 
{
	#a.setType(LIST_VAR);
}
					carithmetic_3 
				)*
;

protected
carithmetic_3	:
                csequence_description
				(
					(
						B_LESS^
					|	B_GREATER^
					|	B_NOTEQUAL^
					|	B_LESSTHANEQUAL^
					|	B_GREATERTHANEQUAL^
					) 
					csequence_description
				)*
;

protected
csequence_description:
                cset_description 
				(
					(	B_CONCATSEQ^
					|	B_PREAPPSEQ^
					|	B_APPSEQ^
					|	B_PREFIXSEQ^
					|	B_SUFFIXSEQ^
					) 
					cset_description
				)*
;


//	Afin de traiter le cas particulier de bool(xx:INT) qui 
//	n'est pas permis pour f(x+1)
//	On a une expression dans bool(E) car il peut y avoir l'appartenance
protected
cset_description :
                "bool"^ B_LPAREN! expression B_RPAREN!
			|	cfunctional_set
;

protected
cfunctional_set	:
                cfunctional_const_set 
				(
					(	B_RELATION^
					|	B_PARTIAL^
					|	B_TOTAL^
					|	B_PARTIAL_INJECT^
					|	B_TOTAL_INJECT^
					|	B_PARTIAL_SURJECT^
					|	B_TOTAL_SURJECT^
					|	B_BIJECTION^
					)
		   			cfunctional_const_set
				)*
;

protected
cfunctional_const_set:
                cset_constructors     
				(
					(	B_DOMAINRESTRICT^
					|	B_RANGERESTRICT^
					|	B_DOMAINSUBSTRACT^
					|	B_RANGESUBSTRACT^
					|	B_OVERRIDEFORWARD^
					|	B_OVERRIDEBACKWARD^
					|	B_RELPROD^
					) 
					cset_constructors
				)*
;

protected
cset_constructors:
                cpaire 
				(
					(	B_UNION^
					|	B_INTER^
					)
					cpaire
				)*
;

protected
cpaire		:
                carithmetic_0	( B_MAPLET^ carithmetic_0)*
;

protected
carithmetic_0	:
                carithmetic_1 	( ( B_POWER^ |B_MULT^)		carithmetic_1)*	
;

protected
carithmetic_1	:
                carithmetic_2 	( (B_DIV^ | "mod"^) 		carithmetic_2)*
;

protected
carithmetic_2	:
                cbases 	( (B_ADD^ | B_MINUS^) 			cbases)*
;

// Dans la regle suivante on remplace <t,u> par [t,u]
protected
cbases		:
                B_SEQEMPTY
			|	B_BRACKOPEN^ 	listPredicate B_BRACKCLOSE!
			|	c:B_LESS^
// declarations are ambiguous with "<" in predicate
       
                    {#c.setType(B_BRACKOPEN);}	listPredicate 
                B_GREATER!
			|	basic_sets
			|	cbasic_value (B_RANGE^ carithmetic_0)?		// Il y avait predicate
			|	B_EMPTYSET
			|	B_CURLYOPEN^ cvalue_set B_CURLYCLOSE!
			|	quantification
			|	q_lambda
;

// Dans un ensemble il peut y avoir 
protected
cvalue_set	:
                (list_var B_SUCH) 	=> list_var 	 B_SUCH^  expression
            |	    			       predicate 	(B_COMMA^ predicate)*
;

// Dans la egle on renomme +aa en unary_add aa idem avec -
protected
cbasic_value	:
                a:B_ADD^
   // declarations are ambiguous with "a+b"
                    {#a.setType(UNARY_ADD);} 	cunary_basic_value_inverted
			|	b:B_MINUS^ 
// declarations are ambiguous with "a-b"
                    {#b.setType(UNARY_MINUS);} 	cunary_basic_value_inverted
			|						                    cunary_basic_value_inverted
			|	B_ASTRING
			|	is_rec
			|	"TRUE"^ 
			|	"FALSE"^
;

// On a eu un cas ff~(..)~[ .. ]~
protected
cunary_basic_value_inverted:
	            cunary_basic_value (B_TILDE^)?
;

protected
cunary_basic_value:
                predInvertedParamInvertedQuoted 
				(	c:B_BRACKOPEN^ 
// declarations are ambiguous with "[a]" in sequence definition
                        {#c.setType(APPLY_TO);}  
						predicate 
					B_BRACKCLOSE!
				)?
			|	B_NUMBER
;

// Attention on en fait peut etre beaucoup
//		( ....)' (.....)
protected
predInvertedParamInvertedQuoted:
				predInvertedParamInverted 
				(
					B_QUOTEIDENT^ predInvertedParamInverted
				)*
;

protected
predInvertedParamInverted:	
        predInvertedParam (B_TILDE^)?
		;

protected
predInvertedParam:		
        predParentInverted (B_LPAREN^ list_New_Predicate B_RPAREN!)*
		;

// For all functor who are reserved word in B grammar.
// in some case I can write ran(f) or ran f
protected
predParentInverted:	
                    r:"ran"^ {#r.setType(B_RAN);}  	pred_parent (B_TILDE^)? 
				|   n:"not"^ {#n.setType(B_NOT);}  	pred_parent (B_TILDE^)?
				|   d:"dom"^ {#d.setType(B_DOM);}  	pred_parent (B_TILDE^)?
                |   				                pred_parent (B_TILDE^)?
						 
;

protected
pred_parent	:
                c:B_LPAREN^ {#c.setType(PARENT);}
                    pred_func_composition
				B_RPAREN!
			|	nameRenamedDecorated 
;

protected
pred_func_composition:
                predicate 
				( 
					(	B_SEMICOLON^ 
					| 	B_PARALLEL^
// Il y avait ca juste pour les predicats si pb il faudra verifier pour expression
//					|	B_COMMA^
					) 
					predicate
				)* 
;

//
// Expression with typing 
//

expression			
    options {defaultErrorHandler = true;} 			// let ANTLR handle errors
:
                logical_1 		(B_IMPLIES^		logical_1)*
		;

protected
logical_1	:
                logical_2 		(("or"^ | B_AND^) 	logical_2)*
		;

logical_2	:		subset_description
				( ( 	B_EQUIV^ 
				    |	B_EQUAL^  
				    |	B_INSET^	// Il faut pouvoir prendre en compte f(xx) : T
				  )   
				  subset_description
				)*
		;

protected
subset_description:
                extended_pair
				(
					( 	B_SUBSET^
					|	B_NOTSUBSET^
					|	B_STRICTSUBSET^
					|	B_NOTSTRICTSBSET^
					)
					arithmetic_3
				)*
		;

protected
extended_pair	:
                arithmetic_3
				( 
					a:B_COMMA^ 
{
	#a.setType(LIST_VAR);
}	
					arithmetic_3
				)*
		;



arithmetic_3	:
                sequence_description
				( 
					(	B_NOTINSET^
					|	B_LESS^
					|	B_GREATER^
					|	B_NOTEQUAL^
					|	B_LESSTHANEQUAL^
					|	B_GREATERTHANEQUAL^
					)
					sequence_description
				)*
		;

sequence_description:		set_description 
				(
					(	B_CONCATSEQ^
					|	B_PREAPPSEQ^
					|	B_APPSEQ^
					|	B_PREFIXSEQ^
					|	B_SUFFIXSEQ^
					)
				 	set_description
				)*
		;


set_description :
                "bool"^ B_LPAREN! expression B_RPAREN!
							//	Afin de traiter le cas particulier de bool(xx:INT) qui 
							//	n'est pas permis pour f(x+1)
			|
				functional_set
		;

functional_set	:
                functional_const_set 
				( 
					(
						B_RELATION^
					|	B_PARTIAL^
					|	B_TOTAL^
					|	B_PARTIAL_INJECT^
					|	B_TOTAL_INJECT^
					|	B_PARTIAL_SURJECT^
					|	B_TOTAL_SURJECT^
					|	B_BIJECTION^
					)
					functional_const_set
				)*
;

functional_const_set:
                basic_constructors 
				(	
					(	B_DOMAINRESTRICT^
					|	B_RANGERESTRICT^
					|	B_DOMAINSUBSTRACT^
					|	B_RANGESUBSTRACT^
					|	B_OVERRIDEFORWARD^
					|	B_OVERRIDEBACKWARD^
					|	B_RELPROD^
					)
					basic_constructors
				)*
;

protected
basic_constructors:
                new_couple 
				(
					(	B_UNION^
					|	B_INTER^
					)
					new_couple
				)*
;

protected
new_couple	:
                arithmetic_0
	            (
                    B_MAPLET^
                    arithmetic_0
                )*
;

arithmetic_0	:		arithmetic_1 	( (B_POWER^ | B_MULT^)			arithmetic_1)*	
		;

arithmetic_1	:		arithmetic_2 	( (B_DIV^   | "mod"^)   		arithmetic_2)*
		;

arithmetic_2	:		bases	 	( (B_ADD^   | B_MINUS^) 		bases)*
		;

protected
bases		:
                basic_sets
			|	basic_value 				(B_RANGE^ 	arithmetic_0)?
			|	B_SEQEMPTY
			|	B_BRACKOPEN^ 				listPredicate 	B_BRACKCLOSE!
			|	c:B_LESS^ {#c.setType(B_BRACKOPEN);}	listPredicate 	B_GREATER!
			|	B_EMPTYSET
			|	B_CURLYOPEN^ 				value_set 	B_CURLYCLOSE!
			|	quantification
			|	q_lambda
		;

// Dans un ensemble il peut y avoir 
// Decembre 2000, un seul B_SUCH
protected
value_set	:
            (list_var B_SUCH) 	=> list_var 	(B_SUCH^  expression)
    |	            			   predicate 	(B_COMMA^ predicate)*
		;

protected
basic_value	:
                a:B_ADD^   {#a.setType(UNARY_ADD);} 	unary_basic_value_inverted
			|	b:B_MINUS^ {#b.setType(UNARY_MINUS);} 	unary_basic_value_inverted
			|						unary_basic_value_inverted
			|	B_ASTRING
			|	is_record
			|	"TRUE"^ 
			|	"FALSE"^
		;


// On a eu un cas ff~(..)~[ .. ]~
protected
unary_basic_value_inverted:	unary_basic_value (B_TILDE^)?
			;

protected
unary_basic_value:
                expInvertedParamInvertedQuoted 
				(	c:B_BRACKOPEN^
{
	#c.setType(APPLY_TO);
} 
						predicate 
				   	B_BRACKCLOSE!
				)?
			|	B_NUMBER
		;

protected
expInvertedParamInvertedQuoted:	
                expInvertedParamInverted 
				(
                    B_QUOTEIDENT^ expInvertedParamInverted
				)*
				// Attention on en fait peut etre beaucoup
				//			( ....)' (.....)
		;

protected
expInvertedParamInverted:	expInvertedParam (B_TILDE^)?
		;

protected
expInvertedParam:
                expParentInverted 
				(
					B_LPAREN^ 
						list_New_Predicate 
					B_RPAREN!
				)*
		;

protected
expParentInverted	:
                    r:"ran"^ {#r.setType(B_RAN);} 	expression_parent (B_TILDE^)?
				| 	n:"not"^ {#n.setType(B_NOT);} 	expression_parent (B_TILDE^)?
				|	d:"dom"^ {#d.setType(B_DOM);} 	expression_parent (B_TILDE^)?
				|					                expression_parent (B_TILDE^)?
		;

protected
expression_parent:
                c:B_LPAREN^ 
{
	#c.setType(PARENT);
}
					expression_func_composition
				B_RPAREN!
			|	nameRenamedDecorated 
		;

protected
expression_func_composition:
                expression 
				( 
					(
						B_SEMICOLON^ 
					| 	B_PARALLEL^
					) 
					expression
				)* 
		;

// The primitive types.
protected
basic_sets	:
		        "INT"
			|	"INT1"
			|	"INTEGER"
			|	"INTEGER1"
			|	"BOOL"
			|	"NAT"
			|	"NAT1"
			|	"NATURAL"
			|	"NATURAL1"
			|	"STRING"
		;
// Il faut absorber toutes les parentheses
protected
quantification	:		
                (B_FORALL^ | B_EXISTS^)
			(
				(B_LPAREN B_LPAREN B_IDENTIFIER B_COMMA) =>
					(B_LPAREN! q_quantification B_RPAREN!)
			|	(B_LPAREN B_IDENTIFIER B_COMMA) =>
					(q_quantification)
			|	(B_LPAREN B_IDENTIFIER B_POINT) =>
					(B_LPAREN! q_quantification B_RPAREN!)
			|	(B_LPAREN B_LPAREN B_IDENTIFIER B_RPAREN) =>
					(B_LPAREN! q_quantification B_RPAREN!)	
			|	(B_LPAREN B_IDENTIFIER B_RPAREN) =>
					(q_quantification)	
			|	(B_IDENTIFIER) =>
					q_quantification
			)
		;

protected
q_quantification:
                list_var 
				B_POINT!
				B_LPAREN! 
					expression 
				B_RPAREN!
		;

// Attention il peut y avoir des parentheses
// Mais on les gardes pas

// Il y a de nombreux cas posant des pb d'ambiguite
//
protected
q_lambda	:	(	B_LAMBDA^
			|	"PI"^
			|	"SIGMA"^
			|	"UNION"^
			|	"INTER"^
			)	
			(
				(B_LPAREN B_LPAREN B_IDENTIFIER B_COMMA)  =>	(B_LPAREN! q_operande B_RPAREN!)
			|	(B_LPAREN B_IDENTIFIER B_COMMA)           =>	(q_operande)
			|	(B_LPAREN B_IDENTIFIER B_POINT)           =>	(B_LPAREN! q_operande B_RPAREN!)
			|	(B_LPAREN B_LPAREN B_IDENTIFIER B_RPAREN) =>	(B_LPAREN! q_operande B_RPAREN!)	
			|	(B_LPAREN B_IDENTIFIER B_RPAREN)          =>	(q_operande)	
			|	(B_IDENTIFIER)                            =>	(q_operande)
			)
		;


// ATTENTION
// A verifier plus tard si on a predicate ou expression

protected
q_operande	:
                list_var
				B_POINT!
				B_LPAREN!
					expression
				B_SUCH^
					expression
				B_RPAREN!
		;



protected
list_var	:
	 	(B_LPAREN) =>	B_LPAREN^   list_identifier B_RPAREN!
    |                               list_identifier 
		;

// Somes imaginaries tokens for conflict
dummy 		:
        UNARY_ADD
    |	UNARY_MINUS
        
    |	APPLY_TO
    |	B_SELECTOR
    |	LIST_VAR
    |	PARENT
        
    |	B_NOT
    |	B_DOM
    |	B_RAN

    |   PARALLEL
    |   OP_DEF
    |   INSET
    |   FUNC_CALL_PARAM
    |   SEQUENTIAL
    |   EXP_DEF
    |   LIST_DEF
    |   SUBST_DEF
    ;

// My B lexer
//--------------


// Import the necessary classes 
//-----------------------------------------------------------------------------

{
	import java.io.*;

	import antlr.debug.misc.*;
	import antlr.DumpASTVisitor;

// Our Packages
	import abtools.DEBUGGING.*;
    import abtools.ANTLR_TOOLS.*;
}
class BLexer extends LExpressionLexer;
options 
{
    importVocab             =   BLexer;
    exportVocab		        =   B	   ;            

	caseSensitive		    =	true	;		    // In B, the case is signifiant
	caseSensitiveLiterals	=	true	;		    // In B, the case is signifiant

   //charVocabulary          = '\0' .. '\u00FF';
	charVocabulary          = '\u0003' .. '\uFFFF';

	testLiterals	    	=	true	;		    // automatically test for literals
    k			            =	10	;               // k characters of lookahead
}

// Introduce some behaviours....

{
 

	protected int 	  tokcolumn   		= 1 ;
	protected int 	  column 	    	= 1 ;
  	protected int 	  tokenNumber  		= 0;
  	protected boolean countingTokens 	= true;


	public void consume() 
	throws CharStreamException { 
	  try {      // for error handling

		if (inputState.guessing > 0)
		{
		 if (text.length() == 0)
		 {	// remenber token start column
			tokcolumn = column;
			System.err.println("Column "+tokcolumn); 
		 }

		 if (LA(1)=='\n') 
			{column = 1;}
		 else
			{column++ ;}
		}
		super.consume();
	   }
	   catch (CharStreamException ignore) 
	   {
	   }
	}

	protected Token makeToken(int t)
	{   
		if ( t != Token.SKIP && countingTokens) 
		{
        		tokenNumber++;
    		}
		MyToken tok = (MyToken) super.makeToken(t);
		tok.setColumn(tokcolumn);
    		tok.setTokenNumber(tokenNumber);
		return tok;
	}
}

// TOTO : "TAMEREFAITDUVELO";
//B_MACHINE 		: "MACHINE"		;
//B_REFINEMENT		: "REFINEMENT"		;
//B_IMPLEMENTATION	: "IMPLEMENTATION"	;
//B_BEGIN			: "BEGIN"		;
//B_END			    : "END" 		;

B_LPAREN		    : '('			;
B_COMMA			    : ','			;
B_RPAREN		    : ')'			;

//B_CONSTRAINTS		: "CONSTRAINTS"	;

//B_EXTEND		    : "EXTENDS"		;
//B_USES		    : "USES"		;
//B_INCLUDES		: "INCLUDES"	;
//B_PROMOTES		: "PROMOTES"	;
//B_SEES		    : "SEES"		;
//B_IMPORTS		    : "IMPORTS"		;

//B_REFINES	    	: "REFINES"		;

//B_CONSTANTS		: "CONSTANTS"		| "CONCRETE_CONSTANTS"	| "VISIBLE_CONSTANTS" ;
//B_ACONSTANTS		: "ABSTRACT_CONSTANTS"	| "HIDDEN_ONSTANTS"	;
//B_SETS		    : "SETS"		;
//B_VALUES	    	: "VALUES"		;

//B_PROPERTIES		: "PROPERTIES"		;
//B_VARIABLES		: "VARIABLES"		
//                  | "ABSTRACT_VARIABLES"	
//                  | "VISIBLE_VARIABLES";

//B_CVARIABLES		: "CONCRETE_VARIABLES"	| "HIDDEN_VARIABLES"	;
//B_INVARIANT		: "INVARIANT"		;
//B_VARIANT		    : "VARIANT"	    	;
//B_INITIALISATION	: "INITIALISATION"	;
//B_ASSERTIONS		: "ASSERTIONS"		;
//B_DEFINITIONS		: "DEFINITIONS"		;
//B_OPERATIONS		: "OPERATIONS"		;

//B_SKIP		    : "skip"		;
//B_PRE			    : "PRE"			;
//B_ASSERT		    : "ASSERT"		;
//B_THEN		    : "THEN"		;
//B_IF			    : "IF"			;
//B_ELSE		    : "ELSE"		;
//B_ELSIF	    	: "ELSIF"		;
//B_CHOICE		    : "CHOICE"		;
//B_OR			    : "OR"			;
//B_ANY			    : "ANY"			;
//B_WHERE		    : "WHERE"		;
//B_SELECT		    : "SELECT"		;
//B_WHEN		    : "WHEN"		;
//B_LET			    : "LET"			;
//B_BE			    : "BE"			;
//B_IN			    : "IN"			;
//B_VAR			    : "VAR"			;


// B_INT		    : "INT"			;
// B_INT1		    : "INT1"		;
// B_INTEGER		: "INTEGER"		;
// B_INTEGER1		: "INTEGER1"	;
// B_BOOL		    : "BOOL"		;
// B_NAT		    : "NAT"			;
// B_NAT1		    : "NAT1"		;
// B_NATURAL		: "NATURAL"		;
// B_NATURAL1		: "NATURAL1"	;

//B_CHAR		    : "CHAR"		;
//B_STRING		    : "STRING"		;

//B_FBOOL		    : "bool"		;

B_PARALLEL 		    : "||" 			;

B_DOUBLE_EQUAL 	    : "==" 			;


B_MINUS 		    : '-' 			;
B_ADD 			    : '+' 			;

B_POWER 		    : "**" 			;
B_MULT 			    : '*' 			;
B_DIV 	    		: '/' 			;


// //B_NOT			    : "not"			;
B_AND 	    		: '&' 			; 
// //B_or			    : "or"			;


B_dollars   		: '$' 			;
B_OUT 	    		: "<--" 		; 
B_garde     		: "==>" 		;


B_SEMICOLON     	: ';' 			;

B_BECOME_ELEM   	: "::"  		;
B_SIMPLESUBST   	: ":=" 			;

B_IMPLIES 	    	: "=>" 			;
B_EQUIV 	    	: "<=>" 		;

B_INSET 	    	: ':' 			;
B_NOTINSET 	    	: "/:" 			;
B_SUBSET 	    	: "<:" 			;
B_NOTSUBSET 	    : "/<:" 		;
B_STRICTSUBSET	    : "<<:" 		;
B_NOTSTRICTSBSET    : "/<<:" 		;

B_EMPTYSET 		    : "{}" 			;

B_CURLYOPEN 	    : '{' 			;
B_CURLYCLOSE 	    : '}' 			;

B_EQUAL 		    : '=' 			;
B_LESS 			    : '<' 			;
B_GREATER 		    : '>' 			;
B_NOTEQUAL 		    : "/=" 			;
B_LESSTHANEQUAL 	: "<=" 			;
B_GREATERTHANEQUAL 	: ">=" 			;

B_PARTIAL 		    : "+->" 		;
B_RELATION 		    : "<->" 		;
B_TOTAL 		    : "-->" 		;
B_PARTIAL_INJECT 	: ">+>" 		;
B_TOTAL_INJECT 		: ">->" 		;
B_PARTIAL_SURJECT 	: "+->>" 		;
B_TOTAL_SURJECT 	: "-->>" 		;
B_BIJECTION 		: ">->>" 		;
B_TILDE 		    : '~' 			;

B_BRACKOPEN 		: '[' 			;
B_BRACKCLOSE 		: ']' 			;

B_QUOTEIDENT 		: "'" 			;

B_MAPLET 		    : "|->" 		;

B_DOMAINRESTRICT 	: "<|" 			;
B_RANGERESTRICT 	: "|>" 			;
B_DOMAINSUBSTRACT 	:"<<|" 			;
B_RANGESUBSTRACT 	: "|>>" 		;
B_OVERRIDEFORWARD 	: "<+" 			;
B_OVERRIDEBACKWARD 	: "+>" 			;
B_RELPROD 		    : "><"  		;


B_CONCATSEQ 		: '^' 			;
B_PREAPPSEQ 		: "->" 			;
B_APPSEQ 		    : "<-" 			;		// We double the \ its a antlr constraints
B_PREFIXSEQ 		: "/|\\" 		;		// We double the \ its a antlr constraints
B_SUFFIXSEQ 		: "\\|/" 		;

B_RANGE 		    : ".." 			;

B_UNION 		    : "\\/" 		;		// We double the \ its a antlr constraints
B_INTER 		    : "/\\" 		;		// We double the \ its a antlr constraints

B_LAMBDA 		    : '%' 			;
B_FORALL 		    : '!' 			;
B_EXISTS 		    : '#' 			;


B_SEQEMPTY 		    : "<>" 
                    | "[]" 		    ;

B_POINT 		    : '.' 			;
//B_BECOME 		    : ":(" 			; 
B_SUCH 			    : '|' 			;

B_CPRED			    : "$0"			;

B_NUMBER 
options { paraphrase = "a number"; }
    :
        ('0'..'9')+
//   ( (DIGIT) => (DIGIT)+)
// (('.'DIGIT)=> '.' (DIGIT)+ {$setType(FLOAT);})?
    ;

// DIGIT:
//         '0'..'9'
// 	;

B_ASTRING 
options {
  	paraphrase = "a string literal";
}  			: '"'! ( ~('"') )* '"'!	;



// February 2003
// En plus

SUBST_TO        : "[["              ;

// a dummy rule to force vocabulary to be all characters (except special
// ones that ANTLR uses internally (0 to 2))
protected
VOCAB
options {
  	paraphrase = "an escape sequence";
}   			:	'\3'..'\377'
			;


// an identifier.  Note that testLiterals is set to true!  This means
// that after we match the rule, we look in the literals table to see
// if it's a literal or really an identifer
B_IDENTIFIER
options 
{	testLiterals = true;  
	paraphrase   = "an identifer";
} 
			:
				('a'..'z'|'A'..'Z') ('a'..'z'|'A'..'Z'|'0'..'9'|'_')*
				
			;

WS
options {
  	paraphrase = "white space";
}  	:	(	' '
		|	'\t'
		|	'\f'
		// handle newlines
		|	(	"\r\n"  // Evil DOS
			|	'\r'    // Macintosh
			|	'\n'    // Unix (the right way)
			)
			{ newline(); }
		)
{ 
	$setType(Token.SKIP);
}		 			// avant a virer des que possible { _ttype = Token.SKIP; }
	;


// multiple-line comments
ML_COMMENT
options {
  	paraphrase = "a comment";
}        :
		"/*"
    		(	/*	'\r' '\n' can be matched in one alternative or by matching
				'\r' in one iteration and '\n' in another.  I am trying to
				handle any flavor of newline that comes in, but the language
				that allows both "\r\n" and "\r" and "\n" to all be valid
				newline is ambiguous.  Consequently, the resulting grammar
				must be ambiguous.  I'm shutting this warning off.
			*/
		options {
		   generateAmbigWarnings=false;
    		}
		   :
		   { LA(2)!='/' }? '*'
		   |	'\r' '\n'		{newline();}
		   |	'\r'			{newline();}
		   |	'\n'			{newline();}
		   |	~('*'|'\n'|'\r')
		)*
    		"*/" {$setType(Token.SKIP);}
|
		"/*?"
    		(	/*	'\r' '\n' can be matched in one alternative or by matching
				'\r' in one iteration and '\n' in another.  I am trying to
				handle any flavor of newline that comes in, but the language
				that allows both "\r\n" and "\r" and "\n" to all be valid
				newline is ambiguous.  Consequently, the resulting grammar
				must be ambiguous.  I'm shutting this warning off.
			*/
		options {
		   generateAmbigWarnings=false;
    		}
		   :
		   { LA(3)!='/' }? "?*"
		   |	'\r' '\n'		{newline();}
		   |	'\r'			{newline();}
		   |	'\n'			{newline();}
		   |	~('?'|'\n'|'\r')  
		)*
    		"?*/" {$setType(Token.SKIP);}
;

// End of file B.g
