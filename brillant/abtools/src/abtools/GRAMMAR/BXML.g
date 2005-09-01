
// 
// 	Author		:	Boulanger Jean-Louis	
//	EMAIL		:	jean.louis.boulanger@wanadoo.fr
// 	File		:	BXML.g

//	Descripton	:	Tree Walker that generate BXML written in ANTLR
//	
//	Copyright 2000-2005 Boulanger Jean-Louis
//

// Releases
//	September 2001  	v 0.1 
//		- Creation
//
//	May	  2002		    v 0.1.1
//		- Modify for use JAVA 2 (1.4) and ANTLR 2.7.2a
//
//  June  2003          v 0.2
//      - Completion and introduce conformity with BRILLANT project
//
//  August 2003         v 0.3
//      - Introduce SUBST_DEF and EXP_DEF Tolen for help treewalking.
//
//  August 2004         v 0.4
//      - Restructuring and Packaging
//
//  November 2004       v 1.1
//      - splitting with POWalker for predicate parsing
//      - pretty pretting
//      - finalisation
//
//  August   2005       v1.2
//      - Pretty printing


// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
//

// /**
//  * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
//  **/
header 
{
    package abtools.GRAMMAR;
}

// Import the necessary classes 
//-----------------------------------------------------------------------------

// A verifier ...

{
	import java.io.*;

	import antlr.debug.misc.*;
	import antlr.DumpASTVisitor;

    import abtools.ANTLR_TOOLS.*;
    import abtools.PRINTING.*;
    import abtools.DEBUGGING.*;
}

// Define a Tree Walker
//-----------------------------------------------------------------------------

class BXML extends POWalker;
options
{
	importVocab 	= BSystem;
    buildAST 	    = false;
    ASTLabelType 	= "MyNode";
 
    // Copied following options from java grammar.
    codeGenMakeSwitchThreshold = 3;
    codeGenBitsetTestThreshold = 4;
    
	k = 1;
}

// Indtroduce some behaviours....

{
// module
    private String module ="BXML.g";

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

// For enabling or disabling the debug MODE
	private static DEBUG debug = new DEBUG();

	public void setDebug (DEBUG newdebug)
	{
		debug = newdebug;
	}

// Section for printing 
	
	public	StringBuffer myBuffer;

    public String toString()
    {
		return myBuffer.toString();
	}
 
	void initializeString()
	{
		myBuffer = new StringBuffer();
	}

	void finalizeString()
	{

        System.out.println(myBuffer.toString());
		// au cas ou ....
	}

	void printToString(String st)
	{
        debug.print(st);
        myBuffer.append(st);
 	}

	void printToStringln(String st)
	{
        debug.println(st);
        myBuffer.append(st+"\n");
	}

	void printToString(MyNode node)
	{
	 debug.print(node.toString());

	 if (node==null)
	 {
	     errors.Internal(module, " Treewalker PB it's a null node");
	 }
	 else 
	 {
	     myBuffer.append(node.getText());
	 }
	}

	void printToStringln(MyNode node)
	{
	 debug.println(node.toString());

	 if (node==null)
	 {
	     errors.Internal(module, " Treewalker PB it's a null node");
	 }
	 else 
	 {
         myBuffer.append(node.getText()+"\n");
	 }
 	}

}

// Grammar become HERE
// -------------------

/** 
 *  Root Rule
 **/
composant 	:
{
	initializeString();
	printToStringln("<AMN>");
}
        (
            machine
        |	refinement
        |	implementation
        )
{
	printToStringln("</AMN>");
	initializeString();
}
;


/**
 * Three types of B composants: simple name or with one or more parameters
 **/

machine:
    #("MACHINE"
{
	
	printToStringln("<MACHINE>");

}
        entete_composant
        clauses
{
	printToString("</MACHINE>");
}
    )
;

refinement      :
    #("REFINEMENT"
{
	
	printToStringln("<REFINEMENT>");
}
        entete_composant
        clauses
{
	printToString("</REFINEMENT>");
}
    )
;

implementation  :	
    #("IMPLEMENTATION"                   
{
	
	printToStringln("<IMPLEMENTATION>");
}
        entete_composant
        clauses
{
	printToString("</IMPLEMENTATION>");
}
    )
;

entete_composant :
{
	printToString("<HEAD>");
}
        paramName
{
	printToString("</HEAD>");
}
;

/**
 *  For all Name with parameters
 **/

paramName	:
    #(B_LPAREN 
        paramName
{
	printToString("<Parameters>");
} 
        listTypedIdentifier
{
	printToString("</Parameters>");
}
    )			
|   name1:an_id
{
	printToString("<NAME>");
	printToString(name1);
	printToString("</NAME>");
}
;

clauses		: 
        (   
            clause
        )*
;

clause		:
                constraints
        |	    refines 
        |      	link
        |	    sets
        |      	values
        |      	constants
        |      	properties
        |      	variables
        |      	invariant
        |      	assertions
        |      	definitions
        |      	initialisation
        |      	operations  
;


listTypedIdentifier: 	
    #(B_COMMA
{
	printToString("<ListIdent>");
}
        listTypedIdentifier
        listTypedIdentifier
{
	printToString("</ListIdent>");
}	
    )	
|	typedIdentifier
;

/**
 * a voir avec GM
 **/
typedIdentifier	:
    #(B_INSET
        nameRenamed
        predicate 
    )	
|	nameRenamed
;

constraints	:	
    #("CONSTRAINTS"
{
	printToStringln("<Constraints>");
}
        predicate
{
	printToStringln("</Constraints>");
}
    )
;

link		:		
    uses 
|	includes
|	sees
|	extendeds
|	promotes
|	imports
;

extendeds	:	
    #("EXTENDS"
{
	printToStringln("<Extends>");
}
        listInstanciation
{
	printToStringln("</Extends>");
}
    )
;

uses:
	#("USES"
{
	printToStringln("<Uses>");
}
        listNames			
{
	printToStringln("</Uses>");
}
    )
;

includes	:
    #("INCLUDES"
{
	printToStringln("<Includes>");
}
        listInstanciation
{
	printToStringln("</Includes>");
}
    )
;

sees:
	#("SEES"
{
	printToStringln("<Sees>");
}
        listNames
{
	printToStringln("</Sees>");
}
    )
;

// BJL
// A verifier l'impression des listes
listNames	:	
    #(B_COMMA 
        listNames
{
	printToString(",");
} 
        nameRenamed
)
|	nameRenamed
;

listInstanciation:	
    #(B_COMMA 
        listInstanciation
        paramRenameValuation
    )
|
    paramRenameValuation
;

paramRenameValuation :
{
	printToStringln("<Declaration>");
}
    #(B_LPAREN 
            paramRenameValuation
            list_New_Predicate
     )
|	nameRenamed
{
	printToStringln("</Declaration>");
}
;

imports		:	
    #("IMPORTS"
{
	printToStringln("<Imports>");
}
        listInstanciation
{
	printToStringln("</Imports>");
}
    )
;

promotes	:	
    #("PROMOTES"
{
	printToStringln("<Promotes>");
}
        listNames
{
	printToStringln("</Promotes>");
}
    )
;

refines		:	
    #("REFINES"				
{
	printToStringln("<Refine>");
}
        name:an_id
{
	printToStringln(name);
	printToStringln("</Refine>");
}
    )
;

constants	:	
    #("CONSTANTS"
{
	printToStringln("<ConcreteConstants>");
}
        listTypedIdentifier		
{
	printToStringln("</ConcreteConstants>");
}
    )
|	#("CONCRETE_CONSTANTS"
{
	printToStringln("<ConcreteConstants>");
}
        listTypedIdentifier
{
	printToStringln("</ConcreteConstants>");
}
    )
|	#("VISIBLE_CONSTANTS"
{
	printToStringln("<AbstractConstants>");
}
        listTypedIdentifier
{
	printToStringln("</AbstractConstants>");
}
    )
|	#("ABSTRACT_CONSTANTS"
{
	printToStringln("<AbstractConstants>");
}
        listTypedIdentifier
{
	printToStringln("</AbstractConstants>");
}
    )
|	#("HIDDEN_CONSTANTS"
{
	printToStringln("<ConcreteConstants>");
}
        listTypedIdentifier
{
	printToStringln("</ConcreteConstants>");
}
    )
;

sets :	
    #("SETS"
{
	printToStringln("<Sets>");
}
        sets_declaration
{
	printToStringln("</Sets>");
}
    )
;


// Extension B', on autorise soit le caractere ; ou le caractere , 
// cela permet de rendre uniforme la notation B

sets_declaration:
{
	printToStringln("<Declaration>");
}
	(
			#(B_SEMICOLON  
				sets_declaration
				sets_declaration
			)	
			|
			#(B_COMMA
				sets_declaration 
				sets_declaration
			)
			|	set_declaration	
	)
{
	printToStringln("</Declaration>");
}
		;

set_declaration :	
    #(B_EQUAL 
        set:an_id
{
	printToString(set);
	printToString("=");
}
        valuation_set
    )
|	
    name:an_id
{
	printToString(name);
}
;

// (01/2001)
is_record	:
    #(t1:"rec"
{
	printToString(t1.getText());
	printToString("(");
}
        listrecord
{
	printToString(")");
}
    )
|
    #(t01:"struct"
{
	printToString(t01.getText());
	printToString("(");
}
        listrecord
{
	printToString(")");
}
    )
;

valuation_set	:	
    #(B_CURLYOPEN
{
	printToString("{");
}
        list_couple
{
	printToString("}");
}
)
|   is_record
|	#(t2:B_MULT 
        valuation_set
{
	printToString(t2.getText());
}
        valuation_set
)
|   #(t3:B_ADD 
        valuation_set
{
	printToString(t3.getText());
}
        valuation_set
    )
|	#(t4:B_MINUS 
        valuation_set
{
	printToString(t4.getText());
}
        valuation_set
    )
|	t5:an_id
{
	printToString(t5);
}
|	basic_sets
;

listrecord	:	
    #(tt:B_COMMA 
        listrecord
{
	printToString("\n"+",");
}
        a_record
    )
|	a_record
;

list_couple	: 	
    #(tt:B_COMMA 
        list_couple
{
	printToString(tt.getText());
}
        couple 
    )
|	couple
;

couple		:	
    #(t1:B_MAPLET 
        a_set_value
{
	printToString(t1.getText());
}
        a_set_value
    )
|   #(t2:B_LPAREN
{
	printToString(t2.getText());
}
        parent_couple
{
	printToString(")");
}
    )
|	a_set_value
;

parent_couple	:	
    #(t1:B_MAPLET 
        a_set_value
{
	printToString(t1.getText());
}
        a_set_value
    )
|
    #(t2:B_COMMA  
        a_set_value
{
	printToString(t2.getText());
}
        a_set_value
    )
|	a_set_value
;

a_set_value	:
    name:an_id
{
	printToString(name);
}
|   #(mi:B_MINUS 	
            val1:B_NUMBER
{
	printToString(mi.getText());
	printToString(val1);
}
    )
|	val:B_NUMBER
{
	printToString(val);
}
|	tr:"TRUE"
{
	printToString(tr.getText());
}
|	fa:"FALSE"
{
	printToString(fa.getText());
}
;

a_record	:	
    #(B_SELECTOR 
        name:an_id
{
	printToString(name);
	printToString(":");
}
        predicate
    )
|	predicate			
;

values		:	
    #(tt:"VALUES"
{
	printToStringln("<Values>");
}
        list_valuation
{
	printToStringln("</Values>");
}
    )
;

list_valuation	:	
    #(tt:B_SEMICOLON 
        list_valuation 
{
	printToString(tt.getText());
}
        set_valuation
    )
|	set_valuation
;

set_valuation	:
    #(tt:B_EQUAL 
        name:an_id
{
	printToString(name);
	printToString(tt.getText());
}
        new_set_or_constant_valuation
    )
;

// On prend en compte le fait qu'on ait 
//	un ensemble de base
//	un ensemble de valeur
//	un intervalle avec ou sans parenthese		=> (1..5) est surement du B'

new_set_or_constant_valuation:
    predicate
;

set_interval_value:	
    #(tt:B_EQUAL 
        a:an_id
{
	printToString(a);
	printToString(tt.getText());
}
        interval_declaration
    )
;

interval_declaration:	
    #(tt:B_RANGE 
        predicate
{
	printToString(tt.getText());
}
        predicate
    )
;

set_rename_value:
	#(tt:B_EQUAL 
        name1:an_id
{
	printToStringln(name1);
	printToString(tt.getText());
}
        name2:an_id
{
	printToStringln(name2);
}
    )
;

properties	:	
    #("PROPERTIES"
{
	printToStringln("<Properties>");
}
        predicate
{
	printToStringln("</Properties>");
}
    )
;

variables	:	
    #("VARIABLES"
{
	printToStringln("<ConcreteVariables>");
} 
        listTypedIdentifier
{
	printToStringln("</ConcreteVariables>");
}
    )
|	#("ABSTRACT_VARIABLES"
{
	printToStringln("<AbstractVariables>");
} 
        listTypedIdentifier
{
	printToStringln("</AbstractVariables>");
}
    )
|	#("VISIBLE_VARIABLES"
{
	printToStringln("<AbstractVariables>");
} 
        listTypedIdentifier
{
	printToStringln("</AbstractVariables>");
}
    )
|   #("CONCRETE_VARIABLES"
{
	printToStringln("<ConcreteVariables>");
}
        listTypedIdentifier
{
	printToStringln("</ConcreteVariables>");
}
    )
|   #("HIDDEN_VARIABLES"
{
	printToStringln("<ConcreteVariables>");
}
        listTypedIdentifier
{
	printToStringln("</ConcreteVariables>");
}
    )
;

invariant	:	
    #("INVARIANT"
{
	printToStringln("<Invariant>");


}
        predicate
{
	printToStringln("</Invariant>");
}
    )
;

definitions	:	
    #("DEFINITIONS"
{
	printToStringln("<Definitions>");
}
        list_def
{
	printToStringln("</Definitions>");
}
    )
;

list_def	:	
    #(tt:LIST_DEF
        list_def
{
	printToStringln("");
	printToString(tt.getText());
} 
        definition
    )
|	definition
;

/**
 *  Attention deux cas
 *     - Une definition
 *     - un acces a un fichier de definition
 **/

definition	:	
    #(B_DOUBLE_EQUAL 
{
	printToString("<Definition>");
	printToString("<Header>");
}
        paramName
{
	printToString("</Header>");
}
        formalText
{
	printToString("</Definition>");
}
    )
|	t3:B_ASTRING
{
	printToStringln("\""+t3+"\"");
}
    ;

formalText	:
    #(EXP_DEF   predicate)
|	#(SUBST_DEF instruction)
|	operation
    ;

assertions	:	
    #("ASSERTIONS"
{
	printToStringln("<Assertions>");
}
        list_assertions
{
	printToStringln("</Assertions>");
}
    )
;

list_assertions	:	
    #(tt:B_SEMICOLON  
        list_assertions
{
	printToString(tt.getText());
}
        list_assertions
)
|	predicate
;

initialisation	:	
    #("INITIALISATION"
{
	printToStringln("<Initialisation>");
}
        instruction
{
	printToStringln("</Initialisation>");
}
    )
;

operations	:	
    #("OPERATIONS"
{
	printToStringln("<Operations>");

System.out.println(myBuffer.toString());
}
        listOperation
{
	printToStringln("</Operations>");
}
    )
;

listOperation	:	
    #(tt:B_SEMICOLON 
        listOperation
{
	printToString(tt.getText());
}
        operation
    )
|	operation
;

operation	:
{
	printToStringln("<Operation>");
}
    #(OP_DEF
            operationHeader
            instruction
     )
{
	printToStringln("</Operation>");
}
;

operationHeader	:
{
	printToStringln("<Header>");
}
	(
			#(tt:B_OUT
{
	printToStringln("<Results>");
}
				listTypedIdentifier
{
	printToStringln("</Results>");
}
				paramName
			)		
			|	paramName
	)
{
	printToStringln("</Header>");
}
;

/**
 * The Generalised Substitution Language
 **/

instruction	:
    #(PARALLEL
{
	printToStringln("<Parallel>");
}
        instruction
        instruction
{
	printToStringln("</Parallel>");
}
    )
|   #(SEQUENTIAL	
{
	printToStringln("<Sequence>");
}
        instruction
        instruction
{
	printToStringln("</Sequence>");
}
    )
|   #("skip"
{
	printToString("<Skip> </Skip>");
}
    )
|   #("BEGIN"
{
	printToStringln("<Block>");
}
        instruction
{
	printToString("</Block>");
} 
    )
|   #("PRE"
{
	printToStringln("<Pre>");
}
        predicate
        instruction
{
	printToStringln("</Pre>");
}
    )
|
    #("ASSERT"
{
    printToStringln("<Assert>");
}
        predicate
        instruction			
{
    printToString("</Assert>");
}
    )
|	#("IF"
{
    printToStringln("<If>");
}
 				predicate
				branche_then
				(branche_elsif)*
				(branche_else)?
{
	printToString("</If>");
}
    )
|   #("CHOICE"
{
	printToStringln("<Choice>");
}
				list_or
{
	printToString("</Choice>");
}
    )
|   #("CASE"
{
    printToStringln("<Case>");
}
        predicate 
        branche_either
        (branche_or)*
        (branche_else)?
{
   printToStringln("</Case>");
}
    )
|   #("ANY" 
{
	printToStringln("<Any>");
}
				listTypedIdentifier
				predicate
				instruction
{
	printToStringln("</Any>");
}
    )
|   #("LET"
{
    printToStringln("<Let>");
}
        listTypedIdentifier
        list_equal
        instruction
{
	printToStringln("</Let>");
}
    )
|   #("SELECT"
{
    printToStringln("<Select>");
}
        predicate 
        branche_then 
        (branche_when)*
        (branche_else)?
{
    printToStringln("</Select>");
}
    )
|   #("WHILE"
{
    printToStringln("<While>");
}
        predicate
        instruction
        variant_or_no
{
   printToStringln("</While>");
}
    )
|   #("VAR"
{
    printToStringln("<Var>");
}
        listTypedIdentifier
        instruction
{
    printToStringln("</Var>");
}
			)
|	simple_affect
;

list_or:
    #("OR"
{
    printToStringln("<Or>");
}
        list_or
        instruction
{
    printToStringln("</Or>");
}
    )
|   instruction
;

branche_when:
    #("WHEN"
{
    printToStringln("<When>");
}
        predicate
        instruction
{
    printToStringln("</When>");
}
    )
;

branche_either :
    #("EITHER"
{
    printToStringln("<Either>");
}
        predicate
        instruction 
{
    printToStringln("</Either>");
}
   )
;

branche_or	:
    #(tt:"OR"
        predicate
        instruction
    )
;

branche_then:
    #("THEN"
{
    printToStringln("<Then>");
}
        instruction
{
    printToStringln("</Then>");
}
    )
;

branche_else:
    #("ELSE"
{
    printToStringln("<Else>");
}
        instruction
{
    printToStringln("</Else>");
}
    )
;

branche_elsif:
    #("ELSIF"
{
    printToStringln("<Elsif>");
}
        predicate
        instruction
{
    printToStringln("</Elsif>");
}
    )
;

variant_or_no:
    #("VARIANT"
{
    printToStringln("<Variant>");
}
        predicate 
{
    printToStringln("</Variant>");
}
       #("INVARIANT"
{
    printToStringln("<Invariant>");
}
            predicate
{
    printToStringln("</Invariant>");
}
        )
    )
|   #("INVARIANT"
{
    printToStringln("<Invariant>");
}
        predicate
{
    printToStringln("</Invariant>");
}
        #("VARIANT" 
{
    printToStringln("<Variant>");
}
            predicate
{
    printToStringln("</Variant>");
}
        )
    ) 
;

list_equal	: 	
    #(tt:B_AND 	
        list_equal 
        an_equal
    )
|	an_equal	
;

an_equal:
    #(tt:B_EQUAL 	
        n1:an_id
{
	printToString(n1);
	printToString("=");
}
        predicate
    )
;

// afin de prendre en compte 
//	soit f (x,y,z)
//	soit f (x) [z]
//	soit f~(x) [z]
//	soit f (x)~

func_call	: 	
    #(t1:B_TILDE
        func_call 			{printToString("~");}
    )
|   #(t2:APPLY_TO
        func_call 			{printToString("[");} 
        list_New_Predicate 		{printToString("]");}
    )
|   #(t3:B_LPAREN
        func_call 			{printToString("(");}
        list_New_Predicate		{printToString(")");}
    )
|   #(t4:B_QUOTEIDENT
        func_call 			{printToString("'");}
        func_call
    )
|   nameRenamed 
;

func_param	:
    list_New_Predicate
;



a_func_call	:
//    #(A_FUNC_CALL
        afc
//    )	
;

afc	:
    #(FUNC_CALL_PARAM
        afc 				{printToString("(");}
        listPredicate 			{printToString(")");}
     )
|
    #(t1:B_QUOTEIDENT
        afc 				{printToString(t1.getText());}
        afc
    )
|	nameRenamed
;

list_func_call	:
    #(tt:B_COMMA
        list_func_call
{
	printToString(tt.getText());
}
        a_func_call
    )
|	a_func_call
;

// Quatre cas 
//	soit 	a,b,c := f(), g(), h()
//	soit	a,b,c <-- f(x)
//	soit	a,b,c :( P )
//	soit	a,b,c :: P
//	soit	P.R (xx,yy)
//	soit 	P.R

simple_affect	:	
        #(t1:B_SIMPLESUBST 	
				list_func_call
{
	printToString(t1.getText());
}
				predicate
			)
			|
			#(t2:B_OUT	 	
				list_func_call
{
	printToString(t2.getText());
}
				func_call
			)
			|
			#(t3:INSET
				list_func_call
{
	printToString(":(");
}
				predicate
{
	printToString(")");
}
			)
			|
			#(t4:B_BECOME_ELEM
			 	list_func_call
{
	printToString(t4.getText());
}
				predicate
			)
			|
			a_func_call
		;


an_id 	:
{
	printToString("<Identifier>");
}
		B_IDENTIFIER
{
	printToString("</Identifier>");
}
	;



// END Of FILE BXML.g
















