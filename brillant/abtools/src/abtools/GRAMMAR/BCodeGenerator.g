//-----------------------------------------------------------------------------
// 
// 	Author		:	Boulanger Jean-Louis	
//	EMAIL		:	jl.boulanger@wanadoo.fr
// 	File		:	BCodeGenerator.g
//	Date		:	Creation 27/03/2003
//	Descripton	:	Code Generator for Another B Parser written in ANTLR
//	
//	Copyright 2000-2003 Boulanger Jean-Louis
//

// Releases
//	March 	2003	v 0.1 	Creation
//  June    2003    v 0.2    First student version
//  July    2003    v 0.2.1  First professor version
//                              - Pretty printing
//                              - Modify list_func_call rule
//  June    2004    v 0.2.2  Passage de CodeGenerator a BCodeGenerator
//                           Pretty-Printing

//
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
//

// /**
//  * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
// **/

header 
{
    package abtools.GRAMMAR;
}

// Import the necessary classes 
//-----------------------------------------------------------------------------

// A verifier ...

{
	import java.io.*;
	import java.util.*; 	// Necesaire pour gerer la classe Date pour creer des variables temporales uniques
	import antlr.debug.misc.*;
	import antlr.DumpASTVisitor;

    import abtools.TYPING.*;
    import abtools.ANTLR_TOOLS.*;
    import abtools.DEBUGGING.*;
    import abtools.PRINTING.*;

}

// Define a Tree Walker
//-----------------------------------------------------------------------------

class BCodeGenerator extends TreeParser;
options
{
	importVocab 	= B;
    buildAST 	    = false;
    ASTLabelType 	= "MyNode";
 
        // Copied following options from java grammar.
    codeGenMakeSwitchThreshold = 3;
    codeGenBitsetTestThreshold = 4;

	k = 1;
}

// Indtroduce some behaviours....

{

// Tabulation Management
	private static INDEX index = new INDEX();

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
	private static DEBUG debug ;

	public void setDebug (DEBUG newdebug)
	{
		debug = newdebug;
	}

//     private static CodeGenerator cg;

// 	public void setCodeGenerator ( CodeGenerator newcg)
// 	{
// 		cg = newcg;
// 	}


	// Le printer courant
	public		Writer 	file;
	private 	OUT 	out ;

	public void	selectTargetFile (Writer newfile)
	{
		file = newfile;
	}



// Section for printing 
	
	protected	StringBuffer myBuffer;



    protected void PrintToString( StringBuffer st) 
    {
        myBuffer.append(st);
    }

    protected void PrintToString( String st) 
    {
        myBuffer.append(st);
    }
    
    protected void PrintToStringln( StringBuffer st) 
    {
        myBuffer.append(st);
    }

    protected void PrintToStringln( String st) 
    {
        myBuffer.append(st);
    }
	
	//protected	StringBuffer TmpInst;
	//protected	StringBuffer TmpPred;

//chaines pour le retour des instructions

    StringBuffer tmp1 = new StringBuffer();
    StringBuffer tmp2 = new StringBuffer();
    StringBuffer tmp3 = new StringBuffer();

	void initializeModule()
	{
		myBuffer = new StringBuffer();
		//TmpInst = new StringBuffer();
		//TmpPred = new StringBuffer();
	}

	void finalizeModule()
	{
	
		// au cas ou ....
	}



}

// Grammar become HERE
// -------------------

/** 
 *  Root Rule
 **/
composant 	:
{
	initializeModule();
}
				(
		 			machine
				|	refinement
				|	implementation
				)
{
	finalizeModule();
}
		;

/**
 * THREE type of B composants simple name or with one or more parameters
 **/

machine         :	#(tt:"MACHINE"
                        paramName
                        clauses
                	)
                ;

refinement      :	#(tt:"REFINEMENT"
                        paramName
                        clauses
                    )
                ;

implementation  :	#(tt:"IMPLEMENTATION"
{
	;
}
                		paramName                       
{
	;
}
                		clauses
{
	;
}
                    )
                ;

clauses		: 	(clause)*
		;

clause		:       refines 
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

/**
 *  For all Name with parameters
 **/

paramName	:	#(B_LPAREN name:B_IDENTIFIER 		
{
	;
} 
				listTypedIdentifier
{
	;
}
			)			
			|
				name1:B_IDENTIFIER
{
	;
}
		;

listTypedIdentifier: 	
            #(B_COMMA
				listTypedIdentifier	
{
	;
}
			 	listTypedIdentifier
			)	
			|	typedIdentifier
		;

typedIdentifier	:
			#(B_INSET
				nameRenamed
{
	;
}
			tmp1=	predicate 
			)	
			|	nn:nameRenamed
{
	;
}

		;

constraints	:
            #(tt:"CONSTRAINTS"
{
	;
}
			tmp1 =	predicate
{
	;
}
			)
		;

link		:	uses 
			|	includes
			|	sees
			|	extendeds
			|	promotes
			|	imports
		;

extendeds	:	#(tt:"EXTENDS"
{
	;
}
				listInstanciation
{
	;
}
			)
		;

uses		:	#(tt:"USES"
{
	;
}
				listNames			
{
	;
}
			)
		;

includes	:	#(tt:"INCLUDES"
{
	;
}
				listInstanciation
{
	;
}
			)
		;

sees		:	#(tt:"SEES"
{
	;
}
				listNames
{
	;
}
			)
		;

listNames	:	#(B_COMMA 
				listNames
{
	;
} 
				nameRenamed
			)
			|	nameRenamed
		;

listInstanciation:	#(B_COMMA 
				listInstanciation
{
	;
}
				paramRenameValuation
			)
			|	paramRenameValuation
		;

paramRenameValuation :	#(t3:B_LPAREN 
				paramRenameValuation
{
	;
}
				list_New_Predicate
{
	;
}
			)
			|	nameRenamed
 		;

imports		:	#(tt:"IMPORTS"
{
	;
}
				  listInstanciation
{
	;
}
			)
		;

promotes	:	#(tt:"PROMOTES"
{
	;
}
			  	listNames
{
	;
}
			)
		;

refines		:	#(tt:"REFINES"				
{
	;
}
				 name:B_IDENTIFIER
{
	;
}
			)
		;

constants	:	#(t1:"CONSTANTS"
{
	;
}
				listTypedIdentifier		
{
	;
}
			)
			|
			#(t2:"CONCRETE_CONSTANTS"
{
	;
}
				listTypedIdentifier
{
	;
}
			)
			|
			#(t3:"VISIBLE_CONSTANTS"
{
	;
}
				listTypedIdentifier
{
	;
}
			)
			|
			#(t4:"ABSTRACT_CONSTANTS"
{
	;
}
				listTypedIdentifier
{
	;
}
			)
			|
			#(t5:"HIDDEN_CONSTANTS"
{
	;
}
				listTypedIdentifier
{
	;
}
			)
		;

sets		:	#(tt:"SETS"
{
	;
}
				  sets_declaration
{
	;
}
			)
		;


// Extension B', on autorise soit le caractere ; ou le caractere , 
// cela permet de rendre uniforme la notation B

sets_declaration:	#(B_SEMICOLON  
				sets_declaration
{
	;
}  
				sets_declaration
			)	
			|
			#(B_COMMA
				sets_declaration 
{
	;
}  
				sets_declaration
			)
			|	set_declaration		
		;


// 12/2001 ajout impression du type de chaque ensemble
//
set_declaration :	#(B_EQUAL 
				  set:B_IDENTIFIER
{
	;
}
				  valuation_set
			)
			|	
				name:B_IDENTIFIER
{
	;
}
		;
// (01/2001)
is_record	:
			#(t1:"rec"
{
	;
}
				listrecord
{
	;
}
			)
			|
			#(t01:"struct"
{
	;
}
				listrecord
{
	;
}
			)
		;

valuation_set	:	#(B_CURLYOPEN
{
	;
}
				  list_couple
{
	;
}
			)
			|
			 is_record
			|
			#(t2:B_MULT 
				valuation_set
{
	;
}
				valuation_set
			)
			|
			#(t3:B_ADD 
				valuation_set
{
	;
}
				valuation_set
			)
			|
			#(t4:B_MINUS 
				valuation_set
{
	;
}
				valuation_set
			)
			|	t5:B_IDENTIFIER
{
	;
}
			|	basic_sets
		;

listrecord	:	#(tt:B_COMMA 
				listrecord
{
	;
}
				a_record
			)
			|	a_record
		;

list_couple	: 	#(tt:B_COMMA 
				list_couple
{
	;
}
				couple 
			)
			|	couple
		;

couple		:	#(t1:B_MAPLET 
				a_set_value
{
	;
}
				a_set_value
			)
			|
			#(t2:B_LPAREN
{
	;
}
				parent_couple
{
	;
}
			)
			|	a_set_value
		;

parent_couple	:	#(t1:B_MAPLET 
				a_set_value
{
	;
}
				a_set_value
			)
			|
			#(t2:B_COMMA  
				a_set_value
{
	;
}
				a_set_value
			)
			|	a_set_value
		;

a_set_value	:		name:B_IDENTIFIER
{
	;
}
			|	
			#(mi:B_MINUS 	
				val1:B_NUMBER
{
	;
}
			)
			|	val:B_NUMBER
{
	;
}
			|	tr:"TRUE"
{
	;
}
			|	fa:"FALSE"
{
	;
}
		;

a_record	:	#(B_SELECTOR 
				name:B_IDENTIFIER
{
	;
}
			tmp1 =	predicate
			)
			|	
			tmp1 =	predicate			
		;

values		:	#(tt:"VALUES"
{
	;
}
			 	list_valuation
{
	;
}
			)
		;

list_valuation	:	#(tt:B_SEMICOLON 
				list_valuation 
{
	;
}
				set_valuation
			)
			|	set_valuation
		;

set_valuation	:	#(tt:B_EQUAL 
				name:B_IDENTIFIER
{
	;
}
				new_set_or_constant_valuation
			)
		;

// On prend en compte le fait qu'on ait 
//	un ensemble de base
//	un ensemble de valeur
//	un intervalle avec ou sans parenthese		=> (1..5) est surement du B'

new_set_or_constant_valuation:
			 tmp1 =	predicate
;

set_interval_value:	#(tt:B_EQUAL 
				a:B_IDENTIFIER
{
	;
}
				interval_declaration
			)
		;

interval_declaration:	#(tt:B_RANGE 
			tmp1 =	predicate
{
	;
}
			tmp1 =	predicate
			)
		;


set_rename_value:	#(tt:B_EQUAL 
				name1:B_IDENTIFIER
{
	;
}
				name2:B_IDENTIFIER
{
	;
}
			)

		;

properties	:	#(tt:"PROPERTIES"
{
	;
}
			tmp1 =	predicate
{
	;
}
			)
		;

variables	:	#(t0:"VARIABLES"
{
	;
} 
				listTypedIdentifier
{
	;
}
			)
			|
			#(t1:"ABSTRACT_VARIABLES"
{
	;
} 
				listTypedIdentifier
{
	;
}
			)
			|
			#(t2:"VISIBLE_VARIABLES"
{
	;
} 
				listTypedIdentifier
{
	;
}
			)
			|
			#(t4:"CONCRETE_VARIABLES"
{
	;
}
				listTypedIdentifier
{
	;
}
			)
			|
			#(t5:"HIDDEN_VARIABLES"
{
	;
}
				listTypedIdentifier
{
	;
}
			)
		;

invariant	:	#(tt:"INVARIANT"
{
	;
}
			tmp1 =	predicate
{
	;
}
			)
		;



definitions	:	#(tt:"DEFINITIONS"
{
	;
}
				list_def
{
	;
}
			)
		;

list_def	:	#(tt:LIST_DEF
				list_def
{
	;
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

definition	:	#(t1:B_DOUBLE_EQUAL 
				paramName
{
	;
}
				formalText
			)
			|	t3:B_ASTRING
{
	;
}
		;

formalText	:	tmp1 =	predicate
			|	instruction
			|	operation
		;

assertions	:	#(tt:"ASSERTIONS"
{
	;
}
				list_assertions
{
	;
}
			)
		;

list_assertions	:	#(tt:B_SEMICOLON  
				list_assertions
{
	;
}
				list_assertions
			)
			|	
			tmp1 =	predicate
		;

initialisation	:	#(tt:"INITIALISATION"
{
	;
}
				  instruction
{
	;
}
			)
		;

operations	:	#(tt:"OPERATIONS"
{
	;
}
				listOperation
{
	;
}
			)
		;

listOperation	:	#(tt:B_SEMICOLON 
				listOperation
{
	;
}
				operation
			)
			|	operation
		;

operation	:	#(tt:OP_DEF
				operationHeader
{
	;
}
				instruction
{
	;
}
			)
		;

operationHeader	:	#(tt:B_OUT
				listTypedIdentifier
{
	;
}
				paramName 
// au cas ou			listTypedIdentifier 		
{
	;
}
			)		
			|	paramName
		;

/**
 * The Generalised Substitution Language
 **/

instruction	:	#(t1:PARALLEL 	
				instruction 			
{
	;
}
			 	instruction
			)
			|
			#(t2:SEQUENTIAL	
{
	PrintToStringln("{");
}

				instruction
				instruction
{
	PrintToStringln("}");
}

			)
			|
			#(t3:"skip"
{
	;
}
			)
			|
			#(t4:"BEGIN"
{
	PrintToStringln("{");
}
				instruction
{

	PrintToStringln("}");
} 
			)
			|
			#(t5:"PRE" 
			tmp1 = 	predicate
{
	PrintToString("assert " +tmp1 + " ;");
}

				instruction

			)
			|
			#(t6:"ASSERT" 				

			tmp1 =	predicate
{
	PrintToString("assert " +tmp1 + " ;");
}

				instruction
{
	;
}
			)
			|	
			#(t7:"IF"
{
	;
}
 			tmp1 =	predicate
				branche_then
				(branche_elsif)*
				(branche_else)?
{
	;
}
				)
			|
			#(t8:"CHOICE"
{
	;
}
				list_or
{
	;
}
			)
			|
			#(t9:"CASE"

			tmp1 =	predicate 
{
//hay que crear una variable y depues asignarle el contenido de tmp1;
//el nombre de la variable temporal creada se almacena en tmp2
//

//?????????????????// como sabemos que es lo que devuelve predicate (entero, real,...) para poder darle tipo a la variable?
//?????????????????//habra que obtener el tipo de la respuesta...

	//obtenemos la fecha y la hora actual para llamar asi a la variable 

	tmp2.append("tmp"); 	//la variable debe comenzar por letra y no por numero
	Date fec = new Date(); 
	int  dat=fec.getDay();
	int hor=fec.getHours();
	int min=fec.getMinutes();
	int sec=fec.getSeconds();
//formato de la variable: tmpXXXXXXXX

	tmp2.append(dat+hor+min+sec);

	tmp3.append(" "); //  aqui habra que escribir el tipo que devuelve predicate
	tmp3.append( tmp2+" = " +tmp1+";");

	PrintToStringln(tmp3);
	PrintToStringln("switch ("+ tmp2 +") {");
}
				branche_either
				(branche_or)*
				(branche_else)?
{
	PrintToStringln("}");
}
			)
			|
			#(t10:"ANY" 
{
	;
}
				listTypedIdentifier 
{
	;
}
			tmp1 =	predicate
{
	;
}
				instruction
{
	;
}
			)
			|
			#(t11:"LET"
{
	;
}
				listTypedIdentifier 
{
	;
}
				list_equal 
{
	;
}
				instruction
{
	;
}
				)
			|
			#(t12:"SELECT"
{
	;
}
			tmp1 =	predicate 
{
	;
}
				instruction
{
	;
}
				(branche_when)*
				(branche_else)?
								
{
	;
}
			)
			|
			#(t13:"WHILE"
{
	;
}
			tmp1 =	predicate
{
	;
}
				instruction
				variant_or_no
{
	;
}
			)
			|
			#(tt:"VAR"
{
	;
}
				listTypedIdentifier
{
	;
}
				instruction
{
	;
}
			)
			|	simple_affect
		;

list_or         :       #(t1:"OR"
                                list_or                         
{
	;
}
                                instruction
                        )
                        |       instruction
                ;


branche_when	:	#(tt:"WHEN"
{
	;
}
			tmp1 =	predicate
{
	;
}
				instruction
			)
		;

branche_either	:	#(tt:"EITHER"

			tmp1 =	predicate 
{
	PrintToStringln("case '"+tmp1 +"' : {");
}
				instruction 
{
	PrintToStringln(" }");
}				
				)
		;

branche_or	:	#(tt:"OR"
{
	;
}
// entonces esto no sera una lista de predicates??? cambio a listpredicate

			tmp1 =	listPredicate
{
	//una vez que devuelva la lista, usar stringtokenizer para cortarla en los predicados, despues hacer bucle y para cada
	// predicado, PrintToStringln("case '"+devdestringtokenizer +"' : {");
	
	;
}
				instruction
{
	PrintToStringln(" }");
}				
			)
		;

branche_then	:	#(tt:"THEN"			
{
	;
}
				instruction
{
	;
}
			)
		;

branche_else	:	#(tt:"ELSE"
{
	;
}
				instruction
			)
		;

branche_elsif	:	#(t1:"ELSIF"
{
	;
}
			tmp1 =	predicate
{
	;
}
				instruction
			)
		;


variant_or_no	:	#(t1:"VARIANT"

				#(t2:"INVARIANT"
{
	;
}
				tmp1 =	predicate
				)
{
	;
}
				tmp2 =	predicate 
			)
			|
			#(t3:"INVARIANT"

				#(t4:"VARIANT"
{
	;
}
				tmp1 =	predicate 
				)
{
	;
}
				tmp2 = 	predicate
			)
		;

list_equal	: 	#(tt:B_AND 	
				list_equal
{
	;
}
				an_equal
			)
			|	an_equal	
		;


an_equal	:	#(tt:B_EQUAL 	
				n1:B_IDENTIFIER
{
	;
}
		 		tmp1 =	predicate
			)
		;

// afin de prendre en compte 
//	soit f (x,y,z)
//	soit f (x) [z]
//	soit f~(x) [z]
//	soit f (x)~

func_call	: 	#(t1:B_TILDE
		 		func_call
{
	;
}
 			)
			|
			#(t2:APPLY_TO
				func_call
{
	;
} 
				list_New_Predicate
{
	;
}
			)
			|
		 	#(t3:B_LPAREN
		 		func_call
{
	;
}
				list_New_Predicate
{
	;
}
			)
			|
			#(t4:B_QUOTEIDENT
				func_call 			
{
	;
}
				func_call
			)
			|
			nameRenamed 
		;

func_param	:	list_New_Predicate
		;

list_New_Predicate:	#(tt:B_COMMA 
				list_New_Predicate
{
	;
}
				new_predicate
			)
			|	new_predicate
		;

new_predicate	:	#(t1:B_SEMICOLON 
				new_predicate
{
	;
}
			tmp1 =	predicate
			)
			|
			#(t2:B_PARALLEL  
				new_predicate
{
	;
}
			tmp1 =	predicate
			)
			|
			tmp1 =	predicate
		;

/**
 * Ne pas utiliser de fonction d'impression pour le renommage ....
 **/

nameRenamed	:	n1:B_IDENTIFIER
{
	;
}
			|
			#(tt:B_POINT 
				nameRenamed
{
	;
}
				nameRenamed
			)
		;

nameRenamedDecorated:	#(tt:B_CPRED 
				nameRenamed
{
	;
}
			)
			|
			nameRenamed
		;

nameRenameDecoratedInverted:	#(tt:B_TILDE 
					nameRenamedDecorated
{
	;
}
				)
			|	nameRenamedDecorated
		;

list_identifier	: 	#(tt:B_COMMA
		 		list_identifier
{
	;
}
				n1:B_IDENTIFIER
{
	;
}
			)
			|	n2:B_IDENTIFIER
{
	;
}
		;

//hacemos que list predicate tambien devuelve un stringbuffer...

listPredicate returns [StringBuffer st]
{
 st= new StringBuffer("");
 StringBuffer tmp1 = new StringBuffer();
 StringBuffer tmp2 = new StringBuffer();

}:			#(tt:B_COMMA
		 	tmp2 =	listPredicate
			tmp1 = 	predicate
{
	PrintToStringln(" ; " +tmp1+" ; ");
}
			)
			|
			tmp1 =	predicate
{
	PrintToStringln( tmp1 +"; ");
}
;

a_func_call	:	
        #(A_FUNC_CALL
            afc
        )	
    ;

afc		:	
        #(FUNC_CALL_PARAM
            afc
            tmp1=	listPredicate
        )
    |
        #(t1:B_QUOTEIDENT
            afc
            afc
        )
    |	nameRenamed
    ;

list_func_call	:	
        #(tt:B_COMMA
            list_func_call
            list_func_call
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
			tmp1 =	predicate
        )
    |
        #(t2:B_OUT	 	
            list_func_call
            func_call
        )
    |
        #(INSET
            list_func_call
			tmp1 =	predicate
        )
    |
        #(t4:B_BECOME_ELEM
            list_func_call
			tmp1 =	predicate
        )
    |
        a_func_call
    ;



/** 
 *  PREDICATE 
 **/

predicate returns [StringBuffer st]
{
 st= new StringBuffer("");
 StringBuffer tmp1 = new StringBuffer();
 StringBuffer tmp2 = new StringBuffer();
}:	
        #(t1:B_AND			
            tmp1 = predicate
            tmp2 = predicate
{
	st =  tmp1;
	st.append ( " && " );
	st.append( tmp2);
}
        )	
|	
        #(t2:"or"
            tmp1 = predicate
            tmp2 = predicate

{
	st = tmp1;
	st.append(" || ");
	st.append(tmp2);
}	
        )
|
        #(t3:B_IMPLIES
            tmp1 =	predicate
			tmp2 =	predicate
        )
|
        #(t4:B_EQUIV
        tmp1 =	predicate
			tmp2 =	predicate
			)
			|
			#(t5:B_MULT
		 	tmp1 =	predicate
			 tmp2 =	predicate
			
{	st = tmp1;
	st.append(" * ");
	st.append(tmp2);
}
			)
			|	
			#(t6:B_POWER
			tmp1 =	predicate
{
	;
}
			tmp2 = 	predicate
			)
			|
			#(t7:B_DIV
	  		tmp1 =	predicate
			 tmp2 =	predicate
{
	st = tmp1;
	st.append(" / ");
	st.append(tmp2);
}
			)
			|
			#(t8:"mod"
	  		tmp1 =	predicate
			 tmp2 =	predicate
{
	st = tmp1;
	st.append(" %");
	st.append(tmp2);
}
			)
			|
			#(t9:UNARY_ADD
{
	;
}
			tmp1 = 	predicate
			)
			|
			#(t10:UNARY_MINUS
{
	;
}
			 tmp1 =	predicate
			)
			|
		 	#(t11:B_ADD 
	  		tmp1 =	predicate
			 tmp1 =	predicate
{
	st = tmp1;
	st.append("  + ");
	st.append(tmp2);
}
			)
			|
			#(t12:B_MINUS
		 	tmp1 =	predicate
			 tmp2 =	predicate
{
	st = tmp1;
	st.append("  - ");
	st.append(tmp2);
}
			)
			|
			#(t13:B_EQUAL
	 		tmp1 =	predicate
			 tmp2 =	predicate
{
	st = tmp1;
	st.append("  == ");
	st.append(tmp2);
}
			)
			|
			#(t14:B_LESS
		 	tmp1 =	predicate
			tmp2 =	predicate
{
	st = tmp1;
	st.append("  < ");
	st.append(tmp2);
}			)
			|
			#(t15:B_GREATER
	 		tmp1 =	predicate
			tmp2 =	predicate
{
	st = tmp1;
	st.append("  > ");
	st.append(tmp2);
}
			)
			|
			#(t16:B_NOTEQUAL
			tmp1=	predicate
			tmp2 =	predicate
{
	st = tmp1;
	st.append("  != ");
	st.append(tmp2);
}
			)
			|
			#(t17:B_LESSTHANEQUAL
		 	tmp1 =	predicate
			tmp2 =	predicate
{
	st = tmp1;
	st.append("  <= ");
	st.append(tmp2);
}
			)
			|
			#(t18:B_GREATERTHANEQUAL
			tmp1 =	predicate
			tmp2 =	predicate
{
	st = tmp1;
	st.append("  >= ");
	st.append(tmp2);
}
			)
			|
			#(t19:B_INSET
			tmp1 =	predicate
{
	;
}
			tmp2 =	predicate
			)
			|
			#(t20:B_NOTINSET
			tmp1 =	predicate
{
	;
}
			tmp2 =	predicate
			)
			|
			#(t21:B_SUBSET
			tmp1 =	predicate
{
	;
}
			tmp2 =	predicate
			)
			|
			#(t22:B_NOTSUBSET
			tmp1 =	predicate
{
	;
}
			tmp2 =	predicate
			)
			|
			#(t23:B_STRICTSUBSET
			tmp1 =	predicate 	
{
	;
}
			tmp2 =	predicate
			)
			|
			#(t24:B_NOTSTRICTSBSET
			tmp1 =	predicate 	
{
	;
}
			tmp2 =	predicate
			)
			|
			#(t25:B_CONCATSEQ
			tmp1 =	predicate 	
{
	;
}
			tmp2 =	predicate
			)
			|
			#(t26:B_PREAPPSEQ
			tmp1 =	predicate 	
{
	;
}
			tmp2 =	predicate
			)
			|
			#(t27:B_APPSEQ
			tmp1 =	predicate
{
	;
}
			tmp2 =	predicate
			)
			|
			#(t28:B_PREFIXSEQ
			tmp1 =	predicate
{
	;
}
			tmp2 =	predicate
			)
			|
			#(t29:B_SUFFIXSEQ
		 	tmp1 =	predicate
{
	;
}
			tmp2 =	predicate
			)
			|	
            #(t30:B_RELATION		
                tmp1 =	predicate
{
	;
}
                tmp2 =	predicate
            )
			|	
            #(t31:B_PARTIAL
                tmp1 =	predicate
{
	;
}
                tmp2 =	predicate
            )
			|	
            #(t32:B_TOTAL
                tmp1 =	predicate
{
	;
}
                tmp2 =	predicate
            )
			|	
            #(t33:B_PARTIAL_INJECT
	tmp1 =	predicate
{
	;
}
                tmp2 =	predicate
            )
			|	
            #(t34:B_TOTAL_INJECT
	tmp1 =	predicate
{
	;
}
                tmp2 =	predicate
            )
			|	
            #(t35:B_PARTIAL_SURJECT
	tmp1 =	predicate
{
	;
}
                tmp2 = 	predicate
            )
			|
	        #(t36:B_TOTAL_SURJECT
	tmp1 =	predicate
{
	;
}
                tmp2 =	predicate
            )
			|
	        #(t37:B_BIJECTION
 		tmp1 =	predicate
{
	;
}
                	tmp2 =	predicate
            )
			|
	        #(t38:B_DOMAINRESTRICT
		tmp1 =	predicate
{
	;
}
                	tmp2 =	predicate
            )
			|
	        #(t39:B_RANGERESTRICT
		tmp1 =	predicate
{
	;
}
		tmp2 =	predicate
            )
			|
	        #(t40:B_DOMAINSUBSTRACT
		tmp1 =	predicate
{
	;
}
		tmp2 =	predicate
            )
			|
	        #(t41:B_RANGESUBSTRACT		
		tmp1 =	predicate 
{				;
} 	
		tmp2 =	predicate
)
			|
	        #(t42:B_OVERRIDEFORWARD		
		tmp1 =	predicate 
{				;
} 
		tmp2 =	predicate
)
			|
	        #(t43:B_OVERRIDEBACKWARD 	
		tmp1 =	predicate
{				;
} 
		tmp2 =	predicate
)
			|
	        #(t44:B_RELPROD 		
		tmp1 =	predicate 
{				;
} 
		tmp2 =	predicate
)
			|
	        #(t45:B_UNION 
		tmp1 =	predicate
{				;
}
		tmp2 =	predicate
)
			|
	        #(t46:B_INTER
		tmp1 =	predicate
{
	;
}
		tmp2 =	predicate
				)
			|	#(t48:B_MAPLET
		tmp1 =	predicate
{
	;
}
		tmp2 =	predicate
				)
			|	#(t49:LIST_VAR
		tmp1 =	 predicate
{
	;
}
		tmp2 =	predicate
				)
			|	#(B_NOT	
{
	;
}
		tmp1 =	predicate
)
			|	#(B_RAN
{
	;
}
		tmp2 =	predicate
)
			|	#(B_DOM
{
	;
}
		tmp1 =	predicate
)
			|	cset_description
			;

cset_description :
				basic_sets 
			|	cbasic_value
			|	#("bool"
{
	;
}
		tmp1 =	predicate
{
	;
}
				)
			|
				#(B_BRACKOPEN
{
	;
}
				tmp1 =	listPredicate
{
	;
}
				)
			|
				#(t2:B_RANGE 		
		tmp1 =	predicate
{
	;
}
		tmp2 =	predicate
				)
			|	t3:B_EMPTYSET
{
	;
}
			|	#(t4:B_CURLYOPEN
{
	;
}
				 			cvalue_set
{
	;
}
				)
			|
				t1:B_SEQEMPTY
{
	;
}
			|	is_record 
			|	quantification
			|	q_lambda
		;

// Dans un ensemble il peut y avoir 
cvalue_set	:		#(t1:B_SUCH
			 		list_var
{
	;
}
		tmp1 =	 predicate
				)
			|	#(t2:B_COMMA
			 		cvalue_set
{
	;
}
		tmp1 =	predicate
				)
			|
		tmp1 =	predicate
		;

cbasic_value	:		t1:B_ASTRING
{
	;
}
			|	t2:B_NUMBER
{
	;
}
			|	#(B_TILDE
				tmp1 =	predicate
{
	;
}
				)
			|	nameRenamedDecorated
			|	#(B_LPAREN
				tmp1 =	predicate
{
	;
}
					 list_New_Predicate
{
	;
}
				)
			|	#(PARENT
{
	;
}
					pred_func_composition
{
	;
}
				)
			|	#(B_QUOTEIDENT 
		 		tmp1 =	predicate
{
	;
}
		 		tmp2 =	predicate 		
		 		 )
			|	#(APPLY_TO
				tmp1 =	predicate
{
	;
}
				tmp2 =	 predicate
{
	;
}
				)
			|	"TRUE"
{
	;
}
			|	"FALSE"
{
	;
}
		;

pred_func_composition:		#(B_SEMICOLON 
					pred_func_composition
{
	;
}
				tmp1 =	predicate
				)
			|	#(t2:B_PARALLEL  
					pred_func_composition
{
	;
}
				tmp1=	predicate
				)
			|	#(t3:B_COMMA	 
					pred_func_composition
{
	;
}
				tmp1 =	predicate
				)
			|	tmp1 =	predicate
		;

basic_sets	:	t1:"INT"
{
	;
}
        |	t2:"INT1"
{
	;
}
	|	t3:"INTEGER"
{
	;
}
        |	t4:"INTEGER1"
{
	;
}
        |	t5:"BOOL"
{
	;
}
        |	t6:"NAT"
{
	;
}
        |	t7:"NAT1"
{
	;
}
	|	t8:"NATURAL"
{
	;
}
	|	t9:"NATURAL1"
{
	;
}
	|	t10:"STRING"{
	;
}
		;

quantification	:		#(t70:B_FORALL
{
	;
}
					list_var
{
	;
}
				tmp1 =	predicate
{
	;
}
				)
			|	#(t71:B_EXISTS
{
	;
}
					list_var
{
	;
}
				tmp1 =	predicate
{
	;
}
				)
		;

// Attention il peut y avoir des parentheses
// Mais on les gardes pas

q_lambda	:		#(t1:B_LAMBDA
{
	;
} 
					q_operande
				)
			|	#(t2:"PI"
{
	;
} 
					q_operande
				)
			|	#(t3:"SIGMA"
{
	;
}
					q_operande
				)
			|	#(t4:"UNION"
{
	;
}
					 q_operande
				)
			|	#(t5:"INTER"
{
	;
}
					 q_operande
				)
		;

q_operande	:	#(t1:B_SUCH
				list_var 
{
	;
}
			tmp1 =	predicate
{
	;
}
			tmp2 =	predicate
{
	;
}
			)
		;

// Dans le second cas il y a un blanc car pas de ( pour separer
list_var	:	#(B_LPAREN
{
	;
}
				list_identifier
{
	;
}
			)
			|
{
	;
}
				list_identifier 
		;




// END Of FILE BCodGenerator.g

















