
// 
// 	Author		:	Boulanger Jean-Louis
//	Email		:	jean.louis.boulanger@wanadoo.fr
// 	File		:	Expression.g
//	Date		:	Creation 10/07/2003
//	Descripton	:	Another B Parser written in ANTLR
//
//	
//	Copyright 2003-2004 Boulanger Jean-Louis
//

// Releases
//  July 2003	            v 0.1
//     	- Creation
//  July 2004               v 0.2
//      -Restructuring and packaging
//  September 2004          v 0.3
//      - Pretty Print
//      - Change LExpression in Expression
//  November 2004
//      - Add basic functor
//  August   2005
//      - Correct Identifer rules by introduction of protected rules
//        called DIGIT and ALPHA 
//  May 2007
//      - Pretty printing
//      - Modification de la prise en compte des ensembles d'elements


//
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
//

header
{
    package abtools.GRAMMAR;
}

// Import the necessary classes 
// -----------------------------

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

// Define a Parser, calling it ExpressionParser
// ---------------------------------------------

class ExpressionParser extends Parser;
options 
{
    exportVocab			=	ExpressionLexer;	// Call its vocabulary "predicate" 
    k				=	2;		        // k tokens lookahead

    codeGenMakeSwitchThreshold 	= 	2;  		    	// Some optimizations
    codeGenBitsetTestThreshold 	= 	3;

    //defaultErrorHandler = false;                  		// Don't generate parser error handlers

    buildAST 			= 	true;
    ASTLabelType 		= 	"MyNode";
} 


// Indtroduce some behaviours....
{
	String module = "Expression.g";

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

}


// Grammar begin  HERE
// -------------------

/**
 *	La regle de base permettant de realiser le parsing
 **/	

analyse_expression :	
            expression
    |	 /* Empty source files are *not* allowed.  */
        {
            System.err.println ( "Warning : Empty expression !" );
            errors.WSyntaxic   ( module, "Expression is empty" );
        }
    ;

analyse_predicate :	
            predicate
    |	 /* Empty source files are *not* allowed.  */
        {
            System.err.println ( "Warning : Empty predicate !" );
            errors.WSyntaxic   ( module, "Predicat is empty" );
        }
    ;

// A (possibly-qualified) B identifier.  
// We start with the first B_IDENTIFIER 
// and expand its name by adding dots and following B_IDENTIFIER

// Dans cette regle, nous introduisons la gestion de la table des symboles 
nameRenamed	:
        B_IDENTIFIER 
        (
            B_POINT^ 
            B_IDENTIFIER
        )*
;

nameRenamedDecorated:
        nameRenamed 
        (
            B_CPRED^
        )?
;

// Some usefull list of specific objects

/**
 * Is_rec 	is applicable for no typing predicate
 * Is_record    is applicable for    typing predicate (expression)
 **/

is_struct	:
        "struct"^ 
            B_LPAREN! 
                listRecord 
            B_RPAREN!
;

is_rec:
        "rec"^
            B_LPAREN! 
                listRecord 
            B_RPAREN!
;

is_record	:
        is_rec
    |	is_struct
;

listRecord	:
        a_record 
        (   
            B_COMMA^ 
            a_record
        )*
;

/**
 *
 * Attention a ne pas mettre n'importe quoi ....
 *	- ne pas oublie que ca peut etre un autre record (01/2001)
 *
 * On change le : en SELECTOR pour retirer les conflits dans les treewalker
 **/
a_record	:	
                (B_IDENTIFIER B_INSET^) => B_IDENTIFIER a:B_INSET^ {#a.setType(B_SELECTOR);} cfunctional_set
	|	cfunctional_set
	|	is_struct
;


listPredicate	:
        predicate 
        ( 
{
System.out.println("ListPredicate");
}
            b:B_COMMA^  {#b.setType(ELEM_SET);} 
            predicate
        )*
;

list_identifier	:
        B_IDENTIFIER  
        ( 
            B_COMMA^ 
            B_IDENTIFIER 
        )*
;

list_New_Predicate:
        new_predicate
        (
            B_COMMA^ 
            new_predicate
        )*
;

new_predicate	:
        expression
        (
            (	B_SEMICOLON^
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
clogical_2	:
	csubset_description
	( 
		( 	
                	B_EQUIV^ 
		|	B_EQUAL^  
		) 
		csubset_description
	)*
;

csubset_description:
// May 2007
// BJL : probleme entre x,y : X et x,y
	(cextended_pair 
	 ( 
				B_SUBSET^
				|	B_NOTSUBSET^
				|	B_STRICTSUBSET^
				|	B_NOTSTRICTSBSET^
				)) =>
		( cextended_pair
			(
				( 
					B_SUBSET^
				|	B_NOTSUBSET^
				|	B_STRICTSUBSET^
				|	B_NOTSTRICTSBSET^
				)
				carithmetic_3
			)
		)
	|	carithmetic_3
;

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
cset_description :
                "bool"^ B_LPAREN! expression B_RPAREN!
	|	cfunctional_set
;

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

cset_constructors:
                cpaire 
				(
					(	B_UNION^
					|	B_INTER^
					)
					cpaire
				)*
;

cpaire		:
                carithmetic_0	( B_MAPLET^ carithmetic_0)*
;

carithmetic_0	:
                carithmetic_1 	( ( B_POWER^ |B_MULT^)		carithmetic_1)*	
;

carithmetic_1	:
                carithmetic_2 	( (B_DIV^ | "mod"^) 		carithmetic_2)*
;

carithmetic_2	:
                cbases 		( (B_ADD^ | B_MINUS^) 		cbases)*
;

// Dans la regle suivante on remplace <t,u> par [t,u]
cbases		:
                	B_SEQEMPTY
		|	B_BRACKOPEN^ 					listPredicate B_BRACKCLOSE!
		|	c:B_LESS^       {#c.setType(B_BRACKOPEN);}	listPredicate B_GREATER!
		|	basic_sets
		|	cbasic_value 	(B_RANGE^ carithmetic_0)?		// Il y avait predicate
		|	B_EMPTYSET
		|	B_CURLYOPEN^ 	cvalue_set 		B_CURLYCLOSE!
		|	quantification
		|	q_lambda
;

// Dans un ensemble il peut y avoir 
cvalue_set	:
                	(alist_var B_SUCH) 	=> 	alist_var 	 B_SUCH^  expression
// BJL - May 2007 retrait suite a probleme, passage a listpredicate 
//       |	    			       		predicate 	(B_COMMA^ predicate)*
	|						listPredicate
{
System.out.println("Predicate - CURLYOPEN - list de predicat");
}
;

// Dans la egle on renomme +aa en unary_add aa idem avec -
cbasic_value	:
                		a:B_ADD^   {#a.setType(UNARY_ADD);} 	cunary_basic_value_inverted
			|	b:B_MINUS^ {#b.setType(UNARY_MINUS);} 	cunary_basic_value_inverted
			|			                    	cunary_basic_value_inverted
			|	B_ASTRING
			|	is_record
			|	"TRUE"^ 
			|	"FALSE"^
;

// On a eu un cas ff~(..)~[ .. ]~
cunary_basic_value_inverted:
	            cunary_basic_value (B_TILDE^)?
;

cunary_basic_value:
                predInvertedParamInvertedQuoted 
				(	c:B_BRACKOPEN^ {#c.setType(APPLY_TO);}  
						predicate 
					B_BRACKCLOSE!
				)?
			|	B_NUMBER
;

// Attention on en fait peut etre beaucoup
//		( ....)' (.....)
predInvertedParamInvertedQuoted:
				predInvertedParamInverted 
				(
					B_QUOTEIDENT^ predInvertedParamInverted
				)*
;

predInvertedParamInverted:	
 			       	predInvertedParam (B_TILDE^)?
		;

predInvertedParam:
				predParentInverted (B_LPAREN^ list_New_Predicate B_RPAREN!)*
		;

// For all functor who are reserved word in B grammar.
// in some case I can write ran(f) or ran f
predParentInverted:
	(	
                    r:"ran"^  {#r.setType(B_RAN);}  	 
		|   n:"not"^  {#n.setType(B_NOT);}  	
		|   d:"dom"^  {#d.setType(B_DOM);} 
                |   e:"min"^  {#e.setType(B_MIN);}  
                |   f:"max"^  {#f.setType(B_MAX);}
                |   g:"card"^ {#g.setType(B_CARD);} 	 
        )?
        pred_parent (B_TILDE^)?
;

pred_parent	:
                c:B_LPAREN^ {#c.setType(PARENT);}
                    pred_func_composition
		B_RPAREN!
	|	nameRenamedDecorated 
;

pred_func_composition:
                predicate 
			( 
				(	B_SEMICOLON^ 
				| 	B_PARALLEL^
// Il y avait ca juste pour les predicats si pb il faudra verifier pour expression
//				|	B_COMMA^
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

logical_1	:
                logical_2 		(("or"^ | B_AND^) 	logical_2)*
;

logical_2	:
	subset_description
	( 
                ( 	B_EQUIV^ 
		|	B_EQUAL^  
		)   
		subset_description
	)*
;

subset_description:
// May 2007
// BJL : probleme entre x,y : X et x,y
		(extended_pair
				(
					( 	B_SUBSET^
					|	B_NOTSUBSET^
					|	B_STRICTSUBSET^
					|	B_NOTSTRICTSBSET^
					|	B_INSET^	// Il faut pouvoir prendre en compte f(xx) : T
					)
					arithmetic_3
				)
		) =>
		( extended_pair
			(
				( 	B_SUBSET^
				|	B_NOTSUBSET^
				|	B_STRICTSUBSET^
				|	B_NOTSTRICTSBSET^
				|	B_INSET^	// Il faut pouvoir prendre en compte f(xx) : T
				)
				arithmetic_3
			)
		)
	|	arithmetic_3
;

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

sequence_description:
                set_description 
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
	|	functional_set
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

basic_constructors:
    new_couple 
    (
        (	B_UNION^
        |	B_INTER^
        )
        new_couple
    )*
;

new_couple	:
    arithmetic_0
    (
        B_MAPLET^
        arithmetic_0
    )*
;

arithmetic_0	:	
    arithmetic_1 	
    ( 
        (
            B_POWER^ 
        |   B_MULT^
        )
        arithmetic_1
    )*	
;

arithmetic_1	:
    arithmetic_2 	
    ( 
        (
            B_DIV^
        |   "mod"^
        )
        arithmetic_2
    )*
;

arithmetic_2:
    bases
    ( 
        (
            B_ADD^   
        |   B_MINUS^
        )
        bases
    )*
;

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
value_set	:
            (alist_var B_SUCH) 	=> 	alist_var 	(B_SUCH^  expression)
// May 2007 - BJL 
//    |	            		 	predicate 	(B_COMMA^ predicate)*
	|				listPredicate
{
System.out.println("CURLYOPEN - list de predicat");
}
	;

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
unary_basic_value_inverted:
	unary_basic_value (B_TILDE^)?
;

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

expInvertedParamInvertedQuoted:	
    expInvertedParamInverted 
    (
        B_QUOTEIDENT^ expInvertedParamInverted
    )*
    // Attention on en fait peut etre beaucoup
    //			( ....)' (.....)
;

expInvertedParamInverted:
	expInvertedParam (B_TILDE^)?
;

expInvertedParam:
    expParentInverted 
    (
        B_LPAREN^ 
        list_New_Predicate 
        B_RPAREN!
    )*
;

expParentInverted	:
	(
                    r:"ran"^  {#r.setType(B_RAN);}
		|   n:"not"^  {#n.setType(B_NOT);}
		|   d:"dom"^  {#d.setType(B_DOM);}
                |   e:"min"^  {#e.setType(B_MIN);} 
                |   f:"max"^  {#f.setType(B_MAX);} 
                |   g:"card"^ {#g.setType(B_CARD);} 
	)?
	expression_parent (B_TILDE^)?
;

expression_parent:
    c:B_LPAREN^ 
{
	#c.setType(PARENT);
}
        expression_func_composition
        B_RPAREN!
    |	nameRenamedDecorated 
;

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

q_quantification:
        alist_var 
        B_POINT!
        B_LPAREN! 
            expression 
        B_RPAREN!
;

// Attention il peut y avoir des parentheses
// Mais on les gardes pas

// Il y a de nombreux cas posant des pb d'ambiguite
//
q_lambda	:	
        (	B_LAMBDA^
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
q_operande	:
        alist_var
        B_POINT!
        B_LPAREN!
            expression
        B_SUCH^
            expression
        B_RPAREN!
;

alist_var:
	 	(B_LPAREN) =>	B_LPAREN^   list_identifier B_RPAREN!
    |                               list_identifier 
;

// Somes imaginaries tokens for conflict
dummy 		:
        UNARY_ADD
    |	UNARY_MINUS

    |	APPLY_TO
    |	B_SELECTOR	// le quote permettant de choisir un element d'une strucure
    |	LIST_VAR
    |   ELEM_SET	// Ensemble des elemnts d'un ensemble
    |	PARENT

// Basic Functor        
    |	B_NOT
    |	B_DOM
    |	B_RAN
    |   B_MIN
    |   B_MAX
    |   B_CARD
    |   B_MOD
;

// My Expression lexer
//--------------------
{

	import java.io.*;

	import antlr.debug.misc.*;
	import antlr.DumpASTVisitor;

// Our Packages
	import abtools.DEBUGGING.*;
    import abtools.ANTLR_TOOLS.*;
}

class ExpressionLexer extends Lexer;
options 
{
    importVocab                 =   ExpressionLexer;
    exportVocab		            =	Expression;		
	caseSensitive		        =	true	;
	caseSensitiveLiterals	    =	true	;

	charVocabulary              =   '\u0003' .. '\uFFFF';
	codeGenBitsetTestThreshold  =   20;

	testLiterals	    	    =	true	;		    // automatically test for literals
    k			                =	4	;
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


B_OUT 	    		: "<--" 		; 
B_garde     		: "==>" 		;

B_BECOME_ELEM   	: "::"  		;
B_SIMPLESUBST   	: ":=" 			;
SUBST_TO            : "[["          ;

B_LPAREN    		: '('			;
B_COMMA 			: ','			;
B_RPAREN    		: ')'			;


B_PARALLEL  		: "||" 			;

B_DOUBLE_EQUAL 		: "==" 			;

B_MINUS 	    	: '-' 			;
B_ADD   			: '+' 			;

B_POWER     		: "**" 			;
B_MULT 			    : '*' 			;
B_DIV 		    	: '/' 			;

B_AND 	    		: '&' 			; 

B_dollars   		: '$' 			;

B_SEMICOLON 		: ';' 			;

B_IMPLIES 	    	: "=>" 			;
B_EQUIV     		: "<=>" 		;

B_INSET 	    	: ':' 			;
B_NOTINSET 	    	: "/:" 			;
B_SUBSET    		: "<:" 			;
B_NOTSUBSET 		: "/<:" 		;
B_STRICTSUBSET		: "<<:" 		;
B_NOTSTRICTSBSET 	: "/<<:" 		;

B_EMPTYSET 		    : "{}" 			;

B_CURLYOPEN 		: '{' 			;
B_CURLYCLOSE 		: '}' 			;

B_EQUAL 		    : '=' 			;
B_LESS 		    	: '<' 			;
B_GREATER   		: '>' 			;
B_NOTEQUAL 		    : "/=" 			;
B_LESSTHANEQUAL 	: "<=" 			;
B_GREATERTHANEQUAL 	: ">=" 			;

B_PARTIAL 		    : "+->" 		;
B_RELATION 	    	: "<->" 		;
B_TOTAL      		: "-->" 		;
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

B_RANGE 	    	: ".." 			;

B_UNION     		: "\\/" 		;		// We double the \ its a antlr constraints
B_INTER 	    	: "/\\" 		;		// We double the \ its a antlr constraints

B_LAMBDA    		: '%' 			;
B_FORALL    		: '!' 			;
B_EXISTS    		: '#' 			;


B_SEQEMPTY 	    	: "<>" | "[]" 		;

B_POINT 		    : '.' 			;
//B_BECOME 		    : ":(" 			; 
B_SUCH 			    : '|' 			;

B_CPRED			    : "$0"			;

B_NUMBER 
options { paraphrase = "a number";}
    : 
        (DIGIT)+ 		;

protected
DIGIT :
        '0'..'9'
;

B_ASTRING 
options { paraphrase = "a string literal";}
    : 
        '"'! ( ~('"') )* '"'!	
    ;


// a dummy rule to force vocabulary to be all characters (except special
// ones that ANTLR uses internally (0 to 2))
protected
VOCAB
options { paraphrase = "an escape sequence";}
    :
        '\3'..'\377'
    ;

protected
ALPHA
 	:	'a'..'z' 
 	|	'A'..'Z'
	//For Unicode compatibility (from 0000 to 00ff)
	|	'\u00C0' .. '\u00D6'
	|	'\u00D8' .. '\u00F6'
	|	'\u00F8' .. '\u00FF'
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
        (ALPHA|'_') (ALPHA|DIGIT|'_')*
    ;


WS
options { paraphrase = "white space";}
    :
        (	' '
		|	'\t'
		|	'\f'
		// handle newlines
		|	(	"\r\n"  // Evil DOS
			|	'\r'    // Macintosh
			|	'\n'    // Unix (the right way)
			)
			{ newline(); }
		)
		{ $setType(Token.SKIP); } 			// avant a virer des que possible { _ttype = Token.SKIP; }
	;


// multiple-line comments
ML_COMMENT
options { paraphrase = "a comment";}
    :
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

// End of file Expression.g
