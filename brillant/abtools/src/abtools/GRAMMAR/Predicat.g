
// 
// 	Author		:	Boulanger Jean-Louis
//	Email		:	jl.boulanger@wanadoo.fr
// 	File		:	Predicat.g
//	Date		:	Creation 3/09/2001
//	Descripton	:	Another B Parser written in ANTLR
//
//	
//	Copyright 2001-2005 Boulanger Jean-Louis
//

// Releases
//	September 3 2001	v 0.1 	Creation
//
//	May	  2002		v 0.1.1
//		- Modify for use JAVA 2 (1.4) and ANTLR 2.7.2a
//
//	August	  2002		v 0.1.2
//		- Modify some commentary and prepare the integration in abtools
//  April     2004      v 0.2
//      - Restructuring and Packaging
//  August    2005      v 0.3
//      - pretty printing
//      - introduce DIGIT and ALPHA rules
//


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

//	import MyNode;
//	import ASTterme;
}

/**
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

// Define a Parser, calling it PredicateParser
// ---------------------------------------------

class PredicatParser extends Parser;
options 
{
    	exportVocab			=	Predicat;	// Call its vocabulary "predicate" 
    	k				=	1 ;		// k tokens lookahead

    	codeGenMakeSwitchThreshold 	= 	2;  		// Some optimizations
    	codeGenBitsetTestThreshold 	= 	3;

//defaultErrorHandler = false;     // Don't generate parser error handlers

    	buildAST 			= 	true;
        ASTLabelType 			= 	"MyNode";
} 


// Indtroduce some behaviours....
{
	string module = "predicate.g";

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
}

// Grammar begin  HERE
// -------------------

/**
 *	La regle de base permettant de realiser le parsing
 **/	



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
// * 	      (110)  /<: /<<: <: <<: 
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


analyse_predicate :		predicate
			|	 /* Empty source files are *not* allowed.  */
                                {
                                        System.err.println ( "Warning : Empty predicate !" );
                                        errors.WSyntaxic   ( module, "The file is empty" );
                                }
		;


// PREDICATE => No typing
predicate	:		clogical_1 		
				( 	B_IMPLIES^
					clogical_1
				)*
		;

protected
clogical_1	:		clogical_2 
				( 
					(	"or"^  
					| 	B_AND^ 
					)
			 		clogical_2
				)*
		;

// On inhibe juste le typing
protected
clogical_2	:		csubset_description
			 	( 
					( 	B_EQUIV^ 
				    	|	B_EQUAL^  
					) 
					csubset_description
				)*
		;

protected
csubset_description:		cextended_pair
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

protected
cextended_pair	:		carithmetic_3	
				( 
					a:B_COMMA^ 
{
	#a.setType(LIST_VAR);
}
					carithmetic_3 
				)*
		;

protected
carithmetic_3	:		csequence_description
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
csequence_description:		cset_description 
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
cset_description :		"bool"^ B_LPAREN! expression B_RPAREN!
			|	cfunctional_set
		;

protected
cfunctional_set	:		cfunctional_const_set 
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
cfunctional_const_set:		cset_constructors     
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
cset_constructors:		cpaire 
				(
					(	B_UNION^
					|	B_INTER^
					)
					cpaire
				)*
		;

protected
cpaire		:		carithmetic_0	( B_MAPLET^ carithmetic_0)*
		;

protected
carithmetic_0	:		carithmetic_1 	( ( B_POWER^ |B_MULT^)		carithmetic_1)*	
		;

protected
carithmetic_1	:		carithmetic_2 	( (B_DIV^ | "mod"^) 		carithmetic_2)*
		;

protected
carithmetic_2	:		cbases 	( (B_ADD^ | B_MINUS^) 			cbases)*
		;

// Dans la regle suivante on remplace <t,u> par [t,u]
protected
cbases		:		B_SEQEMPTY
			|	B_BRACKOPEN^ 	listPredicate B_BRACKCLOSE!
			|	c:B_LESS^       {#c.setType(B_BRACKOPEN);}	listPredicate B_GREATER!
			|	basic_sets
			|	cbasic_value (B_RANGE^ carithmetic_0)?		// Il y avait predicate
			|	B_EMPTYSET
			|	B_CURLYOPEN^ cvalue_set B_CURLYCLOSE!
			|	quantification
			|	q_lambda
		;

// Dans un ensemble il peut y avoir 
protected
cvalue_set	:		(list_var B_SUCH) 	=> list_var 	 B_SUCH^  expression
			|				   predicate 	(B_COMMA^ predicate)*
		;

// Dans la egle on renomme +aa en unary_add aa idem avec -
protected
cbasic_value	:		a:B_ADD^   {#a.setType(UNARY_ADD);} 	cunary_basic_value_inverted
			|	b:B_MINUS^ {#b.setType(UNARY_MINUS);} 	cunary_basic_value_inverted
			|						cunary_basic_value_inverted
			|	B_ASTRING
			|	is_rec
			|	"TRUE"^ 
			|	"FALSE"^
		;

// On a eu un cas ff~(..)~[ .. ]~
protected
cunary_basic_value_inverted:	cunary_basic_value (B_TILDE^)?
		;

protected
cunary_basic_value:		predInvertedParamInvertedQuoted 
				(	c:B_BRACKOPEN^ {#c.setType(APPLY_TO);}  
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
predInvertedParamInverted:	predInvertedParam (B_TILDE^)?
		;

protected
predInvertedParam:		predParentInverted (B_LPAREN^ list_New_Predicate B_RPAREN!)*
		;

protected
predParentInverted:		pred_parent (B_TILDE^)?
		;

protected
pred_parent	:		c:B_LPAREN^ {#c.setType(PARENT);}
				pred_func_composition
				B_RPAREN!
			|	nameRenamedDecorated 
		;

protected
pred_func_composition:		predicate 
				( 
					(	B_SEMICOLON^ 
					| 	B_PARALLEL^
// Il y avait ca juste pour les predicats si pb il faudra verifier pour expression
//					|	B_COMMA^
					) 
					predicate
				)* 
		;


protected
basic_sets	:		"INT"
			|	"INT1"
			|	"INTEGER"
			|	"INTEGER1"
			|	"BOOL"
			|	"NAT"
			|	"NAT1"
			|	"NATURAL"
			|	"NATURAL1"
		;

// Somes imaginaries tokens for conflict
dummy 		:
				UNARY_ADD
			|	UNARY_MINUS
		;


// My Predicate lexer
//--------------------

class PredicatLexer extends Lexer;
options 
{
    	exportVocab		=	Predicat;		// Call its vocabulary "Predicate" 

//    	filter			= 	false	;		// Don't filter but parse all
// 	tokenVocabulary		=	B	;    		// call the vocabulary "Predicate"

	caseSensitive		=	true	;		// In Predicate, the case is signifiant
	caseSensitiveLiterals	=	true	;		// In Predicate, the case is signifiant

	testLiterals		=	true	;		// automatically test for literals
    	k			=	5	;               // k characters of lookahead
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


B_LPAREN		: '('			;
B_COMMA			: ','			;
B_RPAREN		: ')'			;


B_PARALLEL 		: "||" 			;

B_DOUBLE_EQUAL 		: "==" 			;

B_MINUS 		: '-' 			;
B_ADD 			: '+' 			;

B_POWER 		: "**" 			;
B_MULT 			: '*' 			;
B_DIV 			: '/' 			;

B_AND 			: '&' 			; 

B_dollars 		: '$' 			;
B_OUT 			: "<--" 		; 
B_garde 		: "==>" 		;


B_SEMICOLON 		: ';' 			;

B_BECOME_ELEM 		: "::"  		;
B_SIMPLESUBST 		: ":=" 			;

B_IMPLIES 		: "=>" 			;
B_EQUIV 		: "<=>" 		;

B_INSET 		: ':' 			;
B_NOTINSET 		: "/:" 			;
B_SUBSET 		: "<:" 			;
B_NOTSUBSET 		: "/<:" 		;
B_STRICTSUBSET		: "<<:" 		;
B_NOTSTRICTSBSET 	: "/<<:" 		;

B_EMPTYSET 		: "{}" 			;

B_CURLYOPEN 		: '{' 			;
B_CURLYCLOSE 		: '}' 			;

B_EQUAL 		: '=' 			;
B_LESS 			: '<' 			;
B_GREATER 		: '>' 			;
B_NOTEQUAL 		: "/=" 			;
B_LESSTHANEQUAL 	: "<=" 			;
B_GREATERTHANEQUAL 	: ">=" 			;

B_PARTIAL 		: "+->" 		;
B_RELATION 		: "<->" 		;
B_TOTAL 		: "-->" 		;
B_PARTIAL_INJECT 	: ">+>" 		;
B_TOTAL_INJECT 		: ">->" 		;
B_PARTIAL_SURJECT 	: "+->>" 		;
B_TOTAL_SURJECT 	: "-->>" 		;
B_BIJECTION 		: ">->>" 		;
B_TILDE 		: '~' 			;

B_BRACKOPEN 		: '[' 			;
B_BRACKCLOSE 		: ']' 			;

B_QUOTEIDENT 		: "'" 			;

B_MAPLET 		: "|->" 		;

B_DOMAINRESTRICT 	: "<|" 			;
B_RANGERESTRICT 	: "|>" 			;
B_DOMAINSUBSTRACT 	:"<<|" 			;
B_RANGESUBSTRACT 	: "|>>" 		;
B_OVERRIDEFORWARD 	: "<+" 			;
B_OVERRIDEBACKWARD 	: "+>" 			;
B_RELPROD 		: "><"  		;


B_CONCATSEQ 		: '^' 			;
B_PREAPPSEQ 		: "->" 			;
B_APPSEQ 		: "<-" 			;		// We double the \ its a antlr constraints
B_PREFIXSEQ 		: "/|\\" 		;		// We double the \ its a antlr constraints
B_SUFFIXSEQ 		: "\\|/" 		;

B_RANGE 		: ".." 			;

B_UNION 		: "\\/" 		;		// We double the \ its a antlr constraints
B_INTER 		: "/\\" 		;		// We double the \ its a antlr constraints

B_LAMBDA 		: '%' 			;
B_FORALL 		: '!' 			;
B_EXISTS 		: '#' 			;


B_SEQEMPTY 		: "<>" | "[]" 		;

B_POINT 		: '.' 			;
//B_BECOME 		: ":(" 			; 
B_SUCH 			: '|' 			;

B_CPRED			: "$0"			;

protected 
DIGIT
:
        '0' .. '9'
;

protected
B_NUMBER 
options {
  	paraphrase = "a number";
}
    : 
        (DIGIT)+
;

protected 
ALPHA
:
      'a' .. 'z' 
    | 'A' .. 'Z'
;

B_ASTRING 
options {
  	paraphrase = "a string literal";
}  			: '"'! ( ~('"') )* '"'!	;


// a dummy rule to force vocabulary to be all characters (except special
// ones that ANTLR uses internally (0 to 2))
protected
VOCAB
options {
  	paraphrase = "an escape sequence";
}
:
	'\3'..'\377'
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
        (ALPHA) (ALPHA | DIGIT |'_')*			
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
		{ $setType(Token.SKIP); } 			// avant a virer des que possible { _ttype = Token.SKIP; }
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
