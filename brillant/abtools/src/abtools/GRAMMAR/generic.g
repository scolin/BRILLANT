
// 
// 	Author		:	Boulanger Jean-Louis	(jl.boulanger@wanadoo.fr)
// 	File		:	generic.g
//	Date		:	Creation 04/07/2001
//	Descripton	:	A PO Generator written in ANTLR
//
//	
//	Copyright 2001-2002 Boulanger Jean-Louis
//

// Releases
//	July 07 2001		v 0.1 	
//		- Creation
//
//	May	  2002		v 0.1.1
//		- Modify for use JAVA 2 (1.4) and ANTLR 2.7.2a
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
//-----------------------------------------------------------------------------


{
	import antlr.ASTFactory;
	import antlr.collections.ASTEnumeration;

// our packages
    import abtools.DEBUGGING.*;
    import abtools.ANTLR_TOOLS.*;
}

/**
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/


class generic extends Parser;
options 
{
	buildAST = true;
        importVocab     = B;
	exportVocab	= PO;
        ASTLabelType    = "MyNode";
}

{

// The main tree
	public ASTterme previous_gop;


// Somes generals sub-PO
	public static 	MyNode 	A	=	null;
	public static	MyNode 	B	=	null;
	public static 	MyNode 	context	=	null;


// Somes generals informations
	public static   MyNode I;
	public static   MyNode C;
	public static   MyNode P;
	public static   MyNode INIT;



// The Proof obligations
	public static   MyNode POinit 	=	 null;

	
	private void generateContext()
	{
		MyNode tmp =  #([BTRUE,"BTRUE"]);

		A = null;

		// ATTENTION
		// define A 
		// define B

		if (C != null)
			tmp	= (MyNode) astFactory.dupTree(#C) ;
		if (P != null)
			tmp	= #([B_AND,"&"], #tmp, #P);

		context = tmp;
	}

	public void setPreviousGOP(ASTterme ast)
	{
		ASTFactory astFactory = new ASTFactory();
		astFactory.setASTNodeType("MyNode");

// Memorized
		previous_gop 	= ast;

// Prepared the INVARIANT
		I            	= (MyNode) ast.getI();
//		I.setComment("INVARIANT");

// Prepared the C
		C		= (MyNode) ast.getC();
//		C.setComment("CONSTRAINTS");

// Prepared the P
		P		= (MyNode) ast.getP();
//		P.setComment("CONSTRAINTS");

// Prepared the INIT
		INIT		= (MyNode) ast.getINIT();
//		INIT.setComment("INITIALISATION");

		generateContext();
	}


	private void  poINITmch()
	{
		MyNode tmp1 = null;

		if (I != null)
			tmp1	= (MyNode) astFactory.dupTree(#I) ;
		else
			tmp1	= #([BTRUE,"BTRUE"]) ;

		if (INIT != null)
			tmp1 	= #([SUBST_TO,"[["], #INIT, #tmp1);
		else
			tmp1	= #([BTRUE,"BTRUE"]) ;

		if (context != null)
			POinit = #( [B_IMPLIES,"=>"], astFactory.dupTree(#context), #tmp1);
		else
			POinit = #tmp1;

//			POinit	= #(		[B_IMPLIES,"=>"]
//					, 	#([B_AND, "&"  ] , #C   , #P)
//					, 	#([APPLY_TO,"["] , #INIT, #I) 
//				); 
	}

	public  void generate()
	{
		ASTFactory astFactory = new ASTFactory();
		astFactory.setASTNodeType("MyNode");

		poINITmch();
	}

	public MyNode getPO()
	{
		return (MyNode) POinit;
	}
}

rule :
	"bouffon"
;

// Somes imaginaries tokens for manipulate PO
dummy	:
		APO
//	|	SUBST_TO
	|	BTRUE
;
