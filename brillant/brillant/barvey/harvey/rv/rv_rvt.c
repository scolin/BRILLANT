/*****************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.9  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.8  2003/05/23 19:22:05  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.7  2003/04/09 09:32:43  deharbe
 * Changed syntax of RV theory, so that variables must be explicitly
 * quantified.
 *
 * Set FLOTTER as the default clausification method for the theory.
 *
 * Revision 1.6  2003/04/07 09:50:54  deharbe
 * Added support for integers in front-end.
 *
 * Revision 1.5  2003/02/17 14:07:53  deharbe
 * Changed path of certification script so that it runs on configurations where
 * the current directory is not in the PATH.
 *
 * Revision 1.4  2003/02/10 16:31:12  deharbe
 * Fixed the following bugs:
 *   - made formula preprocessing work with subsumed paths elimination.
 *   - propositions appearing in axioms mixed with other kinds of literals
 *   are no longer abstracted away.
 *   - only hypothesis literals are used to construct the BDD that simplifies
 *   the goal in the subsumed paths elimination.
 *
 * Moved the PCL related code to a different location (a specific library).
 *
 * Adopted generally more efficient default settings.
 *
 * Revision 1.3  2003/01/21 10:34:57  deharbe
 * Incremental verification: fffffffffaster!
 *
 * Revision 1.2  2003/01/16 13:41:14  deharbe
 * Detect BDD overflow (and quit if that happens).
 * Simplifies goal with ground axioms.
 *
 * Revision 1.1.1.1  2002/12/17 16:27:19  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *
 * Author(s): David Deharbe
 *
 * Description: This file contains implementation of routines 
 * dealing with values of types RVTerm and RVTermList.
 *****************************************************************/
/* {{{ Include statements */
#include <assert.h>   /* for assert() */
#include <malloc.h>
#include <ctype.h>
#include <string.h>
#include "bdduser.h"
#include "rvt.h"
#include "rv_bdd.h"
#include "rv_proof.h"
#include "rv_rvt.h"
#include "rv_util.h"
/* }}} */
/* {{{ Definition of global variables */
ATerm AT_TRUE, AT_FALSE;        /** represent boolean constant terms */
ATermTable AT_ATOM_TABLE;       /** memoizes atomicity test */
ATermTable AT_BDD_TABLE;        /** memoizes BDD construction */
ATermTable AT_PREPROCESS_TABLE; /** memoizes literal preprocessing */
ATermTable AT_ORIGINAL_TABLE;   /** memoizes inverse of preprocessing */
ATermTable AT_VARIABLES_TABLE;  /** memoizes free variables in terms */
/* }}} */
/* {{{ Definition of local variables */
/* }}} */
/* {{{ Declaration of local functions */
static bdd  RVTiteToBdd       (bdd_manager, RVTermList, const int);
static bdd  RVTandToBdd       (bdd_manager, RVTermList);
static bdd  RVTorToBdd        (bdd_manager, RVTermList);
static bdd  RVTimpliesToBdd   (bdd_manager, RVTermList);
static bdd  RVTequivalentToBdd(bdd_manager, RVTermList);
static bdd  RVTnotToBdd       (bdd_manager, RVTermList);
static bdd  RVTequalToBdd     (bdd_manager, RVTermList);
static bdd  RVTopToBddArgs    (bdd_manager, char *, unsigned, bdd *, const int);
static bdd  RVTopToBdd        (bdd_manager, char *, RVTermList, const int);
static bdd  RVTtoBdd          (bdd_manager, RVTerm, const int);
static void RVTgetSignatureAux(RVTerm, RVTermList *, ATermTable);
static int  RVTisArray        (RVTerm term);
static int  RVTisArray2       (RVTerm term);
static int  RVTisSet          (RVTerm term);
static void RVTgetSymbolTable (RVTerm, RVTermList, ATermTable *, ATermTable *, int);
static void setATable         (ATermTable myTable, ATerm myKey, ATerm myValue);
static void RVTrefineSubformulae(bdd_manager, ATermTable, int, bdd**, ATermTable *);
static bdd  RVTliftIte        (bdd_manager, ATermTable, RVTerm, ATermTable *, ATermTable *, const int, const int);
static bdd  RVTliftIteIte     (bdd_manager, ATermTable, RVTermList, ATermTable *, ATermTable *, const int, const int);
static bdd  RVTliftIteAnd     (bdd_manager, ATermTable, RVTermList, ATermTable *, ATermTable *, const int);
static bdd  RVTliftIteOr      (bdd_manager, ATermTable, RVTermList, ATermTable *, ATermTable *, const int);
static bdd  RVTliftIteNot     (bdd_manager, ATermTable, RVTermList, ATermTable *, ATermTable *, const int);
static bdd  RVTliftIteEqual   (bdd_manager, ATermTable, RVTermList, ATermTable *, ATermTable *, const int);
static bdd  RVTliftIteImpl    (bdd_manager, ATermTable, RVTermList, ATermTable *, ATermTable *, const int);
static bdd  RVTliftIteEquiv   (bdd_manager, ATermTable, RVTermList, ATermTable *, ATermTable *, const int);
/* }}} */
/* {{{ Definition of global functions */
/* {{{ void RVTinit(int argc, char * argv[], ATerm * bottomOfStack) */

/** \brief Initializes RVTerm data structures and library.
 *
 * The ATerm library is initialized (see ATerm library documentation).
 * The aterms AT_TRUE, AT_FALSE and the aterm tables AT_ATOM_TABLE,
 * AT_BDD_TABLE are initialized.
 *
 */

void RVTinit(int argc, char * argv[], ATerm * bottomOfStack)
{
  int myArgc = 1;
  char * myArgv [] = {"-at-print-gc-info"};

  ATinit(myArgc, myArgv, bottomOfStack);
  initRvtermApi();
  AT_TRUE = ATmake("<int>", 1);
  AT_FALSE = ATmake("<int>", 0);
  AT_ATOM_TABLE=ATtableCreate(1023, 75);
  AT_BDD_TABLE=ATtableCreate(1023, 75);
  AT_PREPROCESS_TABLE=ATtableCreate(1023, 75);
  AT_ORIGINAL_TABLE=ATtableCreate(1023, 75);
  AT_VARIABLES_TABLE=ATtableCreate(1023, 75);
}

/* }}} */
/* {{{  void RVTLgetSymbolTable(RVTermList myTermList, ATermTable * myPredicates, ATermTable * myFunctions) */
void RVTLgetSymbolTable(RVTermList myTermList, ATermTable * myPredicates, ATermTable * myFunctions)
{
  while (isRVTermListEmpty(myTermList) == ATfalse)
  {
    RVTgetSymbolTable(getRVTermListFirst(myTermList), makeRVTermListEmpty(), myPredicates, myFunctions, 1);
    myTermList = getRVTermListRest(myTermList);
  }
}
/*}}}  */

/* {{{ bdd RVTgetBddAnnotation(RVTerm myTerm) */
/*! \brief returns MT-BDD associated with a term in the memoization table if any, 0 otherwise.
 *
 */
bdd RVTgetBddAnnotation(RVTerm myTerm)
{
    ATerm myBddAnnotation; 
    bdd resBdd;

    myBddAnnotation = ATtableGet(AT_BDD_TABLE, (ATerm) myTerm);
    if (myBddAnnotation == 0)
    {
      resBdd = 0;
    }
    else
    {
      int blobLength;

      ATmatch(myBddAnnotation, "<blob>", &blobLength, &resBdd);
    }
    return resBdd;
}

/* }}} */
/* {{{ bdd RVTgetBdd(bdd_manager myBddMgr, RVTerm myTerm, const int isBool) */
/*! \brief returns the MT-BDD representing a given term.
 *
 * Builds, if not already done, and returns the MT-BDD representing the given 
 * term.
 *
 * isBool states whether the given term shall be considered of type Boolean
 * or not.
 *
 * When the call is completed, the MT-BDD myBdd is stored in AT_BDD_TABLE under
 * the key myTerm. Also, if the MT-BDD is a BDD variable, then myTerm is
 * also stored in BDD_TERM_TABLE under the key myBdd.
 *
 */
bdd RVTgetBdd(bdd_manager myBddMgr, RVTerm myTerm, const int isBool)
{
  bdd    resBdd;
  RVTerm actualTerm;

  assert (isValidRVTerm(myTerm) == ATtrue);

  actualTerm = (RVTerm) ATtableGet(AT_PREPROCESS_TABLE, RVTermToTerm(myTerm));
  actualTerm = (actualTerm != 0 ? actualTerm : myTerm);

  if (isRVTermBool(myTerm) == ATtrue)
    {
      if (isRVBoolTrue(getRVTermBool(myTerm)) == ATtrue)
	{
	  resBdd = bdd_one(myBddMgr);
	}
      else
	{
	  resBdd = bdd_zero(myBddMgr);
	}
    }
  else
    {
      resBdd = RVTgetBddAnnotation(myTerm);
      if (resBdd == 0)
	{
	  /* computes bdd here */
	  ATerm myBddAnnotation;

	  resBdd = RVTtoBdd(myBddMgr, myTerm, isBool);
	  myBddAnnotation = ATmake("<blob>", sizeof(bdd), resBdd);
	  ATtablePut(AT_BDD_TABLE, (ATerm) myTerm, myBddAnnotation);
	}
    }

  return resBdd;
}

/* }}} */
/* {{{  bdd RVTcubeToBdd(bdd_manager bddMgr, const RVTermList proofLiterals) */
/** \brief! Converts a set of literals to a BDD.
 *
 * PROOFgetHypothesis takes as input a BDD manager, a list of literals, and returns the BDD representing 
 * the conjunction of these literals.
 *
 */
bdd RVTcubeToBdd(bdd_manager bddMgr, const RVTermList proofLiterals)
{
  bdd        result;
  bdd        tmp;
  RVTermList ptr;

  do
  {
    result = bdd_one(bddMgr);
    for (ptr = proofLiterals; isRVTermListEmpty(ptr) != ATtrue; ptr = getRVTermListRest(ptr))
    {
      RVTerm literalTerm = getRVTermListFirst(ptr);
      tmp = result;
      result = bdd_and(bddMgr, result, RVTgetBdd(bddMgr, literalTerm, 1));
      bdd_free(bddMgr, tmp);
    }
    if (bdd_overflow(bddMgr))
    {
      bdd_resize_manager(bddMgr);
    }
    else
    {
      break;
    }
  } while (1);
  return result;
}
/*}}}  */
/* {{{ ATbool RVTisAtom(RVTerm myTerm) */

/*! \brief Checks if myTerms is an atom.
 *
 * This function tests if myTerm is an atom, or a subterm thereof.
 * Atoms are either boolean constants, predicate application to
 * closed terms, without boolean connectives, or equalities between 
 * closed terms without boolean connectives.
 *
 */
ATbool RVTisAtom(RVTerm myTerm)
{
  ATbool myAnnotationValue;
  ATerm myAnnotationTerm;

  assert (isValidRVTerm(myTerm));

  myAnnotationTerm = ATtableGet(AT_ATOM_TABLE, (ATerm) myTerm);
  if (myAnnotationTerm != 0)
  {
    assert (myAnnotationTerm == AT_TRUE || myAnnotationTerm == AT_FALSE);
    myAnnotationValue = myAnnotationTerm == AT_TRUE ? ATtrue : ATfalse;
  }
  else
  {
    if (isRVTermBool(myTerm) == ATtrue || isRVTermId(myTerm) == ATtrue)
    {
      myAnnotationValue = ATtrue;
    }
    else
    {
      RVTermList myArgList;
      char * myFn;

      assert (isRVTermAppl(myTerm));

      myAnnotationValue = ATtrue;
      myArgList = getRVTermArgs(myTerm);

      while (isRVTermListEmpty(myArgList) == ATfalse)
      {
	if (RVTisAtom(getRVTermListFirst(myArgList)) == ATfalse)
	{
	  myAnnotationValue = ATfalse;
	}
	myArgList = getRVTermListRest(myArgList);
      }
      myFn = getRVTermFn(myTerm);
      if (myAnnotationValue == ATfalse ||
	  isRVTermIte(myTerm) == ATtrue ||
	  isRVTermAnd(myTerm) == ATtrue ||
	  isRVTermOr(myTerm) == ATtrue ||
	  isRVTermImplies(myTerm) == ATtrue ||
	  isRVTermEquivalent(myTerm) == ATtrue ||
	  isRVTermNot(myTerm) == ATtrue)
      {
	myAnnotationValue = ATfalse;
      }
    }
    ATtablePut(AT_ATOM_TABLE, (ATerm) myTerm,
	       myAnnotationValue == ATtrue ? AT_TRUE : AT_FALSE);
  }
  return myAnnotationValue;
}

/* }}} */
/* {{{  void RVTfprintPrefix(FILE * myFile, RVTerm myTerm) */
void RVTfprintPrefix(FILE * myFile, RVTerm myTerm)
{
  if (isRVTermId(myTerm) == ATtrue)
  {
    fputs(getRVTermId(myTerm), myFile);
  }
  else if (isRVTermAppl(myTerm) == ATtrue)
  {
    RVTermList myArgs;
    fputs(getRVTermFn(myTerm), myFile);
    fputc('(', myFile);
    for (myArgs = getRVTermArgs(myTerm); 
	 isRVTermListEmpty(myArgs) == ATfalse; 
	 myArgs = getRVTermListRest(myArgs))
    {
      RVTerm myArg = getRVTermListFirst(myArgs);
      RVTfprintPrefix(myFile, myArg);
      if (isRVTermListEmpty(getRVTermListRest(myArgs)) == ATfalse)
      {
	fputs(", ", myFile);
      }
    }
    fputc(')', myFile);
  } else {
    if (getRVTermBool(myTerm) == makeRVBoolTrue())
    {
      fputs("haRVey_true", myFile);
    }
    else
    {
      fputs("haRVey_false", myFile);
    }
  }
}
/* }}}  */
/* {{{ RVTermList RVTgetSignature (RVTermList literalList) */
/*! Returns the signature of the terms in literalList 
 */
RVTermList RVTgetSignature (RVTermList literalList)
{
  RVTermList resultList;
  RVTermList literalPtr;
  ATermTable visitedTab;

  resultList = makeRVTermListEmpty();
  visitedTab = ATtableCreate(1023, 75);

  for (literalPtr = literalList; 
       isRVTermListEmpty(literalPtr) == ATfalse; 
       literalPtr = getRVTermListRest(literalPtr))
  {
    RVTgetSignatureAux(getRVTermListFirst(literalPtr), & resultList, visitedTab);
  }

  ATtableDestroy(visitedTab);

  return RVTermListReverse(resultList);
}
/* }}}  */
/* {{{  void RVTprintSignature(const char * myTitle, const RVTermList mySignature) */

void RVTprintSignature(const char * myTitle, const RVTermList mySignature)
{
  RVTermList myFns;

  fprintf(stderr, "\n%s:\n", myTitle);
  for (myFns = mySignature;
       isRVTermListEmpty(myFns) == ATfalse;
       myFns = getRVTermListRest(myFns))
  {
    ATfprintf(stderr, "%s\n", getRVTermFn(getRVTermListFirst(myFns)));
  }
}
/*}}}  */
/* {{{  ATbool RVTisGround(RVTerm myTerm) */
ATbool RVTisGround(RVTerm myTerm)
{
  if (isRVTermAppl(myTerm) == ATtrue)
  {
    char * op;
    op = getRVTermFn(myTerm);
    if (strcmp(op, "forall") == 0 || strcmp(op, "exists") == 0)
    {
      return 0;
    }
    else
    {
      RVTermList args;
      for (args = getRVTermArgs(myTerm); isRVTermListEmpty(args) == ATfalse; args = getRVTermListRest(args))
      {
	if (RVTisGround(getRVTermListFirst(args)) == 0)
	{
	  return 0;
	}
      }
      return 1;
    }
  }
  return 1;
}

/*}}}  */
/* {{{ RVTerm RVTpreprocessLiteral(RVTerm myLiteral) */
RVTerm RVTpreprocessLiteral(RVTerm myLiteral)
{
  RVTerm resultTerm;

  resultTerm = (RVTerm) ATtableGet(AT_PREPROCESS_TABLE, RVTermToTerm(myLiteral));

  if (resultTerm == 0)
  {
    resultTerm = myLiteral; /** set result to default value */
    /** {{{ if the literal is a negation */
    if (isRVTermAppl(myLiteral) && isRVTermNot(myLiteral))
    {
      RVTerm myAtom = getRVTermListFirst(getRVTermArgs(myLiteral));
      /** {{{ if the atom is an equality */
      if (isRVTermAppl(myAtom) && isRVTermEqual(myAtom))
      {
	RVTerm leftArg, rightArg;
	char * accessorName;

	leftArg = getRVTermListFirst(getRVTermArgs(myAtom));
	rightArg = getRVTermListFirst(getRVTermListRest(getRVTermArgs(myAtom)));

	/** {{{ get the possible accessor of the disequation arguments */
	if (RVTisArray(leftArg) || RVTisArray(rightArg))
	{
	  accessorName = "read";
	}
	else if (RVTisArray2(leftArg) == ATtrue || RVTisArray2(rightArg))
	{
	  accessorName = "select";
	}
	else if (RVTisSet(leftArg) || RVTisSet(rightArg))
	{
	  accessorName = "mem";
	}
	else
	{
	  accessorName = 0;
	}
	/* }}} */
	/** {{{ if there is an accessor, change the disequation */
	if (accessorName != 0)
	{
	  RVTerm     accessLeft;
	  RVTerm     accessRight;
	  RVTerm     someIndex;
	  RVTermList leftVariables;
	  RVTermList rightVariables;
	  RVTermList freeVariables;

	  leftVariables = RVTgetVariables(leftArg);
	  rightVariables = RVTgetVariables(rightArg);
	  freeVariables = RVTermListUnion(leftVariables, rightVariables);

	  if (isRVTermListEmpty(freeVariables) == ATtrue)
	  {
	    someIndex = makeRVTermId(UTILfreshName("sk"));
	  }
	  else
	  {
	    someIndex = makeRVTermAppl(UTILfreshName("sk"), freeVariables);
	  }

	  if (strcmp(accessorName, "read") == 0 || strcmp(accessorName, "select") == 0)
	  {
	    accessLeft = makeRVTermAppl(accessorName,
				        makeRVTermListMulti(leftArg,
							    makeRVTermListMulti(someIndex, makeRVTermListEmpty())));
	    accessRight = makeRVTermAppl(accessorName,
				         makeRVTermListMulti(rightArg,
							     makeRVTermListMulti(someIndex, makeRVTermListEmpty())));
	  }
	  else
	  {
	    accessLeft = makeRVTermAppl(accessorName,
				        makeRVTermListMulti(someIndex,
							    makeRVTermListMulti(leftArg, makeRVTermListEmpty())));
	    accessRight = makeRVTermAppl(accessorName,
				         makeRVTermListMulti(someIndex,
							     makeRVTermListMulti(rightArg, makeRVTermListEmpty())));
	  }
	  resultTerm = makeRVTermNot(makeRVTermEqual(accessLeft, accessRight));
	}
	/* }}} */
      }
      /* }}} */
    }
    /* }}} */
    ATtablePut(AT_PREPROCESS_TABLE, RVTermToTerm(myLiteral), RVTermToTerm(resultTerm));
    ATtablePut(AT_ORIGINAL_TABLE, RVTermToTerm(resultTerm), RVTermToTerm(myLiteral));
  }

  return resultTerm;
}
/* }}} */
/* {{{  RVTerm RVTgetOriginalLiteral(RVTerm myTerm) */
RVTerm RVTgetOriginalLiteral(RVTerm myTerm)
{
  RVTerm resultTerm;
  resultTerm = RVTermFromTerm(ATtableGet(AT_ORIGINAL_TABLE, RVTermToTerm(myTerm)));
  return resultTerm == 0 ? myTerm : resultTerm;
}
/*}}}  */
/* {{{ RVTermList RVTgetVariables(RVTerm myTerm) */
RVTermList RVTgetVariables(RVTerm myTerm)
{
  ATerm      myAnnotationTerm;
  RVTermList myAnnotationValue;

  assert (isValidRVTerm(myTerm));

  myAnnotationTerm = ATtableGet(AT_VARIABLES_TABLE, (ATerm) myTerm);
  if (myAnnotationTerm != 0)
  {
    myAnnotationValue = RVTermListFromTerm(myAnnotationTerm);
  }
  else
  {
    if (isRVTermBool(myTerm) == ATtrue)
    {
      myAnnotationValue = makeRVTermListEmpty();
    }
    else if (isRVTermId(myTerm) == ATtrue)
    {
      char * charPtr;

      charPtr = getRVTermId(myTerm);

      myAnnotationValue = (islower(* charPtr) ? makeRVTermListEmpty() : makeRVTermListMulti(myTerm, makeRVTermListEmpty()));
    }
    else
    {
      RVTermList myArgList;

      myAnnotationValue = makeRVTermListEmpty();
      myArgList = getRVTermArgs(myTerm);

      while (isRVTermListEmpty(myArgList) == ATfalse)
      {
	myAnnotationValue = RVTermListUnion(RVTgetVariables(getRVTermListFirst(myArgList)), myAnnotationValue);
	myArgList = getRVTermListRest(myArgList);
      }
    }
    ATtablePut(AT_VARIABLES_TABLE, (ATerm) myTerm, RVTermListToTerm(myAnnotationValue));
  }
  return myAnnotationValue;
}

/*}}}  */
/* {{{  void RVTrefineFormula(bdd_manager bddMgr, bdd myFormula, ATermTable myAbstraction, const int myDepth, bdd * resBdd, ATermTable * resAbstraction) */
void RVTrefineFormula(bdd_manager bddMgr, bdd myFormula, ATermTable myAbstraction, const int myDepth, bdd * resBdd, ATermTable * resAbstraction)
{
  bdd * theSubstitution;
  theSubstitution = malloc((1+2*bdd_vars(bddMgr))*sizeof(bdd));
  RVTrefineSubformulae(bddMgr, myAbstraction, myDepth, &theSubstitution, resAbstraction);
  bdd_temp_assoc(bddMgr, theSubstitution, 1);
  bdd_assoc(bddMgr, -1);
  *resBdd = bdd_substitute(bddMgr, myFormula);
  free(theSubstitution);
}
/*}}}  */
/* }}} */
/* {{{ Definition of local functions */
/* {{{ static bdd RVTiteToBdd(bdd_manager myBddMgr, RVTermList myArgs, const int isBool) */
static bdd RVTiteToBdd(bdd_manager myBddMgr, RVTermList myArgs, const int isBool)
{
  bdd ifBdd, thenBdd, elseBdd;
  bdd resBdd;

  assert (isValidRVTermList(myArgs));

  ifBdd = RVTgetBdd(myBddMgr, getRVTermListFirst(myArgs), 1);
  thenBdd = RVTgetBdd(myBddMgr, getRVTermListFirst(getRVTermListRest(myArgs)), 
		      isBool);
  elseBdd = RVTgetBdd(myBddMgr,
		      getRVTermListFirst(getRVTermListRest(getRVTermListRest(myArgs))), 
		      isBool);
  if (isBool)
  {
    resBdd = bdd_ite(myBddMgr, ifBdd, thenBdd, elseBdd);
  }
  else
  {
    resBdd = mtbdd_ite(myBddMgr, ifBdd, thenBdd, elseBdd);
  }
  return resBdd;
}
/* }}} */
/* {{{ static bdd RVTandToBdd(bdd_manager myBddMgr, RVTermList myArgs) */
static bdd RVTandToBdd(bdd_manager myBddMgr, RVTermList myArgs)
{
  bdd resBdd;
  assert (isValidRVTermList(myArgs));

  if (isRVTermListEmpty(myArgs) == ATtrue)
  {
    resBdd = bdd_one(myBddMgr);
  }
  else
  {
    resBdd = bdd_and(myBddMgr,
		     RVTgetBdd(myBddMgr, getRVTermListFirst(myArgs), 1),
		     RVTandToBdd(myBddMgr, getRVTermListRest(myArgs)));
  }
  return resBdd;
}
/* }}} */
/* {{{ static bdd RVTorToBdd(bdd_manager myBddMgr, RVTermList myArgs) */
static bdd RVTorToBdd(bdd_manager myBddMgr, RVTermList myArgs)
{
  bdd resBdd;

  assert (isValidRVTermList(myArgs));

  if (isRVTermListEmpty(myArgs) == ATtrue)
  {
    resBdd = bdd_zero(myBddMgr);
  }
  else
  {
    resBdd = bdd_or(myBddMgr,
		    RVTgetBdd(myBddMgr, getRVTermListFirst(myArgs), 1),
		    RVTorToBdd(myBddMgr, getRVTermListRest(myArgs)));
  }
  return resBdd;
}
/* }}} */
/* {{{ static bdd RVTimpliesToBdd(bdd_manager myBddMgr, RVTermList myArgs) */
static bdd RVTimpliesToBdd(bdd_manager myBddMgr, RVTermList myArgs)
{
  bdd bddLeft, bddRight;

  assert (isValidRVTermList(myArgs));

  bddLeft = RVTgetBdd(myBddMgr, getRVTermListFirst(myArgs), 1);
  bddRight = RVTgetBdd(myBddMgr, getRVTermListFirst(getRVTermListRest(myArgs)), 1);
  return bdd_or(myBddMgr, bdd_not(myBddMgr, bddLeft), bddRight);
}
/* }}} */
/* {{{ static bdd RVTequivalentToBdd(bdd_manager myBddMgr, RVTermList myArgs) */
static bdd RVTequivalentToBdd(bdd_manager myBddMgr, RVTermList myArgs)
{
  bdd bddLeft, bddRight;

  assert (isValidRVTermList(myArgs));

  bddLeft = RVTgetBdd(myBddMgr, getRVTermListFirst(myArgs), 1);
  bddRight = RVTgetBdd(myBddMgr, getRVTermListFirst(getRVTermListRest(myArgs)), 1);
  return bdd_xnor(myBddMgr, bddLeft, bddRight);
}
/* }}} */
/* {{{ static bdd RVTnotToBdd(bdd_manager myBddMgr, RVTermList myArgs) */
static bdd RVTnotToBdd(bdd_manager myBddMgr, RVTermList myArgs)
{
  bdd bddArg;

  assert (isValidRVTermList(myArgs));

  bddArg = RVTgetBdd(myBddMgr, getRVTermListFirst(myArgs), 1);
  return bdd_not(myBddMgr, bddArg);
}
/* }}} */
/* {{{ static bdd RVTequalToBdd(bdd_manager myBddMgr, RVTermList myArgs) */
static bdd RVTequalToBdd(bdd_manager myBddMgr, RVTermList myArgs)
{
  RVTerm leftTerm, rightTerm;
  bdd leftBdd, rightBdd, eqBdd;

  assert (isValidRVTermList(myArgs) == ATtrue);

  leftTerm = getRVTermListFirst(myArgs);
  rightTerm = getRVTermListFirst(getRVTermListRest(myArgs));

  leftBdd = RVTgetBdd(myBddMgr, leftTerm, 0);
  rightBdd = RVTgetBdd(myBddMgr, rightTerm, 0);

  eqBdd = mtbdd_equal(myBddMgr, leftBdd, rightBdd, BDDeqTerm, 0);

  return eqBdd;
}
/* }}} */
/* {{{ static bdd RVTopToBddArgs(bdd_manager myBddMgr, char * myFn, unsigned myArgNb, bdd * myArgs, const int isBool) */
static bdd RVTopToBddArgs(bdd_manager myBddMgr, char * myFn, unsigned nbArgs, bdd * myArgs, const int isBool)
{
  unsigned i;
  long     myIndex, topIndex;
  bdd      resBdd;

  assert(nbArgs > 0);

  /* {{{ computes level of argument with highest bdd level */
  topIndex = -1l;
  for (i = 0; i < nbArgs; i += 1)
  {
    myIndex = bdd_if_index(myBddMgr, myArgs[i]);
    if (myIndex != -1l && (topIndex == -1l || myIndex < topIndex))
    {
      topIndex = myIndex;
    }
  }
  /* }}} */
  /* {{{ computes result bdd */
  if (topIndex == -1l)
  {
    /* {{{ base case: all arguments are mtbdd terminal values */
    RVTermList myArgList;
    RVTerm     myTerm;

    myArgList = makeRVTermListEmpty();
    for (i = nbArgs; i != 0; i -= 1)
    {
      myArgList = makeRVTermListMulti(BDDgetTerm(myArgs[i-1]), myArgList);
    }
    myTerm = makeRVTermAppl(myFn, myArgList);
    resBdd = RVTgetBdd(myBddMgr, myTerm, isBool);
    /* }}} */
  }
  else
  {
    /* {{{ general case: some argument is not a mtbdd terminal value */
    bdd   thenBdd, elseBdd;
    bdd * newArgs;

    newArgs = malloc(sizeof(bdd) * nbArgs);

    for (i = 0; i < nbArgs; i += 1)
    {
      if (topIndex == bdd_if_index(myBddMgr, myArgs[i]))
      {
	newArgs[i] = bdd_then(myBddMgr, myArgs[i]);
      }
      else
      {
	newArgs[i] = myArgs[i];
      }
    }
    thenBdd = RVTopToBddArgs(myBddMgr, myFn, nbArgs, newArgs, isBool);

    for (i = 0; i < nbArgs; i += 1)
    {
      if (topIndex == bdd_if_index(myBddMgr, myArgs[i]))
      {
	newArgs[i] = bdd_else(myBddMgr, myArgs[i]);
      }
      /* the other elements are already in place */
    }
    elseBdd = RVTopToBddArgs(myBddMgr, myFn, nbArgs, newArgs, isBool);

    resBdd = mtbdd_ite(myBddMgr, 
		       bdd_var_with_index(myBddMgr, topIndex),
		       thenBdd, elseBdd);

    free(newArgs);
    /* }}} */
  }
  /* }}} */
  return resBdd;
}
/* }}} */
/* {{{ static bdd RVTopToBdd(bdd_manager myBddMgr, char * myFn, RVTermList myArgs, const int isBool) */
static bdd RVTopToBdd(bdd_manager myBddMgr, char * myFn, RVTermList myArgs, const int isBool)
{
  RVTermList args;
  unsigned   i, argBddTabSz;
  bdd *      argBddTab;
  bdd        resBdd;

  argBddTabSz = RVTermListLength(myArgs);
  argBddTab = malloc(sizeof(bdd) * argBddTabSz);

  for (i=0, args=myArgs; i<argBddTabSz; i+=1, args=getRVTermListRest(args))
  {
    argBddTab[i] = RVTgetBdd(myBddMgr, getRVTermListFirst(args), 0);
  }
  resBdd = RVTopToBddArgs(myBddMgr, myFn, argBddTabSz, argBddTab, isBool);

  return resBdd;
}
/* }}} */
/* {{{ static bdd RVTtoBdd(bdd_manager myBddgr, RVTerm myTerm, const int isBool) */
static bdd RVTtoBdd(bdd_manager myBddMgr, RVTerm myTerm, const int isBool)
{
  bdd resBdd;

  if (RVTisAtom(myTerm) == ATtrue)
  {
    resBdd = BDDnewVar(myBddMgr, myTerm, isBool);
  }
  else
  {
    char *     myFn;
    RVTermList myArgs;

    assert(isRVTermAppl(myTerm) == ATtrue);

    myFn = getRVTermFn(myTerm);
    myArgs = getRVTermArgs(myTerm);
    if (isRVTermIte(myTerm) == ATtrue)
    {
      resBdd = RVTiteToBdd(myBddMgr, myArgs, isBool);
    }
    else if (isRVTermAnd(myTerm) == ATtrue)
    {
      resBdd = RVTandToBdd(myBddMgr, myArgs);
    }
    else if (isRVTermOr(myTerm) == ATtrue)
    {
      resBdd = RVTorToBdd(myBddMgr, myArgs);
    }
    else if (isRVTermImplies(myTerm) == ATtrue)
    {
      resBdd = RVTimpliesToBdd(myBddMgr, myArgs);
    }
    else if (isRVTermEquivalent(myTerm) == ATtrue)
    {
      resBdd = RVTequivalentToBdd(myBddMgr, myArgs);
    }
    else if (isRVTermNot(myTerm) == ATtrue)
    {
      resBdd = RVTnotToBdd(myBddMgr, myArgs);
    }
    else if (isRVTermEqual(myTerm) == ATtrue)
    {
      resBdd = RVTequalToBdd(myBddMgr, myArgs);
    }
    else
    {
      resBdd = RVTopToBdd(myBddMgr, myFn, myArgs, isBool);
    }
  }
  return resBdd;
}
/* }}} */
/* {{{  static void RVTgetSignatureAux(RVTerm myTerm, RVTermList * precedenceList, ATermTable visitedTab) */
static void RVTgetSignatureAux(RVTerm myTerm, RVTermList * precedenceList, ATermTable visitedTab)
{
  if (ATtableGet(visitedTab, (ATerm) myTerm) == 0)
  {
    /** {{{ process myTerm */
    ATtablePut(visitedTab, (ATerm) myTerm, (ATerm) myTerm);
    if (isRVTermAppl(myTerm))
    {
      RVTermList myArgs;
      char *     myOp = getRVTermFn(myTerm);
      /** {{{ if myTerm is a function application */
      if (isRVTermIte(myTerm) == ATfalse &&
	  isRVTermAnd(myTerm) == ATfalse &&
	  isRVTermOr(myTerm) == ATfalse &&
	  isRVTermNot(myTerm) == ATfalse &&
	  isRVTermEqual(myTerm) == ATfalse &&
	  isRVTermImplies(myTerm) == ATfalse &&
	  isRVTermEquivalent(myTerm) == ATfalse &&
	  isRVTermForall(myTerm) == ATfalse &&
	  isRVTermExists(myTerm) == ATfalse)
      {
	RVTermList opList;

	/** {{{ see if it is in the precedence list */
	opList = * precedenceList;
	while (isRVTermListEmpty(opList) == ATfalse &&
	       strcmp(getRVTermId(getRVTermListFirst(opList)), myOp) != 0)
	{
	  opList = getRVTermListRest(opList);
	}
	/* }}} */
	/** {{{ puts it, if it is not in the precedence list */
	if (isRVTermListEmpty(opList) == ATtrue)
	{
	  *precedenceList = makeRVTermListMulti(makeRVTermId(myOp), *precedenceList);
	}
	/* }}} */
      }
      /* }}} */
      /** {{{ processes subterms */
      for (myArgs = getRVTermArgs(myTerm);
	   isRVTermListEmpty(myArgs) == ATfalse;
	   myArgs = getRVTermListRest(myArgs))
      {
	RVTgetSignatureAux(getRVTermListFirst(myArgs), precedenceList, visitedTab);
      }
      /* }}} */
    }
    /* }}} */
  }
}
/*}}}  */
/* {{{  static int RVTisArray(RVTerm term) */

static int RVTisArray(RVTerm term)
{
  if (isRVTermAppl(term) == ATtrue && strcmp(getRVTermFn(term), "write") == 0)
  {
    return 1;
  }
  if (isRVTermId(term) == ATtrue)
  {
    char * termString;
    
    termString = getRVTermId(term);
    return strncmp(termString, "array", strlen("array")) == 0;
  }
  return 0;
}

/*}}}  */
/* {{{  static int RVTisArray2(RVTerm term) */

static int RVTisArray2(RVTerm term)
{
  if (isRVTermAppl(term) == ATtrue && strcmp(getRVTermFn(term), "store") == 0)
  {
    return 1;
  }
  if (isRVTermId(term) == ATtrue)
  {
    char * termString;
    
    termString = getRVTermId(term);
    return strncmp(termString, "vector", strlen("vector")) == 0;
  }
  return 0;
}

/*}}}  */
/* {{{  static int RVTisSet(RVTerm term) */

static int RVTisSet(RVTerm term)
{
  if (isRVTermAppl(term) == ATtrue && strcmp(getRVTermFn(term), "ins") == 0)
  {
    return 1;
  }
  if (isRVTermId(term) == ATtrue)
  {
    char * termString;
    
    termString = getRVTermId(term);
    return strncmp(termString, "set", strlen("set")) == 0;
  }
  return 0;

}
/* }}}  */
/* {{{ RVTermList RVTgetFormulaAtomList(RVTerm myFormula) */
/** \brief returns the list of atoms in a formula
 *
 * Takes as input a formula.
 *
 * Returns the list of atoms that are in that formula.
 *
 * Notes:
 * . If the given term is not a formula, the behavior is not specified.
 * . The function does not memoize intermediate computations.
 *
 */
RVTermList RVTgetFormulaAtomList(RVTerm myFormula)
{
  if (isRVTermId(myFormula) == ATtrue)
  {
    return makeRVTermListMulti(myFormula, makeRVTermListEmpty());
  }
  else if (isRVTermAppl(myFormula) == ATtrue)
  {
    char * myFn;

    myFn = getRVTermFn(myFormula);
    if (strcmp(myFn, "and") == 0         || strcmp(myFn, "or") == 0       ||
        strcmp(myFn, "not") == 0         || strcmp(myFn, "implies") == 0  ||
        strcmp(myFn, "equivalent") == 0  || strcmp(myFn, "ite") == 0)
    {
      RVTermList argPtr;
      RVTermList result;
      result = makeRVTermListEmpty();
      for (argPtr = getRVTermArgs(myFormula); isRVTermListEmpty(argPtr) == ATfalse; argPtr = getRVTermListRest(argPtr))
      {
        result = RVTermListUnion(result, RVTgetFormulaAtomList(getRVTermListFirst(argPtr)));
      }
      return result;
    }
    else if (strcmp(myFn, "forall") == 0  || strcmp(myFn, "exists") == 0)
    {
      RVTermList currArg;
      RVTermList nextArg;
      currArg = getRVTermArgs(myFormula);
      nextArg = getRVTermListRest(currArg);
      while (isRVTermListEmpty(nextArg) == ATfalse)
      {
        currArg = nextArg;
	nextArg = getRVTermListRest(currArg);
      }
      return RVTgetFormulaAtomList(getRVTermListFirst(currArg));
    }
    {
      return makeRVTermListMulti(myFormula, makeRVTermListEmpty());
    }
  }
  else
  {
    return makeRVTermListEmpty();
  }

}

/* }}} */
/* {{{ static void RVTgetSymbolTable(RVTerm myTerm, RVTermList boundVariables, ATermTable * myPredicates, ATermTable * myFunctions, int isBool) */

static void RVTgetSymbolTable(RVTerm myTerm, RVTermList boundVariables, ATermTable * myPredicates, ATermTable * myFunctions, int isBool)
{
  char * opStr;
  if (isRVTermId(myTerm) == ATtrue)
  {
    opStr = getRVTermId(myTerm);
    if (ATindexOf((ATermList) boundVariables, (ATerm) myTerm, 0) == -1)
    {
      setATable(isBool ? *myPredicates : *myFunctions, RVTermToTerm(myTerm), ATmake("<int>", 0));
    }
  }
  else if (isRVTermAppl(myTerm) == ATtrue)
  {
    int     argsBool;
    RVTermList myArgs;
   
    opStr = getRVTermFn(myTerm);
    myArgs = getRVTermArgs(myTerm);

    if (strcmp(opStr, "forall") == 0 || strcmp(opStr, "exists") == 0)
    {
      RVTermList argCurr, argNext;
      argCurr = myArgs;
      do
      {
	argNext = getRVTermListRest(argCurr);
	if (isRVTermListEmpty(argNext) == ATtrue) break;
	argCurr = argNext;
      } while (1);
      RVTgetSymbolTable(getRVTermListFirst(argCurr), 
			(RVTermList) ATconcat((ATermList) boundVariables, ATgetPrefix((ATermList) myArgs)), 
			myPredicates, myFunctions, 1);
    }
    else 
    {
      if (strcmp(opStr, "and") != 0 && strcmp(opStr, "or") != 0 &&
	  strcmp(opStr, "ite") != 0 && strcmp(opStr, "not") != 0 &&
	  strcmp(opStr, "equal") != 0 && strcmp (opStr, "implies") != 0 &&
	  strcmp(opStr, "equivalent") != 0)
      {
	setATable(isBool ? *myPredicates : *myFunctions, 
		  RVTermToTerm(makeRVTermId(getRVTermId(myTerm))), 
		  ATmake("<int>", RVTermListLength(myArgs)));
	argsBool = 0;
      }
      else if (isRVTermEqual(myTerm) == ATtrue)
      {
	argsBool = 0;
      }
      else
      {
	argsBool = 1;
      }

      while (isRVTermListEmpty(myArgs) == ATfalse)
      {
	RVTgetSymbolTable(getRVTermListFirst(myArgs), boundVariables, myPredicates, myFunctions, argsBool);
	myArgs = getRVTermListRest(myArgs);
      }
    }
  }
}

/*}}}  */
/* {{{  static void setATable(ATermTable myTable, ATerm myKey, ATerm myValue) */

static void setATable(ATermTable myTable, ATerm myKey, ATerm myValue)
{
  ATerm foundValue;

  foundValue = ATtableGet(myTable, myKey);
  if (foundValue == 0)
  {
    ATtablePut(myTable, myKey, myValue);
  }
  else if (foundValue != myValue)
  {
    fprintf(stderr, "Warning: storing conflicting values in hash table (rv/rv_rvt.c:setATable).\n");
  }
}

/*}}}  */
/* {{{  static void RVTrefineSubformulae(bdd_manager bddMgr, ATermTable myAbstraction, int myDepth, bdd**theSubstitution, ATermTable * resAbstraction) */
static void RVTrefineSubformulae(bdd_manager bddMgr, ATermTable myAbstraction, int myDepth, bdd**theSubstitution, ATermTable * resAbstraction)
{
  ATermTable termAbstraction;
  ATermList  keyPtr;
  ATermTable liftMem;
  int        i;
  
  *resAbstraction = ATtableCreate(1023, 75);
  termAbstraction = ATtableCreate(1023, 75);
  liftMem = ATtableCreate(1023, 75);

  i = 0;
  for (keyPtr = ATtableKeys(myAbstraction); ATisEmpty(keyPtr) == ATfalse; keyPtr = ATgetNext(keyPtr))
  {
    ATerm  key;
    ATerm  value;
    RVTerm abstractedFormula;
    bdd    proposition;
    int    blobLength;

    key = ATgetFirst(keyPtr);
    value = ATtableGet(myAbstraction, key);
    abstractedFormula = RVTermFromTerm(key);
    assert(ATmatch(value, "<blob>", &blobLength, &proposition) == ATtrue);
    (*theSubstitution)[i] = proposition;
    i += 1;
    *theSubstitution[i] = RVTliftIte(bddMgr, liftMem, abstractedFormula, resAbstraction, &termAbstraction, 1, myDepth);
    i += 1;
  }
  (*theSubstitution)[i] = 0;
  ATtableDestroy(termAbstraction);
  ATtableDestroy(liftMem);
}
/*}}}  */
/* {{{  static bdd RVTliftIte(bdd_manager bddMgr, ATermTable myMem, RVTerm myTerm, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int isBool, const int myDepth) */
static bdd RVTliftIte(bdd_manager bddMgr, ATermTable myMem, RVTerm myTerm, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int isBool, const int myDepth)
{
  ATerm value;
  bdd result;
  if ((value = ATtableGet(myMem, RVTermToTerm(myTerm))) != 0 ||
      (value = ATtableGet(*formulaAbstraction, RVTermToTerm(myTerm))) != 0 ||
      (value = ATtableGet(*termAbstraction, RVTermToTerm(myTerm))) != 0)
  {
    int blobLength;
    ATmatch(value, "<blob>", &blobLength, &result);
  }
  else if (RVTisAtom(myTerm) == ATtrue)
  {
    result = BDDnewVar(bddMgr, myTerm, isBool);
  }
  else if (myDepth <= 0)
  {
    result = BDDnewAbstractVar(bddMgr, myTerm, isBool);
    ATtablePut(isBool ? *formulaAbstraction : *termAbstraction, 
	       RVTermToTerm(myTerm), ATmake("<blob>", sizeof(bdd), result));
  }
  else
  {
    char *     myFn;
    RVTermList myArgs;
    assert(isRVTermAppl(myTerm) == ATtrue);
    myFn = getRVTermFn(myTerm);
    myArgs = getRVTermArgs(myTerm);
    if (isRVTermNot(myTerm) == ATtrue)
    {
      result = RVTliftIteNot(bddMgr, myMem, myArgs, formulaAbstraction, termAbstraction, myDepth-1);
    }
    else if (isRVTermAnd(myTerm) == ATtrue)
    {
      result = RVTliftIteAnd(bddMgr, myMem, myArgs, formulaAbstraction, termAbstraction, myDepth-1);
    }
    else if (isRVTermOr(myTerm) == ATtrue)
    {
      result = RVTliftIteOr(bddMgr, myMem, myArgs, formulaAbstraction, termAbstraction, myDepth-1);
    }
    else if (isRVTermImplies(myTerm) == ATtrue)
    {
      result = RVTliftIteImpl(bddMgr, myMem, myArgs, formulaAbstraction, termAbstraction, myDepth-1);
    }
    else if (isRVTermEquivalent(myTerm) == ATtrue)
    {
      result = RVTliftIteEquiv(bddMgr, myMem, myArgs, formulaAbstraction, termAbstraction, myDepth-1);
    }
    else if (isRVTermEqual(myTerm) == ATtrue)
    {
      result = RVTliftIteEqual(bddMgr, myMem, myArgs, formulaAbstraction, termAbstraction, myDepth-1);
    }
    else if (isRVTermIte(myTerm) == ATtrue)
    {
      result = RVTliftIteIte(bddMgr, myMem, myArgs, formulaAbstraction, termAbstraction, isBool, myDepth-1);
    }
    else
    {
      result = RVTopToBdd(bddMgr, myFn, myArgs, isBool);
    }
  }
  return result;
}
/*}}}  */
/* {{{  static bdd RVTliftIteIte(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int isBool, const int myDepth) */
static bdd RVTliftIteIte(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int isBool, const int myDepth)
{
  bdd ifBdd, thenBdd, elseBdd;
  bdd resBdd;

  assert (isValidRVTermList(myArgs));

  ifBdd = RVTliftIte(bddMgr, myMem, getRVTermListFirst(myArgs), formulaAbstraction, termAbstraction, 1, myDepth);
  thenBdd = RVTliftIte(bddMgr, myMem, getRVTermListFirst(getRVTermListRest(myArgs)), 
		       formulaAbstraction, termAbstraction, isBool, myDepth);
  elseBdd = RVTliftIte(bddMgr, myMem, getRVTermListFirst(getRVTermListRest(getRVTermListRest(myArgs))), 
		      formulaAbstraction, termAbstraction, isBool, myDepth);
  if (isBool)
  {
    resBdd = bdd_ite(bddMgr, ifBdd, thenBdd, elseBdd);
  }
  else
  {
    resBdd = mtbdd_ite(bddMgr, ifBdd, thenBdd, elseBdd);
  }
  return resBdd;
}
/*}}}  */
/* {{{  static bdd RVTliftIteAnd(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth) */
static bdd RVTliftIteAnd(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth)
{
  bdd result;
  assert (isValidRVTermList(myArgs));

  if (isRVTermListEmpty(myArgs) == ATtrue)
  {
    result = bdd_one(bddMgr);
  }
  else
  {
    result = bdd_and(bddMgr,
		     RVTliftIte(bddMgr, myMem, getRVTermListFirst(myArgs), formulaAbstraction, termAbstraction, 1, myDepth),
		     RVTliftIteAnd(bddMgr, myMem, getRVTermListRest(myArgs), formulaAbstraction, termAbstraction, myDepth));
  }
  return result;
}
/*}}}  */
/* {{{  static bdd RVTliftIteOr(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth) */
static bdd RVTliftIteOr(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth)
{
  bdd result;
  assert (isValidRVTermList(myArgs));

  if (isRVTermListEmpty(myArgs) == ATtrue)
  {
    result = bdd_one(bddMgr);
  }
  else
  {
    result = bdd_or(bddMgr,
		     RVTliftIte(bddMgr, myMem, getRVTermListFirst(myArgs), formulaAbstraction, termAbstraction, 1, myDepth),
		     RVTliftIteOr(bddMgr, myMem, getRVTermListRest(myArgs), formulaAbstraction, termAbstraction, myDepth));
  }
  return result;
}
/*}}}  */
/* {{{  static bdd RVTliftIteImpl(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth) */
static bdd RVTliftIteImpl(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth)
{
  bdd left, right;
  left = RVTliftIte(bddMgr, myMem, getRVTermListFirst(myArgs), formulaAbstraction, termAbstraction, 1, myDepth);
  right = RVTliftIte(bddMgr, myMem, getRVTermListFirst(getRVTermListRest(myArgs)), formulaAbstraction, termAbstraction, 1, myDepth);
  return bdd_or(bddMgr, bdd_not(bddMgr, left), right);
}
/*}}}  */
/* {{{  static bdd RVTliftIteEquiv(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth) */
static bdd RVTliftIteEquiv(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth)
{
  bdd left, right;
  left = RVTliftIte(bddMgr, myMem, getRVTermListFirst(myArgs), formulaAbstraction, termAbstraction, 1, myDepth);
  right = RVTliftIte(bddMgr, myMem, getRVTermListFirst(getRVTermListRest(myArgs)), formulaAbstraction, termAbstraction, 1, myDepth);
  return bdd_xnor(bddMgr, bdd_not(bddMgr, left), right);
}
/*}}}  */
/* {{{  static bdd RVTliftIteNot(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth) */
static bdd RVTliftIteNot(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth)
{
  bdd arg;
  arg = RVTliftIte(bddMgr, myMem, getRVTermListFirst(myArgs), formulaAbstraction, termAbstraction, 1, myDepth);
  return bdd_not(bddMgr, arg);
}
/*}}}  */
/* {{{  static bdd RVTliftIteEqual(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth) */
static bdd RVTliftIteEqual(bdd_manager bddMgr, ATermTable myMem, RVTermList myArgs, ATermTable *formulaAbstraction, ATermTable *termAbstraction, const int myDepth)
{
  bdd left, right;
  left = RVTliftIte(bddMgr, myMem, getRVTermListFirst(myArgs), formulaAbstraction, termAbstraction, 0, myDepth);
  right = RVTliftIte(bddMgr, myMem, getRVTermListFirst(getRVTermListRest(myArgs)), formulaAbstraction, termAbstraction, 0, myDepth);
  return mtbdd_equal(bddMgr, left, right, BDDeqTerm, 0);
}
/*}}}  */
/* }}} */

