/*********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.7  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.6  2003/05/23 19:22:04  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.5  2003/04/07 09:50:54  deharbe
 * Added support for integers in front-end.
 *
 * Revision 1.4  2003/02/10 16:31:11  deharbe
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
 * Revision 1.3  2003/01/30 08:56:09  deharbe
 * Subsumed path elimination refactored to make it more easily testable.
 *
 * Default values of options have a more efficient setting.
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
 *****************************************************************/
/* {{{ Include statements */
#include <assert.h> /** for assert() */
#include <malloc.h> /** for malloc() and free() */
#include <string.h> /** for bzero() */
#include "bdduser.h"
#include "rvt.h"
#include "rv_bdd.h"
#include "rv_opt.h"
#include "rv_rvt.h"
#include "rv_type.h"
/* }}} */
/* {{{ Declaration of local functions */
static void BDDoverflowFn(bdd_manager, pointer);
/* }}} */
/* {{{ Definition of global variables */

/*! BDD_INFO maintains information about BDD variables.
 *
 * BDD variables are layered in levels. The first level corresponds
 * to variable representing purely propositional terms, the second
 * layer corresponds to predicate terms, while the third layer corresponds
 * to equalities.
 */
RVBddInfo BDD_INFO;

/*! BDD_MGR is the bdd manager.
 */
bdd_manager     BDD_MGR;

int BDD_STOP_HEIGHT = 1;
int BDD_STOP_SIZE = 1;
/* }}} */
/* {{{ Definition of local variables */
static unsigned BDD_TO_TERM_TAB_SZ;
static RVTerm * BDD_TO_TERM_TAB;
/* }}} */
/* {{{ Declaration of local functions */
/* }}} */
/* {{{ Definition of global functions */
/* {{{ void BDDinit(int argc, char * argv[]) */
/*! Initializes BDD-related structures.
 *
 * A new bdd manager is created and stored under the 
 * global variable BDD_MGR. The node limit of BDD_MGR
 * is set to a high value (in order to avoid a mysterious
 * segmentation fault).
 *
 * An association table BDD->RVTerm is also created
 * and stored under the local variable BDD_TO_TERM_TAB.
 * This association table is a dynamic vector.
 *
 * Finally the global variable BDD_INFO is initialized.
 */
void BDDinit(int argc, char * argv[])
{
  unsigned i;

  /* {{{ Initialization of BDD_MGR */
  BDD_MGR = bdd_init();
  bdd_node_limit(BDD_MGR, 1 << 20);
  bdd_dynamic_reordering(BDD_MGR, bdd_reorder_none);
  bdd_overflow_closure(BDD_MGR, BDDoverflowFn, 0);
  bdd_resize_data(BDD_MGR, bdd_reorder_stable_window3, 0.67, 2);

  /* }}} */
  /* {{{ Initialization of BDD_TO_TERM_TAB */
  BDD_TO_TERM_TAB_SZ = 256;
  BDD_TO_TERM_TAB = malloc(sizeof(RVTerm) * BDD_TO_TERM_TAB_SZ);
  for (i = 0; i < BDD_TO_TERM_TAB_SZ; i += 1)
  {
    BDD_TO_TERM_TAB[i] = 0;
  }
  ATprotectArray((ATerm *) BDD_TO_TERM_TAB, BDD_TO_TERM_TAB_SZ);
  /* }}} */
  /* {{{ Initialization of BDD_INFO */
  BDD_INFO.propn = BDD_INFO.prop1 = bdd_new_var_first(BDD_MGR);
  BDD_INFO.propnb = 1;
  BDD_INFO.predn = BDD_INFO.pred1 = bdd_new_var_after(BDD_MGR, BDD_INFO.prop1);
  BDD_INFO.prednb = 1;
  BDD_INFO.eqln = BDD_INFO.eql1 = bdd_new_var_after(BDD_MGR, BDD_INFO.pred1);
  BDD_INFO.eqlnb = 1;
  BDD_INFO.absn = BDD_INFO.abs1 = bdd_new_var_after(BDD_MGR, BDD_INFO.eql1);
  BDD_INFO.absnb = 1;
  /* }}} */

}

/* }}} */
/* {{{ void BDDquit(void) */
/*! Deletes BDD-related structures.
 *
 */
void BDDquit(void)
{
  bdd_quit(BDD_MGR);
  ATunprotectArray((ATerm *) BDD_TO_TERM_TAB);
  free(BDD_TO_TERM_TAB);
}
/* }}} */

/* {{{ bdd BDDnewAbstractVar(bdd_manager bddMgr, RVTerm myTerm, const int isBool) */

bdd BDDnewAbstractVar(bdd_manager bddMgr, RVTerm myTerm, const int isBool)
{
  if (isBool)
  {
    /* {{{ */
    BDD_INFO.absn = bdd_new_var_last(bddMgr);
    BDD_INFO.absnb += 1;

    return BDD_INFO.absn;
    /* }}} */
  }
  else
  {
    /* {{{ Creates a MT-BDD constant */
    return mtbdd_get_terminal(bddMgr, (long) myTerm, 0);
    /* }}} */
  }
}
/* }}} */
/* {{{ bdd BDDnewVar(bdd_manager bddMgr, RVTerm myTerm, const int isBool) */
/* \brief Associates a BDD node to a term
 *
 * BDDnewVar takes as input a term and a boolean. It associates with the
 * given term and returns a MT-BDD terminal value, if the boolean is 0, 
 * a BDD decision variable, otherwise. BDDnewVar is memoized: when called
 * twice with the same term, it returns the same result.
 *
 */
bdd BDDnewVar(bdd_manager bddMgr, RVTerm myTerm, const int isBool)
{
  bdd resBdd;

  resBdd = RVTgetBddAnnotation(myTerm);
  if (resBdd == 0)
  {
    if (isBool)
    {
      /* {{{ creates a BDD variable */
      if (isRVTermId(myTerm) == ATtrue)
      {
	/* {{{ The term is a 0-ary predicate, e.g. a propositional constant */
	resBdd = bdd_new_var_before(bddMgr, BDD_INFO.pred1);
	BDD_INFO.propn = resBdd;
	BDD_INFO.propnb += 1;
	/* }}} */
      } else if (isRVTermAppl(myTerm) == ATtrue && 
		 isRVTermEqual(myTerm) == ATtrue)
      {
	/* {{{ The term is an equation */
	resBdd = bdd_new_var_before(bddMgr, BDD_INFO.abs1);
	BDD_INFO.eqln = resBdd;
	BDD_INFO.eqlnb += 1;
	/* }}} */
      }
      else
      {
	/* {{{ The term is a n-ary predicate, n > 0 */
	resBdd = bdd_new_var_before(bddMgr, BDD_INFO.eql1);
	BDD_INFO.predn = resBdd;
	BDD_INFO.prednb += 1;
	/* }}} */
      }
      BDDputTerm(resBdd, myTerm);
      /* }}} */
    }
    else
    {
      /* {{{ Creates a MT-BDD constant */
      resBdd = mtbdd_get_terminal(bddMgr, (long) myTerm, 0);
      /* }}} */
    }
  }
  return resBdd;
}
/* }}} */
/* {{{ void BDDputTerm(bdd myBdd, RVTerm myTerm) */
void BDDputTerm(bdd myBdd, RVTerm myTerm)
{
  long myId;

  assert(bdd_type(BDD_MGR, myBdd) == BDD_TYPE_POSVAR);

  myId = bdd_if_id(BDD_MGR, myBdd);
  /* {{{ Resize BDD_TO_TERM_TAB if necessary */
  while (myId >= BDD_TO_TERM_TAB_SZ)
  {
    long     i;
    RVTerm * tmp = BDD_TO_TERM_TAB;

    BDD_TO_TERM_TAB = malloc(2 * sizeof(RVTerm) * BDD_TO_TERM_TAB_SZ);
    for (i = 0; i < BDD_TO_TERM_TAB_SZ; i += 1)
    {
      BDD_TO_TERM_TAB[i] = tmp[i];
    }
    BDD_TO_TERM_TAB_SZ *= 2;
    for (; i < BDD_TO_TERM_TAB_SZ; i += 1)
    {
      BDD_TO_TERM_TAB[i] = 0;
    }
    ATprotectArray((ATerm *) BDD_TO_TERM_TAB, BDD_TO_TERM_TAB_SZ);
    ATunprotectArray((ATerm *) tmp);
    free(tmp);
  }
  /* }}} */
  BDD_TO_TERM_TAB[myId] = myTerm;
}
/* }}} */
/* {{{ RVTerm BDDgetTerm(bdd myBdd) */
RVTerm BDDgetTerm(bdd myBdd)
{
  long myId;
  RVTerm resTerm;

  assert (bdd_type(BDD_MGR, myBdd) == BDD_TYPE_POSVAR ||
	  bdd_type(BDD_MGR, myBdd) == BDD_TYPE_CONSTANT);

  if (bdd_type(BDD_MGR, myBdd) == BDD_TYPE_POSVAR)
  {
    /*! {{{ myBdd is a decision variable */
    myId = bdd_if_id(BDD_MGR, myBdd);
    assert (myId < BDD_TO_TERM_TAB_SZ);
    resTerm = BDD_TO_TERM_TAB[myId];
    /* }}} */
  }
  else
  {
    /*! {{{ myBdd is a terminal value */
    long dummy;
    mtbdd_terminal_value(BDD_MGR, myBdd, (long *) & resTerm, &dummy);
    /* }}} */
  }

  return resTerm;
}
/* }}} */
/* {{{ bdd BDDeqTerm(bdd_manager myBddMgr, bdd leftBdd, bdd RightBdd, pointer env) */

/*! Builds a BDD variable corresponding to the equality of two terms.
 *
 * Given two MT-BDDs representing terms, constructs the BDD variable
 * representing the equality between these terms. The association 
 * between the BDD and the term is stored.
 * The parameter env is present for compatibility with the BDD library.
 */
bdd BDDeqTerm(bdd_manager myBddMgr, bdd leftBdd, bdd rightBdd, pointer env)
{
  long leftValue, rightValue, dummyValue;
  RVTerm leftTerm, rightTerm;
  RVTermList argList;
  bdd resBdd;

  mtbdd_terminal_value(myBddMgr, leftBdd, & leftValue, & dummyValue);
  mtbdd_terminal_value(myBddMgr, rightBdd, & rightValue, & dummyValue);

  if (leftValue < rightValue)
  {
    leftTerm = (RVTerm) leftValue;
    rightTerm = (RVTerm) rightValue;
  }
  else
  {
    leftTerm = (RVTerm) rightValue;
    rightTerm = (RVTerm) leftValue;
  }

  assert (isValidRVTerm(leftTerm) == ATtrue);
  assert (isValidRVTerm(rightTerm) == ATtrue);

  argList = makeRVTermListMulti(leftTerm, 
				makeRVTermListMulti(rightTerm, 
						    makeRVTermListEmpty()));

  resBdd = RVTgetBdd(myBddMgr, makeRVTermAppl("equal", argList), 1);

  return resBdd;
}
/* }}} */
/* {{{ void BDDnamingFn(bdd_manager bddm, bdd f, pointer env, FILE * fp) */
void BDDnamingFn(bdd_manager bddm, bdd f, pointer env, FILE * fp)
{
  RVTfprintPrefix(fp, BDDgetTerm(f));
}
/* }}} */
/* {{{  void BDDtermIdFn(bdd_manager bddm, INT_PTR v1, INT_PTR v2, pointer env, FILE * fp) */
void BDDtermIdFn(bdd_manager bddm, INT_PTR v1, INT_PTR v2, pointer env, FILE * fp)
{
  RVTfprintPrefix(fp, (RVTerm) v1);
}
/* }}}  */
void BDDgetCube(bdd_manager bddMgr, bdd myBdd, bdd ** theCube)
{
  bdd   currBdd;
  bdd   sonBdd;
  bdd * ptrBdd;

  *theCube = malloc(sizeof(bdd) * (1 + bdd_vars(bddMgr)));
  bzero(*theCube, sizeof(bdd) * (1 + bdd_vars(bddMgr)));

  currBdd = bdd_identity(bddMgr, myBdd);
  ptrBdd = *theCube;
  while (currBdd != bdd_one(bddMgr))
  {
    sonBdd = bdd_then(bddMgr, currBdd);
    if (sonBdd != bdd_zero(bddMgr))
    {
      *ptrBdd = bdd_if(bddMgr, currBdd);
    }
    else
    {
      *ptrBdd = bdd_not(bddMgr, bdd_if(bddMgr, currBdd));
      sonBdd = bdd_else(bddMgr, currBdd);
    }
    ptrBdd += 1;
    bdd_free(bddMgr, currBdd);
    currBdd = sonBdd;
  }
}

/* {{{ void BDDgetBranch(bdd_manager bddMgr, bdd myBdd, bdd ** thePrefix, bdd * theSubtree, int (* myStopFn)(bdd_manager, bdd)) */
/** \brief gets a generalized branch from a BDD.
 *
 * Given a BDD, returns a so-called generalized branch of this BDD. 
 * For each non-null subtree t of a BDD, the corresponding generalized
 * branch is a pair composed of the path from the root of the BDD to 
 * the root of t, and t itself.
 * The result is given via parameters thePrefix and theSubtree. thePrefix is a
 * null-terminated array of BDD variables (positive or negated),
 * corresponding to the prefix of the generalized branch and
 * theSubtree a pointer to the BDD of the subtree.  myStopFn and
 * myCollectFn are functions that indicate respectively if the
 * recursion shall be stopped at the given BDD, and if the given
 * (variable) BDD shall be added to the prefix or can be safely
 * abstracted.
 *
 * Notes: 
 *  1. The memory to represent 'thePrefix' is allocated within
 *  the function with malloc(). It is up to the caller to free it.  
 *  2. The function parameters take as input a BDD manager, the BDD in question, and
 *  a generic context, typed as a pointer.
 */
void BDDgetBranch(bdd_manager bddMgr, bdd myBdd, bdd ** thePrefix, bdd * theSubtree, 
		  int (* myStopFn)(bdd_manager, bdd, pointer), pointer myStopEnv,
		  int (* myCollectFn)(bdd_manager, bdd, pointer), pointer myCollectEnv)
{
  int  prefixLength;
  int  done;

  *thePrefix = malloc(sizeof(bdd) * (1 + bdd_vars(bddMgr)));
  bzero(*thePrefix, sizeof(bdd) * (1 + bdd_vars(bddMgr)));

  prefixLength = 0;
  bdd_unfree(bddMgr, myBdd);
  while (myBdd != bdd_one(bddMgr) && myStopFn(bddMgr, myBdd, myStopEnv) == 0)
  {
    bdd sonBdd;
    bdd ifBdd;

    ifBdd = bdd_if(bddMgr, myBdd);
    sonBdd = bdd_then(bddMgr, myBdd);

    if (sonBdd == bdd_zero(bddMgr))
    {
      sonBdd = bdd_else(bddMgr, myBdd);
      if (myCollectFn(bddMgr, ifBdd, myCollectEnv))
      {
	(*thePrefix)[prefixLength++] = bdd_not(bddMgr, ifBdd);
      }
    }
    else
    {
      if (myCollectFn(bddMgr, ifBdd, myCollectEnv))
      {
	(*thePrefix)[prefixLength++] = ifBdd;
      }
    }
    bdd_free(bddMgr, myBdd);
    myBdd = sonBdd;
  }
  done = 0;
  do
  {
    switch (bdd_type(bddMgr, myBdd))
    {
      case BDD_TYPE_ONE: 
	done = 1;
	break;
      case BDD_TYPE_POSVAR: 
      case BDD_TYPE_NEGVAR: 
	if (myCollectFn(bddMgr, bdd_if(bddMgr, myBdd), myCollectEnv))
	{
	  (*thePrefix)[prefixLength++] = myBdd;
	}
	myBdd = bdd_one(bddMgr);
	done = 1;
	break;
      case BDD_TYPE_NONTERMINAL: 
	{
	  bdd sonBdd;
	  bdd ifBdd;

	  ifBdd = bdd_if(bddMgr, myBdd);
	  sonBdd = bdd_then(bddMgr, myBdd);
	  if (sonBdd == bdd_zero(bddMgr))
	  {
	    if (myCollectFn(bddMgr, ifBdd, myCollectEnv))
	    {
	      (*thePrefix)[prefixLength++] = bdd_not(bddMgr, ifBdd);
	    }
	    myBdd = bdd_else(bddMgr, myBdd);
	  }
	  else
	  {
	    bdd_free(bddMgr, sonBdd);
	    sonBdd = bdd_else(bddMgr, myBdd);
	    if (sonBdd == bdd_zero(bddMgr))
	    {
	      if (myCollectFn(bddMgr, ifBdd, myCollectEnv))
	      {
		(*thePrefix)[prefixLength++] = ifBdd;
	      }
	      myBdd = bdd_then(bddMgr, myBdd);
	    }
	    else
	    {
	      bdd_free(bddMgr, sonBdd);
	      done = 1;
	    }
	  }
	}
	break;
      default: 
	fprintf(stderr, "Internal error in BDDgetBranch (rv/rv_bdd.c).\n");
	done = 1;
	break;
    }
  } while (done == 0);
  *theSubtree = myBdd;
}

/*}}}  */
/* {{{  int BDDstopHeightFn(bdd_manager bddMgr, bdd fn, pointer height) */
int BDDstopHeightFn(bdd_manager bddMgr, bdd fn, pointer height)
{
  return bdd_height(bddMgr, fn) <= (int) height;
}
/*}}}  */
/* {{{  int BDDstopSizeFn(bdd_manager bddMgr, bdd fn, pointer size) */
int BDDstopSizeFn(bdd_manager bddMgr, bdd fn, pointer size)
{
  return bdd_size(bddMgr, fn, 1) <= (int) size;
}
/*}}}  */
/* {{{  int BDDstopNoneFn(bdd_manager bddMgr, bdd fn, pointer none) */
int BDDstopNoneFn(bdd_manager bddMgr, bdd fn, pointer none)
{
  return 0;
}
/*}}}  */
/* {{{  int BDDcollectAbsentFn(bdd_manager bddMgr, bdd fn, pointer vector) */
int BDDcollectAbsentFn(bdd_manager bddMgr, bdd fn, pointer vector)
{
  return BDDindexOf((bdd *) vector, fn) == -1;
}
/*}}}  */
/* {{{ int BDDindexOf(bdd *, bdd) */
/** \brief Returns the position of elem in vector
 *
 * Given a null-terminated array of BDD 'vector' and a BDD 'elem', returns
 * the position of 'elem' in 'vector' (the starting position being 0), or
 * -1 if it is not present.
 */
int BDDindexOf(bdd * vector, const bdd elem)
{
  bdd * ptr = vector;
  while (* ptr != 0 && *ptr != elem)
  {
    ptr += 1;
  }
  return *ptr == elem ? ptr - vector : -1;
}
/* }}} */
/* }}} */
/* {{{ Definition of local functions */
/* {{{ static void BDDoverflowFn(bdd_manager, pointer) */
static void BDDoverflowFn(bdd_manager mgr, pointer p)
{
  if (OPTIONS.Verbose > 0)
  {
    fprintf(stdout, " <BDD OVERFLOW> ");
  }
}
/* }}} */
/* }}} */
