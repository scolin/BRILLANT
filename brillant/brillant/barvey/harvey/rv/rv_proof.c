/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.12  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.11  2003/05/23 19:22:04  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.10  2003/04/09 13:24:47  deharbe
 * Tried to clean up the interface between logic and theory reasoning.
 *
 * Revision 1.9  2003/03/10 13:53:25  deharbe
 * Corrected boundary condition bug in BDD traversal for proof obligation
 * generation.
 *
 * Revision 1.8  2003/02/17 14:07:53  deharbe
 * Changed path of certification script so that it runs on configurations where
 * the current directory is not in the PATH.
 *
 * Revision 1.7  2003/02/11 09:57:17  deharbe
 * Release 0.2.1
 *
 * Revision 1.6  2003/02/10 16:31:12  deharbe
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
 * Revision 1.5  2003/01/30 08:56:09  deharbe
 * Subsumed path elimination refactored to make it more easily testable.
 *
 * Default values of options have a more efficient setting.
 *
 * Revision 1.4  2003/01/21 14:09:10  deharbe
 * Fixed a bug in PROOFgetBranch that produced erroneous results.
 *
 * Fixed PROVERcheck so that the proof is extracted only when the incremental
 * option is set.
 *
 * Revision 1.3  2003/01/21 10:34:57  deharbe
 * Incremental verification: fffffffffaster!
 *
 * Revision 1.2  2003/01/16 13:41:14  deharbe
 * Detect BDD overflow (and quit if that happens).
 * Simplifies goal with ground axioms.
 *
 * Revision 1.1.1.1  2002/12/17 16:27:20  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *
 **********************************************************************/
/* {{{ Include directives */
#include <stdlib.h> /* exit() */
#include <malloc.h> /* malloc() and free() */
#include <stdio.h>  /* FILE, fopen() */
#include <string.h> /* bzero() */
#include <assert.h> /* assert() */
#include "bdduser.h"
#include "rvt.h"
#include "rv_opt.h"
#include "rv_stat.h"
#include "rv_bdd.h"
#include "rv_rvt.h"
#include "rv_proof.h"
#include "rv_prover.h"
#include "rv_sat.h"
#include "rv_util.h"
/* }}} */

/* {{{ Declaration of local functions */
static void       PROOFcheckUnsatAux(bdd_manager, bdd, RVProverEnv, RVTermList, ATermTable, const int);
static RVTermList PROOFgetCube(bdd_manager, bdd, RVTermList);
static bdd        PROOFabstractTerm(bdd_manager bddMgr, RVTerm myTerm, ATermTable abstractionMap, const int isBool);
static void       PROOFreorderLiterals(bdd_manager, RVTermList);
/* }}} */

/* {{{ Definition of global functions */

/* {{{  void PROOFinit(void) */
void PROOFinit(void)
{
}
/* }}}  */

/* {{{  void PROOFcheckUnsat(bdd_manager bddMgr, bdd myFormula, RVProverEnv proverEnv, RVTermList cubeRemovable, ATermTable myAbstraction, const int myDepth) */
void PROOFcheckUnsat(bdd_manager bddMgr, bdd myFormula, RVTermList myAxioms, RVTermList interpretedSymbols, RVTermList cubeRemovable)
{
  RVProverEnv   proverEnv;
  unsigned long ceCounter = 0;

  proverEnv.theory.axioms = myAxioms;
  proverEnv.theory.symbols = interpretedSymbols;

  /* {{{ Verbose > 2 */
  if (OPTIONS.Verbose > 2)
  {
    fprintf(stdout, "We have to show that the following is unsatisfiable:\n");
    bdd_print_bdd(bddMgr, myFormula, BDDnamingFn, BDDtermIdFn, 0, stdout);
  }
  /* }}} */
  while (myFormula != bdd_zero(bddMgr))
  {
    RVTermList branchLiterals;
    RVTermList proofLiterals;
    RVTermList prunedLiterals;
    bdd        prunedBdd;
    int        proofStatus;

    /** {{{ Pick a tree branch, get its prefix, subtree, and compute the corresponding BDD */
    branchLiterals = PROOFgetCube(bddMgr, myFormula, cubeRemovable);
    if (OPTIONS.Verbose > 2)
    {
      ATfprintf(stdout, "branch literals: %l\n", branchLiterals);
    }
    /* }}} */
    /* {{{ Check if the branch is unsatisfiable */
    proofLiterals = makeRVTermListEmpty();
    proofStatus = SATcheck(branchLiterals, &proofLiterals, (void *) &proverEnv);
    /* }}} */
    /* {{{ Update statistics */
    STATISTICS.proofobligations += 1;
    if (!proofStatus)
    {
      STATISTICS.proofsuccesses += 1;
    }
    /* }}} */
    /* {{{ Output counterexample */
    if (proofStatus)
    {
      char * outFileName;
      FILE * outFile;
      ceCounter += 1;
      outFileName = malloc(sizeof(char)*(1+strlen(OPTIONS.OutputDirectory)+strlen("/harvey_ce.")+ulStrSize(ceCounter)));
      sprintf(outFileName, "%s/harvey-ce.%lu",OPTIONS.OutputDirectory,ceCounter); 
      outFile = fopen(outFileName, "w");
      if (outFile == 0)
      {
        fprintf(stderr, "Cannot open counterexample file \042%s\042.", outFileName);
        exit(ERR_OUTFILE);
      }
      ATwriteToBinaryFile(RVTermListToTerm(branchLiterals), outFile);
      if (OPTIONS.Verbose > 0)
      {
        fprintf(stdout, "Counterexample written to binary file \042%s\042.\n", outFileName);
      }
      fclose(outFile);
      free(outFileName);
    }
    /* }}} */
    /* {{{ Try to simplify the goal with the hypothesis clauses used in the proof */
    if (!proofStatus && OPTIONS.SubsumedPathsElimination)
    {
      prunedLiterals = proofLiterals;
    }
    else if (OPTIONS.AllCounterExamples || (!proofStatus && !OPTIONS.SubsumedPathsElimination))
    {
      prunedLiterals = branchLiterals;
    }
    else if (proofStatus && !OPTIONS.AllCounterExamples)
    {
      bdd_free(bddMgr, myFormula);
      return;
    }
    prunedBdd = RVTcubeToBdd(bddMgr, prunedLiterals);
    if (prunedBdd == bdd_zero(bddMgr))
    {
      if (OPTIONS.SubsumedPathsElimination)
      {
        prunedLiterals = branchLiterals;
        prunedBdd = RVTcubeToBdd(bddMgr, prunedLiterals);
      }
      if (prunedBdd == bdd_zero(bddMgr))
      {
        fprintf(stdout, "Abort: propositionally inconsistent true branch");
        assert(0);
      }
    }
    /* {{{ Verbose > 2 */
    if (OPTIONS.Verbose > 2)
    {
      fprintf(stdout, "Pruning:\n");
      ATfprintf(stdout, "%l\n", prunedLiterals);
      bdd_print_bdd(bddMgr, prunedBdd, BDDnamingFn, BDDtermIdFn, 0, stdout);
    }
    /* }}} */
    {
      bdd tmp1 = prunedBdd;
      bdd tmp2 = myFormula;
      bdd tmp3;
      CATCH_OVERFLOW( \
        tmp3 = bdd_not(bddMgr, prunedBdd); \
        myFormula = bdd_and(bddMgr, tmp2, tmp3);)
      bdd_free(bddMgr, tmp1);
      bdd_free(bddMgr, tmp2);
      bdd_free(bddMgr, tmp3);
    }
    if (OPTIONS.SubsumedPathsElimination && OPTIONS.ReorderingHeuristics)
    {
      PROOFreorderLiterals(bddMgr, proofLiterals);
    }
  }
}
/* }}} */

/* {{{  void PROOFcheckUnsat(bdd_manager bddMgr, RVTerm myFormula, RVTermList myAxioms, RVTermList interpretedSymbols, bdd * cubeRemovable) */
/*
void PROOFcheckUnsat(bdd_manager bddMgr, RVTerm myFormula, RVTermList myAxioms, RVTermList interpretedSymbols, bdd * cubeRemovable)
{
  RVProverEnv proverEnv;
  ATermTable  abstractionMap;
  bdd         formulaBdd;

  ATprintf("PROOFcheckUnsat (%t, %l)\n", myFormula, myAxioms);

  proverEnv.theory.axioms = myAxioms;
  proverEnv.theory.symbols = interpretedSymbols;

  abstractionMap = ATtableCreate(7, 75);
  
  formulaBdd = PROOFabstractTerm(bddMgr, myFormula, abstractionMap, 1);

  PROOFcheckUnsatAux(bddMgr, formulaBdd, proverEnv, cubeRemovable, abstractionMap, 1);
}*/
/* }}} */

/* }}} */

/* {{{ Definition of local functions */

/* {{{  void PROOFcheckUnsatAux(bdd_manager bddMgr, bdd myFormula, RVProverEnv proverEnv, RVTermList cubeRemovable, ATermTable myAbstraction, const int myDepth) */
static void PROOFcheckUnsatAux(bdd_manager bddMgr, bdd myFormula, RVProverEnv proverEnv, RVTermList cubeRemovable, ATermTable myAbstraction, const int myDepth)
{
  bdd        primedFormula;
  ATermTable newAbstraction;
  bdd        newFormula;

  ATprintf("PROOFcheckUnsatAux\n\t myDepth = %d\n myFormula = ", myDepth);
  bdd_print_bdd(bddMgr, myFormula, 0, 0, 0, stdout);


  primedFormula = bdd_zero(bddMgr);
  /* {{{ Verbose > 2 */
  if (OPTIONS.Verbose > 2)
  {
    fprintf(stdout, "We have to show that the following is unsatisfiable:\n");
    bdd_print_bdd(bddMgr, myFormula, BDDnamingFn, BDDtermIdFn, 0, stdout);
  }
  /* }}} */
  while (myFormula != bdd_zero(bddMgr))
  {
    RVTermList proofLiterals;
    RVTermList branchPrefix;
    bdd        hypothesisBdd;
    int        proofStatus;
    unsigned   branchDepth;

    printf("PROOFcheckUnsatAux - myFormula = ");
    //bdd_print_bdd(bddMgr, myFormula, BDDnamingFn, BDDtermIdFn, 0, stdout);
    bdd_print_bdd(bddMgr, myFormula, 0, 0, 0, stdout);
    /** {{{ Pick a tree branch, get its prefix, subtree, and compute the corresponding BDD */
    branchPrefix = PROOFgetCube(bddMgr, myFormula, cubeRemovable);
    ATprintf("PROOFcheckUnsatAux - branchPrefix = %l.\n", branchPrefix);
    
    /* }}} */
    /* {{{ Check if the branch is unsatisfiable */
    proofLiterals = makeRVTermListEmpty();
    proofStatus = SATcheck(branchPrefix, &proofLiterals, (void *) &proverEnv);
    ATprintf("PROOFcheckUnsatAux - proofLiterals = %l.\n", proofLiterals);
    /* }}} */
    /* {{{ Update statistics */
    branchDepth = RVTermListLength(branchPrefix);
    STATISTICS.proofobligations += 1;
    /* }}} */
    /* {{{ Try to simplify the goal with the hypothesis clauses used in the proof */
    if (proofStatus == 0)
    {
      bdd tmp;
      /* {{{ Verbose > 1 */
      if (OPTIONS.Verbose > 1)
      {
	fprintf(stdout, "Simplifying goal with the hypothesis used in the proof.\n");
      }
      /* }}} */
      /* {{{ Verbose > 2 */
      if (OPTIONS.Verbose > 2)
      {
	fprintf(stdout, "The literals used in the proof were:\n");
	ATfprintf(stdout, " - %l\n", proofLiterals);
      }
      /* }}} */
      hypothesisBdd = RVTcubeToBdd(bddMgr, proofLiterals);
      /* {{{ Verbose > 2 */
      if (OPTIONS.Verbose > 2)
      {
	fprintf(stdout, "The BDD representing all the literals used in the proof are:\n");
	bdd_print_bdd(bddMgr, hypothesisBdd, BDDnamingFn, BDDtermIdFn, 0, stdout);
      }
      /* }}} */
      tmp = myFormula;
      myFormula = bdd_and(bddMgr, myFormula, bdd_not(bddMgr, hypothesisBdd));
      bdd_free(bddMgr, hypothesisBdd);
      bdd_free(bddMgr, tmp);
      /* {{{ Verbose > 2 */
      if (OPTIONS.Verbose > 2)
      {
	fprintf(stdout, "From the previous proof, we can thus conclude that the following is valid:\n");
	bdd_print_bdd(bddMgr, bdd_not(bddMgr, hypothesisBdd), BDDnamingFn, BDDtermIdFn, 0, stdout);
	fprintf(stdout, "from which we are now left to prove that the following is invalid:\n");
	bdd_print_bdd(bddMgr, myFormula, BDDnamingFn, BDDtermIdFn, 0, stdout);
      }
      /* }}} */
      STATISTICS.proofsuccesses += 1;
    }
    else
    {
      /* {{{ If the proof contains abstracted literals */
      if (1)
      {
	bdd tmp;
	bdd branch;
	branch = RVTcubeToBdd(bddMgr, branchPrefix);
	tmp = myFormula;
	myFormula = bdd_and(bddMgr, myFormula, bdd_not(bddMgr, branch));
	bdd_free(bddMgr, tmp);
	tmp = primedFormula;
	primedFormula = bdd_or(bddMgr, primedFormula, branch);
	bdd_free(bddMgr, branch);
      }
      /* }}} */
      /* {{{ */
      else
      {
	return;
      }
      /* }}} */
    }
    /* }}} */
  }
  if (primedFormula == bdd_zero(bddMgr))
  {
    return;
  }
  RVTrefineFormula(bddMgr, primedFormula, myAbstraction, myDepth, &newFormula, &newAbstraction);
  PROOFcheckUnsatAux(bddMgr, newFormula, proverEnv, cubeRemovable, newAbstraction, 2*myDepth);
  bdd_free(bddMgr, newFormula);
  ATtableDestroy(newAbstraction);
}
/* }}} */

/* {{{  static RVTermList PROOFgetCube(bdd_manager bddMgr, bdd myFormula, bdd * cubeRemovable); */
/* \brief Gets a cube from a given formula
 *
 * PROOFgetCube takes as input a bdd manager, the bdd of a formula \phi, and a null-terminated array
 * of bdds representing literals that shall not appear in the cube. It returns a list of terms corresponding
 * to the literals in a cube of \phi.
 *
 */
static RVTermList PROOFgetCube(bdd_manager bddMgr, bdd myFormula, RVTermList cubeRemovable)
{
  RVTermList result;
  bdd       *branchBddPrefix;
  bdd       *branchVar;

  BDDgetCube(bddMgr, myFormula, & branchBddPrefix);
  result = makeRVTermListEmpty();
  for (branchVar = branchBddPrefix; *branchVar != 0; branchVar += 1)
  {
    RVTerm literal;
    RVTerm atom;
    assert (bdd_type(bddMgr, *branchVar) == BDD_TYPE_POSVAR || bdd_type(bddMgr, *branchVar) == BDD_TYPE_NEGVAR);
    if (bdd_type(bddMgr, *branchVar) == BDD_TYPE_POSVAR)
    {
      atom = BDDgetTerm(*branchVar);
    }
    else
    {
      atom = BDDgetTerm(bdd_not(bddMgr, *branchVar));
    }
    if (ATindexOf((ATermList) RVTermListToTerm(cubeRemovable), RVTermToTerm(atom), 0) == -1)
    {
      if (bdd_type(bddMgr, *branchVar) == BDD_TYPE_POSVAR)
      {
        literal = atom;
      }
      else
      {
        literal = makeRVTermNot(atom);
      }
  //fprintf(stdout, "Adding %s%li ", 
          //bdd_type(bddMgr, *branchVar) == BDD_TYPE_POSVAR?"++":"--", bdd_if_id(bddMgr, *branchVar));
//ATfprintf(stdout, "(%t)\n", literal);
      result = makeRVTermListMulti(literal, result);
    }
  }
  result = RVTermListReverse(result);
  return result;
}

/*}}}  */

/* {{{ static bdd PROOFabstractTerm(bdd_manager bddMgr, RVTerm myTerm, ATermTable abstractionMap, const int isBool) */
/* \brief Creates a BDD terminal representing a term.
 *
 * PROOFabstractTerm receives as input a term 'myTerm', an association table 'abstractionMap',
 * and an integer 'isBool', stating if 'myTerm' is a formula or not.
 * PROOFabstractTerm creates a new BDD variable 'v' and stores the association ('myTerm', 'v')
 * in 'abstractionMap'. 'v' is returned. However, if 'myTerm' is a negation, then the association
 * is realized with its argument, and the result is the negation of 'v'.
 *
 */
static bdd PROOFabstractTerm(bdd_manager bddMgr, RVTerm myTerm, ATermTable abstractionMap, const int isBool)
{
  bdd result;

  if (isRVTermNot(myTerm) == ATtrue)
  {
    RVTerm argTerm;
    bdd    argBdd;

    argTerm = getRVTermListFirst(getRVTermArgs(myTerm));
    argBdd = BDDnewAbstractVar(bddMgr, argTerm, isBool);
    ATtablePut(abstractionMap, RVTermToTerm(argTerm), ATmake("<blob>", sizeof(bdd), argBdd));
    result = bdd_not(bddMgr, argBdd);
  }
  else
  {
    result = BDDnewVar(bddMgr, myTerm, isBool);
    ATtablePut(abstractionMap, RVTermToTerm(myTerm), ATmake("<blob>", sizeof(bdd), result));
  }
  return result;
}
/* }}} */

/* {{{ static void PROOFreorderLiterals(bdd_manager bddMgr, RVTermList proofLiterals) */

/* PROOFreorderLiterals reorders the BDDs placing the atoms corresponding to proof
 * literals on top of the order. In the final order, each atom keeps its relative value 
 * w.r.t the initial order.
 * */

static void PROOFreorderLiterals(bdd_manager bddMgr, const RVTermList proofLiterals)
{
  RVTermList ptrLiteral;         /* iterator over proofLiterals */
  int        i;                  /* counter */
  bdd *      proofVariables;     /* array storing bdd variables */
  int        proofVariablesSize; /* size of this array */

  /* The array is allocated, with one entry per proof literal. */
  proofVariablesSize = RVTermListLength(proofLiterals);
  proofVariables = malloc(proofVariablesSize*sizeof(bdd));

  /* The array is filled. */
  for (i = 0, ptrLiteral = proofLiterals; i < proofVariablesSize; i += 1)
  {
    bdd myVariable;

    myVariable = RVTgetBdd(bddMgr, getRVTermListFirst(ptrLiteral), 1);
    if (bdd_type(bddMgr, myVariable) == BDD_TYPE_NEGVAR)
    {
	    myVariable = bdd_not(bddMgr, myVariable);
    }
    proofVariables[i] = myVariable;
  }
  /* The array is informed to the BDD manager that reorders the BDD nodes. */
  bdd_reorder_set_top_variables(bddMgr, proofVariables, proofVariablesSize);
  bdd_dynamic_reordering(bddMgr, bdd_reorder_top_variables);
  bdd_reorder(bddMgr);

  /* The array is no longer useful */
  free(proofVariables);
}
/* }}} */
/* }}} */
