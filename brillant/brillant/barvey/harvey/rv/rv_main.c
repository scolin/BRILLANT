/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.10.2.1  2003/11/11 12:10:42  david
 * Added missing files in rv.
 * Added files to automate the making of source distributions.
 *
 * Revision 1.10  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.9  2003/05/23 19:22:04  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.8  2003/04/09 13:24:46  deharbe
 * Tried to clean up the interface between logic and theory reasoning.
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
 * Revision 1.5  2003/02/10 16:31:11  deharbe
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
 * Revision 1.4  2003/01/30 08:56:09  deharbe
 * Subsumed path elimination refactored to make it more easily testable.
 *
 * Default values of options have a more efficient setting.
 *
 * Revision 1.3  2003/01/21 10:34:56  deharbe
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
 * Author(s): David Deharbe
 *
 **********************************************************************/
/* {{{ include directives */
#include <sys/resource.h>
#include <string.h>
#include <argp.h>
#include <stdlib.h>
#include <malloc.h>
#include "rvterm.h"
#include "pcl.h"
#include "rvt.h"
#include "rv_bdd.h"
#include "rv_dfg.h"
#include "rv_opt.h"
#include "rv_proof.h"
#include "rv_prover.h"
#include "rv_rvt.h"
#include "rv_stat.h"
#include "rv_theory.h"
#include "rv_type.h"
/* }}} */
/* {{{ declaration of local functions */
static void reportResult (bdd bddProblem);
/* }}} */
/* {{{ definition of global functions */
/* {{{ int main (int argc, char ** argv) */
int main (int argc, char ** argv)
{
  ATerm      bottomOfStack;
  RVProblem  myProblem;
  RVTermList myTheory;
  RVTerm     myGoal;
  RVTermList interpretedSymbols;
  RVTermList cubeRemovable;
  bdd        bddProblem;
  FILE *     fileProblem;
  bdd        theoryConstraint;

  /* {{{ parse program options */
  OPTinit();
  argp_parse(&argp, argc, argv, 0, 0, &OPTIONS);
  if (OPTIONS.Verbose > 0)
  {
    OPTprint(argc, argv, stdout);
  }
  /* }}} */
  /* {{{ initialize the different modules (the order is meaningful) */
  setbuf(stdout, 0);
  RVTinit(argc, argv, &bottomOfStack);
  BDDinit(argc, argv);
  STATinit();
  PROVERinit();
  PCLinit(0);
  /* }}} */
  /* {{{ load the problem (axioms and goal) */
  fileProblem = fopen(OPTIONS.Filename, "r");
  if (fileProblem == 0)
  {
    fprintf(stdout, 
	    "fatal error: cannot read from file %s.\n", 
	    OPTIONS.Filename);
    exit(ERR_INFILE);
  }
  myProblem = (RVProblem) ATreadFromFile(fileProblem);
  myTheory = RVTermListReverse(getRVProblemTheory(myProblem));
  myGoal = getRVProblemQuestion(myProblem);
  if (OPTIONS.Verbose > 0)
  {
    fprintf(stdout, "File %s read.\n", OPTIONS.Filename);
  }
  if (OPTIONS.Verbose > 2)
  {
    RVTermList myAxioms;
    RVTerm     myAxiom;
    fprintf(stdout, "Theory:\n");
    for (myAxioms = myTheory; isRVTermListEmpty(myAxioms) == ATfalse; myAxioms = getRVTermListRest(myAxioms))
    {
      myAxiom = getRVTermListFirst(myAxioms);
      RVTfprintPrefix(stdout, myAxiom);
      fprintf(stdout, "\n");
    }
    fprintf(stdout, "Goal:\n");
    RVTfprintPrefix(stdout, myGoal);
    fprintf(stdout, "\n");
  }
  /* }}} */ 
  /* {{{ producing the file with the CNF of the axioms in TPTP format (theory-cnf.tptp) */
  PROVERoutputCNF(OPTIONS.OutputDirectory, myTheory);
  /* }}} */
  /* {{{ build BDD */
  if (OPTIONS.Verbose > 0) fprintf(stdout, "transforming input into case tree\n");
  bddProblem = RVTgetBdd(BDD_MGR, myGoal, 1);
  if (bddProblem == 0)
  {
    fprintf(stdout, "Sorry, the case tree is too large... I am desisting.\n");
  }
  if (OPTIONS.Verbose > 2) 
  {
    fprintf(stdout, "negated goal:\n");
    bdd_print_bdd(BDD_MGR, bdd_not(BDD_MGR, bddProblem), BDDnamingFn, BDDtermIdFn, 0, stdout);
  }
  /* }}} */
  /* {{{ compute precedence list */
  if (OPTIONS.Verbose > 0) fprintf(stdout, "computing operator precedence\n");
  interpretedSymbols = RVTgetSignature(myTheory);
  /* }}} */
  /* {{{ compute removable propositions */
  if (OPTIONS.Verbose > 0) fprintf(stdout, "computing removable propositions\n");
  cubeRemovable = THEORYgetRemovablePropositions(myTheory);
  /* }}} */
  /* {{{ print test order, if user asked it */
  if (OPTIONS.Verbose > 1) 
  {
    long myIndex;

    fprintf(stdout, "Order of the tests in the BDD\n");
    if (BDD_INFO.propnb > 1)
    {
      fprintf(stdout, "Propositional tests:\n");
      for (myIndex = 1; myIndex < BDD_INFO.propnb; myIndex += 1)
      {
	fprintf(stdout, "%li: ", myIndex);
	RVTfprintPrefix(stdout, BDDgetTerm(bdd_if(BDD_MGR, bdd_var_with_index(BDD_MGR, myIndex))));
	fprintf(stdout, "\n");
      }
    }
    if (BDD_INFO.prednb > 1)
    {
      fprintf(stdout, "Predicate tests:\n");
      for (myIndex = BDD_INFO.propnb+1; myIndex < BDD_INFO.propnb+BDD_INFO.prednb; myIndex += 1)
      {
	fprintf(stdout, "%li: ", myIndex);
	RVTfprintPrefix(stdout, BDDgetTerm(bdd_if(BDD_MGR, bdd_var_with_index(BDD_MGR, myIndex))));
	fprintf(stdout, "\n");
      }
    }
    if (BDD_INFO.eqlnb > 1)
    {
      fprintf(stdout, "Equational tests:\n");
      for (myIndex = BDD_INFO.propnb+BDD_INFO.prednb+1; 
	   myIndex < BDD_INFO.propnb+BDD_INFO.prednb+BDD_INFO.eqlnb; 
	   myIndex += 1)
      {
	fprintf(stdout, "%li: ", myIndex);
	RVTfprintPrefix(stdout, BDDgetTerm(bdd_if(BDD_MGR, bdd_var_with_index(BDD_MGR, myIndex))));
	fprintf(stdout, "\n");
      }
    }

  }
  /* }}} */
  /* {{{ find ground axioms and reduce the goal */
  if (OPTIONS.Verbose > 0) fprintf(stdout, "constraining goal with ground axioms\n");
  theoryConstraint = THEORYgetConstraint(BDD_MGR, myTheory);
  /* }}} */
  /* {{{ check the goal is valid */
  if (OPTIONS.Verbose > 0) fprintf(stdout, "checking unsatisfiability of the negation of the goal\n");
  PROOFcheckUnsat(BDD_MGR, bdd_not(BDD_MGR, bddProblem), myTheory, interpretedSymbols, cubeRemovable);
  /* }}} */
  /* {{{ report statistics and result to user */
  reportResult(bddProblem);
  /* }}} */
  /* {{{ finalize the different modules */
  PCLquit();
  PROVERquit();
  /* }}} */
  return ERR_NOERR;
}
/* }}} */
/* {{{ Definitions of local functions */
/* {{{ static void reportResult(bdd bddProblem) */
static void reportResult (bdd bddProblem)
{
  struct rusage usageChildren, usageSelf;
  float userChildren, systemChildren, userSelf, systemSelf;

  /* {{{ get the different timings */
  getrusage(RUSAGE_CHILDREN, &usageChildren);
  userChildren = (usageChildren.ru_utime.tv_sec)+(usageChildren.ru_utime.tv_usec)/1000000.0;
  systemChildren = (usageChildren.ru_stime.tv_sec)+(usageChildren.ru_stime.tv_usec)/1000000.0;
  getrusage(RUSAGE_SELF, &usageSelf);
  userSelf = (usageSelf.ru_utime.tv_sec)+(usageSelf.ru_utime.tv_usec)/1000000.0;
  systemSelf = (usageSelf.ru_stime.tv_sec)+(usageSelf.ru_stime.tv_usec)/1000000.0;
  /* }}} */
  /* {{{ report information to user */
  if (OPTIONS.Verbose > 0)
  {
    fprintf(stdout, "usage statistics\n");
    fprintf(stdout, "%lu BDD nodes (%lu to represent goal formula)\n", 
	    bdd_total_size(BDD_MGR), bdd_size(BDD_MGR, bddProblem, 1));
    fprintf(stdout, "%lu proof obligation%s - %lu unsatisfiable (success rate %.2f%%)\n", 
	    STATISTICS.proofobligations, STATISTICS.proofobligations > 1 ? "s": "", STATISTICS.proofsuccesses,
	    100 * ((float) STATISTICS.proofsuccesses)/STATISTICS.proofobligations);
    fprintf(stdout, "clauses: total = %li, average: %.2f per proof obligation.\n", 
	    STATISTICS.clauses, 
	    ((float) STATISTICS.clauses)/STATISTICS.proofobligations);
    fprintf(stdout, "literals: total = %li, average: %.2f per clause\n", 
	    STATISTICS.literals, 
	    ((float) STATISTICS.literals)/STATISTICS.clauses);

    fprintf(stdout, 
	    "Saturation >>> User time: %.3f s - System time: %.3f s - Total time: %.3f s.\n",
	    userChildren, systemChildren, userChildren+systemChildren);
    fprintf(stdout, 
	    "     Other >>> User time: %.3f s - System time: %.3f s - Total time: %.3f s\n",
	    userSelf, systemSelf, userSelf+systemSelf);
    fprintf(stdout, 
	    "     Total >>> User time: %.3f s - System time: %.3f s - Total time: %.3f s\n",
	    userChildren+userSelf, systemChildren+systemSelf,
	    userChildren+userSelf+systemChildren+systemSelf);
    if (STATISTICS.proofobligations == STATISTICS.proofsuccesses)
    {
      fprintf(stdout, "All proof obligations have been checked successfully.\n");
    }
    else
    {
      long failures;

      failures = STATISTICS.proofobligations - STATISTICS.proofsuccesses;
      fprintf(stdout, "%li proof obligation%s not been checked successfully.\n", 
	      failures, failures > 1 ? "s have": " has");
    }
  }
  else if (OPTIONS.Verbose == -1)
  {
    fprintf(stdout, "%s: %.3f %.3f %li %li %.2f%% %c\n", 
	    OPTIONS.Filename, 
	    userChildren+userSelf+systemChildren+systemSelf,
	    userChildren+systemChildren,
	    STATISTICS.proofobligations,
	    STATISTICS.literals,
	    ((float) STATISTICS.literals)/STATISTICS.proofobligations,
	    STATISTICS.proofsuccesses == STATISTICS.proofobligations ? '1' : '0');
  }
  else if (OPTIONS.Verbose == -2)
  {
    fprintf(stdout, "%s: %li/%li\n", OPTIONS.Filename, STATISTICS.proofsuccesses, STATISTICS.proofobligations);
  }
  /* }}} */
}
/* }}} */
/* }}} */
/* }}} */
