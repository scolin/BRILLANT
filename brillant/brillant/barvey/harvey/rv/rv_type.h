/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.8  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.7  2003/05/23 19:22:05  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.6  2003/04/09 13:24:47  deharbe
 * Tried to clean up the interface between logic and theory reasoning.
 *
 * Revision 1.5  2003/04/07 09:50:54  deharbe
 * Added support for integers in front-end.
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
 * Revision 1.3  2003/01/30 08:56:09  deharbe
 * Subsumed path elimination refactored to make it more easily testable.
 *
 * Default values of options have a more efficient setting.
 *
 * Revision 1.2  2003/01/21 10:34:57  deharbe
 * Incremental verification: fffffffffaster!
 *
 * Revision 1.1.1.1  2002/12/17 16:27:20  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *
 **********************************************************************/
#ifndef __RV_TYPE_H
#define __RV_TYPE_H
/* {{{ Include directives */
#include <assert.h>
#include "rvt.h"
#include "bdduser.h"
/* }}} */
/* {{{ Definitions of data types */
/* {{{ RVExitValue */
/** Program exit values */
typedef enum 
{
  ERR_NOERR = 0,
  ERR_USAGE,
  ERR_INFILE,
  ERR_PARSE,
  ERR_SYSTEM,
  ERR_OUTFILE
}
RVExitValue;
/* }}} */
/* {{{ RVStatistics */
/** Program statistics */
typedef struct
{
  long literals;
  long clauses;
  long proofobligations;
  long proofsuccesses;
}
RVStatistics;
/* }}} */
/* {{{ RVBddInfo */
/** BDD-related information */
typedef struct
{
  bdd  prop1;
  bdd  propn;
  long propnb;
  bdd  pred1;
  bdd  predn;
  long prednb;
  bdd  eql1;
  bdd  eqln;
  long eqlnb;
  bdd  abs1;
  bdd  absn;
  long absnb;
}
RVBddInfo;
/* }}} */
/* {{{ RVOptions */
typedef struct
{
  int    Safe;
  int    DeleteFiles;
  char * OutputDirectory;
  int    ShowStatistics;
  int    AllCounterExamples;
  int    SubsumedPathsElimination;
  int    ReorderingHeuristics;
  int    Verbose;
  char * Filename;
  char * EOptions;
} RVOptions;
/* }}} */
/* {{{ RVNonce */
typedef long * RVNonce;
/* }}} */
/* {{{ RVTheory */
typedef struct
{
  RVTermList axioms;
  RVTermList symbols;
  bdd        constraint;
}
RVTheory;
/* }}} */
/* {{{ RVProverEnv */
typedef struct 
{
  bdd_manager bddMgr;
  RVTheory    theory;
}
RVProverEnv;
/* }}} */
/* }}} */
/* {{{ Declaration of global variables */
/* }}} */
#endif /* __RV_TYPE_H */
