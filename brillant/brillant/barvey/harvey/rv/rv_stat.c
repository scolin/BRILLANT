/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.4  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.3  2003/05/23 19:22:05  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.2  2003/02/10 16:31:12  deharbe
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
 * Revision 1.1.1.1  2002/12/17 16:27:20  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *
 **********************************************************************/
/* {{{ Include directives */
#include <sys/resource.h>
#include <string.h>
#include "rv_stat.h"
/* }}} */
/* {{{ Declaration of global variables */
RVStatistics STATISTICS;
/* }}} */
/* {{{ Definition of global functions */
/* {{{ float STATtimeElapsed(void) */
float STATtimeElapsed(void)
{
  struct rusage usage;
  float result;

  result = 0;

  getrusage(RUSAGE_CHILDREN, &usage);
  result += 
    usage.ru_utime.tv_sec+
    usage.ru_utime.tv_usec/1000000.0 + 
    usage.ru_stime.tv_sec+
    usage.ru_stime.tv_usec/1000000.0;
  getrusage(RUSAGE_SELF, &usage);
  result += 
    usage.ru_utime.tv_sec+
    usage.ru_utime.tv_usec/1000000.0 + 
    usage.ru_stime.tv_sec+
    usage.ru_stime.tv_usec/1000000.0;

  return result;
}

/* }}} */
/* {{{ void STATinit(void) */
void STATinit(void)
{
  STATISTICS.clauses = STATISTICS.literals = 0;
  STATISTICS.proofobligations = STATISTICS.proofsuccesses = 0;
}
/* }}}  */
/* }}}  */
