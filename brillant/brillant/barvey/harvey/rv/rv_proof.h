/**********************************************************************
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
 * Revision 1.5  2003/04/09 13:24:47  deharbe
 * Tried to clean up the interface between logic and theory reasoning.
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
 * Revision 1.1.1.1  2002/12/17 16:27:20  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *
 **********************************************************************/
#ifndef __RV_PROOF_H
#define __RV_PROOF_H
/* {{{ Include directives */
#include "rvt.h"
#include "bdduser.h"
/* }}} */
/* {{{ Declaration of global routines */
//extern void PROOFcheckIncremental(bdd_manager, bdd, RVTermList, RVTermList, bdd *);
extern void PROOFcheckUnsat      (bdd_manager, bdd, RVTermList, RVTermList, RVTermList);
/* }}} */
#endif /* __RV_PROOF_H */
