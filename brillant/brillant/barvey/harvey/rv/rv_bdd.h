/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.5  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.4  2003/05/23 19:22:04  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.3  2003/02/10 16:31:11  deharbe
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
 * Revision 1.2  2003/01/30 08:56:09  deharbe
 * Subsumed path elimination refactored to make it more easily testable.
 *
 * Default values of options have a more efficient setting.
 *
 * Revision 1.1.1.1  2002/12/17 16:27:19  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *
 **********************************************************************/
#ifndef __RV_BDD_H
#define __RV_BDD_H
/* {{{ Include directives */
#include <assert.h>
#include "rvt.h"
#include "bdduser.h"
#include "rv_type.h"
/* }}} */

/* {{{ Macro definitions */
#define CATCH_OVERFLOW(stm) \
   do \
   { \
     {stm} \
     if (bdd_overflow(BDD_MGR)) \
     { \
       bdd_resize_manager(BDD_MGR); \
     } \
     else \
     { \
       break; \
     } \
   } while (1);
/* }}} */
/* {{{ declaration of global variables */

extern bdd_manager BDD_MGR;
extern RVBddInfo   BDD_INFO;
extern int         BDD_STOP_SIZE;
extern int         BDD_STOP_HEIGHT;
/* }}} */
/* {{{ declaration of global functions */
extern void BDDinit(int argc, char * argv[]);
extern void BDDquit(void);
extern bdd BDDnewAbstractVar(bdd_manager, RVTerm, const int);
extern bdd BDDnewVar(bdd_manager, RVTerm myTerm, const int isBool);
extern void BDDputTerm(bdd myBdd, RVTerm myTerm);
extern RVTerm BDDgetTerm(bdd myBdd);
extern bdd BDDeqTerm(bdd_manager myBddMgr, bdd leftBdd, bdd rightBdd, pointer env);
extern void BDDnamingFn(bdd_manager, bdd, pointer, FILE *);
extern void BDDtermIdFn(bdd_manager, INT_PTR, INT_PTR, pointer, FILE *);
extern void BDDgetCube(bdd_manager bddMgr, bdd myBdd, bdd ** theCube);
extern void BDDgetBranch(bdd_manager bddMgr, bdd myBdd, bdd ** thePrefix, bdd * theSubtree, 
		  int (* myStopFn)(bdd_manager, bdd, pointer), pointer myStopEnv,
		  int (* myCollectFn)(bdd_manager, bdd, pointer), pointer myCollectEnv);
extern int BDDstopHeightFn(bdd_manager bddMgr, bdd fn, pointer height);
extern int BDDstopSizeFn(bdd_manager bddMgr, bdd fn, pointer size);
extern int BDDstopNoneFn(bdd_manager bddMgr, bdd fn, pointer none);
extern int BDDcollectAbsentFn(bdd_manager bddMgr, bdd fn, pointer vector);
extern int BDDindexOf(bdd *, const bdd);
/* }}} */
#endif
