#ifndef _RVT__H
#define _RVT__H

#include "rvterm.h"
/* {{{ protect/unprotect functionality */

extern void       RVTermProtect(RVTerm *);
extern void       RVTermUnprotect(RVTerm *);
extern void       RVTermListProtect(RVTermList *);
extern void       RVTermListUnprotect(RVTermList *);
extern void       RVBoolProtect(RVBool *);
extern void       RVBoolUnprotect(RVBool *);
extern void       RVProblemProtect(RVProblem *);
extern void       RVProblemUnprotect(RVProblem *);

/* }}} */
/* {{{ extra functionality */

extern unsigned   RVTermListLength(RVTermList list);
extern RVTermList RVTermListReverse(RVTermList list);
extern RVTermList RVTermListConcatenate(const RVTermList l1, const RVTermList l2);
extern RVTermList RVTermListUnion(const RVTermList l1, const RVTermList l2);
extern RVTermList RVTermListIntersect(const RVTermList l1, const RVTermList l2);
extern RVTermList RVTermListDiff(const RVTermList l1, const RVTermList l2);
extern ATbool     isRVTermIte(RVTerm);
extern ATbool     isRVTermAnd(RVTerm);
extern ATbool     isRVTermOr(RVTerm);
extern ATbool     isRVTermImplies(RVTerm);
extern ATbool     isRVTermEquivalent(RVTerm);
extern ATbool     isRVTermNot(RVTerm);
extern ATbool     isRVTermEqual(RVTerm);
extern ATbool     isRVTermForall(RVTerm);
extern ATbool     isRVTermExists(RVTerm);
extern RVTerm     makeRVTermNot(RVTerm);
extern RVTerm     makeRVTermEqual(RVTerm, RVTerm);
/* }}} */
/* {{{ macro definitions */
#define RVTindexOf(list, elem, idx) \
  ATindexOf((ATermList) (list), (ATerm) elem, idx)

/* }}} */
#endif
