/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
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
#ifndef __RV_STAT_H
#define __RV_STAT_H
/* {{{ Include directives */
#include "rv_type.h"
/* }}} */
/* {{{ Declaration of global variables */
extern RVStatistics STATISTICS;
/* }}} */
/* {{{ Declaration of global routines */
extern void STATinit(void);
extern float STATtimeElapsed(void);
/* }}} */
#endif /* __RV_STAT_H */
