/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.3  2003/04/07 09:50:54  deharbe
 * Added support for integers in front-end.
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
 * Revision 1.1.1.1  2002/12/17 16:27:19  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *
 **********************************************************************/
#ifndef __RV_UTIL_H
#define __RV_UTIL_H
/* {{{ include directives */
#include "rv_type.h"
/* }}} */
/* {{{ declaration of global variables */
/* }}} */
/* {{{ declaration of global functions */
extern char * UTILfreshName(const char * nameClass);
extern RVNonce UTILinitNonce(void);
extern void UTILquitNonce(RVNonce);
extern long UTILnewNonce(RVNonce);
extern long ulStrSize(unsigned long val);
extern long lStrSize(long val);
extern int  cmdStrNbArgs(char * cmdStr);
/* }}} */
#endif /* __RV_UTIL_H */
