/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.1.2.1  2003/11/11 12:10:42  david
 * Added missing files in rv.
 * Added files to automate the making of source distributions.
 *
 * Revision 1.1  2003/10/03 08:47:57  david
 * Merged modifications suggested by Pascal Fontaine.
 *
 * Revision 1.1  2003/05/23 20:18:48  deharbe
 * Added satisfiability checking layer.
 *
 *
 * Copyright 2003 LORIA and UFRN
 *
 **********************************************************************/
#ifndef __RV_SAT_H
#define __RV_SAT_H
/* {{{ Include directives */
#include "rvt.h"
/* }}} */
/* {{{ declaration of global variables */
/* }}} */
/* {{{ declaration of global functions */
extern int SATcheck(RVTermList branchPrefix, RVTermList * proofClauses, void * satEnv);
/* }}} */
#endif
