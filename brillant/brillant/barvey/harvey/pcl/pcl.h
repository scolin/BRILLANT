/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.1  2003/02/10 16:27:16  deharbe
 * Added a library to parse proof in PCL.
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 ***********************************************************************/
#ifndef __RV_PCL_H
#define __RV_PCL_H
/* {{{ include directives */
#include <stdio.h>
#include "rvt.h"
/* }}} */
/* {{{ declaration of global routines */
extern void       PCLinit(int isOffline);
extern void       PCLquit(void);
extern RVTermList PCLgetProofClauses(FILE * inFile);
/* }}} */
#endif
