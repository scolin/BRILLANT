/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.1  2003/04/09 09:32:42  deharbe
 * Changed syntax of RV theory, so that variables must be explicitly
 * quantified.
 *
 * Set FLOTTER as the default clausification method for the theory.
 *
 *
 * Copyright 2003 LORIA and UFRN
 *
 **********************************************************************/
#ifndef __RV_DFG_H
#define __RV_DFG_H
/* {{{ Include directives */
#include <stdlib.h>
#include "rvt.h"
/* }}} */
/* {{{ Declaration of global functions */
void DFGoutputTheory(FILE * outFile, RVTermList myTheory);
/* }}} */
#endif
