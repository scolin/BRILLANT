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
 * Revision 1.1  2003/05/23 19:22:05  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 *
 * Copyright 2003 LORIA and UFRN
 *
 * Author(s): David Deharbe
 *
 **********************************************************************/
#ifndef __RV_THEORY_H
#define __RV_THEORY_H
/* {{{ include directives */
#include "rvt.h"
/* }}} */
/* {{{ declaration of global variables */
/* }}} */
/* {{{ declaration of global functions */
extern bdd        THEORYgetConstraint(bdd_manager, RVTermList);
extern RVTermList THEORYgetRemovablePropositions(const RVTermList);
/* }}} */
#endif
