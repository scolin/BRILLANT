/**********************************************************************
 * The haRVey project
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.1.1.1  2002/12/17 16:27:19  deharbe
 * initial import into CVS
 *
 *
 **********************************************************************/

#include "rvt.h"

/* {{{ void RVTermProtect(RVTerm * t) */

void RVTermProtect(RVTerm * t)
{
  ATprotect((ATerm*) t);
}

/* }}} */

/* {{{ void RVTermUnprotect(RVTerm * t) */

void RVTermUnprotect(RVTerm * t)
{
  ATunprotect((ATerm*) t);
}

/* }}} */

/* {{{ void RVTermListProtect(RVTermList * t) */

void RVTermListProtect(RVTermList * t)
{
  ATprotect((ATerm*) t);
}

/* }}} */

/* {{{ void RVTermListUnprotect(RVTermList * t) */

void RVTermListUnprotect(RVTermList * t)
{
  ATunprotect((ATerm*) t);
}

/* }}} */

/* {{{ void RVBoolProtect(RVBool * t) */

void RVBoolProtect(RVBool * t)
{
  ATprotect((ATerm*) t);
}

/* }}} */

/* {{{ void RVBoolUnprotect(RVBool * t) */

void RVBoolUnprotect(RVBool * t)
{
  ATunprotect((ATerm*) t);
}

/* }}} */

/* {{{ void RVProblemProtect(RVProblem * t) */

void RVProblemProtect(RVProblem * t)
{
  ATprotect((ATerm*) t);
}

/* }}} */

/* {{{ void RVProblemUnprotect(RVProblem * t) */

void RVProblemUnprotect(RVProblem * t)
{
  ATunprotect((ATerm*) t);
}

/* }}} */
