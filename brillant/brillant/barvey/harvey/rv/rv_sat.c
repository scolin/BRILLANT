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
 * Author(s): David Deharbe.
 *
 **********************************************************************/
/* {{{ Include directives */
#include "rv_prover.h"
#include "rv_sat.h"
#include "rv_type.h"
/* }}} */
/* {{{ Definition of global functions */
/* {{{  int SATcheck(RVTermList goalLiterals, RVTermList *proofLiterals, void *satEnv) */
/** \brief implementation of generic decision procedure.
 *
 * Takes as input goalLiterals, a set (conjunction) of ground literals, proofLiterals,
 * the address of a list of terms, and satEnv the address of a generic parameter.
 *
 * Returns 0 if conjunction of goalLiterals is unsatisfiable, a non null value otherwise.
 * If the conjunction is unsatisfiable, stores at the address proofLiterals a list of
 * terms containing a subset of goalLiterals, otherwise nothing is changed at this address.
 */ 
int SATcheck(RVTermList goalLiterals, RVTermList *proofLiterals, void *satEnv)
{
  int           result;
  RVProverEnv * env;

  env = (RVProverEnv *) satEnv;

  result = PROVERcheck(goalLiterals, proofLiterals, env->theory.axioms, env->theory.symbols);

  return result;
}

/*}}}  */
/* }}} */
