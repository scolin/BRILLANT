/*****************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.7  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.6  2003/05/23 19:22:05  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.5  2003/04/09 13:24:47  deharbe
 * Tried to clean up the interface between logic and theory reasoning.
 *
 * Revision 1.4  2003/04/07 09:50:54  deharbe
 * Added support for integers in front-end.
 *
 * Revision 1.3  2003/02/10 16:31:12  deharbe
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
 * Revision 1.2  2003/01/16 13:41:14  deharbe
 * Detect BDD overflow (and quit if that happens).
 * Simplifies goal with ground axioms.
 *
 * Revision 1.1.1.1  2002/12/17 16:27:19  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *****************************************************************/
#ifndef __RV_RVT_H
#define __RV_RVT_H

/* {{{ includes */
#include "bdduser.h"
#include "aterm1.h"
#include "rvt.h"
/* }}} */
/* {{{ declaration of global variables */
extern ATermTable AT_BDD_TABLE;  /** associates a MTBDD to terms */
extern ATermTable AT_ATOM_TABLE; /** indicates if a term is an atom */
extern ATerm      AT_FALSE;      /** term for boolean value false */
extern ATerm      AT_TRUE;       /** term for boolean value true */
/* }}} */
/* {{{ declaration of global routines */

/** initializes term-related data structures */
extern void RVTinit(int argc, char * argv[], ATerm * bottomOfStack);

/** builds the symbol table from an ATermList of formulae (boolean terms) */
extern void RVTLgetSymbolTable(RVTermList myTermList, ATermTable * myPredicates, ATermTable * myFunctions);

/** bdd RVTgetBddAnnotation(bdd_manager myBddMgr, RVTerm myTerm) */
extern bdd RVTgetBddAnnotation(RVTerm myTerm);

/** returns MTBDD corresponding to term */
extern bdd RVTgetBdd(bdd_manager myBddMgr, RVTerm myTerm, const int isBool);

/** returns BDD corresponding to a conjunction of ground literals */
extern bdd RVTcubeToBdd(bdd_manager, RVTermList);

/** tests if given term is an atom or not */
extern ATbool RVTisAtom(RVTerm myTerm);

/** tests if given term is ground or not */
extern ATbool RVTisGround(RVTerm myTerm);

/** prints a term in TPTP-like syntax */
extern void RVTfprintPrefix(FILE *, RVTerm);

/** returns the signature of a list of terms */
extern RVTermList RVTgetSignature (RVTermList literalList);

/** returns the list of variables of a term */
extern RVTermList RVTgetVariables(RVTerm myTerm);

/** prints a signature to stderr (for debugging purposes only)*/
extern void RVTprintSignature(const char *, const RVTermList);

/** preprocesses literal so that proofs terminate */
extern RVTerm RVTpreprocessLiteral(RVTerm myLiteral);

/** returns the original form of a literal (before pre-processing) */
extern RVTerm RVTgetOriginalLiteral(RVTerm myLiteral);

/** returns the list of atoms in a formula */
extern RVTermList RVTgetFormulaAtomList(RVTerm myFormula);

/** refines a formula up to given syntactical depth */
extern void RVTrefineFormula(bdd_manager, bdd, ATermTable, const int, bdd *, ATermTable *);
/* }}} */

#endif /* __RV_RVT_H */
