/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.4  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.3  2003/05/23 19:22:04  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.2  2003/04/09 09:34:22  deharbe
 * Removed dead code (declaration and definition of local function printAxiom).
 *
 * Revision 1.1  2003/04/09 09:32:42  deharbe
 * Changed syntax of RV theory, so that variables must be explicitly
 * quantified.
 *
 * Copyright 2003 LORIA and UFRN
 *
 * Author(s): David Deharbe
 *
 * Description: This file contains routines to deal with the DFG format
 * used by SPASS/FLOTTER. 
 *
 **********************************************************************/

/* {{{ Include directives */
#include <string.h>
#include <stdlib.h>
#include <malloc.h>
#include "rvterm.h"
#include "rvt.h"
#include "rv_rvt.h"
#include "rv_dfg.h"
/* }}} */

/* {{{ Declaration of global variables */
/* }}} */

/* {{{ Declaration of local functions */
static void printOpTable(FILE * outFile, ATermTable opTable, char * opId);
static void printTerm(FILE * outFile, RVTerm myTerm);
/* }}} */

/* {{{ Definition of global functions */

/* {{{  void DFGoutputTheory(FILE * outFile, RVTermList myTheory) */
void DFGoutputTheory(FILE * outFile, RVTermList myTheory)
{
  ATermTable functionTable, predicateTable;

  functionTable = ATtableCreate(63, 75);
  predicateTable = ATtableCreate(63, 75);
  RVTLgetSymbolTable(myTheory, &predicateTable, &functionTable);

  fprintf(outFile, "begin_problem(Dummy).\n");
  fprintf(outFile, "list_of_descriptions.\n");
  fprintf(outFile, "name({*dummy*}).\n");
  fprintf(outFile, "author({*haRVey*}).\n");
  fprintf(outFile, "status(unknown).\n");
  fprintf(outFile, "description({*conversion of axiomatic theory to CNF*}).\n");
  fprintf(outFile, "end_of_list.\n");

  fprintf(outFile, "list_of_symbols.\n");
  printOpTable(outFile, functionTable, "functions");
  printOpTable(outFile, predicateTable, "predicates");
  fprintf(outFile, "end_of_list.\n");

  fprintf(outFile, "list_of_formulae(axioms).\n");
  {
    RVTermList axiomPtr;
    RVTerm     axiomTerm;

    axiomPtr = myTheory;
    while (isRVTermListEmpty(axiomPtr) == ATfalse)
    {
      axiomTerm = getRVTermListFirst(axiomPtr);
      fprintf(outFile, "formula(");
      printTerm(outFile,axiomTerm);
      fprintf(outFile, ").\n");
      axiomPtr = getRVTermListRest(axiomPtr);
    }
  }
  fprintf(outFile, "end_of_list.\n");
  fprintf(outFile, "end_problem.\n");
  ATtableDestroy(functionTable);
  ATtableDestroy(predicateTable);
}

/* }}}  */
/* }}} */
/* {{{ Definition of local functions */
/* {{{  void printOpTable(FILE * outFile, ATermTable opTable, char * opId) */
void printOpTable(FILE * outFile, ATermTable opTable, char * opId)
{
  ATermList opList;
  opList = ATtableKeys(opTable);
  if (ATisEmpty(opList) == ATfalse)
  {
    ATermList opPtr;
    ATerm     opArity;
    ATerm     opTerm;
    int       arity;

    fprintf(outFile, "%s[", opId);
    opPtr = opList; 
    while (ATisEmpty(opPtr) == ATfalse)
    {
      opTerm = ATgetFirst(opPtr);
      opArity = ATtableGet(opTable, opTerm);
      ATmatch(opArity, "<int>", &arity);
      fprintf(outFile, "(%s, %i)", getRVTermId(RVTermFromTerm(opTerm)), arity);
      opPtr = ATgetNext(opPtr);
      if (ATisEmpty(opPtr) == ATfalse)
      {
	fprintf(outFile, ", ");
      }
    }
    fprintf(outFile, "].\n");
  }
}
/*}}}  */
/* {{{ static void printTerm(FILE * outFile, RVTerm myTerm) */
static void printTerm(FILE * outFile, RVTerm myTerm)
{
  if (isRVTermBool(myTerm) == ATtrue)
  {
    if (getRVTermBool(myTerm) == makeRVBoolTrue())
    {
      fprintf(outFile, "true");
    }
    else
    {
      fprintf(outFile, "false");
    }
  } 
  else if (isRVTermId(myTerm) == ATtrue)
  {
    fprintf(outFile, "%s", getRVTermId(myTerm));
  }
  else
  {
    RVTermList argList;
    char *     strOp;

    strOp = getRVTermFn(myTerm);
    argList = getRVTermArgs(myTerm);

    if (strcmp(strOp, "forall") == 0 || strcmp(strOp, "exists") == 0)
    {
      RVTermList curr, next, nextnext;

      fprintf(outFile, "%s([", strcmp(strOp, "forall") == 0 ? "forall":"exists");
      curr = argList;
      printTerm(outFile, getRVTermListFirst(curr));
      next = getRVTermListRest(curr);
      do 
      {
	nextnext = getRVTermListRest(next);
	if (isRVTermListEmpty(nextnext) == ATtrue) break;
	curr = next;
	next = nextnext;
	nextnext = getRVTermListRest(nextnext);
	fprintf(outFile, ", ");
	printTerm(outFile, getRVTermListFirst(curr));
      } while (1);
      fprintf(outFile, "], ");
      curr = next;
      printTerm(outFile, getRVTermListFirst(curr));
      fprintf(outFile, ")");
    }
    else if (strcmp(strOp, "ite") == 0)
    {
      RVTerm ifTerm;
      RVTerm thenTerm;
      RVTerm elseTerm;

      ifTerm = getRVTermListFirst(argList);
      argList = getRVTermListRest(argList);
      thenTerm = getRVTermListFirst(argList);
      argList = getRVTermListRest(argList);
      elseTerm = getRVTermListFirst(argList);
      fprintf(outFile, "and(implies(");
      printTerm(outFile, ifTerm);
      fprintf(outFile, ", ");
      printTerm(outFile, thenTerm);
      fprintf(outFile, "), implies(not(");
      printTerm(outFile, ifTerm);
      fprintf(outFile, "), ");
      printTerm(outFile, elseTerm);
      fprintf(outFile, "))");
    }
    else
    {
      RVTermList argPtr;
      RVTerm     argTerm;

      if (strcmp(strOp, "equivalent") == 0)
      {
	fprintf(outFile, "equiv(");
      }
      else
      {
	fprintf(outFile, "%s(", strOp);
      }
      argPtr = argList; 
      while (isRVTermListEmpty(argPtr) == ATfalse)
      {
	argTerm = getRVTermListFirst(argPtr);
	printTerm(outFile, argTerm);
	argPtr = getRVTermListRest(argPtr);
	if (isRVTermListEmpty(argPtr) == ATfalse)
	{
	  fprintf(outFile, ", ");
	}
      }
      fprintf(outFile, ")");
    }
  }

}

/*}}}  */
/*}}}  */

