/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.11.2.1  2003/11/11 12:10:42  david
 * Added missing files in rv.
 * Added files to automate the making of source distributions.
 *
 * Revision 1.11  2003/10/02 22:57:02  david
 * Added a BDD reordering heuristics to try to improve the generation of
 * proof obligations (so far, the results are not up to our expectations).
 *
 * Added two new values to the verbose option to make it easier to benchmark
 * and certificate the tool.
 *
 * Revision 1.10  2003/05/23 19:22:04  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 * Revision 1.9  2003/04/09 13:24:47  deharbe
 * Tried to clean up the interface between logic and theory reasoning.
 *
 * Revision 1.8  2003/04/07 09:50:54  deharbe
 * Added support for integers in front-end.
 *
 * Revision 1.7  2003/02/10 16:31:12  deharbe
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
 * Revision 1.6  2003/01/30 08:56:09  deharbe
 * Subsumed path elimination refactored to make it more easily testable.
 *
 * Default values of options have a more efficient setting.
 *
 * Revision 1.5  2003/01/23 14:47:21  deharbe
 * Added a routine to print a token.
 *
 * Set maximum execution time for eprover to 600 (instead of 1800).
 *
 * Revision 1.4  2003/01/21 14:09:10  deharbe
 * Fixed a bug in PROOFgetBranch that produced erroneous results.
 *
 * Fixed PROVERcheck so that the proof is extracted only when the incremental
 * option is set.
 *
 * Revision 1.3  2003/01/21 10:34:57  deharbe
 * Incremental verification: fffffffffaster!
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
 *
 **********************************************************************/
/* {{{ Include directives */
#include <string.h>
#include <stdlib.h>
#include <ctype.h>
#include <assert.h>
#include <malloc.h>
#include "aterm2.h"
#include "rvt.h"
#include "pcl.h"
#include "rv_prover.h"
#include "rv_proof.h"
#include "rv_opt.h"
#include "rv_stat.h"
#include "rv_rvt.h"
#include "rv_util.h"
/* }}} */
/* {{{ Definition of data types */
typedef struct PROVERPrintEnv_ {
  int isAxiom;
  ATermTable printedTerms;
  RVStatistics * pgStatistics;
} * PROVERPrintEnv;
/* }}} */
/* {{{ Declaration of local variables */
static RVNonce        clauseNonce;
static RVNonce        proofNonce;
/* }}} */
/* {{{ Declaration of local functions */
static void   PROVERprintLiteralTop(FILE * myFile, RVTerm myTerm);
static void   PROVERprintLiteralSubterms(FILE * myFile, RVTerm myTerm, ATermTable printedTerms);
static void   PROVERprintLiteralFlattened(FILE * myFile, RVTerm myTerm, ATermTable printedTerms);
static void   PROVERprintLiteral(FILE * myFile, RVTerm myTerm, ATermTable printedTerms); 
static void   PROVERprintLiterals(FILE *, RVTermList, ATermTable);

static void PROVERprintHeader(FILE *, char *, char *);

static char * PROVERgenerateCommand(char *, char *, RVTermList);

static RVTermList PROVERtailorPrecedence(RVTermList, RVTermList);
static RVTermList PROVERextractClauses(char * proofFileName);

static void PROVERconstructFileNames(long proofId, char ** inFileName, char ** outFileName);
/*}}}  */
/* {{{ Definition of local functions */
/* {{{  static void PROVERprintLiteralTop(FILE * myFile, RVTerm myTerm) */
/*! prints to 'myFile' the so-called top-level view of 'myTerm'.
 *
 * The following examples explain how 'myTerm' is output to 'myFile':
 *  myTerm -> output
 * "a"     -> "a"
 * "true"  -> "true"
 * "a = b" -> equal(vn("a"), vn("b"))
 * "p(a)"  -> p(vn("a"))
 * where vn is some positive integer code that is uniquely attributed to 
 * each distinct subterm.
 */
static void PROVERprintLiteralTop(FILE * myFile, RVTerm myTerm)
{
  if (isRVTermId(myTerm) == ATtrue)
  {
    /* {{{ identifier */
    fputs(getRVTermId(myTerm), myFile);
    /* }}} */
  }
  else if (isRVTermBool(myTerm) == ATtrue)
  {
    /* {{{ booleans */
    if (getRVTermBool(myTerm) == makeRVBoolTrue())
    {
      fputs("haRVey_true", myFile);
    }
    else
    {
      fputs("haRVey_false", myFile);
    }
    /* }}} */
  }
  else
  {
    /* {{{ function application */
    RVTermList myArgs;
    fputs(getRVTermFn(myTerm), myFile);
    fputc('(', myFile);
    for (myArgs = getRVTermArgs(myTerm);
	 isRVTermListEmpty(myArgs) == ATfalse;
         myArgs = getRVTermListRest(myArgs))
    {
      RVTerm myArg = getRVTermListFirst(myArgs);
      if (isRVTermId(myArg))
      {
	fputs(getRVTermId(myArg), myFile);
      }
      else if (isRVTermBool(myArg) == ATtrue)
      {
	if (getRVTermBool(myArg) == makeRVBoolTrue())
	{
	  fputs("haRVey_true", myFile);
	}
	else
	{
	  fputs("haRVey_false", myFile);
	}
      }
      else
      {
	fprintf(myFile, "%lu", (long unsigned) myArg);
      }
      if (isRVTermListEmpty(getRVTermListRest(myArgs)) == ATtrue)
      {
	fputc(')', myFile);
      }
      else
      {
	fputc(',', myFile);
      }
    }
    /* }}} */
  }
}
/* }}}  */
/* {{{  static void PROVERprintLiteralSubterms(FILE * myFile, RVTerm myTerm, ATermTable printedTerms) */
static void PROVERprintLiteralSubterms(FILE * myFile, RVTerm myTerm, ATermTable printedTerms)
{
  RVTermList myArgs;

  if (isRVTermAppl(myTerm) == ATfalse) return;

  for (myArgs = getRVTermArgs(myTerm);
       isRVTermListEmpty(myArgs) == ATfalse;
       myArgs = getRVTermListRest(myArgs))
  {
    RVTerm myArg;

    myArg = getRVTermListFirst(myArgs);
    if (isRVTermAppl(myArg))
    {
      PROVERprintLiteralFlattened(myFile, myArg, printedTerms);
    }
  }
}
/*}}}  */
/* {{{  static void PROVERprintLiteralFlattened(FILE * myFile, RVTerm myTerm, ATermTable printedTerms) */
static void PROVERprintLiteralFlattened(FILE * myFile, RVTerm myTerm, ATermTable printedTerms)
{
  if (ATtableGet(printedTerms, (ATerm) myTerm) != 0) return;
  if (isRVTermAppl(myTerm) == ATfalse) return;

  ATtablePut(printedTerms, (ATerm) myTerm, (ATerm) myTerm);
  fprintf(myFile, "input_clause(haRVey_clause%li, hypothesis, [++equal(%lu,", 
	  UTILnewNonce(clauseNonce), (unsigned long) myTerm);
  PROVERprintLiteralTop(myFile, myTerm);
  fprintf(myFile, ")]).\n");
  PROVERprintLiteralSubterms(myFile, myTerm, printedTerms);
}
/* }}}  */
/* {{{  static void PROVERprintLiteral(FILE * myFile, RVTerm myLiteral, ATermTable printedTerms) */
static void PROVERprintLiteral(FILE * myFile, RVTerm myLiteral, ATermTable printedTerms)
{

  if (ATtableGet(printedTerms, (ATerm) myLiteral) == 0)
  {
    RVTerm atomTerm;
    int    isNegation;

    ATtablePut(printedTerms, (ATerm) myLiteral, (ATerm) myLiteral);

    isNegation = (isRVTermAppl(myLiteral) == ATtrue) && (isRVTermNot(myLiteral) == ATtrue);

    atomTerm = isNegation ? getRVTermListFirst(getRVTermArgs(myLiteral)) : myLiteral;

    fprintf(myFile, 
	    "input_clause(haRVey_clause%li, hypothesis, [%s", 
	    UTILnewNonce(clauseNonce), 
	    isNegation ? "--": "++");
    PROVERprintLiteralTop(myFile, atomTerm);
    fprintf(myFile, "]).\n");

    if (OPTIONS.Verbose > 2)
    {

      printf("printing unit clause ");
      RVTfprintPrefix(stdout, myLiteral);
      printf("\ninput_clause(haRVey_clauseXX, hypothesis, [%s", 
	     isNegation ? "--": "++");
      PROVERprintLiteralTop(stdout, atomTerm);
      printf("]).\n");
    }

    STATISTICS.clauses += 1;
    STATISTICS.literals += 1;

    PROVERprintLiteralSubterms(myFile, atomTerm, printedTerms);
  }
}
/*}}}  */
/* {{{  static void PROVERprintLiterals(FILE * myFile, RVTermList myLiterals, ATermTable printedTerms)
 *! 'clauses' is a list of unit clauses.
 * Prints 'clauses' on the file pointed to by 'fptr'.
 */
static void PROVERprintLiterals(FILE * myFile, RVTermList myLiterals, ATermTable printedTerms)
{
  if (isRVTermListEmpty(myLiterals) == ATfalse)
  {
    fprintf(myFile,"# Literals derived from problem description\n");
    do
    {
      RVTerm theLiteral = getRVTermListFirst(myLiterals);
      RVTerm preprocessedLiteral = RVTpreprocessLiteral(theLiteral);
      if (OPTIONS.Verbose > 2)
      {
	printf("printing clause ");
	RVTfprintPrefix(stdout, preprocessedLiteral);
	printf("\n");
      }
      PROVERprintLiteral(myFile, preprocessedLiteral, printedTerms);
      myLiterals = getRVTermListRest(myLiterals);
    }
    while (isRVTermListEmpty(myLiterals) == ATfalse);
    fprintf(myFile,"\n");
  }
}

/*}}}  */
/* {{{  static void PROVERprintHeader(FILE * myFile, char * myFileName, char * myCommand) */
static void PROVERprintHeader(FILE * myFile, char * myFileName, char * myCommand)
{
  fprintf(myFile,"# File %s\n", myFileName);
  fprintf(myFile,"# Proof obligation in the E prover syntax, automatically generated with ebdd.\n");
  fprintf(myFile,"# compiled with: %s\n\n", myCommand);
}
/*}}}  */
/* {{{  static void PROVERprintObligation(FILE * myFile, char * myFileName, char * myCommand, RVTermList myLiterals); */
/*! Outputs to the file named 'name' and pointed to by  'fptr' a proof 
 * obligation.
 * This output is divided into two parts:
*   - the header
*   - the 'literals' composing the current conjunct.
*/

static void PROVERprintObligation(FILE * myFile, char * myFileName, char * myCommand, RVTermList myLiterals)
{
  ATermTable printedTerms;

  printedTerms = ATtableCreate(127, 75);
  PROVERprintHeader(myFile, myFileName, myCommand);
  PROVERprintLiterals(myFile, myLiterals, printedTerms);
}
/*}}}  */
/* {{{ static char * PROVERgenerateCommand(char * inFileName, char * outFileName, RVTermList symbolPrecedence) */
/*! This routine builds a lengthy string that will be used as the command line
 * to start EProver with the correct arguments.
 * The generated string shall be freed by the caller.
 */
static char * PROVERgenerateCommand(char * inFileName, char * outFileName, RVTermList symbolPrecedence)
{
  char *     proofCmd;
  unsigned   proofCmdLgth;
  unsigned   offset;
  RVTermList ptrSymbol;

  /* {{{ Computes the length of the command string */
  proofCmdLgth = 0;

  proofCmdLgth += strlen("eprover");
  if (OPTIONS.EOptions != 0)
  {
    proofCmdLgth += 1 + strlen(OPTIONS.EOptions);
  }
  proofCmdLgth += strlen(" -l 4");
  proofCmdLgth += strlen(" --tptp-in");
  proofCmdLgth += strlen(" -xAuto");
  if (OPTIONS.Safe == 0)
  {
    proofCmdLgth += strlen(" -tAuto");
  }
  else
  {
    RVTermList ptrSymbol;

    proofCmdLgth += strlen(" -tLPO");
    proofCmdLgth += strlen(" --precedence=");
    ptrSymbol = symbolPrecedence;
    while (isRVTermListEmpty(ptrSymbol) == ATfalse)
    {
      proofCmdLgth += strlen(getRVTermFn(getRVTermListFirst(ptrSymbol))); 
      ptrSymbol = getRVTermListRest(ptrSymbol);
      if (isRVTermListEmpty(ptrSymbol) == ATfalse)
      {
	proofCmdLgth += 1; /* for '>' */
      }
    }
    proofCmdLgth += 2; /* for '"' */
    proofCmdLgth += strlen(" --order-precedence-generation=const_min");
    proofCmdLgth += strlen(" --literal-selection-strategy=SelectNegativeLiterals");
  }
  proofCmdLgth += strlen(OPTIONS.OutputDirectory);
  proofCmdLgth += strlen(" /theory-cnf.tptp");
  proofCmdLgth += 1+strlen(inFileName);
  proofCmdLgth += strlen(" > ");
  proofCmdLgth += strlen(outFileName);
  proofCmdLgth += strlen(" && grep -q \042Proof found\042 ");
  proofCmdLgth += strlen(outFileName);
  proofCmdLgth += 1; /* reserve space for trailing null character */

  /* }}} */
  /* {{{ Allocates and fills memory to represent the command string */
  proofCmd = malloc(sizeof(char) * proofCmdLgth);

  offset = 0;

  sprintf(proofCmd+offset, "eprover");
  offset += strlen("eprover");

  if (OPTIONS.EOptions != 0)
  {
    sprintf(proofCmd+offset, " %s", OPTIONS.EOptions);
    offset += 1+strlen(OPTIONS.EOptions);
  }

  sprintf(proofCmd+offset, " -l 4");
  offset += strlen(" -l 4");
  sprintf(proofCmd+offset, " --tptp-in");
  offset += strlen(" --tptp-in");
  sprintf(proofCmd+offset, " -xAuto");
  offset += strlen(" -xAuto");
  if (OPTIONS.Safe == 0)
  {
    sprintf(proofCmd+offset, " -tAuto");
    offset += strlen(" -tAuto");
  }
  else
  {
    sprintf(proofCmd+offset, " -tLPO");
    offset += strlen(" -tLPO");
    sprintf(proofCmd+offset, " --precedence=\042");
    offset += strlen(" --precedence=\042");
    ptrSymbol = symbolPrecedence;
    while (isRVTermListEmpty(ptrSymbol) == ATfalse)
    {
      char * fnSymbol;
      fnSymbol = getRVTermFn(getRVTermListFirst(ptrSymbol));
      sprintf(proofCmd+offset, "%s", fnSymbol);
      offset += strlen(fnSymbol);
      ptrSymbol = getRVTermListRest(ptrSymbol);
      if (isRVTermListEmpty(ptrSymbol) == ATfalse)
      {
	sprintf(proofCmd+offset, ">");
	offset += 1; 
      }
    }
    sprintf(proofCmd+offset, "\042");
    offset += 1;
    sprintf(proofCmd+offset, " --order-precedence-generation=const_min");
    offset += strlen(" --order-precedence-generation=const_min");
    sprintf(proofCmd+offset, " --literal-selection-strategy=SelectNegativeLiterals");
    offset += strlen(" --literal-selection-strategy=SelectNegativeLiterals");
  }
  sprintf(proofCmd+offset, " %s/theory-cnf.tptp", OPTIONS.OutputDirectory);
  offset += strlen(OPTIONS.OutputDirectory);
  offset += strlen(" /theory-cnf.tptp");
  sprintf(proofCmd+offset, " %s", inFileName);
  offset += 1+strlen(inFileName);
  sprintf(proofCmd+offset, " > ");
  offset += strlen(" > ");
  sprintf(proofCmd+offset, "%s", outFileName);
  offset += strlen(outFileName);
  sprintf(proofCmd+offset, " && grep -q \042Proof found\042 ");
  offset += strlen(" && grep -q \042Proof found\042 ");
  sprintf(proofCmd+offset, "%s", outFileName);
  offset += strlen(outFileName);
  /* }}} */

  return proofCmd;
}
/*}}}  */
/* {{{  static RVTermList PROVERtailorPrecedence(RVTermList myLiterals, RVTermList interpretedSymbols) */
/** Computes the precedence of symbols int the current proof obligation, so
 * that termination is guaranteed. The order is first interpreted symbols,
 * and second uninterpreted symbols.
 *
 * E prover chokes when given, in the signature order, some symbols that do 
 * not occur in the proof obligation, or when given twice the same symbol.
 * We therefore need to tailor the previously computed precedence list to 
 * the signature of the current set of literals.
 */
static RVTermList PROVERtailorPrecedence(RVTermList myLiterals, RVTermList interpretedSymbols)
{
  RVTermList poSignature, symbolPtr;
  RVTermList goalInterpretedSymbols, goalUninterpretedSymbols;

  /** {{{ computes the signature of the list of literals in myGoal */
  poSignature = RVTgetSignature(myLiterals);
  /* }}} */
  /** {{{ tailors the signature */
  goalInterpretedSymbols = goalUninterpretedSymbols = makeRVTermListEmpty();

  for (symbolPtr = poSignature; 
       isRVTermListEmpty(symbolPtr) == ATfalse; 
       symbolPtr = getRVTermListRest(symbolPtr))
  {
    RVTermList * goalSymbols;
    RVTerm     symbol;

    symbol = getRVTermListFirst(symbolPtr);

    goalSymbols = ATindexOf((ATermList) interpretedSymbols, (ATerm) symbol, 0) >= 0 ?
	          &goalInterpretedSymbols: &goalUninterpretedSymbols;

    if (ATindexOf((ATermList) *goalSymbols, (ATerm) symbol, 0) == -1)
    {
      *goalSymbols = makeRVTermListMulti(symbol, *goalSymbols);
    }
  }
  /* }}} */

  return (RVTermList) ATconcat((ATermList) goalInterpretedSymbols, (ATermList) goalUninterpretedSymbols);
}
/*}}}  */
/* {{{  static RVTermList PROVERextractClauses(char * proofFileName) */

static RVTermList PROVERextractClauses(char * proofFileName)
{
  char *     commandString;
  char *     pclFileName;
  int        commandLength;
  RVTermList proofClauses;
  FILE *     pclFile;
 
  pclFileName = malloc(sizeof(char) * (strlen(OPTIONS.OutputDirectory) + strlen("/haRVey_proof") + 1));
  sprintf(pclFileName,"%s/haRVey_proof", OPTIONS.OutputDirectory);
  commandLength = strlen("epclextract ") + strlen(proofFileName) + strlen(" | grep initial > ") + strlen(pclFileName) + 1;
  commandString = malloc(sizeof(char) * commandLength);
  sprintf(commandString, "epclextract %s | grep initial > %s", proofFileName, pclFileName);
  system(commandString);
  pclFile = fopen(pclFileName, "r");
  proofClauses = PCLgetProofClauses(pclFile);
  fclose(pclFile);

  return proofClauses;
}

/*}}}  */
/* {{{  static void PROVERconstructFileNames(long proofId, char ** inFileName, char ** outFileName) */
static void PROVERconstructFileNames(long proofId, char ** inFileName, char ** outFileName)
{
  if (OPTIONS.DeleteFiles)
  {
    *inFileName = (char *) malloc(sizeof(char) * (1 + strlen(OPTIONS.OutputDirectory)+strlen("/prover.in")));
    *outFileName = (char *) malloc(sizeof(char) * (1 + strlen(OPTIONS.OutputDirectory)+strlen("/prover.ou")));

    sprintf(*inFileName, "%s/.prover.in", OPTIONS.OutputDirectory);
    sprintf(*outFileName, "%s/.prover.ou", OPTIONS.OutputDirectory);
  }
  else
  {
    long fileNameStrLgth;

    fileNameStrLgth = 1 + lStrSize(proofId) + 
      strlen(OPTIONS.OutputDirectory)+strlen("/prover.in.");
    *inFileName = malloc(sizeof(char) *  fileNameStrLgth);
    *outFileName = malloc(sizeof(char) * fileNameStrLgth);

    sprintf(*inFileName, "%s/prover.in.%li",
	    OPTIONS.OutputDirectory, proofId);
    sprintf(*outFileName, "%s/prover.ou.%li", 
	    OPTIONS.OutputDirectory, proofId);
  }
}

/*}}}  */
/* }}} */
/* {{{ Definition of global functions */
/* {{{  void PROVERinit(void) */
void PROVERinit(void)
{
  proofNonce = UTILinitNonce();
}
/*}}}  */
/* {{{  void PROVERquit(void) */
void PROVERquit(void)
{
  UTILquitNonce(proofNonce);
}
/*}}}  */
/* {{{  int PROVERcheck(RVTermList myLiterals, RVTermList * proofLiterals, RVTermList myAxioms, RVTermList interpretedSymbols) */

int PROVERcheck(RVTermList myLiterals, RVTermList * proofLiterals, RVTermList myAxioms, RVTermList interpretedSymbols)
{
  FILE *       inFile;
  long         proofId;
  char *       inFileName;
  char *       outFileName;
  char *       proofCmd;
  int          exitCode;
  RVTermList   proofPrecedence;

  long         nbLiteralsBefore, nbLiteralsAfter;
  float        timeBefore, timeAfter;

  /* {{{ Verbose > 2 */
  if (OPTIONS.Verbose > 2)
  {
    RVTermList literalPtr;

    for (literalPtr = myLiterals;
	 isRVTermListEmpty(literalPtr) == ATfalse;
	 literalPtr = getRVTermListRest(literalPtr))
    {
      RVTfprintPrefix(stdout, getRVTermListFirst(literalPtr));
      printf("\n");
    }
  }
  /* }}} */
  nbLiteralsBefore = STATISTICS.literals;

  clauseNonce = UTILinitNonce();
  proofId = UTILnewNonce(proofNonce);
  PROVERconstructFileNames(proofId, &inFileName, &outFileName);

  /* {{{ computes operator precedence list */
  proofPrecedence = OPTIONS.Safe ?
                    PROVERtailorPrecedence(myLiterals, interpretedSymbols) : 
                    makeRVTermListEmpty();
  /* }}} */
  /* {{{ computes proof command line string */
  proofCmd = PROVERgenerateCommand(inFileName, outFileName, proofPrecedence);
  /* }}} */
  /* {{{ fills haRVey-to-prover file with proof obligation */
  inFile = fopen(inFileName, "w");
  if (inFile == 0)
  {
    fprintf(stderr, "Unable to generate proof obligation to file %s (suggestion: use option --output-directory).\n", inFileName);
    exit(ERR_SYSTEM);
  }
  PROVERprintObligation(inFile, inFileName, proofCmd, myLiterals);
  fclose(inFile);
  /* }}} */
  /* {{{ run the prover */
  timeBefore = STATtimeElapsed();
  exitCode = system(proofCmd);
  timeAfter = STATtimeElapsed();
  /* }}} */
  /* {{{ update and print some statistics */
  nbLiteralsAfter = STATISTICS.literals;
  if (OPTIONS.Verbose > 1)
  {
    fprintf(stdout, 
	    "proof obligation %li contains %li literals, and is saturated in %.3f seconds.\n",
	    proofId,
	    nbLiteralsAfter - nbLiteralsBefore,
	    timeAfter - timeBefore);
  }
  if (OPTIONS.Verbose > 0)
  {
    if (exitCode == 0)
    {
      fprintf(stdout, "proof obligation %li checked (is unsatisfiable).\n", proofId);
    }
    else
    {
      fprintf(stdout, "proof obligation %li has not been shown unsatisfiable.\n", proofId);
    }
  }
  /* }}} */
  /* {{{ print some debugging information */
  if (exitCode != 0 && OPTIONS.Verbose > 0)
  {
    RVTermList ptr;
    for (ptr = myLiterals; isRVTermListEmpty(ptr) == ATfalse; ptr = getRVTermListRest(ptr))
    {
      RVTfprintPrefix(stdout, getRVTermListFirst(ptr));
      fprintf(stdout, "\n");
    }
  }
  /* }}} */

  if (exitCode == 0)
  {
    RVTermList proofClauses;
    RVTermList itrClause;

    proofClauses = PROVERextractClauses(outFileName);

    *proofLiterals = makeRVTermListEmpty();
    for (itrClause = proofClauses; isRVTermListEmpty(itrClause) == ATfalse; itrClause = getRVTermListRest(itrClause))
    {
      RVTermList literalList;
      RVTerm     proofLiteral;
      RVTerm     originalLiteral;
      /* each proof clause either results from the clausification of an axiom, 
       * or is a (unit) clause that is part of the current satisfiability checking
       * problem. We want to get all literals occurring in the latter case. */
      literalList = RVTermListFromTerm(RVTermToTerm(getRVTermListFirst(itrClause)));
      proofLiteral = getRVTermListFirst(literalList);
      originalLiteral = RVTgetOriginalLiteral(proofLiteral);
      if (ATindexOf((ATermList) myLiterals, (ATerm) originalLiteral, 0) >= 0)
      {
	*proofLiterals = makeRVTermListMulti(originalLiteral, *proofLiterals);
      }
    }
  }
  else
  {
    *proofLiterals = makeRVTermListEmpty();
  }

  free(inFileName);
  free(outFileName);
  free(proofCmd);
  UTILquitNonce(clauseNonce);

  return exitCode;
}
/* }}}  */
/* {{{  void PROVERoutputCNF(const char * outputDirectory, const RVTermList axiomList) */
/* \brief Outputs theory in conjunctive normal formal
 *
 * PROVERoutputCNF takes as input a string identifying an output directory and a list of axioms.
 * It outputs the theory presented by these axioms, in the stated directory, to 
 * the following files:
 * 1. theory.dfg (dfg format of the axioms)
 * 2. theory-cnf.dfg (dfg format of the CNF of the axioms)
 * 3. theory-cnf.tptp (TPTP format of the CNF of the axioms)
 * dfg is the format of the SPASS/FLOTTER toolset. TPTP is a standard theorem-proving format.
 * This function relies on the existence of the following tools in the execution path of
 * the program user: FLOTTER and dfg2tptp.
 */
void PROVERoutputCNF(const char * outputDirectory, const RVTermList axiomList)
{
  if (isRVTermListEmpty(axiomList) == ATtrue)
  {
    char * tptpFileName;
    FILE * tptpFile;
    tptpFileName = malloc((strlen(outputDirectory) + strlen("/theory-cnf.tptp") + 1) * sizeof(char));
    sprintf(tptpFileName, "%s/theory-cnf.tptp", outputDirectory);
    if ((tptpFile = fopen(tptpFileName, "w")) == 0)
    {
      fprintf(stderr, "Cannot write file \042$OUTPUTDIR/theory-cnf.tptp\042.\nAborting...\n");
      exit(ERR_OUTFILE);
    }
    fprintf(tptpFile, "%% No axioms\n");
    fclose(tptpFile);
    free(tptpFileName);
  }
  else
  {
    char * cmdString;
    char * theoryFileName;
    FILE * theoryFile;

    theoryFileName = malloc((strlen(outputDirectory) + strlen("/theory.dfg") + 1) * sizeof(char));
    sprintf(theoryFileName, "%s/theory.dfg", outputDirectory);
    theoryFile = fopen(theoryFileName, "w");
    if (theoryFile == 0)
    {
      fprintf(stderr, "Cannot write file \042$OUTPUTDIR/theory.dfg\042.\nAborting...\n");
      exit(ERR_OUTFILE);
    }
    DFGoutputTheory(theoryFile, axiomList);
    fclose(theoryFile);
    free(theoryFileName);
    cmdString = malloc((strlen("cd %s; FLOTTER theory.dfg theory-cnf.dfg > /dev/null; dfg2tptp theory-cnf.dfg theory-cnf.tptp") + strlen(outputDirectory) + 1) * sizeof(char));
    sprintf(cmdString, "cd %s; FLOTTER theory.dfg theory-cnf.dfg > /dev/null; dfg2tptp theory-cnf.dfg theory-cnf.tptp",
	    outputDirectory);
    system(cmdString);
    free(cmdString);
  }
}
/* }}}  */
/* }}} */
