/**********************************************************************
 * main.c
 *
 * rvc
 *
 * Copyright (C) 2002, David Deharbe
 *
 **********************************************************************/
#include <stdio.h>
#include <malloc.h>
#include <argp.h>
#include "rvc.h"

/* {{{ Declaration of variables */
char *    programName = "rvc";
char *    programVersion = "0.3.1rc1";
RVProblem parseTerm;

/* }}} */
/* {{{ Definition of functions */
/* {{{ static void usage(FILE * out) */
static void usage(FILE * out)
{
  fprintf(out, "%s %s\n", programName, programVersion);
  fprintf(out, "usage: %s INFILE [OUTFILE]\n", programName);
}

/* }}} */

/* {{{ static void initData(int argc, char * argv[], ATerm* bottomOfStack) */
static void initData(int argc, char * argv[], ATerm* bottomOfStack) 
  /* initializes data structures for parsing */
{
  
  ATinit(argc, argv, bottomOfStack);
  initRvtermApi();

  DefInit();
  ATprotect((ATerm*) &parseTerm);
}
/* }}} */

/* {{{ static void quitData(void) */
static void quitData(void) /* frees up memory used by data structures */
{
  DefQuit();
}
/* }}} */
static char * buildOutFileName(const char * inFileName)
{
  char * result;


  result = malloc(sizeof(char) * (strlen(inFileName) + 2));
  sprintf(result, "%s", inFileName);
  strcpy(result+strlen(inFileName)-2, "baf");

  return result;
}

/* {{{ int main (int argc, char * argv[]) */
int main (int argc, char * argv[])
{
  ATerm  bottomOfStack;
  int    parseStatus;
  char * outFileName;
  FILE * outFile;

  if (argc != 2 && argc != 3)
  {
    usage(stderr);
    return ERR_USAGE;
  }
  yyerrornb = 0;
  yylineno = 1;
  yydebug = 0;
  yyinname = argv[1];
  yyin = fopen(yyinname, "r");

  if (yyin == 0)
    {
      fprintf(stderr, "cannot input from file %s.\n", argv[1]);
      return ERR_INPUT;
    }

  initData(argc, argv, &bottomOfStack);

  parseStatus = yyparse();

  if (parseStatus != 0 || yyerrornb != 0)
    {
      fprintf(stderr, "%u error%s: no output produced.\n", yyerrornb, yyerrornb == 1? "": "s");
      quitData();
      return ERR_PARSE;
    }

  if (argc == 2)
  {
    outFileName = buildOutFileName(argv[1]);
  }
  else
  {
    outFileName = argv[2];
  }
  outFile = fopen(outFileName, "w");
  if (outFile == 0)
  {
    fprintf(stderr, "cannout output to file %s.\n", outFileName);
  }
  ATwriteToBinaryFile(RVProblemToTerm(parseTerm),outFile);

  quitData();
  return ERR_NOERR;
}

/* }}} */
/* }}} */

