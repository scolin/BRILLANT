/**********************************************************************
 * rv_type
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.2  2003/02/10 16:31:11  deharbe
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
 * Revision 1.1.1.1  2002/12/17 16:27:19  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *
 **********************************************************************/
#ifndef __RV_TYPE_H
#define __RV_TYPE_H
/* {{{ Include directives */
#include <assert.h>
#include <bdduser.h>
/* }}} */
/* {{{ Definitions of data types */
/** Program exit values */
typedef enum 
  {
    ERR_NOERR = 0,
    ERR_USAGE,
    ERR_INFILE,
    ERR_PARSE,
    ERR_SYSTEM
  }
ExitValue;
/** Heuristics */
typedef enum 
  {
    SPLIT_DEPTH,
    SPLIT_HEIGHT,
    SPLIT_SIZE
  }
SplitHeuristics;
/* }}} */
/* {{{ Declaration of global variables */
/*! {{{ Definition of global variables needed by scanner/parser */
extern FILE *   yyin; /*! input file */
extern unsigned yylineno; /*! line counter */
extern int      yydebug; /*! flag */
extern char *   yytext; /*! current token */
/* }}} */
/* }}} */
#endif /* __RV_TYPE_H */
