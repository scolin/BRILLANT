/**********************************************************************
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.1  2003/01/30 08:56:18  deharbe
 * lsp2rvt is now rvc.
 *
 * Revision 1.2  2003/01/16 13:40:22  deharbe
 * Changed interface so that the output is no longer sent to stdout. The output
 * is either specified by the user, or derived from the input file name.
 *
 * Revision 1.1.1.1  2002/12/17 16:27:19  deharbe
 * initial import into CVS
 *
 *
 * Copyright (C) 2002, David Deharbe
 *
 **********************************************************************/
#ifndef LSP2RVT__H_
#define LSP2RVT__H_

#include "aterm1.h"
#include "aterm2.h"
#include "rvt.h"

enum errorCodes
{
  ERR_NOERR = 0,
  ERR_INPUT,
  ERR_USAGE,
  ERR_PARSE
};

extern int yyparse(void);

extern void   DefInit(void);
extern void   DefQuit(void);
extern void   DefPut(unsigned index, RVTerm t);
extern RVTerm DefGet(unsigned index);

extern unsigned   RVTlistLength(RVTermList list);
extern RVTermList RVTlistReverse(RVTermList list);
extern void       RVTinit(void);
extern void       RVTprotect(RVTerm *);
extern void       RVTunprotect(RVTerm *);
extern void       RVTLprotect(RVTermList *);
extern void       RVTLunprotect(RVTermList *);
extern void       RVBprotect(RVBool *);
extern void       RVBunprotect(RVBool *);

extern RVProblem  parseTerm;

extern FILE *   yyin; /* input file */
extern char *   yyinname; /* input file name */
extern unsigned yyerrornb; /* number of parse errors */
extern unsigned yylineno; /* line counter */
extern int      yydebug; /* flag */
extern char *   yytext; /* current token */
extern void     yyerror (const char *); /* error reporting routine in parser */
extern int      yywrap (void); /* needed by scanner code */
extern int      yyparse(void);

#endif /* LSP2RVT__H_ */
