/**********************************************************************
 * lsp2rvt.y
 *
 * Copyright (C) 2002, David Deharbe
 *
 **********************************************************************/

/* C declarations */
%{
#include <stdio.h>
#include "rvc.h"

%}

/* Bison declarations */
%union {
  RVProblem problem;
  RVTermList terms;
  RVBool bool;
  RVTerm trm;
  unsigned numeral;
  char * string;
}

%token LP
%token RP
%token EQ
%token ITE
%token FORALL
%token EXISTS
%token AND
%token OR
%token NOT
%token IMP
%token EQV
%token MINUS
%token PLUS
%token TIMES
%token DIV
%token LT
%token LE
%token GT
%token GE
%token NEQ
%token <bool> TRUE FALSE
%token <numeral> DEF 
%token <numeral> USE
%token <numeral> NAT
%token <string> ID

%type <problem> problem 
%type <terms> theory list_of_terms opt_list_of_terms
%type <trm> question term

/* Grammar rules */
%start problem

%%

problem: theory question
{ 
  $$ = makeRVProblemProblem($1, $2); 
  parseTerm = $$;
  RVProblemProtect(&parseTerm);
}
;

theory: LP opt_list_of_terms RP
{ $$ = $2; 
}
;

question: term
{ $$ = $1;
}
;

term: ID
{ 
  $$ = makeRVTermId($1); 
}
    | NAT
{
  $$ = makeRVTermNum($1);
}
    | TRUE
{ 
  $$ = makeRVTermBool(makeRVBoolTrue()); 
}
    | FALSE
{ 
  $$ = makeRVTermBool(makeRVBoolFalse()); 
}
    | DEF term
{ 
  DefPut($1, $2);
  $$ = $2; 
}
    | USE
{ 
  $$ = DefGet($1); 
}
    | LP ITE list_of_terms RP
{ 
  if (RVTermListLength($3) != 3)
    {
      yyerror("wrong number of arguments for ite");
    }
  $$ = makeRVTermAppl("ite", RVTermListReverse($3)); 
}
    | LP FORALL list_of_terms RP
{ 
  if (RVTermListLength($3) < 2)
    {
      yyerror("wrong number of arguments for forall");
    }
  $$ = makeRVTermAppl("forall", RVTermListReverse($3)); 
}
    | LP EXISTS list_of_terms RP
{ 
  if (RVTermListLength($3) < 2)
    {
      yyerror("wrong number of arguments for exists");
    }
  $$ = makeRVTermAppl("exists", RVTermListReverse($3)); 
}
    | LP ID list_of_terms RP
{ 
  $$ = makeRVTermAppl($2, RVTermListReverse($3)); 
}
    | LP AND opt_list_of_terms RP
{ 
  if (RVTermListLength($3) == 0)
    {
      yyerror("wrong number of arguments for and");
    }
  $$ = makeRVTermAppl("and", RVTermListReverse($3)); 
}
    | LP OR opt_list_of_terms RP
{ 
  if (RVTermListLength($3) == 0)
    {
      yyerror("wrong number of arguments for and");
    }
  $$ = makeRVTermAppl("or", RVTermListReverse($3)); 
}
    | LP NOT opt_list_of_terms RP
{ 
  if (RVTermListLength($3) != 1)
    {
      yyerror("wrong number of arguments for not");
    }
  $$ = makeRVTermAppl("not", $3); 
}
    | LP EQ opt_list_of_terms RP
{ 
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for =");
    }
  $$ = makeRVTermAppl("equal", RVTermListReverse($3)); 
}
    | LP IMP opt_list_of_terms RP
{ 
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for ->");
    }
  $$ = makeRVTermAppl("implies", RVTermListReverse($3)); 
}
    | LP EQV opt_list_of_terms RP
{ 
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for <->");
    }
  $$ = makeRVTermAppl("equivalent", RVTermListReverse($3)); 
}
    | LP GT opt_list_of_terms RP
{
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for >");
    }
  $$ = makeRVTermAppl("gt", RVTermListReverse($3)); 
}
    | LP GE opt_list_of_terms RP
{
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for >=");
    }
  $$ = makeRVTermAppl("ge", RVTermListReverse($3)); 
}
    | LP LT opt_list_of_terms RP
{
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for <");
    }
  $$ = makeRVTermAppl("lt", RVTermListReverse($3)); 
}
    | LP LE opt_list_of_terms RP
{
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for <=");
    }
  $$ = makeRVTermAppl("le", RVTermListReverse($3)); 
}
    | LP NEQ opt_list_of_terms RP
{
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for !=");
    }
  $$ = makeRVTermAppl("neq", RVTermListReverse($3)); 
}
    | LP MINUS opt_list_of_terms RP
{
  if (RVTermListLength($3) != 1)
    {
      yyerror("wrong number of arguments for - (unary)");
    }
  $$ = makeRVTermAppl("minus", $3); 
}
    | LP PLUS opt_list_of_terms RP
{
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for + (binary)");
    }
  $$ = makeRVTermAppl("plus", RVTermListReverse($3)); 
}
    | LP TIMES opt_list_of_terms RP
{
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for * (binary)");
    }
  $$ = makeRVTermAppl("times", RVTermListReverse($3)); 
}
    | LP DIV opt_list_of_terms RP
{
  if (RVTermListLength($3) != 2)
    {
      yyerror("wrong number of arguments for / (binary)");
    }
  $$ = makeRVTermAppl("div", RVTermListReverse($3)); 
}
;

list_of_terms: term
{ 
  $$ = makeRVTermListMulti($1, makeRVTermListEmpty()); 
}
             | list_of_terms term
{ 
  $$ = makeRVTermListMulti($2, $1); 
}
;

opt_list_of_terms: /* empty */
{ 
  $$ = makeRVTermListEmpty(); 
}
                   | list_of_terms
{ 
  $$ = $1; 
}
;

%%

/* Additional C code */
FILE * yyin;
unsigned yylineno;
int yydebug;
unsigned yyerrornb;
char * yyinname;

void yyerror(const char * string)
{
  yyerrornb += 1;
  fprintf(stderr, "%s:%u: %s [token = %s].\n", yyinname, yylineno, string, yytext);
}

int yywrap (void)
{
   return 1;
}

int checkQuantifiedFormula(RVTermList argList)
{
  /* assumption: the length of argList is greater than 2.
   * result: returns 1 if all but the first argument must be identifiers, 0 otherwise
   */
  RVTermList variables;

  variables = getRVTermListRest(argList);
  while (isRVTermListEmpty(variables) == ATfalse)
  {
    if (isRVTermId(getRVTermListFirst(variables)) == ATfalse)
    {
      return 0;
    }
  }
  return 1;
}
