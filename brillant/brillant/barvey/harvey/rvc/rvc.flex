/**********************************************************************
 * rv.flex
 *
 * Scanner generator input for haRVey.
 *
 * Copyright (C) 2002, David Deharbe
 *
 **********************************************************************/
%{
#include <stdlib.h>
#include "rvc.h"
#include "rvc.tab.h"
%}
digit		[0-9]
char		[a-zA-Z]
underscore	"_"
plus		"+"
minus		"-"
times		"*"
div		"/"
identifier	({char}({char}|{underscore}|{digit})*)
nat		{digit}+
%%
";".*"\n"	{ yylineno += 1;}
"("		{ return LP; }
")"		{ return RP; }
ite		{ return ITE; }
forall		{ return FORALL; }
exists		{ return EXISTS; }
and		{ return AND; }
or		{ return OR; }
not		{ return NOT; }
true		{ return TRUE; }
false		{ return FALSE; }
"<->"           { return EQV; }
"->"            { return IMP; }
"#"{nat}"="	{ yylval.numeral = (unsigned) strtol(yytext+1, 0, 0);
                  return DEF;}
"#"{nat}"#"	{ yylval.numeral = (unsigned) strtol(yytext+1, 0, 0);
                  return USE;}
"="		{ return EQ; }
{plus}          { return PLUS; }
{minus}         { return MINUS; }
{times}         { return TIMES; }
{div}           { return DIV; }
{identifier}	{ yylval.string = strdup(yytext);
                  return ID; }
"<"             { return LT; }
"<="            { return LE; }
">"             { return GT; }
">="            { return GE; }
"!="            { return NEQ; }
{nat}           { yylval.numeral = (unsigned) strtol(yytext, 0, 0);
                  return NAT; }
"\n"		{ yylineno += 1;}
[ \t]+		/* eat up space */
.		{ yyerror("unrecognized character"); }
%%
/* user code */
