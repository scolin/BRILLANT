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
 * Revision 1.1  2003/02/10 16:27:16  deharbe
 * Added a library to parse proof in PCL.
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 ***********************************************************************/

/* {{{ Include directives */
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <ctype.h>
#include "pcl.h"
/* }}} */
extern int isblank();
/* {{{ Type declarations */
typedef enum {
  PLUS_SIGN,
  MINUS_SIGN,
  EQUAL,
  LPAR,
  RPAR,
  COMMA,
  INT,
  ID,
  END,
  ERROR
} tokenType;

typedef struct token_ {
  tokenType type;
  union {
    char * id;
    long   num;
  } value;
} token;

typedef struct word_ {
  char * text;
  int size;
  int length;
} word;
/* }}} */
/* {{{ declaration of local variables */
static word currentWord;
static token currentToken;
static int currentLine;
static int offline;
/* }}} */
/* {{{ declaration of local functions */
static void       printToken(token myToken, FILE * outFile);
static void       reportSyntaxError(FILE * outFile, char * expectedStr);
static void       PCLlexInit(void);
static void       PCLlexQuit(void);
static void       PCLlexGetToken(FILE * inFile);
static void       PCLlexAddCharacter(char c);
static void       PCLlexEatSpaces(FILE *);
static void       PCLlexSt0(FILE *);
static void       PCLlexSt1(FILE *);
static void       PCLlexSt2(FILE *);
static void       PCLlexSt3(FILE *);
static void       PCLlexSt4(FILE *);
static void       PCLlexSt5(FILE *);
static void       PCLlexSt6(FILE *);
static void       PCLlexSt7(FILE *);
static void       PCLlexSt8(FILE *);
static void       PCLlexSt9(FILE *);
static void       PCLlexSt10(FILE *);
static RVTermList PCLreadLine(FILE * inFile);
static RVTerm     PCLreadLiteral(FILE * inFile);
static tokenType  PCLreadSign(FILE * inFile);
static RVTerm     PCLreadAtom(FILE * inFile);
static RVTerm     PCLreadEquation(FILE * inFile);
static RVTerm     PCLreadPredicate(FILE * inFile, char * predName);
static RVTerm     PCLreadTerm(FILE * inFile);
static RVTermList PCLreadArgList(FILE * inFile);
/* }}} */
/* {{{ definition of global functions */
/* {{{ void PCLinit(int isOffline) */
void PCLinit(int isOffline)
{
  offline = isOffline;
  PCLlexInit();
}
/* }}} */
/* {{{ void PCLquit(void) */
void PCLquit(void)
{
  PCLlexQuit();
}
/* }}} */
/* {{{ RVTermList PCLgetProofClauses(FILE * inFile) */
RVTermList PCLgetProofClauses(FILE * inFile)
{
  RVTermList result;
  RVTermList clause;

  result = makeRVTermListEmpty();
  do
  {
    clause = PCLreadLine(inFile);
    if (clause != 0 && clause != makeRVTermListEmpty())
    {
      result = makeRVTermListMulti(RVTermFromTerm(RVTermListToTerm(clause)), result);
    }
  }
  while (clause != 0);
  return RVTermListReverse(result);
}
/* }}} */
/* }}} */
/* {{{ definition of local functions */
/* {{{  static void printToken(token myToken, FILE * outFile) */

static void printToken(token myToken, FILE * outFile)
{
  switch (myToken.type)
  {
    case PLUS_SIGN:
      fputc('+', outFile);
      break;
    case MINUS_SIGN:
      fputc('-', outFile);
      break;
    case EQUAL:
      fputc('=', outFile);
      break;
    case LPAR:
      fputc('(', outFile);
      break;
    case RPAR:
      fputc('(', outFile);
      break;
    case COMMA:
      fputc(',', outFile);
      break;
    case INT:
      fprintf(outFile, "%li", myToken.value.num);
      break;
    case ID:
      fputs(myToken.value.id, outFile);
      break;
    case END:
      fputs("<eof>", outFile);
      break;
    case ERROR:
      fputs("<error>", outFile);
      break;
  }
}

/*}}}  */
/* {{{  static void reportSyntaxError(FILE * outFile, char * expectedStr) */

static void reportSyntaxError(FILE * outFile, char * expectedStr)
{
  fprintf(outFile, "syntax error (line %i): expected %s, found ", currentLine, expectedStr);
  printToken(currentToken, outFile);
  fprintf(outFile, ".\n");
}

/*}}}  */
/* {{{  static void reportLexError(FILE * outFile, char * expectedChars, char foundChar) */

static void reportLexError(FILE * outFile, char * expectedChars, char foundChar)
{
  fprintf(outFile, "lexical error (line %i): expected %s, found %c (current token is ", currentLine, expectedChars, foundChar);
  printToken(currentToken, outFile);
  fprintf(outFile, ").\n");
}

/*}}}  */
/* {{{ static void PCLlexInit(void) */
static void PCLlexInit(void)
{
  currentToken.type = ERROR;
  currentWord.length = 0;
  currentWord.size = 12;
  currentWord.text = malloc(sizeof(char) * (1 + currentWord.size));
}
/*}}}  */
/*{{{ static void PCLlexQuit(void) */
static void PCLlexQuit(void)
{
  free(currentWord.text);
}
/*}}} */
/* {{{  static void PCLlexGetToken(FILE * inFile) */

static void PCLlexGetToken(FILE * inFile)
{
  currentWord.length = 0;
  PCLlexEatSpaces(inFile);
  PCLlexSt0(inFile);
}

/*}}}  */
/* {{{  static void PCLlexAddCharacter(char c) */

static void PCLlexAddCharacter(char c)
{
  if (c == 0)
    {
      currentWord.text[currentWord.length] = 0;
    }
  else
    {
      if (currentWord.size == currentWord.length)
	{
	  currentWord.text = realloc(currentWord.text, sizeof(char) * (1 + 2 * currentWord.size));
	  currentWord.size *= 2;
	}
      currentWord.text[currentWord.length] = c;
      currentWord.length += 1;
    }
}

/*}}}  */
/* {{{  static void PCLlexEatSpaces(FILE * inFile) */

static void PCLlexEatSpaces(FILE * inFile)
{
  char c;

  do {
    c = fgetc(inFile);
  }
  while (c == ' ' || c == '\t');
  ungetc(c, inFile);
}

/*}}}  */
/* {{{  static void PCLlexSt0(FILE * inFile) */
/** pre-condition: the next character on stream inFile is the first character of the forthcoming token 
 * post-condition: the next character on stream inFile is the first character after the current token and 
 *                 currentToken holds the forthcoming token. */
static void PCLlexSt0(FILE * inFile)
{
  char c;

  c = fgetc(inFile);
  switch (c) {
  case ']': 
    currentToken.type = END;
    break;
  case '+': 
    currentToken.type = PLUS_SIGN;
    PCLlexAddCharacter(c);
    PCLlexSt1(inFile);
    break;
  case '-':
    currentToken.type = MINUS_SIGN;
    PCLlexAddCharacter(c);
    PCLlexSt2(inFile);
    break;
  case '(':
    currentToken.type = LPAR;
    PCLlexAddCharacter(c);
    PCLlexSt3(inFile);
    break;
  case ')':
    currentToken.type = RPAR;
    PCLlexAddCharacter(c);
    PCLlexSt3(inFile);
    break;
  case ',':
    currentToken.type = COMMA;
    PCLlexAddCharacter(c);
    PCLlexSt3(inFile);
    break;
  case 'e':
    PCLlexAddCharacter(c);
    PCLlexSt4(inFile);
    break;
  default:
    PCLlexAddCharacter(c);
    if (isalpha(c))
      {
	PCLlexSt9(inFile);
      }
    else if (isdigit(c))
      {
	PCLlexSt10(inFile);
      }
    else
      {
	reportLexError(stderr, "[a-zA-Z0-9+-(,)]", c);
	fprintf(stderr, "error: unexpected character %c\n", c);
	currentToken.type = ERROR;
	currentWord.length = 1;
	currentWord.text[0] = c;
	currentWord.text[1] = 0;
      }
  }
}

/*}}}  */
/* {{{  static void PCLlexSt1(FILE * inFile) */

static void PCLlexSt1(FILE * inFile)
{
  char c;

  c = fgetc(inFile);
  PCLlexAddCharacter(c);
  if (c == '+')
    {
      PCLlexSt3(inFile);
    }
  else
    {
      reportLexError(stderr, "+", c);
      currentToken.type = ERROR;
    }
}

/*}}}  */
/* {{{  static void PCLlexSt2(FILE * inFile) */

static void PCLlexSt2(FILE * inFile)
{
  char c;

  c = fgetc(inFile);
  PCLlexAddCharacter(c);
  if (c == '-')
    {
      PCLlexSt3(inFile);
    }
  else
    {
      PCLlexAddCharacter(0);
      reportLexError(stderr, "-", c);
      currentToken.type = ERROR;
    }
}

/*}}}  */
/* {{{  static void PCLlexSt3(FILE * inFile) */
/** pre-condition: the next character on inFile is the first character after the token 
 * post-condition: the next character on inFile is the first character after the token
 * */
static void PCLlexSt3(FILE * inFile)
{
  PCLlexAddCharacter(0);
  PCLlexEatSpaces(inFile);
}

/*}}}  */
/* {{{  static void PCLlexSt4(FILE * inFile) */

static void PCLlexSt4(FILE * inFile)
{
  char c;

  c = fgetc(inFile);
  if (c == 'q')
    {
      PCLlexAddCharacter(c);
      PCLlexSt5(inFile);
    }
  else if (isalnum(c) || c == '_')
    {
      currentToken.type = ID;
      PCLlexSt9(inFile);
    }
  else if (c == ']' || c == '+' || c == '-' || c == '(' || c == ')' || c == ',' || isblank(c))
    {
      ungetc(c, inFile);
      PCLlexAddCharacter(0);
      currentToken.type = ID;
      currentToken.value.id = strdup(currentWord.text);
      PCLlexSt3(inFile);
    }
  else
    {
      PCLlexAddCharacter(0);
      reportLexError(stderr, "[a-zA-Z_+-(),]", c);
      currentToken.type = ERROR;
    }
}

/*}}}  */
/* {{{  static void PCLlexSt5(FILE * inFile) */

static void PCLlexSt5(FILE * inFile)
{
  char c;

  c = fgetc(inFile);
  if (c == 'u')
    {
      PCLlexAddCharacter(c);
      PCLlexSt6(inFile);
    }
  else if (isalnum(c) || c == '_')
    {
      currentToken.type = ID;
      PCLlexSt9(inFile);
    }
  else if (c == ']' || c == '+' || c == '-' || c == '(' || c == ')' || c == ',' || isblank(c))
    {
      ungetc(c, inFile);
      PCLlexAddCharacter(0);
      currentToken.type = ID;
      currentToken.value.id = strdup(currentWord.text);
      PCLlexSt3(inFile);
    }
  else
    {
      PCLlexAddCharacter(0);
      reportLexError(stderr, "[a-zA-Z_+-(),]", c);
      currentToken.type = ERROR;
    }
}

/*}}}  */
/* {{{  static void PCLlexSt6(FILE * inFile) */

static void PCLlexSt6(FILE * inFile)
{
  char c;

  c = fgetc(inFile);
  if (c == 'a')
    {
      PCLlexAddCharacter(c);
      PCLlexSt7(inFile);
    }
  else if (isalnum(c) || c == '_')
    {
      currentToken.type = ID;
      PCLlexSt9(inFile);
    }
  else if (c == ']' || c == '+' || c == '-' || c == '(' || c == ')' || c == ',' || isblank(c))
    {
      ungetc(c, inFile);
      PCLlexAddCharacter(0);
      currentToken.type = ID;
      currentToken.value.id = strdup(currentWord.text);
      PCLlexSt3(inFile);
    }
  else
    {
      PCLlexAddCharacter(0);
      reportLexError(stderr, "[a-zA-Z_+-(),]", c);
      currentToken.type = ERROR;
    }
}

/*}}}  */
/* {{{  static void PCLlexSt7(FILE * inFile) */

static void PCLlexSt7(FILE * inFile)
{
  char c;

  c = fgetc(inFile);
  if (c == 'l')
    {
      PCLlexAddCharacter(c);
      PCLlexSt8(inFile);
    }
  else if (isalnum(c) || c == '_')
    {
      currentToken.type = ID;
      PCLlexSt9(inFile);
    }
  else if (c == ']' || c == '+' || c == '-' || c == '(' || c == ')' || c == ',' || isblank(c))
    {
      ungetc(c, inFile);
      PCLlexAddCharacter(0);
      currentToken.type = ID;
      currentToken.value.id = strdup(currentWord.text);
      PCLlexSt3(inFile);
    }
  else
    {
      PCLlexAddCharacter(0);
      reportLexError(stderr, "[a-zA-Z_+-(),]", c);
      currentToken.type = ERROR;
    }
}

/*}}}  */
/* {{{  static void PCLlexSt8(FILE * inFile) */

static void PCLlexSt8(FILE * inFile)
{
  char c;

  c = fgetc(inFile);
  if (c == '+' || c == '-' || c == '(' || c == ')' || c == ',' || isblank(c))
    {
      ungetc(c, inFile);
      currentToken.type = EQUAL;
      PCLlexSt3(inFile);
    }
  else if (isalnum(c) || c == '_')
    {
      PCLlexAddCharacter(c);
      currentToken.type = ID;
      PCLlexSt9(inFile);
    }
  else
    {
      PCLlexAddCharacter(0);
      reportLexError(stderr, "[a-zA-Z_+-(),]", c);
      currentToken.type = ERROR;
    }
}

/*}}}  */
/* {{{  static void PCLlexSt9(FILE * inFile) */
/** pre-condition: part of an identifier has been read and stored in currentWord.text
 * post-condition: the next character is the first character after the token
 *                 currentToken holds the current token.
 * */

static void PCLlexSt9(FILE * inFile)
{
  char c;

  c = fgetc(inFile);
  if (c == ']' || c == '+' || c == '-' || c == '(' || c == ')' || c == ',' || isblank(c))
    {
      ungetc(c, inFile);
      PCLlexAddCharacter(0);
      currentToken.type = ID;
      currentToken.value.id = strdup(currentWord.text);
      PCLlexSt3(inFile);
    }
  else if (isalnum(c) || c == '_')
    {
      PCLlexAddCharacter(c);
      PCLlexSt9(inFile);
    }
  else
    {
      PCLlexAddCharacter(0);
      reportLexError(stderr, "[a-zA-Z_+-(),]", c);
      currentToken.type = ERROR;
    }
}

/*}}}  */
/* {{{  static void PCLlexSt10(FILE * inFile) */

static void PCLlexSt10(FILE * inFile)
{
  char c;

  c = fgetc(inFile);
  if (c == '+' || c == '-' || c == '(' || c == ')' || c == ',' || isblank(c))
    {
      ungetc(c, inFile);
      if (offline)
      {
	PCLlexAddCharacter(0);
	currentToken.type = ID;
	currentToken.value.id = malloc(sizeof(char) * (2 + strlen(currentWord.text)));
	sprintf(currentToken.value.id, "c%s", currentWord.text);
      }
      else
      {
	currentToken.type = INT;
	sscanf(currentWord.text,"%li", &currentToken.value.num);
      }
      PCLlexSt3(inFile);
    }
  else if (isdigit(c))
    {
      PCLlexAddCharacter(c);
      PCLlexSt10(inFile);
    }
  else
    {
      PCLlexAddCharacter(0);
      reportLexError(stderr, "[a-zA-Z_+-(),]", c);
      fprintf(stderr, "error: found character %c (expected digit, or separator character)\n", c);
      currentToken.type = ERROR;
    }
}

/*}}}  */
/* {{{ static RVTermList PCLreadLine(FILE * inFile) */
/**       <num> : [<literal>{,<literal>}*] initial */
static RVTermList PCLreadLine(FILE * inFile)
{
  char       c;
  RVTermList result;
  RVTerm     literal;
  int        isOffline;
    
  PCLlexEatSpaces(inFile);

  c = fgetc(inFile);
  if (c == EOF) 
  {
    return 0;
  }
  ungetc(c, inFile);

  isOffline = offline;
  offline = 0;
  PCLlexGetToken(inFile);
  if (currentToken.type != INT)
  {
      reportSyntaxError(stdout, "expected INTEGER");
  }
  else
  {
      sscanf(currentWord.text, "%i", & currentLine);
  }
  offline = isOffline;

  PCLlexEatSpaces(inFile);
  if (fgetc(inFile) != ':')
  {
    reportSyntaxError(stdout, "expected ':'");
  }
  PCLlexEatSpaces(inFile);
  if (fgetc(inFile) != '[')
  {
    reportSyntaxError(stdout, "expected '['");
  }
  result = makeRVTermListEmpty();
  do
  {
    literal = PCLreadLiteral(inFile);
    if (literal != 0)
    {
      result = makeRVTermListMulti(literal, result);
    }
  } 
  while (currentToken.type == COMMA);

  if (currentToken.type != END)
  {
    reportSyntaxError(stdout, "expected ']'");
  }
  do 
  {
    c = fgetc(inFile);
  }
  while (c != '\n' && c != EOF);

  return RVTermListReverse(result);
}
/*}}} */
/* {{{  static RVTerm PCLreadLiteral(FILE * inFile) */
/**
 * post-condition: currentToken must be the first token after the literal (COMMA or END)
 */
static RVTerm PCLreadLiteral(FILE * inFile)
{
  RVTerm    myAtom;
  RVTerm    result;
  tokenType mySign;
  mySign = PCLreadSign(inFile);
  myAtom = PCLreadAtom(inFile);
  if (myAtom == 0 || mySign == ERROR)
  {
    return 0;
  }
  if (mySign == PLUS_SIGN)
  {
    result = myAtom;
  }
  else
  {
    result = makeRVTermNot(myAtom);
  }
  return result;
}

/*}}}  */
/* {{{  static tokenType PCLreadSign(FILE * inFile) */

static tokenType PCLreadSign(FILE * inFile)
{
  token result;

  PCLlexGetToken(inFile);
  result = currentToken;
  if (result.type == PLUS_SIGN || result.type == MINUS_SIGN)
  {
    return result.type;
  }
  else
  {
    reportSyntaxError(stderr, "++ or --");
    return ERROR;
  }
}

/*}}}  */
/* {{{  static RVTerm PCLreadAtom(FILE * inFile) */
/**
 * post-condition: currentToken must be the first token after the atom (COMMA or END)
 */

static RVTerm PCLreadAtom(FILE * inFile)
{
  PCLlexGetToken(inFile);
  switch (currentToken.type)
  {
    case EQUAL:
      return PCLreadEquation(inFile);
      break;
    case ID:
      return PCLreadPredicate(inFile, strdup(currentToken.value.id));
      break;
    default:
      reportSyntaxError(stderr, "equal or identifier");
      return 0;
  }
}

/*}}}  */
/* {{{  static RVTerm PCLreadEquation(FILE * inFile) */
/** pre-condition: the next character on inFile is the 1st character after "equal"
 * post-condition: the next character on inFile is the 1st character after the closing right parenthesis
 *                 currentToken
 * */
static RVTerm PCLreadEquation(FILE * inFile)
{
  RVTerm left, right;

  PCLlexGetToken(inFile);
  if (currentToken.type != LPAR)
  {
    reportSyntaxError(stderr, "left parenthesis");
    return 0;
  }
  left = PCLreadTerm(inFile);
  right = PCLreadTerm(inFile);
  PCLlexGetToken(inFile);
  if (left != 0 && right != 0)
  {
    return makeRVTermEqual(left, right);
  }
  else
  {
    return 0;
  }
}

/*}}}  */
/* {{{  static RVTerm PCLreadPredicate(FILE * inFile, char * predName) */

/** pre-condition: the next character on inFile is the 1st character after the predicate identifier
 * post-condition: the next character on inFile is the 1st character after the optional argument list
 * */
static RVTerm PCLreadPredicate(FILE * inFile, char * predName)
{
  RVTerm result;

  PCLlexGetToken(inFile);
  if (currentToken.type == LPAR)
  {
    result = makeRVTermAppl(predName, PCLreadArgList(inFile));
    PCLlexGetToken(inFile);
  }
  else if (currentToken.type == COMMA || currentToken.type == END)
  {
    result = makeRVTermId(predName);
  }
  else
  {
    reportSyntaxError(stderr, "'(' ',' or ']' (reading predicate)");
    result = 0;
  }
  return result;
}

/*}}}  */
/* {{{  static RVTermList PCLreadArgList(FILE * inFile) */
/** pre-condition: the current character is the first character after a left parenthesis 
 * */

static RVTermList PCLreadArgList(FILE * inFile)
{
  RVTermList argList;
  RVTerm     argTerm;

  argList = makeRVTermListEmpty();
  do
  {
    argTerm = PCLreadTerm(inFile);
    argList = makeRVTermListMulti(argTerm, argList);
    if (currentToken.type != RPAR && currentToken.type != COMMA)
    {
      reportSyntaxError(stderr, "',' or ')' (reading argument list)");
    }
  }
  while (currentToken.type != RPAR);

  return RVTermListReverse(argList);
}

/*}}}  */
/* {{{  static RVTerm PCLreadTerm(FILE * inFile) */
/**
 * post-condition: currentToken is the first token after the term (COMMA, RPAR, END)
 * */
static RVTerm PCLreadTerm(FILE * inFile)
{
  RVTerm result;

  PCLlexGetToken(inFile);
  if (currentToken.type == INT)
  {
    result = (RVTerm) currentToken.value.id;
    PCLlexGetToken(inFile);
  }
  else if (currentToken.type == ID)
  {
    char *    myId;
    tokenType nextType;

    myId = currentToken.value.id;

    PCLlexGetToken(inFile);
    nextType = currentToken.type;

    if (nextType == LPAR)
    {
      result = makeRVTermAppl(myId, PCLreadArgList(inFile));
      PCLlexGetToken(inFile);
    }
    else if (nextType == COMMA || nextType == RPAR)
    {
      result = makeRVTermId(myId);
    }
  }
  else
  {
    reportSyntaxError(stderr, "expected INT or ID(ARG_LIST) (read term)\n");
    result = 0;
  }
  return result;
}

/*}}}  */
/*}}}  */

