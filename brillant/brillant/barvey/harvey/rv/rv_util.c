/**********************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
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
 * Revision 1.2  2003/01/21 10:34:57  deharbe
 * Incremental verification: fffffffffaster!
 *
 * Revision 1.1.1.1  2002/12/17 16:27:20  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *
 **********************************************************************/
/* {{{ Include directives */
#include <malloc.h>
#include <stdio.h>
#include <string.h>
#include "rv_util.h"
/* }}} */
/* {{{ Declaration of local variables */
static unsigned long nameCounter = 0;
/* }}} */
/* {{{ Declaration of local functions */
/* }}} */
/* {{{ Definition of global functions */
/* {{{  long ulStrSize(unsigned long val) */

long ulStrSize(unsigned long val)
{
  long result;
  result = 1;
  while (val > 9)
  {
    val /= 10;
    result += 1;
  }
  return result;
}

/*}}}  */
/* {{{  long lStrSize(long val) */

long lStrSize(long val)
{
  long result;
  result = 1;
  while (val > 9)
  {
    val /= 10;
    result += 1;
  }
  return result;
}

/*}}}  */

/* {{{  RVNonce UTILinitNonce(void) */
RVNonce UTILinitNonce(void)
{
  RVNonce result;

  result = malloc(sizeof(long));
  *result = 0;
  
  return result;
}
/*}}}  */
/* {{{  void UTILquitNonce(RVNonce n) */
void UTILquitNonce(RVNonce n)
{
  free(n);
}
/*}}}  */
/* {{{  long UTILnewNonce(RVNonce n) */
long UTILnewNonce(RVNonce n)
{
  *n += 1;
  return *n;
}
/*}}}  */

/* {{{ char * UTILfreshName(const char * nameClass) */
char * UTILfreshName(const char * nameClass)
{
  char *   resultName;
  unsigned resultLength;

  /* {{{ compute result name length */
  resultLength = strlen("haRVey_") + strlen(nameClass) + 1;
  resultLength += ulStrSize(nameCounter);
  /* }}} */
  /* {{{ allocate memory to represent fresh name */
  resultName = malloc(sizeof(char) * resultLength);
  /* }}} */
  /* {{{ store fresh name in allocated memory */
  sprintf(resultName, "haRVey_%s%lu", nameClass, nameCounter);
  /* }}} */
  nameCounter += 1;
  return resultName;
}
/* }}} */

int cmdStrNbArgs(char * cmdStr)
{
  int    nbArgs;
  char * chPtr;
  nbArgs = 0;
  chPtr = cmdStr;
  while (*chPtr != 0)
  {
    while (*chPtr == ' ')
    {
      chPtr += 1;
    }
    nbArgs += 1;
    while (* chPtr != ' ' && * chPtr != 0)
    {
      chPtr += 1;
    }
  }
  return nbArgs;
}
/* }}} */
