/*****************************************************************
 * rv
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.3  2003/02/10 16:31:11  deharbe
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
 * Revision 1.1.1.1  2002/12/17 16:27:20  deharbe
 * initial import into CVS
 *
 *
 * Copyright 2002, 2003 LORIA and UFRN
 *****************************************************************/
/* {{{ Include statements */
#include <string.h>
#include <malloc.h>
#include "bdduser.h"
#include "rvt.h"
#include "rv_rvt.h"
/* }}} */
/* {{{ Definition of global variables */
/* }}} */
/* {{{ Definition of local variables */
/* }}} */
/* {{{ Declaration of local functions */
/* {{{  (bdd_manager myBddMgr, bdd myBdd, int * flagTab) */

static int checkMtbddSanityRec
(bdd_manager myBddMgr, bdd myBdd, int * flagTab)
{
  if (bdd_type(myBddMgr, myBdd) == BDD_TYPE_CONSTANT ||
      bdd_type(myBddMgr, myBdd) == BDD_TYPE_ONE  ||
      bdd_type(myBddMgr, myBdd) == BDD_TYPE_ZERO) 
  {
    return 1;
  }
  else
  {
    long rootId;
    int  result;

    rootId = bdd_if_id(myBddMgr, bdd_if(myBddMgr, myBdd));
    if (flagTab[rootId] == 1) 
    {
      return 0;
    }
    flagTab[rootId] = 1;
    result = 
      (checkMtbddSanityRec(myBddMgr, bdd_then(myBddMgr, myBdd), flagTab) &&
       checkMtbddSanityRec(myBddMgr, bdd_else(myBddMgr, myBdd), flagTab));
    flagTab[rootId] = 0;

    return result;
  }

}

/*}}}  */
/* }}} */
/* {{{ Definition of global functions */
/* {{{  int checkMtbddSanity (bdd_manager myBddMgr, bdd myBdd) */
int checkMtbddSanity (bdd_manager myBddMgr, bdd myBdd)
{
  int * flagTab;
  int   result;

  flagTab = malloc(sizeof(int) * (1 + bdd_vars(myBddMgr)));
  bzero(flagTab, sizeof(int) * (1 + bdd_vars(myBddMgr)));
  result = checkMtbddSanityRec(myBddMgr, myBdd, flagTab);
  free(flagTab);

  return result;
}
/*}}}  */
/* }}} */

