/**********************************************************************
 * The haRVey project
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.5  2003/10/02 22:58:33  david
 * ???
 *
 * Revision 1.4  2003/05/23 19:23:10  deharbe
 * Added support for integers.
 *
 * Revision 1.3  2003/04/09 13:25:43  deharbe
 * Added RVTermListIntersect.
 *
 * Revision 1.2  2003/01/16 13:41:36  deharbe
 * Added extra functionalities for RVTermList.
 *
 * Revision 1.1.1.1  2002/12/17 16:27:19  deharbe
 * initial import into CVS
 *
 *
 **********************************************************************/
#include <assert.h>
#include "rvt.h"

/* {{{ static RVTermList RVTermListAppend (RVTermList list, RVTerm term) */

static RVTermList RVTermListAppend (RVTermList list, RVTerm term)
{
  if (isRVTermListEmpty(list))
    {
      return makeRVTermListMulti(term, makeRVTermListEmpty());
    }
  else
    {
      return makeRVTermListMulti(getRVTermListFirst(list), 
				 RVTermListAppend(getRVTermListRest(list), term));
    }
}

/* }}} */

/* {{{ RVTermList RVTermListReverse(RVTermList list) */

RVTermList RVTermListReverse(RVTermList list)
{
  assert(isValidRVTermList(list));

  return RVTermListFromTerm((ATerm) ATreverse((ATermList) RVTermListToTerm(list))); 
}

/* }}} */

/* {{{ static unsigned RVTermListLengthAux(RVTermList list) */

static unsigned RVTermListLengthAux(RVTermList list)
{
  if (isRVTermListEmpty(list))
    {
      return 0;
    }
  else
    {
      return 1 + RVTermListLengthAux(getRVTermListRest(list));
    }
}

/* }}} */

/* {{{ unsigned RVTermListLength(RVTermList list) */

unsigned RVTermListLength(RVTermList list)
{
  assert(isValidRVTermList(list));

  return RVTermListLengthAux(list);
}

/* }}} */

/* {{{  RVTermList RVTermListConcatenate(const RVTermList l1, const RVTermList l2) */

RVTermList RVTermListConcatenate(const RVTermList l1, const RVTermList l2)
{
  return RVTermListFromTerm((ATerm) ATconcat((ATermList) l1, (ATermList) l2));
}

/*}}}  */

/* {{{  RVTermList RVTermListUnion(const RVTermList l1, const RVTermList l2) */
RVTermList RVTermListUnion(const RVTermList l1, const RVTermList l2)
{
  if (isRVTermListEmpty(l1) == ATtrue)
  {
    return l2;
  }
  else
  {
    RVTerm elem = getRVTermListFirst(l1);
    if (ATindexOf((ATermList) l2, (ATerm) elem, 0) == -1)
    {
      return makeRVTermListMulti(elem, RVTermListUnion(getRVTermListRest(l1), l2));
    }
    else
    {
      return RVTermListUnion(getRVTermListRest(l1), l2);
    }
  }

}

/*}}}  */

/* {{{  RVTermList RVTermListIntersect(const RVTermList l1, const RVTermList l2) */
RVTermList RVTermListIntersect(const RVTermList l1, const RVTermList l2)
{
  if (isRVTermListEmpty(l1) == ATtrue)
  {
    return makeRVTermListEmpty();
  }
  else
  {
    RVTerm elem = getRVTermListFirst(l1);
    if (ATindexOf((ATermList) l2, (ATerm) elem, 0) == -1)
    {
      return RVTermListIntersect(getRVTermListRest(l1), l2);
    }
    else
    {
      return makeRVTermListMulti(elem, RVTermListIntersect(getRVTermListRest(l1), l2));
    }
  }

}

/*}}}  */

/* {{{  RVTermList RVTermListDiff(const RVTermList l1, const RVTermList l2) */
RVTermList RVTermListDiff(const RVTermList l1, const RVTermList l2)
{
  if (isRVTermListEmpty(l1) == ATtrue)
  {
    return makeRVTermListEmpty();
  }
  else
  {
    RVTerm elem = getRVTermListFirst(l1);
    if (ATindexOf((ATermList) l2, (ATerm) elem, 0) != -1)
    {
      return RVTermListDiff(getRVTermListRest(l1), l2);
    }
    else
    {
      return makeRVTermListMulti(elem, RVTermListDiff(getRVTermListRest(l1), l2));
    }
  }

}

/*}}}  */

ATbool isRVTermIte(RVTerm myTerm)
{
  char * myFn = getRVTermFn(myTerm);
  return (strcmp(myFn, "ite") == 0 ? ATtrue : ATfalse);
}

ATbool isRVTermAnd(RVTerm myTerm)
{
  char * myFn = getRVTermFn(myTerm);
  return (strcmp(myFn, "and") == 0 ? ATtrue : ATfalse);
}

ATbool isRVTermOr(RVTerm myTerm)
{
  char * myFn = getRVTermFn(myTerm);
  return (strcmp(myFn, "or") == 0 ? ATtrue : ATfalse);
}

ATbool isRVTermImplies(RVTerm myTerm)
{
  char * myFn = getRVTermFn(myTerm);
  return (strcmp(myFn, "implies") == 0 ? ATtrue : ATfalse);
}

ATbool isRVTermEquivalent(RVTerm myTerm)
{
  char * myFn = getRVTermFn(myTerm);
  return (strcmp(myFn, "equivalent") == 0 ? ATtrue : ATfalse);
}

ATbool isRVTermNot(RVTerm myTerm)
{
  char * myFn = getRVTermFn(myTerm);
  return (strcmp(myFn, "not") == 0 ? ATtrue : ATfalse);
}

ATbool isRVTermEqual(RVTerm myTerm)
{
  char * myFn = getRVTermFn(myTerm);
  return (strcmp(myFn, "equal") == 0 ? ATtrue : ATfalse);
}

ATbool isRVTermForall(RVTerm myTerm)
{
  char * myFn = getRVTermFn(myTerm);
  return (strcmp(myFn, "forall") == 0 ? ATtrue : ATfalse);
}

ATbool isRVTermExists(RVTerm myTerm)
{
  char * myFn = getRVTermFn(myTerm);
  return (strcmp(myFn, "exists") == 0 ? ATtrue : ATfalse);
}

RVTerm makeRVTermNot(RVTerm myTerm)
{
  return makeRVTermAppl("not", makeRVTermListMulti(myTerm, makeRVTermListEmpty()));
}

RVTerm makeRVTermEqual(RVTerm leftTerm, RVTerm rightTerm)
{
  return makeRVTermAppl("equal", 
			makeRVTermListMulti(leftTerm, 
					    makeRVTermListMulti(rightTerm, 
								makeRVTermListEmpty())));
}
