#include <assert.h>

#include <aterm2.h>
#include <deprecated.h>
#include "rvterm.h"

/*{{{  typedefs */

typedef struct ATerm _RVBool;
typedef struct ATerm _RVTerm;
typedef struct ATerm _RVTermList;
typedef struct ATerm _RVProblem;

/*}}}  */

/*{{{  void initRvtermApi(void) */

void initRvtermApi(void)
{
  init_rvterm_dict();
}

/*}}}  */

/*{{{  term conversion functions */

/*{{{  RVBool RVBoolFromTerm(ATerm t) */

RVBool RVBoolFromTerm(ATerm t)
{
  return (RVBool)t;
}

/*}}}  */
/*{{{  ATerm RVBoolToTerm(RVBool arg) */

ATerm RVBoolToTerm(RVBool arg)
{
  return (ATerm)arg;
}

/*}}}  */
/*{{{  RVTerm RVTermFromTerm(ATerm t) */

RVTerm RVTermFromTerm(ATerm t)
{
  return (RVTerm)t;
}

/*}}}  */
/*{{{  ATerm RVTermToTerm(RVTerm arg) */

ATerm RVTermToTerm(RVTerm arg)
{
  return (ATerm)arg;
}

/*}}}  */
/*{{{  RVTermList RVTermListFromTerm(ATerm t) */

RVTermList RVTermListFromTerm(ATerm t)
{
  return (RVTermList)t;
}

/*}}}  */
/*{{{  ATerm RVTermListToTerm(RVTermList arg) */

ATerm RVTermListToTerm(RVTermList arg)
{
  return (ATerm)arg;
}

/*}}}  */
/*{{{  RVProblem RVProblemFromTerm(ATerm t) */

RVProblem RVProblemFromTerm(ATerm t)
{
  return (RVProblem)t;
}

/*}}}  */
/*{{{  ATerm RVProblemToTerm(RVProblem arg) */

ATerm RVProblemToTerm(RVProblem arg)
{
  return (ATerm)arg;
}

/*}}}  */

/*}}}  */
/*{{{  constructors */

/*{{{  RVBool makeRVBoolTrue() */

RVBool makeRVBoolTrue()
{
  return (RVBool)(ATerm)ATmakeAppl0(afun0);
}

/*}}}  */
/*{{{  RVBool makeRVBoolFalse() */

RVBool makeRVBoolFalse()
{
  return (RVBool)(ATerm)ATmakeAppl0(afun1);
}

/*}}}  */
/*{{{  RVTerm makeRVTermBool(RVBool bool) */

RVTerm makeRVTermBool(RVBool bool)
{
  return (RVTerm)(ATerm)ATmakeAppl1(afun2, (ATerm)bool);
}

/*}}}  */
/*{{{  RVTerm makeRVTermId(char * id) */

RVTerm makeRVTermId(char * id)
{
  return (RVTerm)(ATerm)ATmakeAppl1(afun3, (ATerm)ATmakeAppl0(ATmakeAFun(id, 0, ATtrue)));
}

/*}}}  */
/*{{{  RVTerm makeRVTermNum(int num) */

RVTerm makeRVTermNum(int num)
{
  return (RVTerm)(ATerm)ATmakeAppl1(afun4, (ATerm)ATmakeInt(num));
}

/*}}}  */
/*{{{  RVTerm makeRVTermAppl(char * fn, RVTermList args) */

RVTerm makeRVTermAppl(char * fn, RVTermList args)
{
  return (RVTerm)(ATerm)ATmakeAppl2(afun5, (ATerm)ATmakeAppl0(ATmakeAFun(fn, 0, ATtrue)), (ATerm)args);
}

/*}}}  */
/*{{{  RVTermList makeRVTermListEmpty() */

RVTermList makeRVTermListEmpty()
{
  return (RVTermList)(ATerm)ATempty;
}

/*}}}  */
/*{{{  RVTermList makeRVTermListMulti(RVTerm first, RVTermList rest) */

RVTermList makeRVTermListMulti(RVTerm first, RVTermList rest)
{
  return (RVTermList)(ATerm)ATinsert((ATermList)rest, (ATerm)first);
}

/*}}}  */
/*{{{  RVProblem makeRVProblemProblem(RVTermList theory, RVTerm question) */

RVProblem makeRVProblemProblem(RVTermList theory, RVTerm question)
{
  return (RVProblem)(ATerm)ATmakeAppl2(afun6, (ATerm)theory, (ATerm)question);
}

/*}}}  */

/*}}}  */
/*{{{  equality functions */

ATbool isEqualRVBool(RVBool arg0, RVBool arg1)
{
  return ATisEqual((ATerm)arg0, (ATerm)arg1);
}

ATbool isEqualRVTerm(RVTerm arg0, RVTerm arg1)
{
  return ATisEqual((ATerm)arg0, (ATerm)arg1);
}

ATbool isEqualRVTermList(RVTermList arg0, RVTermList arg1)
{
  return ATisEqual((ATerm)arg0, (ATerm)arg1);
}

ATbool isEqualRVProblem(RVProblem arg0, RVProblem arg1)
{
  return ATisEqual((ATerm)arg0, (ATerm)arg1);
}

/*}}}  */
/*{{{  RVBool accessors */

/*{{{  ATbool isValidRVBool(RVBool arg) */

ATbool isValidRVBool(RVBool arg)
{
  if (isRVBoolTrue(arg)) {
    return ATtrue;
  }
  else if (isRVBoolFalse(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  inline ATbool isRVBoolTrue(RVBool arg) */

inline ATbool isRVBoolTrue(RVBool arg)
{
  if (ATgetAFun((ATermAppl)arg) != ATgetAFun(patternRVBoolTrue)) {
    return ATfalse;
  }
#ifndef DISABLE_DYNAMIC_CHECKING
  assert(arg != NULL);
  assert(ATmatchTerm((ATerm)arg, patternRVBoolTrue));
#endif
  return ATtrue;
}

/*}}}  */
/*{{{  inline ATbool isRVBoolFalse(RVBool arg) */

inline ATbool isRVBoolFalse(RVBool arg)
{
  if (ATgetAFun((ATermAppl)arg) != ATgetAFun(patternRVBoolFalse)) {
    return ATfalse;
  }
#ifndef DISABLE_DYNAMIC_CHECKING
  assert(arg != NULL);
  assert(ATmatchTerm((ATerm)arg, patternRVBoolFalse));
#endif
  return ATtrue;
}

/*}}}  */

/*}}}  */
/*{{{  RVTerm accessors */

/*{{{  ATbool isValidRVTerm(RVTerm arg) */

ATbool isValidRVTerm(RVTerm arg)
{
  if (isRVTermBool(arg)) {
    return ATtrue;
  }
  else if (isRVTermId(arg)) {
    return ATtrue;
  }
  else if (isRVTermNum(arg)) {
    return ATtrue;
  }
  else if (isRVTermAppl(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  inline ATbool isRVTermBool(RVTerm arg) */

inline ATbool isRVTermBool(RVTerm arg)
{
  if (ATgetAFun((ATermAppl)arg) != ATgetAFun(patternRVTermBool)) {
    return ATfalse;
  }
#ifndef DISABLE_DYNAMIC_CHECKING
  assert(arg != NULL);
  assert(ATmatchTerm((ATerm)arg, patternRVTermBool, NULL));
#endif
  return ATtrue;
}

/*}}}  */
/*{{{  inline ATbool isRVTermId(RVTerm arg) */

inline ATbool isRVTermId(RVTerm arg)
{
  if (ATgetAFun((ATermAppl)arg) != ATgetAFun(patternRVTermId)) {
    return ATfalse;
  }
#ifndef DISABLE_DYNAMIC_CHECKING
  assert(arg != NULL);
  assert(ATmatchTerm((ATerm)arg, patternRVTermId, NULL));
#endif
  return ATtrue;
}

/*}}}  */
/*{{{  inline ATbool isRVTermNum(RVTerm arg) */

inline ATbool isRVTermNum(RVTerm arg)
{
  if (ATgetAFun((ATermAppl)arg) != ATgetAFun(patternRVTermNum)) {
    return ATfalse;
  }
#ifndef DISABLE_DYNAMIC_CHECKING
  assert(arg != NULL);
  assert(ATmatchTerm((ATerm)arg, patternRVTermNum, NULL));
#endif
  return ATtrue;
}

/*}}}  */
/*{{{  inline ATbool isRVTermAppl(RVTerm arg) */

inline ATbool isRVTermAppl(RVTerm arg)
{
  if (ATgetAFun((ATermAppl)arg) != ATgetAFun(patternRVTermAppl)) {
    return ATfalse;
  }
#ifndef DISABLE_DYNAMIC_CHECKING
  assert(arg != NULL);
  assert(ATmatchTerm((ATerm)arg, patternRVTermAppl, NULL, NULL));
#endif
  return ATtrue;
}

/*}}}  */
/*{{{  ATbool hasRVTermBool(RVTerm arg) */

ATbool hasRVTermBool(RVTerm arg)
{
  if (isRVTermBool(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  RVBool getRVTermBool(RVTerm arg) */

RVBool getRVTermBool(RVTerm arg)
{
  
    return (RVBool)ATgetArgument((ATermAppl)arg, 0);
}

/*}}}  */
/*{{{  RVTerm setRVTermBool(RVTerm arg, RVBool bool) */

RVTerm setRVTermBool(RVTerm arg, RVBool bool)
{
  if (isRVTermBool(arg)) {
    return (RVTerm)ATsetArgument((ATermAppl)arg, (ATerm)bool, 0);
  }

  ATabort("RVTerm has no Bool: %t\n", arg);
  return (RVTerm)NULL;
}

/*}}}  */
/*{{{  ATbool hasRVTermId(RVTerm arg) */

ATbool hasRVTermId(RVTerm arg)
{
  if (isRVTermId(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  char * getRVTermId(RVTerm arg) */

char * getRVTermId(RVTerm arg)
{
  
    return (char *)ATgetName(ATgetAFun((ATermAppl)ATgetArgument((ATermAppl)arg, 0)));
}

/*}}}  */
/*{{{  RVTerm setRVTermId(RVTerm arg, char * id) */

RVTerm setRVTermId(RVTerm arg, char * id)
{
  if (isRVTermId(arg)) {
    return (RVTerm)ATsetArgument((ATermAppl)arg, (ATerm)ATmakeAppl0(ATmakeAFun(id, 0, ATtrue)), 0);
  }

  ATabort("RVTerm has no Id: %t\n", arg);
  return (RVTerm)NULL;
}

/*}}}  */
/*{{{  ATbool hasRVTermNum(RVTerm arg) */

ATbool hasRVTermNum(RVTerm arg)
{
  if (isRVTermNum(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  int getRVTermNum(RVTerm arg) */

int getRVTermNum(RVTerm arg)
{
  
    return (int)ATgetInt((ATermInt)ATgetArgument((ATermAppl)arg, 0));
}

/*}}}  */
/*{{{  RVTerm setRVTermNum(RVTerm arg, int num) */

RVTerm setRVTermNum(RVTerm arg, int num)
{
  if (isRVTermNum(arg)) {
    return (RVTerm)ATsetArgument((ATermAppl)arg, (ATerm)ATmakeInt(num), 0);
  }

  ATabort("RVTerm has no Num: %t\n", arg);
  return (RVTerm)NULL;
}

/*}}}  */
/*{{{  ATbool hasRVTermFn(RVTerm arg) */

ATbool hasRVTermFn(RVTerm arg)
{
  if (isRVTermAppl(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  char * getRVTermFn(RVTerm arg) */

char * getRVTermFn(RVTerm arg)
{
  
    return (char *)ATgetName(ATgetAFun((ATermAppl)ATgetArgument((ATermAppl)arg, 0)));
}

/*}}}  */
/*{{{  RVTerm setRVTermFn(RVTerm arg, char * fn) */

RVTerm setRVTermFn(RVTerm arg, char * fn)
{
  if (isRVTermAppl(arg)) {
    return (RVTerm)ATsetArgument((ATermAppl)arg, (ATerm)ATmakeAppl0(ATmakeAFun(fn, 0, ATtrue)), 0);
  }

  ATabort("RVTerm has no Fn: %t\n", arg);
  return (RVTerm)NULL;
}

/*}}}  */
/*{{{  ATbool hasRVTermArgs(RVTerm arg) */

ATbool hasRVTermArgs(RVTerm arg)
{
  if (isRVTermAppl(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  RVTermList getRVTermArgs(RVTerm arg) */

RVTermList getRVTermArgs(RVTerm arg)
{
  
    return (RVTermList)ATgetArgument((ATermAppl)arg, 1);
}

/*}}}  */
/*{{{  RVTerm setRVTermArgs(RVTerm arg, RVTermList args) */

RVTerm setRVTermArgs(RVTerm arg, RVTermList args)
{
  if (isRVTermAppl(arg)) {
    return (RVTerm)ATsetArgument((ATermAppl)arg, (ATerm)args, 1);
  }

  ATabort("RVTerm has no Args: %t\n", arg);
  return (RVTerm)NULL;
}

/*}}}  */

/*}}}  */
/*{{{  RVTermList accessors */

/*{{{  ATbool isValidRVTermList(RVTermList arg) */

ATbool isValidRVTermList(RVTermList arg)
{
  if (isRVTermListEmpty(arg)) {
    return ATtrue;
  }
  else if (isRVTermListMulti(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  inline ATbool isRVTermListEmpty(RVTermList arg) */

inline ATbool isRVTermListEmpty(RVTermList arg)
{
  if (!ATisEmpty((ATermList)arg)) {
    return ATfalse;
  }
#ifndef DISABLE_DYNAMIC_CHECKING
  assert(arg != NULL);
  assert(ATmatchTerm((ATerm)arg, patternRVTermListEmpty));
#endif
  return ATtrue;
}

/*}}}  */
/*{{{  inline ATbool isRVTermListMulti(RVTermList arg) */

inline ATbool isRVTermListMulti(RVTermList arg)
{
  if (ATisEmpty((ATermList)arg)) {
    return ATfalse;
  }
#ifndef DISABLE_DYNAMIC_CHECKING
  assert(arg != NULL);
  assert(ATmatchTerm((ATerm)arg, patternRVTermListMulti, NULL, NULL));
#endif
  return ATtrue;
}

/*}}}  */
/*{{{  ATbool hasRVTermListFirst(RVTermList arg) */

ATbool hasRVTermListFirst(RVTermList arg)
{
  if (isRVTermListMulti(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  RVTerm getRVTermListFirst(RVTermList arg) */

RVTerm getRVTermListFirst(RVTermList arg)
{
  
    return (RVTerm)ATgetFirst((ATermList)arg);
}

/*}}}  */
/*{{{  RVTermList setRVTermListFirst(RVTermList arg, RVTerm first) */

RVTermList setRVTermListFirst(RVTermList arg, RVTerm first)
{
  if (isRVTermListMulti(arg)) {
    return (RVTermList)ATreplace((ATermList)arg, (ATerm)first, 0);
  }

  ATabort("RVTermList has no First: %t\n", arg);
  return (RVTermList)NULL;
}

/*}}}  */
/*{{{  ATbool hasRVTermListRest(RVTermList arg) */

ATbool hasRVTermListRest(RVTermList arg)
{
  if (isRVTermListMulti(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  RVTermList getRVTermListRest(RVTermList arg) */

RVTermList getRVTermListRest(RVTermList arg)
{
  
    return (RVTermList)ATgetNext((ATermList)arg);
}

/*}}}  */
/*{{{  RVTermList setRVTermListRest(RVTermList arg, RVTermList rest) */

RVTermList setRVTermListRest(RVTermList arg, RVTermList rest)
{
  if (isRVTermListMulti(arg)) {
    return (RVTermList)ATreplaceTail((ATermList)arg, (ATermList)rest, 1);
  }

  ATabort("RVTermList has no Rest: %t\n", arg);
  return (RVTermList)NULL;
}

/*}}}  */

/*}}}  */
/*{{{  RVProblem accessors */

/*{{{  ATbool isValidRVProblem(RVProblem arg) */

ATbool isValidRVProblem(RVProblem arg)
{
  if (isRVProblemProblem(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  inline ATbool isRVProblemProblem(RVProblem arg) */

inline ATbool isRVProblemProblem(RVProblem arg)
{
#ifndef DISABLE_DYNAMIC_CHECKING
  assert(arg != NULL);
  assert(ATmatchTerm((ATerm)arg, patternRVProblemProblem, NULL, NULL));
#endif
  return ATtrue;
}

/*}}}  */
/*{{{  ATbool hasRVProblemTheory(RVProblem arg) */

ATbool hasRVProblemTheory(RVProblem arg)
{
  if (isRVProblemProblem(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  RVTermList getRVProblemTheory(RVProblem arg) */

RVTermList getRVProblemTheory(RVProblem arg)
{
  
    return (RVTermList)ATgetArgument((ATermAppl)arg, 0);
}

/*}}}  */
/*{{{  RVProblem setRVProblemTheory(RVProblem arg, RVTermList theory) */

RVProblem setRVProblemTheory(RVProblem arg, RVTermList theory)
{
  if (isRVProblemProblem(arg)) {
    return (RVProblem)ATsetArgument((ATermAppl)arg, (ATerm)theory, 0);
  }

  ATabort("RVProblem has no Theory: %t\n", arg);
  return (RVProblem)NULL;
}

/*}}}  */
/*{{{  ATbool hasRVProblemQuestion(RVProblem arg) */

ATbool hasRVProblemQuestion(RVProblem arg)
{
  if (isRVProblemProblem(arg)) {
    return ATtrue;
  }
  return ATfalse;
}

/*}}}  */
/*{{{  RVTerm getRVProblemQuestion(RVProblem arg) */

RVTerm getRVProblemQuestion(RVProblem arg)
{
  
    return (RVTerm)ATgetArgument((ATermAppl)arg, 1);
}

/*}}}  */
/*{{{  RVProblem setRVProblemQuestion(RVProblem arg, RVTerm question) */

RVProblem setRVProblemQuestion(RVProblem arg, RVTerm question)
{
  if (isRVProblemProblem(arg)) {
    return (RVProblem)ATsetArgument((ATermAppl)arg, (ATerm)question, 1);
  }

  ATabort("RVProblem has no Question: %t\n", arg);
  return (RVProblem)NULL;
}

/*}}}  */

/*}}}  */
/*{{{  sort visitors */

/*{{{  RVBool visitRVBool(RVBool arg) */

RVBool visitRVBool(RVBool arg)
{
  if (isRVBoolTrue(arg)) {
    return makeRVBoolTrue();
  }
  if (isRVBoolFalse(arg)) {
    return makeRVBoolFalse();
  }
  ATabort("not a RVBool: %t\n", arg);
  return (RVBool)NULL;
}

/*}}}  */
/*{{{  RVTerm visitRVTerm(RVTerm arg, RVBool (*acceptBool)(RVBool), char * (*acceptId)(char *), int (*acceptNum)(int), char * (*acceptFn)(char *), RVTermList (*acceptArgs)(RVTermList)) */

RVTerm visitRVTerm(RVTerm arg, RVBool (*acceptBool)(RVBool), char * (*acceptId)(char *), int (*acceptNum)(int), char * (*acceptFn)(char *), RVTermList (*acceptArgs)(RVTermList))
{
  if (isRVTermBool(arg)) {
    return makeRVTermBool(
        acceptBool ? acceptBool(getRVTermBool(arg)) : getRVTermBool(arg));
  }
  if (isRVTermId(arg)) {
    return makeRVTermId(
        acceptId ? acceptId(getRVTermId(arg)) : getRVTermId(arg));
  }
  if (isRVTermNum(arg)) {
    return makeRVTermNum(
        acceptNum ? acceptNum(getRVTermNum(arg)) : getRVTermNum(arg));
  }
  if (isRVTermAppl(arg)) {
    return makeRVTermAppl(
        acceptFn ? acceptFn(getRVTermFn(arg)) : getRVTermFn(arg),
        acceptArgs ? acceptArgs(getRVTermArgs(arg)) : getRVTermArgs(arg));
  }
  ATabort("not a RVTerm: %t\n", arg);
  return (RVTerm)NULL;
}

/*}}}  */
/*{{{  RVTermList visitRVTermList(RVTermList arg, RVTerm (*acceptFirst)(RVTerm)) */

RVTermList visitRVTermList(RVTermList arg, RVTerm (*acceptFirst)(RVTerm))
{
  if (isRVTermListEmpty(arg)) {
    return makeRVTermListEmpty();
  }
  if (isRVTermListMulti(arg)) {
    return makeRVTermListMulti(
        acceptFirst ? acceptFirst(getRVTermListFirst(arg)) : getRVTermListFirst(arg),
        visitRVTermList(getRVTermListRest(arg), acceptFirst));
  }
  ATabort("not a RVTermList: %t\n", arg);
  return (RVTermList)NULL;
}

/*}}}  */
/*{{{  RVProblem visitRVProblem(RVProblem arg, RVTermList (*acceptTheory)(RVTermList), RVTerm (*acceptQuestion)(RVTerm)) */

RVProblem visitRVProblem(RVProblem arg, RVTermList (*acceptTheory)(RVTermList), RVTerm (*acceptQuestion)(RVTerm))
{
  if (isRVProblemProblem(arg)) {
    return makeRVProblemProblem(
        acceptTheory ? acceptTheory(getRVProblemTheory(arg)) : getRVProblemTheory(arg),
        acceptQuestion ? acceptQuestion(getRVProblemQuestion(arg)) : getRVProblemQuestion(arg));
  }
  ATabort("not a RVProblem: %t\n", arg);
  return (RVProblem)NULL;
}

/*}}}  */

/*}}}  */
