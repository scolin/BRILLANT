#ifndef _RVTERM_H
#define _RVTERM_H

/*{{{  includes */

#include <aterm1.h>
#include "rvterm_dict.h"

/*}}}  */

/*{{{  typedefs */

typedef struct _RVBool *RVBool;
typedef struct _RVTerm *RVTerm;
typedef struct _RVTermList *RVTermList;
typedef struct _RVProblem *RVProblem;

/*}}}  */

void initRvtermApi(void);

/*{{{  term conversion functions */

RVBool RVBoolFromTerm(ATerm t);
ATerm RVBoolToTerm(RVBool arg);
RVTerm RVTermFromTerm(ATerm t);
ATerm RVTermToTerm(RVTerm arg);
RVTermList RVTermListFromTerm(ATerm t);
ATerm RVTermListToTerm(RVTermList arg);
RVProblem RVProblemFromTerm(ATerm t);
ATerm RVProblemToTerm(RVProblem arg);

/*}}}  */
/*{{{  constructors */

RVBool makeRVBoolTrue();
RVBool makeRVBoolFalse();
RVTerm makeRVTermBool(RVBool bool);
RVTerm makeRVTermId(char * id);
RVTerm makeRVTermNum(int num);
RVTerm makeRVTermAppl(char * fn, RVTermList args);
RVTermList makeRVTermListEmpty();
RVTermList makeRVTermListMulti(RVTerm first, RVTermList rest);
RVProblem makeRVProblemProblem(RVTermList theory, RVTerm question);

/*}}}  */
/*{{{  equality functions */

ATbool isEqualRVBool(RVBool arg0, RVBool arg1);
ATbool isEqualRVTerm(RVTerm arg0, RVTerm arg1);
ATbool isEqualRVTermList(RVTermList arg0, RVTermList arg1);
ATbool isEqualRVProblem(RVProblem arg0, RVProblem arg1);

/*}}}  */
/*{{{  RVBool accessors */

ATbool isValidRVBool(RVBool arg);
inline ATbool isRVBoolTrue(RVBool arg);
inline ATbool isRVBoolFalse(RVBool arg);

/*}}}  */
/*{{{  RVTerm accessors */

ATbool isValidRVTerm(RVTerm arg);
inline ATbool isRVTermBool(RVTerm arg);
inline ATbool isRVTermId(RVTerm arg);
inline ATbool isRVTermNum(RVTerm arg);
inline ATbool isRVTermAppl(RVTerm arg);
ATbool hasRVTermBool(RVTerm arg);
RVBool getRVTermBool(RVTerm arg);
RVTerm setRVTermBool(RVTerm arg, RVBool bool);
ATbool hasRVTermId(RVTerm arg);
char * getRVTermId(RVTerm arg);
RVTerm setRVTermId(RVTerm arg, char * id);
ATbool hasRVTermNum(RVTerm arg);
int getRVTermNum(RVTerm arg);
RVTerm setRVTermNum(RVTerm arg, int num);
ATbool hasRVTermFn(RVTerm arg);
char * getRVTermFn(RVTerm arg);
RVTerm setRVTermFn(RVTerm arg, char * fn);
ATbool hasRVTermArgs(RVTerm arg);
RVTermList getRVTermArgs(RVTerm arg);
RVTerm setRVTermArgs(RVTerm arg, RVTermList args);

/*}}}  */
/*{{{  RVTermList accessors */

ATbool isValidRVTermList(RVTermList arg);
inline ATbool isRVTermListEmpty(RVTermList arg);
inline ATbool isRVTermListMulti(RVTermList arg);
ATbool hasRVTermListFirst(RVTermList arg);
RVTerm getRVTermListFirst(RVTermList arg);
RVTermList setRVTermListFirst(RVTermList arg, RVTerm first);
ATbool hasRVTermListRest(RVTermList arg);
RVTermList getRVTermListRest(RVTermList arg);
RVTermList setRVTermListRest(RVTermList arg, RVTermList rest);

/*}}}  */
/*{{{  RVProblem accessors */

ATbool isValidRVProblem(RVProblem arg);
inline ATbool isRVProblemProblem(RVProblem arg);
ATbool hasRVProblemTheory(RVProblem arg);
RVTermList getRVProblemTheory(RVProblem arg);
RVProblem setRVProblemTheory(RVProblem arg, RVTermList theory);
ATbool hasRVProblemQuestion(RVProblem arg);
RVTerm getRVProblemQuestion(RVProblem arg);
RVProblem setRVProblemQuestion(RVProblem arg, RVTerm question);

/*}}}  */
/*{{{  sort visitors */

RVBool visitRVBool(RVBool arg);
RVTerm visitRVTerm(RVTerm arg, RVBool (*acceptBool)(RVBool), char * (*acceptId)(char *), int (*acceptNum)(int), char * (*acceptFn)(char *), RVTermList (*acceptArgs)(RVTermList));
RVTermList visitRVTermList(RVTermList arg, RVTerm (*acceptFirst)(RVTerm));
RVProblem visitRVProblem(RVProblem arg, RVTermList (*acceptTheory)(RVTermList), RVTerm (*acceptQuestion)(RVTerm));

/*}}}  */

#endif /* _RVTERM_H */
