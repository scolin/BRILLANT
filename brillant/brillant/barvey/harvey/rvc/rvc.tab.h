typedef union {
  RVProblem problem;
  RVTermList terms;
  RVBool bool;
  RVTerm trm;
  unsigned numeral;
  char * string;
} YYSTYPE;
#define	LP	257
#define	RP	258
#define	EQ	259
#define	ITE	260
#define	FORALL	261
#define	EXISTS	262
#define	AND	263
#define	OR	264
#define	NOT	265
#define	IMP	266
#define	EQV	267
#define	MINUS	268
#define	PLUS	269
#define	TIMES	270
#define	DIV	271
#define	LT	272
#define	LE	273
#define	GT	274
#define	GE	275
#define	NEQ	276
#define	TRUE	277
#define	FALSE	278
#define	DEF	279
#define	USE	280
#define	NAT	281
#define	ID	282


extern YYSTYPE yylval;
