/**********************************************************************
 * rvc
 *
 * $Log$
 * Revision 1.1  2004/04/13 14:14:44  gmariano
 * (MG) expérimentation bharvey
 *
 * Revision 1.2  2003/02/10 16:31:42  deharbe
 * Updated copyright status.
 *
 *
 * Copyright (C) 2002, 2003 LORIA and UFRN
 *
 **********************************************************************/
#include <stdio.h>
#include <stdlib.h>
#include "rvterm.h"
#include "rvc.h"
#include <assert.h>

static RVTerm * DefTab = NULL;
static unsigned DefTabSz;

void DefInit(void)
{
  int i;
  DefTabSz = 64;
  DefTab = malloc(DefTabSz * sizeof(RVTerm));

  assert(DefTab != NULL);

  for (i = 0; i < DefTabSz; i+=1)
    {
      DefTab[i] = NULL;
    }
  ATprotectArray((ATerm*) DefTab, DefTabSz); 
}

RVTerm DefGet(unsigned idx)
{
  if (idx <= DefTabSz && DefTab[idx] != 0)
    {
      return DefTab[idx];
    }
  else
    {
      yyerror("abbreviation used before definition.");
      return 0;
    }
}

void DefPut(unsigned idx, RVTerm term)
{
  while (idx >= DefTabSz)
    {
      RVTerm * tmp = DefTab;
      unsigned i;

      DefTab = malloc(2 * DefTabSz * sizeof (RVTerm));

      assert(DefTab != NULL);

      for (i = 0; i < DefTabSz; i+=1)
	{
	  DefTab[i] = tmp[i];
	}
      for (; i < 2*DefTabSz; i+=1)
	{
	  DefTab[i] = NULL;
	}
      ATunprotectArray((ATerm*) tmp);
      free(tmp);
      tmp = NULL;
      DefTabSz *= 2;
      ATprotectArray((ATerm*) DefTab, DefTabSz);
    }

  DefTab[idx] = term;
}

void DefQuit (void)
{
  ATunprotectArray((ATerm*) DefTab);
  free(DefTab);
  DefTab = NULL;
  DefTabSz = 0;
}

