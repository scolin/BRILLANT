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
 * Revision 1.1  2003/10/03 08:47:57  david
 * Merged modifications suggested by Pascal Fontaine.
 *
 * Revision 1.1  2003/05/23 19:22:05  deharbe
 * Important modifications in the architecture of rv.
 *
 * Changed the set of program options.
 *
 * SPASS/flotter now handles quantifiers.
 *
 *
 * Copyright 2003 LORIA and UFRN
 *
 * Author(s): David Deharbe
 *
 * Description: This file groups functions processing the theory part
 * of haRVey problems.
 *
 **********************************************************************/
/* {{{ include directives */
#include <malloc.h> /* for malloc() and free() */
#include <string.h> /* for strlen() */
#include <stdlib.h>
#include "aterm1.h"
#include "aterm2.h"
#include "rvterm.h"
#include "rvt.h"
#include "rv_rvt.h" /* for RVTisGround and RVTgetBdd() */
#include "rv_type.h"
#include "rv_theory.h"
/* }}} */
/* {{{ declaration of global variables */
/* }}} */
/* {{{ declaration of local functions */
/* }}} */
/* {{{ definition of global functions */
/* {{{ bdd THEORYgetConstraint(bdd_manager bddMgr, RVTermList myTheory) 
 * \brief Computes the BDD representing ground axioms
 *
 * THEORYgetConstraint takes as input a BDD manager, and a list of axioms.
 * It returns the BDD representing the conjunction of the ground axioms.
 *
 */
bdd THEORYgetConstraint(bdd_manager bddMgr, RVTermList myTheory)
{
  bdd        groundAxioms;
  RVTermList axiomPtr;

  for (groundAxioms = bdd_one(bddMgr), axiomPtr = myTheory; 
       isRVTermListEmpty(axiomPtr) == ATfalse; 
       axiomPtr = getRVTermListRest(axiomPtr))
  {
    RVTerm axiom;

    axiom = getRVTermListFirst(axiomPtr);
    if (RVTisGround(axiom) == ATtrue)
    {
      bdd tmp;
      tmp = groundAxioms;
      groundAxioms = bdd_and(bddMgr, groundAxioms, RVTgetBdd(bddMgr, axiom, 1));
      bdd_free(bddMgr, tmp);
    }
  }
  return groundAxioms;
}
/* }}}  */

/* {{{  RVTermList THEORYgetRemovablePropositions(RVTermList myTheory) */
/* \brief Returns the theory symbols that can be removed from proof obligations
 *
 * The literals appearing in the theory may be partitionned into two classes:
 * (1) purely propositionals, and (2) others. The class (2) is the smallest set
 * composed of literals that are either non-propositional (predicates), or are
 * propositionals and appear together with other literals of class (2) in the
 * same axiom.
 * 
 * Literals that fall into class (1) can be removed from the proof obligations.
 * The goal of this routine is to compute such class. It implements the Union-Find
 * algorithm to identify and build the two classes.
 */
/* We first define the data structure required to implement the type of linked lists used in the UnionFind algorithm (simply-linked, circular, with all cells pointing to the head). */
typedef struct classCell_
{
  struct classCell_ * next;
  RVTerm class;
  RVTerm atom;
} classCell, * classList;

/* A global variable indicates class (2) */
static RVTerm nullClass;
/* A global variable maps each atom to its class */
static ATermTable mapClass;

#ifdef DEBUG_THEORY
static void printClass(void)
{
  ATermList  classPtr;

  ATprintf("printing mapClass\n");
  for (classPtr = ATtableKeys(mapClass); ATisEmpty(classPtr) == ATfalse; classPtr = ATgetNext(classPtr))
  {
    ATerm     key = ATgetFirst(classPtr);
    ATerm     value = ATtableGet(mapClass, key);
    int       blobLength;
    classList classFirst;

    ATmatch(value, "<blob>", &blobLength, &classFirst);
    if (classFirst != 0)
    {
      classList classPtr;
      ATprintf("   key=%t, value=%xd, class=%t\n", key, value, RVTermToTerm(classFirst->class));
      ATprintf(" %t -> ", classFirst->atom);
      classPtr = classFirst->next;
      while (classPtr != classFirst)
	{
	  ATprintf(" %t -> ", classPtr->atom);
	  classPtr = classPtr->next;
	}
      ATprintf(" %t.\n", classPtr->atom);
    }
    else
    {
      ATprintf("  key=%t, <empty>\n", key);
    }
  }
}
#endif
/* Allocates and initializes all data structures */
static void allocClass(void)
{
  classList nullList;

  mapClass = ATtableCreate(273,75);

  nullClass = makeRVTermId("");
  nullList = malloc(sizeof(struct classCell_));
  nullList->next = nullList;
  nullList->class = nullList->atom = nullClass;

  ATtablePut(mapClass, RVTermToTerm(nullClass), ATmake("<blob>", sizeof(classList), nullList));
}

/* Frees the memory used by data structures */
static void freeClass(void)
{
  ATermList  keyList;

  keyList = ATtableKeys(mapClass);
  while (ATisEmpty(keyList) == ATfalse)
  {
    ATerm     key = ATgetFirst(keyList);
    ATerm     value = ATtableGet(mapClass, key);
    int       blobLength;
    classList classFirst;
    classList classPtr;
    ATerm     atom;

    ATmatch(value, "<blob>", &blobLength, &classFirst);
    classPtr = classFirst->next; 
    while (classPtr != classFirst)
    {
      classList temp = classPtr;

      atom = RVTermToTerm(classPtr->atom);
      classPtr = classPtr->next;
      free(temp);
      ATtableRemove(mapClass, atom);
      keyList = ATremoveElement(keyList, atom);
    }
    atom = RVTermToTerm(classFirst->atom);
    free(classFirst);
    ATtableRemove(mapClass, atom);
    keyList = ATremoveElement(keyList, atom);
  }
  ATtableDestroy(mapClass);
}

/* Tests if an atom is already associated with a class */
static int hasClass(RVTerm atom)
{
  return (int) ATtableGet(mapClass, RVTermToTerm(atom));
}

/* Sets a yet unclassified atom into a class */
static void setClass(RVTerm atom, RVTerm class)
{
  classList atomCell = malloc(sizeof(struct classCell_));
  ATerm     classTerm;
  int       blobLength;

  atomCell->class = class;
  atomCell->atom = atom;

  classTerm = ATtableGet(mapClass, RVTermToTerm(class));
  if (classTerm) /* the class is not empty */
  {
    classList classFirst;
    ATmatch(classTerm, "<blob>", &blobLength, &classFirst);

    atomCell->next = classFirst->next;
    classFirst->next = atomCell;
    ATtablePut(mapClass, RVTermToTerm(atom), classTerm);
  }
  else /* the class is empty */
  {
    atomCell->next = atomCell;
    ATtablePut(mapClass, RVTermToTerm(atom), ATmake("<blob>", sizeof(classList), atomCell));
  }
}

/* Gets the class representative of a given atom */
static RVTerm getClass(RVTerm atom)
{
  ATerm classTerm;
  classList classFirst;
  int       blobLength;

  classTerm = ATtableGet(mapClass, RVTermToTerm(atom));
  ATmatch(classTerm, "<blob>", &blobLength, &classFirst);

  return classFirst->class;
}
/* Moves all atoms from class a1 to class a2 */
static void changeClass(RVTerm source, RVTerm dest)
{
  classList srcList;
  classList destList;
  classList ptr, prev;
  int       blobLength;
  ATerm     destListTerm;

  if (source == dest) return;

  /* initialize destList and srcList */
  destListTerm = ATtableGet(mapClass, RVTermToTerm(dest));
  ATmatch(destListTerm, "<blob>", &blobLength, &destList);
  ATmatch(ATtableGet(mapClass, RVTermToTerm(source)), "<blob>", &blobLength, &srcList);

  /* set the class of the head of the list */
  srcList->class = dest;
  ATtablePut(mapClass, RVTermToTerm(srcList->atom), destListTerm);

  /* for each each element in srcList, set its class to destClass */
  for (prev = ptr = srcList->next; ptr != srcList; prev = ptr, ptr = ptr->next)
  {
    ptr->class = dest;
    ATtablePut(mapClass, RVTermToTerm(ptr->atom), destListTerm);
  }
  prev->next = destList->next;
  destList->next = srcList;
}

/* Returns the class of interest: propositions that do not appear in a theory together with non-propositional atoms. */
static RVTermList resultClass(void)
{
  ATermList  classPtr;
  RVTermList result;
  ATerm     nullValue;

  result = makeRVTermListEmpty();
  nullValue = ATtableGet(mapClass, RVTermToTerm(nullClass));
  for (classPtr = ATtableKeys(mapClass); ATisEmpty(classPtr) == ATfalse; classPtr = ATgetNext(classPtr))
  {
    ATerm key = ATgetFirst(classPtr);
    if (ATtableGet(mapClass, key) != nullValue)
    {
      result = makeRVTermListMulti(RVTermFromTerm(key), result);
    }
  }
  return result;
}


RVTermList THEORYgetRemovablePropositions(RVTermList myTheory)
{
  RVTermList axiomPtr;
  RVTerm     axiom;
  RVTermList result;

  allocClass();
  for (axiomPtr = myTheory; isRVTermListEmpty(axiomPtr) == ATfalse; axiomPtr = getRVTermListRest(axiomPtr))
  {
    RVTermList atoms;

    axiom = getRVTermListFirst(axiomPtr);
    atoms = RVTgetFormulaAtomList(axiom);

    if (isRVTermListEmpty(atoms) == ATfalse)
    {
      RVTerm     firstAtom;
      RVTermList otherAtoms;
      RVTerm     myClass;
      RVTermList atomPtr;
      RVTerm     atom;

      firstAtom = getRVTermListFirst(atoms);
      otherAtoms = getRVTermListRest(atoms);

      if (!hasClass(firstAtom))
      {
	if (isRVTermId(firstAtom) == ATtrue)
        {
	  setClass(firstAtom, firstAtom);
	}
	else
        {
	  setClass(firstAtom, nullClass);
        }
      }
      myClass = getClass(firstAtom);
      for (atomPtr = otherAtoms; isRVTermListEmpty(atomPtr) == ATfalse; atomPtr = getRVTermListRest(atomPtr))
      {
	atom = getRVTermListFirst(atomPtr);
	if (isRVTermId(atom) == ATfalse)
	{
	  changeClass(myClass, nullClass);
	  myClass = nullClass;
	}
	if (hasClass(atom))
        {
	  changeClass(getClass(atom), myClass);
	}
	else
	{
	  setClass(atom, myClass);
	}
      }
    }
  }
  result = resultClass();
  freeClass();
  return result;
}
/* }}}  */

/* }}} */

