/* Support functions need by miscellaneous BDD routines */


#include "bddint.h"


void
#if defined(__STDC__)
bdd_mark_shared_nodes(bdd_manager bddm, bdd f)
#else
bdd_mark_shared_nodes(bddm, f)
     bdd_manager bddm;
     bdd f;
#endif
{
  BDD_SETUP(f);
  f=BDD_OUTPOS(f);
  if (BDD_IS_CONST(f) || bdd_type_aux(bddm, f) == BDD_TYPE_POSVAR)
    return;
  if (BDD_MARK(f))
    {
      if (BDD_MARK(f) == 1)
	BDD_MARK(f)=2;
      return;
    }
  BDD_MARK(f)=1;
  bdd_mark_shared_nodes(bddm, BDD_THEN(f));
  bdd_mark_shared_nodes(bddm, BDD_ELSE(f));
}


void
#if defined(__STDC__)
bdd_number_shared_nodes(bdd_manager bddm, bdd f, hash_table h, long *next)
#else
bdd_number_shared_nodes(bddm, f, h, next)
     bdd_manager bddm;
     bdd f;
     hash_table h;
     long *next;
#endif
{
  BDD_SETUP(f);
  if (BDD_IS_CONST(f) || ((1 << bdd_type_aux(bddm, f)) & ((1 << BDD_TYPE_POSVAR) | (1 << BDD_TYPE_NEGVAR))))
    return;
  if (BDD_MARK(f) == 0)
    return;
  if (BDD_MARK(f) == 2)
    {
      bdd_insert_in_hash_table(h, f, (pointer)next);
      ++*next;
    }
  BDD_MARK(f)=0;
  bdd_number_shared_nodes(bddm, BDD_THEN(f), h, next);
  bdd_number_shared_nodes(bddm, BDD_ELSE(f), h, next);
}


void
#if defined(__STDC__)
bdd_terminal_id(bdd_manager bddm, bdd f, void (*terminal_id_fn)(bdd_manager, INT_PTR, INT_PTR, pointer, FILE *), pointer env, FILE * fp)
#else
bdd_terminal_id(bddm, f, terminal_id_fn, env, fp)
     bdd_manager bddm;
     bdd f;
     void (*terminal_id_fn)();
     pointer env;
     FILE * fp;
#endif
{
  INT_PTR v1, v2;
#ifndef DEBUG
  printf("--bdd_terminal_id--");
#endif
  mtbdd_terminal_value_aux(bddm, f, &v1, &v2);
  if (f == BDD_ONE(bddm))
    fputc('1',fp);
  else if (f == BDD_ZERO(bddm))
    fputc('0',fp);
  else if (terminal_id_fn)
    (*terminal_id_fn)(bddm, v1, v2, env, fp);
  else
    fprintf(fp, "terminal %li %li", v1, v2);
}


void
#if defined(__STDC__)
bdd_var_name(bdd_manager bddm, bdd v, void(*var_naming_fn)(bdd_manager, bdd, pointer, FILE *), pointer env, FILE * fp)
#else
bdd_var_name(bddm, v, var_naming_fn, env, fp)
     bdd_manager bddm;
     bdd v;
     void (*var_naming_fn)();
     pointer env;
     FILE * fp;
#endif
{
  if (var_naming_fn)
    {
      (*var_naming_fn)(bddm, v, env, fp);
    }
  else
    {
      BDD_SETUP(v);
      fprintf(fp, "var.%d", BDD_INDEXINDEX(v));
    }
}


void
#if defined(__STDC__)
mtbdd_terminal_value_aux(bdd_manager bddm, bdd f, INT_PTR *value1, INT_PTR *value2)
#else
mtbdd_terminal_value_aux(bddm, f, value1, value2)
     bdd_manager bddm;
     bdd f;
     INT_PTR *value1;
     INT_PTR *value2;
#endif
{
  BDD_SETUP(f);
  if (BDD_IS_OUTPOS(f))
    {
      *value1=BDD_DATA0(f);
      *value2=BDD_DATA1(f);
    }
  else
    (*bddm->transform_fn)(bddm, BDD_DATA0(f), BDD_DATA1(f), value1, value2, bddm->transform_env);
}
