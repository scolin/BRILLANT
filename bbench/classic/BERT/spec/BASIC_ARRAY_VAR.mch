MACHINE
  /*----------------------------------------------------------------------**
  ATTENTION : ne jamais valuer INDEX par un ensemble contenant des nombres
  strictement negatifs! Cas sans protection dans la version actuelle.
  **----------------------------------------------------------------------*/
  BASIC_ARRAY_VAR ( INDEX , VALUE )

ABSTRACT_VARIABLES
  arr_vrb

INVARIANT
  /*----------------------------------------------------------------------**
  arr_vrb est une fonction totale de INDEX vers VALUE, pour representer un
  tableau de memoire ou chaque case a une valeur definie.   
  **----------------------------------------------------------------------*/
  arr_vrb : INDEX --> VALUE

INITIALISATION
  arr_vrb :: INDEX --> VALUE

OPERATIONS

  vv <-- VAL_ARRAY ( ii ) = PRE
    ii : INDEX
  THEN
    vv := arr_vrb ( ii )
  END ;

  STR_ARRAY ( ii , vv ) = PRE
    ii : INDEX &
    vv : VALUE
  THEN
    arr_vrb ( ii ) := vv
  END

END
