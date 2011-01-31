/* -----------------------------------------------
   (c) Projet NaBLa - Fevrier 2001
   Types de données classiques
   Pile - C.Attiogbe
   Version  GENERIQUE
-------------------------------------------------*/
MACHINE PileGen
SETS    PILE     /* toutes les piles imaginables */
CONSTANTS
       XX        /* ensemble abstrait pour les element de la pile */
ABSTRACT_CONSTANTS
        pvide, top_p, pop_p, push
        /* pilevide, tete, enlevertete, ajouterelt */
PROPERTIES
        pvide : PILE
&       top_p : PILE +-> XX
&       pop_p : PILE +-> PILE
&       push : XX * PILE --> PILE
/* puis les proprietes de pop_p, push */
&       !(elt, pp).(elt : XX & pp : PILE =>
          top_p(push(elt,pp))=elt)
&       !(elt, pp).(elt : XX & pp : PILE =>
          pop_p(push(elt, pp)) = pp)
/*      +++ axiomes         */

/* maintenant la machine à la B :etat + operation */
VARIABLES 
        pile      /* un etat : une pile */
INVARIANT
        pile : PILE
INITIALISATION
        pile := pvide
OPERATIONS
res <--	top_o = 
	PRE pile /= pvide
	THEN
	   res := top_p(pile)
	END
;
        PUSH(elt) =  /* ajouter elt à la pile */
        PRE  elt : XX
        THEN
             pile := push(elt, pile)
        END
;
res <-- pop_o =       /* retirer elt de la pile */
        PRE pile /= pvide
        THEN
           res := top_p(pile) 
        || pile := pop_p(pile)
        END
END
/* ------------------------------------------ */
