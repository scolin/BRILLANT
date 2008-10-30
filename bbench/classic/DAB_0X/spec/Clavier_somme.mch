/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Modelizes the keyboard for the sum requested by custumers
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/



MACHINE
        Clavier_somme

SEES
        Etat

ABSTRACT_VARIABLES
        somme                /*? sum entered by the customer ?*/
,       etat_cls        /*? fonctionning state of the keyboard ?*/
,       somme_maximum        /*? maximum withdraw amount for a customer ?*/

INVARIANT
        somme              : 100 .. 900
&        etat_cls      : BOOL
&        somme_maximum : 100 .. 900

INITIALISATION
        somme              :: 100 .. 900
||        etat_cls      := FALSE
||        somme_maximum :: 100 .. 900

OPERATIONS

 /*?
  * new customer: sum is set up but not significant
  ?*/
initialiser_clavier_somme =
        BEGIN
                somme :: 100 .. 900
        END
;
 /*?
  * check that the keyboard may be used: no failure
  ?*/
tst_cls <-- tester_clavier_somme =
        BEGIN
                tst_cls :: BOOL
        END
;
 /*?
  * the keyboard is enable, the customer may enter his sum
  * som_max is the result of the maximum amount authorized
  * somme_maximum est set up to som_max
  ?*/
demander_somme ( som_max ) =
        PRE
                som_max : 100 .. 900
        &        etat_cls = FALSE
        THEN
                etat_cls      := TRUE
        ||        somme_maximum := som_max
        END
;
 /*?
  * the keyboard is disable
  ?*/
desactiver_clavier_somme =
        BEGIN
                etat_cls := FALSE
        END
;
 /*?
  * wait for the customer to enter his sum (inferior to somme_maximum),
  * refresh the variable somme
  * return the reading state: Hors_delai if no sum is entered,
  * Incident if a keyboard failure occured, otherwise Valide
  * Delayed operation.
  ?*/
rslt <-- lecture_somme =
        PRE
                etat_cls = TRUE
        THEN
                ANY ctr , som
                WHERE
                        ctr : { Valide , Hors_delai , Incident }
                &        som : 100 .. 900                                   /*? E42 ?*/
                &        ( ctr = Valide => ( som <= somme_maximum ) )       /*? E42 ?*/
                THEN
                        rslt  := ctr
                ||        somme := som
                END
        END
;

 /*?
  * Check that the entered sum is inferior to cse
  * in this case rslt equals Valide, otherwise rslt equaks Invalide
  ?*/
rslt <-- validation_somme ( cse ) =
        PRE
                cse : NAT
        &        etat_cls = FALSE
        THEN
                ANY
                        rsl
                WHERE
                        rsl : { Valide , Invalide }
                 &        ( somme <= cse => rsl = Valide )
                 &  ( somme > cse => rsl = Invalide )
                THEN
                        rslt  := rsl
                END
        END
;
 /*?
  * read operation of the sum asked by the customer
  ?*/
som <-- somme_retrait =
        BEGIN
                som := somme
        END

END
