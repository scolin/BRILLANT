/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Basic Machine
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/



MACHINE
        B_Clavier_somme

CONCRETE_VARIABLES
        /*?
	 * b_etat_cls: equals TRUE if the keyboard is opened
	 ?*/
        b_etat_cls

INVARIANT
        b_etat_cls : BOOL

INITIALISATION
        b_etat_cls := FALSE        /* deals with the GUI */

OPERATIONS


 /*?
  * operation de lecture
  ?*/
ecs <-- b_lire_etat_cls =
        BEGIN
                ecs := b_etat_cls
        END
;

 /*?
  * close the input code keyboard.
  * Usefull to set up a deadline to enter the code
  ?*/
b_desactiver_clavier_somme =
        PRE
                b_etat_cls = TRUE
        THEN
                b_etat_cls := FALSE
        END
;

 /*?
  * keyboard test: tst_cls equals TRUE if an error occurs
  ?*/
tst_cls <-- b_tester_clavier_somme =
        BEGIN
                tst_cls :: BOOL                                                           /*? E24 ?*/
        END
;

 /*?
  * open the keyboard and reset it for the next sum input
  * maxsom is the maximum sum allowed to withdraw
  ?*/
b_demander_somme ( maxsom ) =
        PRE
                b_etat_cls = FALSE
        &        maxsom : 100 .. 900
        THEN
                b_etat_cls := TRUE
        END
;

 /*?
  * val indicates whether a sum (between 100 and 900) is entered,
  * if val = TRUE, somme equals this sum.
  * Operation not delayed
  * The keyboard is not disabled.
  ?*/
val , somme <-- b_somme_saisie =
        PRE
                b_etat_cls = TRUE
        THEN
                ANY rsl , som
                WHERE
                        rsl : BOOL
                &        som : NAT        /* significatif si rsl = TRUE */
                &        ( rsl = TRUE => som : 100 .. 900 )
                THEN
                        somme := som                                                   /*? E32 ?*/
                ||        val   := rsl
                END
        END

END
