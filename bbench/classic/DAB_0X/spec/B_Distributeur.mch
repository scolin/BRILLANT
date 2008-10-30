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
        /* Automatic Cash Dispenser machine */
        B_Distributeur

ABSTRACT_VARIABLES
        b_caisse        /*? sum contained in the cash register ?*/
,        b_corbeille        /*? sum contained in the basket ?*/
,        b_presentoir        /*? sum given by the machine ?*/

INVARIANT
        b_caisse     : NATURAL
&        b_corbeille  : NATURAL
&        b_presentoir : NATURAL

INITIALISATION
        b_caisse , b_corbeille , b_presentoir := 0 , 0 , 0

OPERATIONS

 /*?
  * the cash register gets un certain sum avnc of bille,
  * the basket is emptied.
  ?*/
b_initialiser_distributeur ( avnc ) =
        PRE
                avnc : NAT
        THEN
                b_caisse     := avnc
||                b_corbeille  := 0        /* the banker always empties the basket */
||                b_presentoir := 0
        END
;

 /*?
  * return TRUE if an error occurs.
  ?*/
tst_dst <-- b_tester_distributeur =
        BEGIN
                tst_dst :: BOOL                                                            /*? E24 ?*/
        END
;

 /*?
  * Put out of the machine bills worth for sld.
  * The cash register must contain enough bills.
  ?*/
b_distribuer_billets ( sld ) =
        PRE
                sld : NAT
        &        sld <= b_caisse
        THEN
                b_caisse := b_caisse - sld                                             /*? E22 ?*/
||                b_presentoir := sld                                                   /*? E21 ?*/
          END
;

 /*?
  * return TRUE if the bills are no longer offered
  ?*/
rslt <-- b_retrait_billets =
        CHOICE
                b_presentoir := 0
        ||        rslt             := TRUE                                                      /*? E36 ?*/
        OR
                rslt             := FALSE
        END
;

 /*?
  * The bills are withdrawn from the machine and thrown into the basket
  ?*/
b_jeter_billets =
        PRE
                b_presentoir /= 0
        THEN
                b_presentoir := 0
        ||        b_corbeille  := b_corbeille + b_presentoir                           /*? E23 ?*/
        END


END
