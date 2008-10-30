/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Modelizes the cash register
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/



MACHINE
        Distributeur

SEES
        Etat

ABSTRACT_VARIABLES
        caisse                        /*? cash register balance ?*/
,       corbeille                /*? basket balance ?*/
,       somme_distribuee        /*? sum asked by the custumer ?*/

INVARIANT
        caisse                 : NAT
&        corbeille         : NATURAL
&        somme_distribuee : NATURAL


INITIALISATION
        caisse                 := 0
||        corbeille         := 0
||        somme_distribuee := 0

OPERATIONS

/*?
 * filling of the dab by the banker
 ?*/
initialiser_distrib_mecanique ( avnc ) =
        PRE
                avnc : NAT
        THEN
                caisse                 := avnc
        ||        corbeille         := 0
        ||        somme_distribuee := 0
        END
;
 /*?
  * returns TRUE if there is something wrong
  ?*/
tst_dst <-- tester_distributeur =
        BEGIN
                tst_dst :: BOOL
        END
;
 /*?
  * returns TRUE if there is not enough cash in the cash register
  ?*/
cse_vde <-- tester_caisse_vide =
        BEGIN
                cse_vde := bool ( caisse < 900 )
        END
;
 /*?
  * updates variables somme_distribuee and caisse
  * depending on parameter sld (sum to be given away)
  ?*/
distribuer_billets ( sld ) =
        PRE
                sld : NAT
        &        sld <= caisse
        THEN
                caisse := caisse - sld
        ||        somme_distribuee := sld                                                   /*? E09 ?*/
        END
;

  /*?
   * read operation
   ?*/
sld <-- solde_caisse =
        BEGIN
                sld := caisse
        END
;
 /*?
  * check whether or not the bills are taken away (rslt=Valide if true, rslt=Hors_delai else)
  * somme_retiree indicates that the sum has been taken away, if rslt=Incident
  * Operation with delay
  ?*/
rslt , somme_retiree <-- retrait_billets =
        PRE
                somme_distribuee /= 0
        THEN
                ANY somme , ctr
                WHERE
                        somme : { 0 , somme_distribuee }
                &        ctr : { Valide , Hors_delai , Incident }
                &        ( ctr = Valide => somme = 0 )
                &        ( ctr = Hors_delai => somme = somme_distribuee )
                THEN
                        somme_distribuee := somme
                ||        rslt                 := ctr
                ||        somme_retiree         := bool ( somme = 0 )
                END
        END
;
 /*? the bills to distribute are thrown in the basket ?*/
crediter_corbeille =
        PRE
                somme_distribuee /= 0
        THEN
                corbeille := corbeille + somme_distribuee
        ||        somme_distribuee := 0
        END

END
