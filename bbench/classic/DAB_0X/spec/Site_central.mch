/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Modelizes the entity responsable for the recognition,
 *          authorization and balnce the account for each card
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/



MACHINE
        Site_central

SEES
        Etat , Carte

ABSTRACT_VARIABLES
        clients                /*? known cards set ?*/
,        comptes                /*? balance of known cards ?*/
,        interdits        /*? forbidden cards set (those cards are therefore known) ?*/

INVARIANT
        clients          : POW ( CARTE - { K0 , HS } )
&        comptes          : clients --> NAT
&        interdits : POW ( clients )

INITIALISATION

        ANY cl , co , in WHERE
                cl : POW ( CARTE - { K0 , HS } )
        &        co : cl --> NAT
        &         in : POW ( cl )
        THEN
                clients , comptes , interdits := cl , co , in
        END

OPERATIONS

 /*?
  * debit the account of card crt, with the amount som
  * the account must have enough money
  ?*/
debiter_compte ( crt , som ) =
        PRE
                 crt : CARTE
        &        crt : clients
        &        som : NAT
        &        som <= comptes ( crt )
        THEN
                comptes ( crt ) := comptes ( crt ) - som
        END
;
 /*?
  * recognition, authorization and balance of the account (sld_crt) associated with
  * card crt
  * crt_aut equals Invalide if the card is identified and sld_crt is not significant
  * crt_aut equals Interdite if the card is identified but forbidden, Valide otherwise.
  ?*/
crt_aut , sld_crt <-- carte_autorisee ( crt ) =
        PRE
                crt : CARTE
        THEN
                ANY ctrl , sld WHERE
                        ctrl : { Valide , Invalide , Interdite }
                &        sld  : NAT
                &        ( crt : clients - interdits <=> ( ctrl = Valide ) )
                &        ( crt : interdits <=> ( ctrl = Interdite ) )
                &        ( crt /: clients <=> ( ctrl = Invalide ) )
                &        ( crt : clients => ( sld = comptes ( crt ) ) )
                THEN
                        crt_aut := ctrl
                ||        sld_crt := sld
                END
        END

END
