
/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Modelizes screen informations
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/


MACHINE
        Ecran

SEES
        Etat

INCLUDES
        Messages

ABSTRACT_VARIABLES
        message                /*? message currently displayed ?*/

INVARIANT
        message : MESSAGE

INITIALISATION
        message := Vide

OPERATIONS

 /*?
  * during initialization the screen is empty
  ?*/
initialiser_ecran =
        BEGIN
                message := Vide
        END
;

 /*?
  * The message msg prompts the customer to enter his code;
  * it depends on the previous state of the dab represented by etat and rslt.
  ?*/
msg <-- message_controler_code ( etat , rslt ) =                                       /*? E29 ?*/
        PRE
                etat : { Traitement_carte , Traitement_code }
        &        rslt : STATUT
        &        ( etat = Traitement_code => rslt : { Nouvel , Dernier } )
        &        ( etat = Traitement_carte => rslt = Valide )
        THEN
                ANY n_msg WHERE
                        n_msg : MESSAGE
                &        ( etat = Traitement_carte =>
                                                   n_msg = Entrez_votre_code )
                &        ( etat = Traitement_code =>
                                ( rslt = Nouvel => n_msg = Nouvel_essai )          /*? E54 ?*/
                         &        ( rslt = Dernier => n_msg = Dernier_essai ) )        /*? E54 ?*/
                THEN
                        msg := n_msg
                END
        END
;

 /*?
  * The message msg asks the customer to withdraw his card;
  * previous state of the dab: it may be or may not be accurate
  * etat is the previous state of the dab, rslt is the transition
  * between previous and current state
  ?*/
msg <-- message_restitution_carte ( etat , rslt ) =                                       /*? E33 ?*/
        PRE
                etat : { Traitement_carte , Traitement_code , Traitement_somme , Distribution_billets }
        &        rslt : STATUT
        &        ( etat = Traitement_carte => rslt : { Perimee , Epuisee , Illisible , Invalide } )
        &        ( etat = Traitement_code => rslt : { Hors_delai , Incident } )
        &        ( etat = Traitement_somme => rslt : { Invalide , Hors_delai , Incident } )
        &        ( etat = Distribution_billets => rslt : { Valide , Hors_delai , Incident } )
        THEN
                ANY n_msg WHERE
                        n_msg : MESSAGE
                &        ( etat = Traitement_carte =>
                                ( rslt = Perimee => n_msg = Carte_perimee )
                         &        ( rslt = Epuisee => n_msg = Carte_epuisee )
                         &        ( rslt = Illisible => n_msg = Carte_invalide )
                         &        ( rslt = Invalide => n_msg = Carte_invalide ) )
                &        ( etat = Traitement_code =>
                                ( rslt = Hors_delai => n_msg = Retirez_votre_carte )
                         &      ( rslt = Incident => n_msg = Retirez_votre_carte ) )
                &        ( etat = Traitement_somme =>
                                ( rslt = Invalide => n_msg = Caisse_insuffisante )
                         &      ( rslt = Hors_delai => n_msg = Retirez_votre_carte )
                         &      ( rslt = Incident => n_msg = Retirez_votre_carte ) )
                &        ( etat = Distribution_billets =>
                                ( rslt = Valide  => n_msg = Retirez_votre_carte )
                         &        ( rslt = Hors_delai => n_msg = Billets_confisques ) /*? E37 ?*/
                         &        ( rslt = Incident => n_msg = Retirez_votre_carte )
                         )
                THEN
                        msg := n_msg
                END
        END
;

 /*?
  * message msg informs the customer that his card is confiscated;
  * it depends on the previous state of the dab: it may be or may not be accurate.
  ?*/
msg <-- message_confiscation_carte ( etat , rslt ) =                                      /*? E34 ?*/
        PRE
                etat : ETAT_AUTOMATE
        &        rslt : { Interdite , Incident , Invalide , Hors_delai }
        &        etat : { Traitement_carte , Traitement_code , Restitution_carte }
        THEN
                ANY n_msg WHERE
                        n_msg : MESSAGE
                &        ( etat = Traitement_carte =>
                                 ( rslt = Interdite => n_msg = Carte_interdite ) )
                &        ( etat = Restitution_carte =>
                                 ( rslt = Hors_delai => n_msg = Carte_confisquee )
                         &        ( rslt = Incident  => n_msg = Carte_confisquee ) )
                &        ( etat = Traitement_code =>
                                 ( rslt = Invalide => n_msg = Code_invalide ) )          /*? E54 ?*/
                THEN
                        msg := n_msg
                END
        END
;

 /*?
  * display the message given as a parameter
  ?*/
afficher ( msg ) =
        PRE
                msg : MESSAGE
        THEN
                message := msg
        END
;

 /*?
  * display the message given as a parameter and wait a certain time before continue
  ?*/
afficher_delai ( msg , del ) =
        PRE
                msg : MESSAGE
        &        del : NAT1
        THEN
                message := msg
        END

END
