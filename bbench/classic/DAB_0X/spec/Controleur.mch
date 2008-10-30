/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Modelizes the automaton
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/





MACHINE
        Controleur

SEES
        Etat

ABSTRACT_VARIABLES
        courant ,       /*? current state of the automaton ?*/
        precedent ,       /*? previous state of the automaton ?*/
        resultat ,       /*? transition between the current and previous states ?*/
        etat_dab ,       /*? functioning state depending on the following variables: ?*/
        panne_dab ,       /*? TRUE if there is something wrong with an element ?*/
        caisse_vde        /*? TRUE if there is not enough cash in the cash register ?*/

INVARIANT
        etat_dab   : ETAT_DAB
&        courant    : ETAT_AUTOMATE
&        precedent  : ETAT_AUTOMATE
&        resultat   : STATUT
&        panne_dab  : BOOL
&        caisse_vde : BOOL
&        ( ( panne_dab = TRUE or caisse_vde = TRUE ) <=> ( etat_dab = Hors_service ) )
 /*?
  * usefull to know the previous state, if the current state of the automaton is
  * Traitement_code, Restitution_carte or Confiscation_carte.
  ?*/
&        ( courant = Traitement_code & etat_dab = En_service =>
                precedent : { Traitement_code , Traitement_carte }
         &      ( precedent = Traitement_code => resultat : { Nouvel , Dernier } )
         &      ( precedent = Traitement_carte => resultat = Valide ) )
&        ( courant = Restitution_carte & etat_dab = En_service =>
                precedent : { Traitement_carte , Traitement_code ,
                                Traitement_somme , Distribution_billets }
         &      ( precedent = Traitement_carte => resultat : { Perimee , Epuisee , Illisible , Invalide } )
         &      ( precedent = Traitement_code => resultat : { Hors_delai , Incident } )
         &      ( precedent = Traitement_somme => resultat : { Invalide , Hors_delai , Incident } )
         &      ( precedent = Distribution_billets => resultat : { Valide , Hors_delai , Incident } ) )
&        ( courant = Confiscation_carte & etat_dab = En_service =>
                precedent : { Traitement_carte , Traitement_code , Restitution_carte }
         &      ( precedent = Traitement_carte => resultat = Interdite )
         &      ( precedent = Traitement_code => resultat = Invalide )
         &      ( precedent = Restitution_carte => resultat : { Incident , Hors_delai } ) )


INITIALISATION
        etat_dab   := Hors_service
||        courant    := Veille
||        precedent  := Veille
||        resultat   := Incident
||        panne_dab  := FALSE
||        caisse_vde := TRUE

OPERATIONS

 /*?
  * dab is initialized in sleep mode
  * result is Hors_delai, because the dab is waiting for a customer
  ?*/
initialiser_etat =
        BEGIN
                etat_dab   := En_service
        ||        courant    := Veille
        ||        precedent  := Veille
        ||        resultat   := Hors_delai
        ||        panne_dab  := FALSE
        ||        caisse_vde := FALSE
        END
;
 /*?
  * reading operation
  ?*/
etat <-- etat_distributeur =
        BEGIN
                etat := etat_dab
        END
;
 /*?
  * reading operation
  ?*/
eta_cour , eta_prec , rslt_prec <-- etat_automate =
        BEGIN
                eta_cour  := courant
        ||        eta_prec  := precedent
        ||        rslt_prec := resultat
        END
;
 /*?
  * this shut down is due to an incident
  * something wrong with an element ( tst_dab = TRUE )
  * or not enough cash in the cash register ( cse_vde = TRUE )
  ?*/
mettre_hs ( tst_dab , cse_vde ) =
         PRE
                tst_dab : BOOL
         &        cse_vde : BOOL
         &        ( tst_dab = TRUE or cse_vde = TRUE )
        THEN
                etat_dab   := Hors_service
        ||        panne_dab  := tst_dab
        ||        caisse_vde := cse_vde
        END
;

  /*?
   * The dab is set to automaton sleep mode
   * The dab has first to be disabled because the automaton is interrupted;
   * to enable the dab, it has first to be initialized.
   ?*/
mettre_en_veille =
        PRE
                etat_dab = Hors_service
        THEN
                courant          := Veille
        ||        precedent := courant
        END
;
  /*?
   * definition of the automaton
   * the new state depends on the current state and on the rslt parameter,
   * that characterizes an event or a result
   * the dab must be running
   ?*/
determiner_nouvel_etat ( rslt ) =
        PRE
                etat_dab = En_service
                /* respect de l'invariant : etat_dab = En_service => : */
        &        panne_dab = FALSE
        &        caisse_vde = FALSE
        &        rslt : STATUT
        &        ( courant = Traitement_carte =>
                        rslt : { Valide , Invalide , Illisible , Perimee , Interdite , Incident , Epuisee } )
        &        ( courant = Traitement_code =>
                        rslt : { Valide , Invalide , Nouvel , Dernier , Hors_delai , Incident } )
        &        ( courant = Traitement_somme =>
                        rslt : { Valide , Invalide , Hors_delai , Incident } )
        &        ( courant : { Distribution_billets , Restitution_carte , Veille } =>
                        rslt : { Valide , Hors_delai , Incident } )
        &        ( courant = Confiscation_carte =>
                        rslt : { Valide , Invalide } )
        THEN
                ANY etat WHERE
                        etat : ETAT_AUTOMATE
                &        ( courant = Veille =>
                                ( rslt = Valide    => etat = Traitement_carte )         /*? E14 ?*/ /*? E07 ?*/
                         &        ( rslt = Hors_delai => etat = Veille )                 /*? E06 ?*/
                         &        ( rslt = Incident  => etat = Veille ) )
                &        ( courant = Traitement_carte =>
                                ( rslt = Valide    => etat = Traitement_code )         /*? E40 ?*/
                         &        ( rslt = Invalide  => etat = Restitution_carte )          /*? E46 ?*/
                         &        ( rslt = Illisible => etat = Restitution_carte )          /*? E47 ?*/
                         &        ( rslt = Interdite => etat = Confiscation_carte )  /*? E50 ?*/
                         &        ( rslt = Perimee   => etat = Restitution_carte )          /*? E45 ?*/
                         &        ( rslt = Incident  => etat = Veille )
                         &      ( rslt = Epuisee => etat = Restitution_carte ) )          /*? E49 ?*/
                &        ( courant = Traitement_code =>
                                ( rslt = Valide    => etat = Traitement_somme )           /*? E41 ?*/
                         &        ( rslt = Invalide  => etat = Confiscation_carte )  /*? E43 ?*/ /*? E51 ?*/
                         &        ( rslt = Nouvel    => etat = Traitement_code )         /*? E44 ?*/
                         &        ( rslt = Dernier   => etat = Traitement_code )            /*? E44 ?*/
                         &        ( rslt = Hors_delai => etat = Restitution_carte )
                         &        ( rslt = Incident  => etat = Restitution_carte ) ) /*? E48 ?*/
                &        ( courant = Traitement_somme =>
                                ( rslt = Valide    => etat = Distribution_billets ) /*? E42 ?*/
                         &        ( rslt = Invalide  => etat = Restitution_carte )
                         &        ( rslt = Hors_delai => etat = Restitution_carte )
                         &        ( rslt = Incident  => etat = Restitution_carte ) ) /*? E48 ?*/
                &        ( courant = Distribution_billets =>
                                                      etat = Restitution_carte )          /*? E48 ?*/
                &        ( courant = Restitution_carte =>
                                ( rslt = Valide    => etat = Veille )                  /*? E08 ?*/
                         &        ( rslt = Hors_delai => etat = Confiscation_carte ) /*? E52 ?*/
                         &        ( rslt = Incident  => etat = Confiscation_carte ) )
                &        ( courant = Confiscation_carte =>
                                                      etat = Veille )                   /*? E08 ?*/
                THEN
                        courant   := etat
                ||        precedent := courant
                ||        resultat  := rslt
                END
        END

END
