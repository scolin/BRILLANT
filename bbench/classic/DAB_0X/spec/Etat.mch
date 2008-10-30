/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Modelizes state for the dab and the  automaton
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/


MACHINE
        Etat

SETS
  /*? set of states of the dab ?*/
        ETAT_DAB =
        {        Hors_service , En_service }
;
  /*? set of states of the automaton ?*/
        ETAT_AUTOMATE =
        {        Traitement_carte , Traitement_code ,
                Traitement_somme , Distribution_billets ,
                Restitution_carte , Confiscation_carte ,
                Veille }
;
  /*? set of transitions of the automaton ?*/
        STATUT =
        {        Valide , Invalide , Illisible , Interdite , Perimee , Epuisee ,
                Nouvel , Dernier , Hors_delai , Incident }


END
