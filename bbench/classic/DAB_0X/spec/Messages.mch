/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Defines the set of messages used by the cash dispenser
 *          machine
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/




  /* enumerated set that contains the messages of the DAB */
MACHINE
        Messages

SETS
  /* messages Solde_insuffisant and Credit_insuffisant are not used */
        MESSAGE =
        {        Vide , En_panne , Veuillez_patienter , Entrez_votre_carte ,
                Entrez_votre_code , Nouvel_essai , Dernier_essai ,
                Entrez_somme , Prenez_vos_billets , Carte_perimee ,
                Carte_epuisee , Carte_invalide , Carte_interdite ,
                Caisse_insuffisante , Solde_insuffisant ,
                Credit_insuffisant , Billets_confisques ,
                Retirez_votre_carte , Code_invalide , Carte_confisquee ,
                Merci_de_votre_visite }

END
