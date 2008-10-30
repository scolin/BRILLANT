/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Entry point of the project.
 *          Modelizes the cash dispenser machine functioning
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/




MACHINE
        Main

INCLUDES
        Etat














         /*? invariant sur le nombre de billets ?*/

         /*? respect de l'invariant de Controleur ?*/
                                                                                       /*? E01 ?*/ /*? E02 ?*/
                                                                                      /*? E01 ?*/ /*? E02 ?*/


ABSTRACT_VARIABLES
        caisse , corbeille , retraits , avance ,    /*? to manage the bills ?*/
        etat_dab , panne_dab                       /*? to manage the DAB state ?*/

INVARIANT
        caisse : NAT & corbeille : NAT & retraits : NAT & avance : NAT & etat_dab : ETAT_DAB & panne_dab : BOOL & caisse + corbeille + retraits = avance & ( ( panne_dab = TRUE or caisse < 900 ) <=> ( etat_dab = Hors_service ) )

INITIALISATION
        caisse    := 0
||        corbeille := 0
||        retraits  := 0
||        avance    := 0
||        etat_dab  := Hors_service
||        panne_dab := FALSE

OPERATIONS
  /*
   * the evolution of the variables is defined more sharply in the implementation
   */
        main =
        BEGIN
                caisse , corbeille , retraits , avance , etat_dab , panne_dab : ( caisse : NAT & corbeille : NAT & retraits : NAT & avance : NAT & etat_dab : ETAT_DAB & panne_dab : BOOL & caisse + corbeille + retraits = avance & ( ( panne_dab = TRUE or caisse < 900 ) <=> ( etat_dab = Hors_service ) ) )
        END

END
