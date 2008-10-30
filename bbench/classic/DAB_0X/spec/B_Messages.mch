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
        /* general information screen of the dab */
        B_Messages

SEES
        Messages

CONCRETE_VARIABLES
        /*?
	 * message currently displayed
	 ?*/
        b_msg_aff

INVARIANT
        b_msg_aff : MESSAGE

INITIALISATION
        b_msg_aff := Vide        /* initial state of the GUI */

OPERATIONS

 /*?
  * display the message. We do not deal with failures.
  ?*/
b_afficher ( msg ) =
        PRE
                msg : MESSAGE
        THEN
                b_msg_aff := msg
        END

END
