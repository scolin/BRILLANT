
/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Modelizes the set of cards
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/


MACHINE
        Carte

SETS
        /*? set of existant cards ?*/
        CARTE

CONCRETE_CONSTANTS
        /*?
	 * K0 indicates that the card reader is empty (null card)
	 * HS is usefull when a failure occurs; il is used to lock the card reader
	 * althought the reader is empty (respect of the invariant)
	 ?*/
        K0 , HS

PROPERTIES
        K0 : CARTE
&        HS : CARTE
&        K0 /= HS

END
