/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Defines constants for temporal constraints
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/



MACHINE
        Horloge

CONCRETE_CONSTANTS
        DATE
,        D_min
,        D_max


PROPERTIES
        D_min : NAT
&        D_max : NAT
&        D_min < D_max
&        DATE = D_min .. D_max


END
