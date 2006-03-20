
/* ----------------------------
 * Copyright (c) 2004 - INRETS
 * ----------------------------
 *  Project: 	RLC
 *  Created:	Wed Feb 11 11:32:21 2004
 *  Author: 	Rafael MARCANO
 */

MACHINE
    CrossingArea
    
SETS
    CROSSINGAREA; ZONE
    
VARIABLES
    crossingArea, criticalZone

INVARIANT
    crossingArea <: CROSSINGAREA &
    (card(crossingArea) = 0 or card(crossingArea) = 1) &
    criticalZone : crossingArea --> ZONE

   
INITIALISATION
    crossingArea,criticalZone := {},{}

OPERATIONS
    obj<--createCrossingArea(valCriticalZone) =
    PRE
	not(CROSSINGAREA - crossingArea = {}) &
	card(crossingArea) = 0 &
	valCriticalZone : ZONE
    THEN
	ANY new WHERE
	    new : CROSSINGAREA - crossingArea
	THEN
	    crossingArea := crossingArea \/ {new} ||
	    criticalZone(new) := valCriticalZone ||
	    obj := new
	END
    END;

    rmvCrossingArea(obj) =
    PRE
	obj <: crossingArea &
	card(crossingArea-obj)=0
    THEN
	crossingArea := crossingArea - obj ||
	criticalZone := obj <<| criticalZone
    END
        
END
    
