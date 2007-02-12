
/* ----------------------------
 * Copyright (c) 2004 - INRETS
 * ----------------------------
 *  Project: 	RLC
 *  Created:	Wed Feb 11 11:32:21 2004
 *  Author: 	Rafael MARCANO
 */

MACHINE
    RoadUser
    
USES
    LCUser
 
VARIABLES
    roadUser, rType

INVARIANT
    roadUser <: lcUser &
    rType : roadUser --> INTEGER
       
INITIALISATION
    roadUser,rType := {},{}

OPERATIONS
    setRType(ph,newRType) =
    PRE
	ph : roadUser &
	newRType : INTEGER
    THEN
	rType := rType <+ {ph|->newRType}
    END;

    addRoadUser(new,valRType) =
    PRE 
	new : LCUSER - lcUser &
	not(LCUSER - lcUser = {}) &
	valRType : INTEGER
    THEN
	roadUser := roadUser \/ {new} ||
	rType(new) := valRType
    END;
    
    supRoadUser(obj) =
    PRE obj <: roadUser
    THEN
	roadUser := roadUser - obj ||
	rType := obj <<| rType
    END

END
