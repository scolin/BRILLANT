
/* ----------------------------
 * Copyright (c) 2004 - INRETS
 * ----------------------------
 *  Project: 	RLC
 *  Created:	Wed Feb 11 11:32:21 2004
 *  Author: 	Rafael MARCANO
 */

MACHINE
    PhysicalTrain
    
USES
    LCUser
    
VARIABLES
    physicalTrain, speed, distance 
    
INVARIANT
    physicalTrain <: lcUser &
    speed : physicalTrain --> INTEGER &
    distance : physicalTrain --> INTEGER
       
INITIALISATION
    physicalTrain,speed,distance := {},{},{}

OPERATIONS
    setSpeed(ph,newSpeed) =
    PRE
	ph : physicalTrain &
	newSpeed : INTEGER
    THEN
	speed := speed <+ {ph|->newSpeed}
    END;
    
    setDistance(ph,newDistance) =
    PRE
	ph : physicalTrain &
	newDistance : INTEGER
    THEN
	distance := distance <+ {ph|->newDistance}
    END;
    
    addPhysicalTrain(new,valSpeed,valDistance) =
    PRE
	new : LCUSER - lcUser  &
	not(LCUSER - lcUser = {}) &
	valSpeed : INTEGER &
	valDistance :INTEGER
    THEN
	physicalTrain := physicalTrain \/ {new} ||
	speed(new) := valSpeed ||
	distance(new) := valDistance	
    END;
    
    supPhysicalTrain(obj) =
    PRE
	obj <: physicalTrain
    THEN
	physicalTrain := physicalTrain - obj ||
	speed := obj <<| speed ||
	distance := obj <<| distance
    END
    
END
    
