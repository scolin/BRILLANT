
/* ----------------------------
 * Copyright (c) 2004 - INRETS
 * ----------------------------
 *  Project: 	RLC
 *  Created:	Wed Feb 11 11:32:21 2004
 *  Author: 	Rafael MARCANO
 */
    
MACHINE RLControlSystem
    
INCLUDES LCUser, RoadUser, PhysicalTrain, CrossingArea

VARIABLES
    roadUser_crossingArea, physicalTrain_crossingArea
    
INVARIANT
    lcUser = physicalTrain \/ roadUser &
    physicalTrain /\ roadUser = {} &
    roadUser_crossingArea : roadUser +-> crossingArea &
    physicalTrain_crossingArea : physicalTrain +-> crossingArea &
    physicalTrain_crossingArea~ : crossingArea +-> physicalTrain &

  
    !(obj,obj1).((obj:crossingArea & isCrossing(physicalTrain_crossingArea~(obj))=TRUE &
		  obj1:roadUser & obj=roadUser_crossingArea(obj1))
		 => isCrossing(obj1)=FALSE)
     &
    
    !obj.(obj:crossingArea & obj:ran(physicalTrain_crossingArea)
	  => roadUser_crossingArea~[{obj}]={})
  
        
INITIALISATION
    roadUser_crossingArea,physicalTrain_crossingArea := {},{}
    
OPERATIONS

    newCrossingAreaRoadUser(valCr, valRo) =
    PRE
	valCr : crossingArea &
	valRo : roadUser &
	isCrossing(valRo) = FALSE &
	isCrossing(physicalTrain_crossingArea~(valCr))=FALSE &
	valRo|->valCr /: roadUser_crossingArea &
	valRo /: dom(roadUser_crossingArea) &
	valCr /: ran(roadUser_crossingArea)
    THEN
	roadUser_crossingArea := roadUser_crossingArea <+ {valRo|->valCr}
    END;

    newCrossingAreaPhysicalTrain(valCr, valPh) =
    PRE
	valCr : crossingArea &
	valPh : physicalTrain &
	isCrossing(valPh) = FALSE &
	valPh|->valCr /: physicalTrain_crossingArea &
	valPh /: dom(physicalTrain_crossingArea) &
	valCr /: ran(physicalTrain_crossingArea)
    THEN
	physicalTrain_crossingArea := physicalTrain_crossingArea <+ {valPh|->valCr}
    END/*;    
        
    obj<--createRoadUser(valRType) =
    PRE
	not(LCUSER - lcUser = {}) &
	valRType : INTEGER
    THEN
	ANY new WHERE
	    new : LCUSER - lcUser &
	    new /: ran(roadUser_crossingArea) &
	    new /: ran(physicalTrain_crossingArea) &
	    new /: dom(isCrossing) &
	    new /: lcUser
	THEN
	    addRoadUser(new,valRType) ||
	    addLcUser(new) ||
	    obj := new
	END
    END;
    
    destroyRoadUser(obj) =
    PRE
	obj <: roadUser &
	obj <: lcUser	
    THEN
	supRoadUser(obj) ||
	supLcUser(obj) ||
	roadUser_crossingArea := roadUser_crossingArea |>> obj
    END;

    obj<--createPhysicalTrain(valSpeed,valDistance) =
    PRE
	not(LCUSER - lcUser = {}) &
	valSpeed : INTEGER &
	valDistance : INTEGER
    THEN
	ANY new WHERE
	    new : LCUSER - lcUser
	THEN
	    addPhysicalTrain(new,valSpeed,valDistance) ||
	    addLcUser(new) ||
	    obj := new
	END
    END;
    
    destroyPhysicalTrain(obj) =
    PRE
	obj <: physicalTrain &
	obj <: lcUser	
    THEN
	supPhysicalTrain(obj) ||
	supLcUser(obj) ||
	physicalTrain_crossingArea := physicalTrain_crossingArea |>> obj
    END
    */
END
