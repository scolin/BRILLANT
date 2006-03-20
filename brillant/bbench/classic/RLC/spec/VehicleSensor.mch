/* ----------------------------
 * Copyright (c) 2004 - INRETS
 * ----------------------------
 *  Project: 	RLC
 *  Created:	Wed Feb 11 11:32:21 2004
 *  Author: 	Rafael MARCANO
 */
MACHINE VehicleSensor

SETS vSENSOR

VARIABLES
    vSensor
INVARIANT
    vSensor <: vSENSOR
INITIALISATION
    vSensor:= {}
OPERATIONS

    getVStatus = BEGIN skip END;
        
    obj<--createBSensor =
    PRE
	vSensor/=vSENSOR
    THEN
	ANY new WHERE new:vSENSOR-vSensor	THEN
	    vSensor :=vSensor \/ {new} ||
	    obj:=new
	END
    END;
    
    supvSensor(obj) =
    PRE
	obj <: vSensor
    THEN
	vSensor := vSensor - obj
    END
END
    
