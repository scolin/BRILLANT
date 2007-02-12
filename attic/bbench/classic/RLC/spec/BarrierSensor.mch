/* ----------------------------
 * Copyright (c) 2004 - INRETS
 * ----------------------------
 *  Project: 	RLC
 *  Created:	Wed Feb 11 11:32:21 2004
 *  Author: 	Rafael MARCANO 
 */
MACHINE BarrierSensor

SETS bSENSOR; bSTATE={Opened,Closed,Opening,Closing,SensorFailure}

VARIABLES
    bSensor, bStatus
INVARIANT
    bSensor <: bSENSOR &
    bStatus : bSensor --> bSTATE
INITIALISATION
    bSensor,bStatus := {},{}
OPERATIONS

    getBStatus = BEGIN skip END;
        
    obj<--createBSensor =
    PRE
	bSensor/=bSENSOR
    THEN
	ANY new WHERE new:bSENSOR-bSensor	THEN
	    bSensor := bSensor \/ {new} ||
	    bStatus := bStatus \/ {new|->Opened} ||
	    obj:=new
	END
    END;
    
    supBSensor(obj) =
    PRE
	obj <: bSensor
    THEN
	bSensor := bSensor - obj ||
	bStatus := obj <<| bStatus
    END
END
    