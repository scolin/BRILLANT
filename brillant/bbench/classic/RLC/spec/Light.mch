/* ----------------------------
 * Copyright (c) 2004 - INRETS
 * ----------------------------
 *  Project: 	RLC
 *  Created:	Wed Feb 11 11:32:21 2004
 *  Author: 	Rafael MARCANO
 */
MACHINE
    Light
SETS
    LIGHT;lSTATE={On,Off}
VARIABLES
    light, lState
INVARIANT
    light <: LIGHT &
    lState : light --> lSTATE
INITIALISATION
    light,lState := {},{}
OPERATIONS
    switchOn(obj) =
    PRE
	obj:light & lState(obj)=Off
    THEN
	lState(obj):=On
    END;

    switchOff(obj) =
    PRE
	obj:light & lState(obj)=On
    THEN
	lState(obj):=Off
    END;        

    setLState(obj,newLState) =
    PRE
	obj:light & newLState:lSTATE
    THEN
	lState(obj):=newLState
    END;
    	      
    obj<--createLight =
    PRE
	light/=LIGHT
    THEN
	ANY new WHERE new:LIGHT-light THEN
	    light := light \/ {new} ||
	    lState := lState \/ {(new|->Off)} ||
	    obj:=new
	END
    END;
        
    supLight(obj) =
    PRE
	obj <: light
    THEN
	light := light - obj ||
	lState := obj <<| lState
    END
END
    