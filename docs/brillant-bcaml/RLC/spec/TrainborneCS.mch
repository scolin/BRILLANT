/* ----------------------------
 * Copyright (c) 2004 - INRETS
 * ----------------------------
 *  Project: 	RLC
 *  Created:	Wed Feb 11 11:32:21 2004
 *  Author: 	Rafael MARCANO
 */
MACHINE TrainborneCS

SETS TCS; tSTATE={Entry,Rear,DownSpeed,UpSpeed,StandStill}

VARIABLES
    train, tState
INVARIANT
    train <: TCS &
    tState : train --> tSTATE
INITIALISATION
    train,tState := {},{}
OPERATIONS
    setTState(obj,newTState) =
    PRE
	obj : train &
	newTState : tSTATE
    THEN
	tState := tState <+ {obj|->newTState}
    END;

    res<--getTState(obj) =
    PRE obj : train THEN
	res:=tState(obj)
    END;
    
    obj<--createTrain =
    PRE
	train/=TCS
    THEN
	ANY new WHERE new:TCS-train THEN
	    train :=train \/ {new} ||
	    tState := tState \/ {(new|->Entry)} ||
	    obj:=new
	END
    END;
    
    supTrain(obj) =
    PRE
	obj <: train
    THEN
	train := train - obj ||
	tState := obj <<| tState
    END
END
    