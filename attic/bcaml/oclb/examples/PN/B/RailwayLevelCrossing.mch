
MACHINE RailwayLevelCrossing
INCLUDES
	Light ,
	Barrier ,
	LevelCrossingCS ,
	VehicleSensor ,
	TrainborneCS ,
	OperationsCenter

VARIABLES
	assoc_barriersensor_levelcrossingcs ,
	assoc_barrier_levelcrossingcs ,
	assoc_light_levelcrossingcs ,
	assoc_light_levelcrossingcs ,
	rear ,
	entry ,
	comm_lc_train ,
	comm_lc_oc ,
	comm_train_oc

INVARIANT
	assoc_barriersensor_levelcrossingcs:levelcrossingcs-->barriersensor &
	(assoc_barriersensor_levelcrossingcs)~:barriersensor-->levelcrossingcs &
	assoc_barrier_levelcrossingcs:levelcrossingcs-->barrier &
	(assoc_barrier_levelcrossingcs)~:barrier-->levelcrossingcs &
	assoc_light_levelcrossingcs:levelcrossingcs-->light &
	(assoc_light_levelcrossingcs)~:light-->levelcrossingcs &
	assoc_light_levelcrossingcs:levelcrossingcs-->light &
	(assoc_light_levelcrossingcs)~:light-->levelcrossingcs &
	rear:vehiclesensor-->levelcrossingcs &
	(rear)~:levelcrossingcs-->vehiclesensor &
	entry:vehiclesensor-->levelcrossingcs &
	(entry)~:levelcrossingcs-->vehiclesensor &
	comm_lc_train:trainbornecs+->levelcrossingcs &
	comm_lc_oc:operationscenter<->levelcrossingcs &
	(comm_lc_oc)~:levelcrossingcs-->operationscenter &
	comm_train_oc:trainbornecs-->operationscenter

INITIALISATION
	assoc_barriersensor_levelcrossingcs:={}  ||
	assoc_barrier_levelcrossingcs:={}  ||
	assoc_light_levelcrossingcs:={}  ||
	assoc_light_levelcrossingcs:={}  ||
	rear:={}  ||
	entry:={}  ||
	comm_lc_train:={}  ||
	comm_lc_oc:={}  ||
	comm_train_oc:={}
OPERATIONS
assoc_barriersensor_levelcrossingcs_create(obj1 ,obj2)=
PRE
	obj1:levelcrossingcs &
	obj2:barriersensor
THEN
	assoc_barriersensor_levelcrossingcs:=assoc_barriersensor_levelcrossingcs\/{obj1|->obj2}
END ;

assoc_barriersensor_levelcrossingcs_destroy(obj1 ,obj2)=
PRE
	obj1:levelcrossingcs &
	obj2:barriersensor &
	{obj1|->obj2}<:assoc_barriersensor_levelcrossingcs
THEN
	assoc_barriersensor_levelcrossingcs:=assoc_barriersensor_levelcrossingcs-{obj1|->obj2}
END ;

assoc_barrier_levelcrossingcs_create(obj1 ,obj2)=
PRE
	obj1:levelcrossingcs &
	obj2:barrier
THEN
	assoc_barrier_levelcrossingcs:=assoc_barrier_levelcrossingcs\/{obj1|->obj2}
END ;

assoc_barrier_levelcrossingcs_destroy(obj1 ,obj2)=
PRE
	obj1:levelcrossingcs &
	obj2:barrier &
	{obj1|->obj2}<:assoc_barrier_levelcrossingcs
THEN
	assoc_barrier_levelcrossingcs:=assoc_barrier_levelcrossingcs-{obj1|->obj2}
END ;

assoc_light_levelcrossingcs_create(obj1 ,obj2)=
PRE
	obj1:levelcrossingcs &
	obj2:light
THEN
	assoc_light_levelcrossingcs:=assoc_light_levelcrossingcs\/{obj1|->obj2}
END ;

assoc_light_levelcrossingcs_destroy(obj1 ,obj2)=
PRE
	obj1:levelcrossingcs &
	obj2:light &
	{obj1|->obj2}<:assoc_light_levelcrossingcs
THEN
	assoc_light_levelcrossingcs:=assoc_light_levelcrossingcs-{obj1|->obj2}
END ;

assoc_light_levelcrossingcs_create(obj1 ,obj2)=
PRE
	obj1:levelcrossingcs &
	obj2:light
THEN
	assoc_light_levelcrossingcs:=assoc_light_levelcrossingcs\/{obj1|->obj2}
END ;

assoc_light_levelcrossingcs_destroy(obj1 ,obj2)=
PRE
	obj1:levelcrossingcs &
	obj2:light &
	{obj1|->obj2}<:assoc_light_levelcrossingcs
THEN
	assoc_light_levelcrossingcs:=assoc_light_levelcrossingcs-{obj1|->obj2}
END ;

rear_create(obj1 ,obj2)=
PRE
	obj1:vehiclesensor &
	obj2:levelcrossingcs
THEN
	rear:=rear\/{obj1|->obj2}
END ;

rear_destroy(obj1 ,obj2)=
PRE
	obj1:vehiclesensor &
	obj2:levelcrossingcs &
	{obj1|->obj2}<:rear
THEN
	rear:=rear-{obj1|->obj2}
END ;

entry_create(obj1 ,obj2)=
PRE
	obj1:vehiclesensor &
	obj2:levelcrossingcs
THEN
	entry:=entry\/{obj1|->obj2}
END ;

entry_destroy(obj1 ,obj2)=
PRE
	obj1:vehiclesensor &
	obj2:levelcrossingcs &
	{obj1|->obj2}<:entry
THEN
	entry:=entry-{obj1|->obj2}
END ;

comm_lc_train_create(obj1 ,obj2)=
PRE
	obj1:trainbornecs &
	obj2:levelcrossingcs
THEN
	comm_lc_train:=comm_lc_train\/{obj1|->obj2}
END ;

comm_lc_train_destroy(obj1 ,obj2)=
PRE
	obj1:trainbornecs &
	obj2:levelcrossingcs &
	{obj1|->obj2}<:comm_lc_train
THEN
	comm_lc_train:=comm_lc_train-{obj1|->obj2}
END ;

comm_lc_oc_create(obj1 ,obj2)=
PRE
	obj1:operationscenter &
	obj2:levelcrossingcs
THEN
	comm_lc_oc:=comm_lc_oc\/{obj1|->obj2}
END ;

comm_lc_oc_destroy(obj1 ,obj2)=
PRE
	obj1:operationscenter &
	obj2:levelcrossingcs &
	{obj1|->obj2}<:comm_lc_oc
THEN
	comm_lc_oc:=comm_lc_oc-{obj1|->obj2}
END ;

comm_train_oc_create(obj1 ,obj2)=
PRE
	obj1:trainbornecs &
	obj2:operationscenter
THEN
	comm_train_oc:=comm_train_oc\/{obj1|->obj2}
END ;

comm_train_oc_destroy(obj1 ,obj2)=
PRE
	obj1:trainbornecs &
	obj2:operationscenter &
	{obj1|->obj2}<:comm_train_oc
THEN
	comm_train_oc:=comm_train_oc-{obj1|->obj2}
END ;

traindetection(obj)=
PRE
	obj:levelcrossingcs
THEN
	SELECT state_levelcrossingcs(obj)=deactivated
	THEN
	transition_deactivated_waitingackrequest(obj)
	ELSE
		skip
	END
END ;

fail(obj)=
PRE
	obj:levelcrossingcs
THEN
	SELECT state_levelcrossingcs(obj)=deactivated
	THEN
	transition_deactivated_failure(obj)
	ELSE
		skip
	END
END ;

repair(obj)=
PRE
	obj:levelcrossingcs
THEN
	SELECT state_levelcrossingcs(obj)=failure
	THEN
	transition_failure_deactivated(obj)
	ELSE
		skip
	END
END ;

deactivate(obj)=
PRE
	obj:levelcrossingcs
THEN
	SELECT state_levelcrossingcs(obj)=openingbarrier
	THEN
	transition_openingbarrier_deactivated(obj)
	ELSE
		skip
	END
END ;

traindetection(obj)=
PRE
	obj:levelcrossingcs
THEN
	SELECT state_levelcrossingcs(obj)=closed
	THEN
	transition_closed_openingbarrier(obj)
	ELSE
		skip
	END
END ;

receiveackrequest(obj)=
PRE
	obj:levelcrossingcs
THEN
	SELECT state_levelcrossingcs(obj)=waitingackrequest
	THEN
	transition_waitingackrequest_closingbarrier(obj)
	ELSE
		skip
	END
END ;

t..t+12(obj)=
PRE
	obj:levelcrossingcs
THEN
	SELECT state_levelcrossingcs(obj)=closingbarrier
	THEN
	transition_closingbarrier_fork(obj)
	ELSE
		skip
	END
END

END
