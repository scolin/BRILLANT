
MACHINE LevelCrossingCS
SETS
	LEVELCROSSINGCS  ;
	STATE_LevelCrossingCS={deactivated ,failure ,waitingackrequest ,closingbarrier ,openingbarrier ,closed ,fork}

VARIABLES
	levelcrossingcs ,
	le_state ,
	trainposition ,
	state_levelcrossingcs

INVARIANT
	levelcrossingcs<:LEVELCROSSINGCS &
	le_state:levelcrossingcs-->Undefined &
	trainposition:levelcrossingcs-->Undefined &
	!(le).(le:levelCrossingCS=>state[{redLight}]='On' => state[{yellowLight}]='Off' & state[{yellowLight}]='On' => state[{redLight}]='Off') &
	state_levelcrossingcs:levelcrossingcs-->STATE_LevelCrossingCS

INITIALISATION
	levelcrossingcs:={}  ||
	le_state:={}  ||
	trainposition:={}  ||
	statelevelcrossingcs:={}
OPERATIONS
obj<--levelcrossingcs_create=
PRE
	levelcrossingcs/=LEVELCROSSINGCS
THEN
	ANY new WHERE
	new:LEVELCROSSINGCS-levelcrossingcs

	THEN
	levelcrossingcs:=levelcrossingcs\/{new}  ||
	obj:=new
	END

END ;

levelcrossingcs_destroy(obj)=
PRE
	obj:levelcrossingcs
THEN
	levelcrossingcs:=levelcrossingcs-{obj}
END ;

return<--closebarrier=
BEGIN
	return:={}
END ;

return<--openbarrier=
BEGIN
	return:={}
END ;

return<--turnonredlight=
BEGIN
	return:={}
END ;

return<--turnonyellowlight=
BEGIN
	return:={}
END ;

return<--turnoffredlight=
BEGIN
	return:={}
END ;

return<--turnoffyellowlight=
BEGIN
	return:={}
END ;

transition_deactivated_waitingackrequest(obj)=
PRE
	obj:levelcrossingcs &
	state_levelcrossingcs(obj)=deactivated
THEN
	state_levelcrossingcs(obj):=waitingackrequest
END ;

transition_deactivated_failure(obj)=
PRE
	obj:levelcrossingcs &
	state_levelcrossingcs(obj)=deactivated
THEN
	state_levelcrossingcs(obj):=failure
END ;

transition_failure_deactivated(obj)=
PRE
	obj:levelcrossingcs &
	state_levelcrossingcs(obj)=failure
THEN
	state_levelcrossingcs(obj):=deactivated
END ;

transition_openingbarrier_deactivated(obj)=
PRE
	obj:levelcrossingcs &
	state_levelcrossingcs(obj)=openingbarrier
THEN
	state_levelcrossingcs(obj):=deactivated
END ;

transition_closed_openingbarrier(obj)=
PRE
	obj:levelcrossingcs &
	state_levelcrossingcs(obj)=closed
THEN
	state_levelcrossingcs(obj):=openingbarrier
END ;

transition_waitingackrequest_closingbarrier(obj)=
PRE
	obj:levelcrossingcs &
	state_levelcrossingcs(obj)=waitingackrequest
THEN
	state_levelcrossingcs(obj):=closingbarrier
END ;

transition_closingbarrier_fork(obj)=
PRE
	obj:levelcrossingcs &
	state_levelcrossingcs(obj)=closingbarrier
THEN
	state_levelcrossingcs(obj):=fork
END ;

transition_fork_closed(obj)=
PRE
	obj:levelcrossingcs &
	state_levelcrossingcs(obj)=fork
THEN
	state_levelcrossingcs(obj):=closed
END ;

transition_fork_failure(obj)=
PRE
	obj:levelcrossingcs &
	state_levelcrossingcs(obj)=fork
THEN
	state_levelcrossingcs(obj):=failure
END

END
