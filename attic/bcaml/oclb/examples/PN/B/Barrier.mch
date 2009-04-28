
MACHINE Barrier
SETS
	BARRIER

INCLUDES
	BarrierSensor

VARIABLES
	barrier ,
	b_state ,
	assoc_barrier_barriersensor

INVARIANT
	barrier<:BARRIER &
	b_state:barrier-->Undefined &
	(assoc_barrier_barriersensor:barrier<->barriersensor & (assoc_barrier_barriersensor)~:barrier-->barriersensor)

INITIALISATION
	barrier:={}  ||
	b_state:={}  ||
	assoc_Barrier_BarrierSensor:={}
OPERATIONS
obj<--barrier_create=
PRE
	barrier/=BARRIER
THEN
	ANY new WHERE
	new:BARRIER-barrier

	THEN
	barrier:=barrier\/{new}  ||
	obj:=new
	END

END ;

barrier_destroy(obj)=
PRE
	obj:barrier
THEN
	barrier:=barrier-{obj}
END ;

return<--open=
BEGIN
	return:={}
END ;

return<--close=
BEGIN
	return:={}
END

END
