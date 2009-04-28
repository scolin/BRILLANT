
MACHINE BarrierSensor
SETS
	BARRIERSENSOR

VARIABLES
	barriersensor ,
	barriers_state

INVARIANT
	barriersensor<:BARRIERSENSOR &
	barriers_state:barriersensor-->Undefined

INITIALISATION
	barriersensor:={}  ||
	barriers_state:={}
OPERATIONS
obj<--barriersensor_create=
PRE
	barriersensor/=BARRIERSENSOR
THEN
	ANY new WHERE
	new:BARRIERSENSOR-barriersensor

	THEN
	barriersensor:=barriersensor\/{new}  ||
	obj:=new
	END

END ;

barriersensor_destroy(obj)=
PRE
	obj:barriersensor
THEN
	barriersensor:=barriersensor-{obj}
END ;

return<--getbarrierstate=
BEGIN
	return:={}
END

END
