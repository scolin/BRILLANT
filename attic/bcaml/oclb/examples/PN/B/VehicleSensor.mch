
MACHINE VehicleSensor
SETS
	VEHICLESENSOR

VARIABLES
	vehiclesensor

INVARIANT
	vehiclesensor<:VEHICLESENSOR

INITIALISATION
	vehiclesensor:={}
OPERATIONS
obj<--vehiclesensor_create=
PRE
	vehiclesensor/=VEHICLESENSOR
THEN
	ANY new WHERE
	new:VEHICLESENSOR-vehiclesensor

	THEN
	vehiclesensor:=vehiclesensor\/{new}  ||
	obj:=new
	END

END ;

vehiclesensor_destroy(obj)=
PRE
	obj:vehiclesensor
THEN
	vehiclesensor:=vehiclesensor-{obj}
END ;

return<--sendsignal=
BEGIN
	return:={}
END

END
