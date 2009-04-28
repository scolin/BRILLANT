
MACHINE TrainborneCS
SETS
	TRAINBORNECS

VARIABLES
	trainbornecs ,
	t_state

INVARIANT
	trainbornecs<:TRAINBORNECS &
	t_state:trainbornecs-->Undefined

INITIALISATION
	trainbornecs:={}  ||
	t_state:={}
OPERATIONS
obj<--trainbornecs_create=
PRE
	trainbornecs/=TRAINBORNECS
THEN
	ANY new WHERE
	new:TRAINBORNECS-trainbornecs

	THEN
	trainbornecs:=trainbornecs\/{new}  ||
	obj:=new
	END

END ;

trainbornecs_destroy(obj)=
PRE
	obj:trainbornecs
THEN
	trainbornecs:=trainbornecs-{obj}
END ;

return<--getstatelc=
BEGIN
	return:={}
END ;

return<--applybreaks=
BEGIN
	return:={}
END ;

return<--continuerun=
BEGIN
	return:={}
END ;

return<--releasebreaks=
BEGIN
	return:={}
END ;

return<--downspeed=
BEGIN
	return:={}
END ;

return<--upspeed=
BEGIN
	return:={}
END ;

return<--askack=
BEGIN
	return:={}
END ;

return<--standstill=
BEGIN
	return:={}
END

END
