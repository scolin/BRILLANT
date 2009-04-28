
MACHINE Light
SETS
	LIGHT

VARIABLES
	light ,
	l_state

INVARIANT
	light<:LIGHT &
	l_state:light-->Undefined

INITIALISATION
	light:={}  ||
	l_state:={}
OPERATIONS
obj<--light_create=
PRE
	light/=LIGHT
THEN
	ANY new WHERE
	new:LIGHT-light

	THEN
	light:=light\/{new}  ||
	obj:=new
	END

END ;

light_destroy(obj)=
PRE
	obj:light
THEN
	light:=light-{obj}
END ;

return<--turnoff=
BEGIN
	return:={}
END

END
