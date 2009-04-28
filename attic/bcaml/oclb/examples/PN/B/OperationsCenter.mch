
MACHINE OperationsCenter
SETS
	OPERATIONSCENTER

VARIABLES
	operationscenter

INVARIANT
	operationscenter<:OPERATIONSCENTER

INITIALISATION
	operationscenter:={}
OPERATIONS
obj<--operationscenter_create=
PRE
	operationscenter/=OPERATIONSCENTER
THEN
	ANY new WHERE
	new:OPERATIONSCENTER-operationscenter

	THEN
	operationscenter:=operationscenter\/{new}  ||
	obj:=new
	END

END ;

operationscenter_destroy(obj)=
PRE
	obj:operationscenter
THEN
	operationscenter:=operationscenter-{obj}
END

END
