MACHINE           
	Time(maxtime)

SETS
	TIME
PROPERTIES
	TIME = 0..maxtime
VARIABLES         
	now

INVARIANT         
	now : TIME

INITIALISATION    
	now := 0
END