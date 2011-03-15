MACHINE
	Machine2
VARIABLES
	maxi
INVARIANT
	maxi : 1..10
CONSTANTS
	aa, bb, cc
PROPERTIES
	aa : 1..10 
&	bb : 2..10
&	cc : 3..10 
INITIALISATION
	maxi := max({aa,bb,cc})
END