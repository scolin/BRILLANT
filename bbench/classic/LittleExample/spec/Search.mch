/* Search
 * Author: 
 * Creation date: mar. mars 15 2011
 */
MACHINE
    Search
CONCRETE_CONSTANTS
    tt , nn

PROPERTIES
    nn : NAT
    & tt : 0 .. ( nn - 1 ) --> NAT

OPERATIONS
    ok <-- searching ( xx ) =
    PRE
        xx : NAT
    THEN
        ok := bool ( xx : ran ( tt ) )
    END

END
