/* Utils
 * Author: 
 * Creation date: mar. mars 15 2011
 */
MACHINE
    Utils

OPERATIONS
    res <-- mini ( xx , yy ) =
    PRE
        xx  : NAT &
        yy : NAT
    THEN
        res := min ( { xx , yy } )
    END
    ;
    res <-- maxi ( xx , yy , zz ) =
    PRE
        xx : NAT & yy : NAT & zz : NAT
    THEN
        res := max ( { xx , yy , zz } )
    END


END
