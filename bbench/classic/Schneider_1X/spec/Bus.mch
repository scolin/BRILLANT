MACHINE           Bus

ABSTRACT_VARIABLES tickets , passengers

INVARIANT         tickets : NAT & passengers : NAT & tickets <= passengers

INITIALISATION    tickets , passengers := 0 , 0

OPERATIONS

buy ( mm ) =
  PRE mm : NAT & tickets + mm <= passengers
  THEN tickets := tickets + mm
  END ;

board ( nn ) =
  PRE nn : NAT
      & passengers + nn : NAT
  THEN passengers := passengers + nn
  END ;

dble =
  PRE     2 * tickets : NAT
        & 2 * passengers : NAT
  THEN tickets , passengers := 2 * tickets , 2 * passengers
  END

END
