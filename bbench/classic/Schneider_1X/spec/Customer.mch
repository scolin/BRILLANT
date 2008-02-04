MACHINE           Customer

SEES              Price , Goods

CONCRETE_CONSTANTS limit

PROPERTIES        limit : GOODS --> NAT1

ABSTRACT_VARIABLES purchases

INVARIANT         purchases <: GOODS

INITIALISATION    purchases := {}

OPERATIONS

pp <-- buy ( gg ) =
  PRE gg : GOODS & price ( gg ) <= limit ( gg )
  THEN purchases := purchases \/ { gg } || pp <-- pricequery ( gg )
  END

END
