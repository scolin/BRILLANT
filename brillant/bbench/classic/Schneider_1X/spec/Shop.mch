MACHINE           Shop

SEES              Price , Goods

ABSTRACT_VARIABLES takings

INVARIANT         takings : NAT

INITIALISATION    takings := 0

OPERATIONS

  sale ( gg ) =
  PRE gg : GOODS & takings + price ( gg ) : NAT THEN takings := takings + price ( gg ) END ;

tt <-- total = tt := takings

END
