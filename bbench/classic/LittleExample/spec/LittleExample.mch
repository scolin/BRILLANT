MACHINE LittleExample

VARIABLES yy

INVARIANT yy :  FIN(NAT1)

INITIALISATION yy := {}

OPERATIONS
  read(nn) =
     PRE nn  : NAT1
     THEN yy :=yy \/ {nn}
     END;

mm <-- maximum =
     PRE  yy /= {}
     THEN mm :=max(yy)
     END

END


