MACHINE           Counter

VARIABLES         counter

INVARIANT         counter : NAT

INITIALISATION    counter :: NAT

OPERATIONS

nn <-- number = nn := counter;

zero = counter := 0;

  inc = PRE counter+1 : NAT THEN counter := counter + 1 END;

  dec =
  PRE counter > 0
  THEN counter := counter - 1
  END

END
