MACHINE           Archive(ELEM)

VARIABLES         read, entries

INVARIANT         read : NAT & entries : seq(ELEM)

INITIALISATION    read := 0 || entries := {}

OPERATIONS

ee <-- lookup =
  PRE read : NAT1 & read <= size(entries)
  THEN ee := entries(read) 
  END;

  resetread = read := 0;

  incread = PRE read+1 : NAT THEN read := read + 1 END;

  enter(ee) =
  PRE ee : ELEM
  THEN entries := entries <- ee
  END

END
