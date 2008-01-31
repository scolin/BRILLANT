MACHINE
   MESI
SETS
   ind; 
   vAL={m,e,s,i}
VARIABLES
   gs
INITIALISATION
   gs:=ind * {i} 
INVARIANT
   gs:ind -->vAL &
   (! (p1, p2).((p1 : ind & p2:ind & gs(p1) = m ) => gs(p2) /= s)) &
   (! (p1,p2).((p1 : ind & p2:ind & gs(p1) = m & gs(p2) = m) => p1=p2))
OPERATIONS
  SendWriteInvalidate = 
    ANY p WHERE p : ind & gs(p) = s THEN
    gs := (dom(gs|>{s})*{i} \/
	        dom(gs|>{e})*{i} \/
	        dom(gs|>{m})*{i} \/
          dom(gs|>{i})*{i}) <+ {p |->e}
    END; 
  
  SendRead = 
    ANY p WHERE p : ind & gs(p) = i THEN
    gs := (dom(gs|>{s})*{s} \/
	   dom(gs|>{e})*{s} \/
	   dom(gs|>{m})*{s} \/
           dom(gs|>{i})*{i}) <+ {p |->s}
    END;

  write = 
   ANY p WHERE p : ind & gs(p) = e THEN
    gs := gs <+ {p |-> m}
   END

END