MACHINE
   MESI
SETS
   ind; 
   vAL={mm,ee,ss,ii}

VARIABLES
   gs

INITIALISATION
   gs:=ind * {ii} 

INVARIANT
   gs:ind -->vAL &
   (! (p1, p2).((p1 : ind & p2:ind & gs(p1) = mm ) => gs(p2) /= ss)) &
   (! (p1,p2).((p1 : ind & p2:ind & gs(p1) = mm & gs(p2) = mm) => p1=p2))

OPERATIONS
  SendWriteInvalidate = 
    ANY pp WHERE pp : ind & gs(pp) = ss THEN
    gs := (dom(gs|>{ss})*{ii} \/
	        dom(gs|>{ee})*{ii} \/
	        dom(gs|>{mm})*{ii} \/
          dom(gs|>{ii})*{ii}) <+ {pp |->ee}
    END; 
  
  SendRead = 
    ANY pp WHERE pp : ind & gs(pp) = ii THEN
    gs := (dom(gs|>{ss})*{ss} \/
	   dom(gs|>{ee})*{ss} \/
	   dom(gs|>{mm})*{ss} \/
           dom(gs|>{ii})*{ii}) <+ {pp |->ss}
    END;

  write = 
   ANY pp WHERE pp : ind & gs(pp) = ee THEN
    gs := gs <+ {pp |-> mm}
   END

END