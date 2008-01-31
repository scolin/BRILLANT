MACHINE
   simpleDijkstra
SETS
  pid;
  status={ac,re,sl}
VARIABLES
  state,
  turn 
INVARIANT
  state : pid --> status &
  turn : pid &
  (!(p1,p2) . ((p1:pid & p2:pid & state(p1)= ac & state(p2)=ac) => p1=p2))   
INITIALISATION
  ANY ps WHERE ps : pid THEN turn := ps ||
  state := pid * {sl}
  END
  
OPERATIONS
  sleep =
    ANY pa 
    WHERE pa : pid & state(pa)= ac  
    THEN state := state <+ {pa|->sl}
    END ;
 
 ask =
    ANY pw 
    WHERE pw : pid & state(pw)= sl  
    THEN state := state <+ {pw|->re}
    END ;   
  

  mturn = 
    ANY pr 
    WHERE pr : pid & state(pr)= re & state(turn) = sl
    THEN
	turn := pr 
    END;
 
  activate =
    ANY pr 
    WHERE pr : pid & state(pr) = re  & turn = pr 
    THEN state := state <+ {pr|->ac}
    END    

  
END
