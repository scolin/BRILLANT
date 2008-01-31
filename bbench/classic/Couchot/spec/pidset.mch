MACHINE
   pidset
SETS
  pid;
  status={ac,re,wa}
VARIABLES
  state
INVARIANT
  state : pid --> status &
  (!(p1,p2) . ((p1:pid & p2:pid & state(p1)= ac & state(p2)=ac) => p1=p2))   
INITIALISATION
  state := pid * {wa} 

OPERATIONS
  sleep =
    ANY pa 
    WHERE pa : pid & state(pa)= ac  & re /: ran(state)
    THEN state := state <+ {pa|->wa}
    END ;

  sleepWhileReady = 
    ANY pa 
    WHERE pa : pid & state(pa)= ac  & re : ran(state)
    THEN
      ANY pr WHERE pr :pid & state(pr)=  re 
      THEN
	state:= state <+ {pa|->wa,pr|->ac}
      END
    END;
 
  activate =
    ANY pw 
    WHERE pw : pid & state(pw)= wa  & ac /: ran(state)
    THEN state := state <+ {pw|->ac}
    END ;   

  getReady =
    ANY pw 
    WHERE pw : pid & state(pw)= wa  & ac : ran(state)
    THEN state := state <+ {pw|->re}
    END    
  
END
