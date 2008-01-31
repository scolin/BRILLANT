MACHINE
   Dijkstra
SETS
   pid;
   status={atI0,atI1,atI2,atI3,atI4,atI5}
VARIABLES
   s,
   turn
INVARIANT
   s:pid-->status &
   turn:pid &
   (!(p1,p2).((p1:pid & p2:pid & s(p1)=atI5 & s(p2)=atI5)=>p1=p2)) &
   (!(p3,p4).((p3:pid & p4:pid & s(p3)=atI4 & s(p4)=atI4)=>p3=p4))
INITIALISATION
   ANY ps WHERE ps:pid THEN turn:=ps  ||
      s:=pid * {atI0}
   END
OPERATIONS
   T1=
      ANY p WHERE p:pid & q:pid & s(p)=atI0 &
        (! q .( (q : PID) => (s(q)= atI0 or s(q)=atI1))) THEN
        s:=s <+{p|->atI1}
      END;
   T2= 
      ANY p WHERE p:pid & s(p)=atI1 THEN
        s:=s <+{p|->atI2}
      END;
   T3=
      ANY p WHERE p:pid & s(p)=atI2 & s(turn)=atI0 & turn/=p THEN
        s:=s <+{p|->atI3}
      END;
   T4=
      ANY p WHERE p:pid & s(p)=atI3 THEN
        turn:=p ||
        s:=s <+{p|->atI2}
      END;
   T5=
      ANY p WHERE p:pid & turn=p & s(p)=atI2 THEN
        s:=s <+{p|->atI4}
      END;
   T6=
      ANY p,q WHERE p:pid & q:pid & s(p)=atI4 &( p/=q &(s(q)=atI4 or s(q)=atI5)) THEN
        s:=s<+{p|->atI2}
      END;
   T7=
      ANY p,q WHERE p:pid & q:pid & s(p)=atI4 &(p=q & (s(q)/=atI4 or s(q)/=atI5)) THEN
        s:=s<+{p|->atI5}
      END;
   T8=
      ANY p WHERE p:pid & s(p)=atI5 THEN
        s:=s<+{p|->atI0}
      END
END