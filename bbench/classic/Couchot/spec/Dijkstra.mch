MACHINE
   Dijkstra
SETS
   pid;
   status={atI0,atI1,atI2,atI3,atI4,atI5}
VARIABLES
   ss,
   turn
INVARIANT
   ss:pid-->status 
&  turn:pid 
&  (!(p1,p2).((p1:pid & p2:pid & ss(p1)=atI5 & ss(p2)=atI5)=>p1=p2)) 
&  (!(p3,p4).((p3:pid & p4:pid & ss(p3)=atI4 & ss(p4)=atI4)=>p3=p4))

INITIALISATION
   ANY ps WHERE ps:pid THEN turn:=ps  ||      ss:=pid * {atI0}   END

OPERATIONS
   T1=
      ANY pp,qq WHERE pp:pid & qq:pid & ss(pp)=atI0 &
        (! qq .( (qq : pid) => (ss(qq)= atI0 or ss(qq)=atI1))) THEN
        ss:=ss <+{pp|->atI1}
      END;
   T2= 
      ANY pp WHERE pp:pid & ss(pp)=atI1 THEN
        ss:=ss <+{pp|->atI2}
      END;
   T3=
      ANY pp WHERE pp:pid & ss(pp)=atI2 & ss(turn)=atI0 & turn/=pp THEN
        ss:=ss <+{pp|->atI3}
      END;
   T4=
      ANY pp WHERE pp:pid & ss(pp)=atI3 THEN
        turn:=pp ||
        ss:=ss <+{pp|->atI2}
      END;
   T5=
      ANY pp WHERE pp:pid & turn=pp & ss(pp)=atI2 THEN
        ss:=ss <+{pp|->atI4}
      END;
   T6=
      ANY pp,qq WHERE pp:pid & qq:pid & ss(pp)=atI4 &( pp/=qq &(ss(qq)=atI4 or ss(qq)=atI5)) THEN
        ss:=ss<+{pp|->atI2}
      END;
   T7=
      ANY pp,qq WHERE pp:pid & qq:pid & ss(pp)=atI4 &(pp=qq & (ss(qq)/=atI4 or ss(qq)/=atI5)) THEN
        ss:=ss<+{pp|->atI5}
      END;
   T8=
      ANY pp WHERE pp:pid & ss(pp)=atI5 THEN
        ss:=ss<+{pp|->atI0}
      END
END