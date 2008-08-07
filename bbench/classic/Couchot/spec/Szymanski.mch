MACHINE
   Szymanski
   /* Source: [Baukus, Lakhnech, Stahl 2001] */
CONSTANTS
 pidNumber
PROPERTIES
 pidNumber : NAT
SETS
  PIDS;  /* Abstract finite set of process ids */
  LOCATIONS = {l0, l1, l2, l3, l4, l5, l6, l7}

VARIABLES
  isat   /* isat(i) = l <=> at_l[i] = true */

INVARIANT
  isat :  1..pidNumber --> LOCATIONS &
  (!(p1,p2) . ((p1: 1..pidNumber & p2: 1..pidNumber & isat(p1)= l7 & isat(p2)=l7) => p1=p2)) 

INITIALISATION
  isat :=  (1..pidNumber) *{l0}

OPERATIONS

   loTol1 =
     ANY ii WHERE ii :  1..pidNumber  & isat(ii) = l0 THEN
      isat := isat <+ {ii |-> l1}
     END ; 

   l1Tol2 =
    ANY ii WHERE ii :  1..pidNumber & isat(ii) = l1 &
      (! jj . (jj:  1..pidNumber => (isat(jj)=  l1 or isat(jj)=  l2 or isat(jj) = l4))) THEN
        isat := isat <+ {ii |-> l2}
    END ;

    l2Tol3 =
    ANY ii WHERE ii :  1..pidNumber & isat(ii) = l2 THEN
      isat := isat <+ {ii |-> l3}
    END ;

   l3Tol4 =
   ANY ii WHERE ii :  1..pidNumber &  isat(ii) = l3 &
      ( # j. (j :  1..pidNumber & (isat(j) = l1 or isat(j) = l2))) THEN
        isat := isat <+ {ii |-> l4}
   END ;
  
   l3Tol5 =
   ANY ii WHERE ii :  1..pidNumber &  isat(ii) = l3 &
      ( ! j .(j :  1..pidNumber => (isat(j) /= l1 & isat(j) /= l2))) THEN
        isat := isat <+ {ii |-> l5}
   END ;

   l4Tol5 =
   ANY ii WHERE ii :  1..pidNumber & isat(ii) = l4 &
      (# j .(j :  1..pidNumber & (isat(j) = l5 or isat(j) = l6 or isat(j) = l7))) THEN
        isat := isat <+ {ii |-> l5}
      END;

   l5Tol6=
    ANY ii WHERE ii :  1..pidNumber & isat(ii) = l5 & 
      (! j .(j :  1..pidNumber => (isat(j) /= l3 & isat(j) /= l4))) THEN
        isat := isat <+ {ii |-> l6}
      END;

    l6Tol7=
    ANY ii WHERE ii :  1..pidNumber &  isat(ii) = l6 &
      (! j  . (j :  1..pidNumber => ((j < ii) => (isat(j) = l0 or isat(j) = l1 or isat(j) = l2)))) THEN
        isat := isat <+ {ii |-> l7}         /* Critical section. */
      END;

    l7Tolo=
    ANY ii WHERE ii :  1..pidNumber &  isat(ii) = l7 THEN
      isat := isat <+ {ii |-> l0}
    END

END
