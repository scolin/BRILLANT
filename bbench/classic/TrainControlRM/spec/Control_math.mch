MACHINE           Control_math

VARIABLES         ?

INVARIANT         ?

INITIALISATION    ?

OPERATIONS

	vv <-- add(aa,bb) =
	PRE
		aa: NAT & bb:NAT
	THEN
		vv := aa + bb 
	END; 

  	vv <-- sub(aa,bb) =
	PRE
		aa: NAT &
		bb: NAT &
		aa >= bb
	THEN 
		vv := aa - bb
	END;

	val <-- calc_crit_dist(vv,uu,acc) =
	PRE
		vv : NAT &
		uu: NAT &
		acc :NAT &
		vv >= uu 
	THEN 
		val := (vv *vv) - (uu* uu)/ (2 * acc) 	
	END; 

	val <-- calc_time(vv,uu,acc) =
	PRE
		vv : NAT &
		uu: NAT &
		acc :NAT &
		vv >= uu 
	THEN
		val := (vv - uu)/acc 
	END;

	val <-- calc_min_dist(spd,tme,acc) =
	PRE
		spd : NAT &
		tme : NAT &
		acc : NAT 
	THEN 
		val := spd * tme - (acc * tme * tme)/2
	END  
END	


