MACHINE           TrainCalculations

OPERATIONS

	val <-- calc_plus_times(aa,bb,cc) = 
	PRE
		aa : NAT &
		bb : NAT &
		cc : NAT 
	THEN 
		val := aa + bb * cc 
	END;	

	val <-- calc_minus_times(aa,bb,cc) = 
	PRE
		aa : NAT &
		bb : NAT &
		cc : NAT &
		aa >= (bb * cc)
	THEN 
		val := aa - bb * cc 
	END;	

	val <-- calc_time(vv,uu,aa) = 
	PRE
		vv : NAT &
		uu : NAT &
		aa : NAT1 &
		vv >= uu
	THEN 
		val := (vv - uu)/aa
	END; 

	val <-- calc_dist(spd,ttx,tt) = 
	PRE
		spd : NAT &
		ttx : NAT &
		tt : NAT &
		ttx >= tt
	THEN 
		val := (ttx - tt) * spd 
	END; 
	
	val <-- calc_accelerating_dist(acc,spd,tme) = 
	PRE
		acc : NAT &
		spd : NAT &
		tme : NAT 
	THEN 
		val := (spd * tme) + (acc * tme * tme)/2 
	END; 
	
	val <-- calc_deaccelerating_dist(acc,spd,tme) = 
	PRE
		acc : NAT &
		spd : NAT &
		tme : NAT &
		(spd * tme) >= (acc * tme * tme)/2
	THEN 
		val := (spd * tme) - (acc * tme * tme)/2 
	END 

END
