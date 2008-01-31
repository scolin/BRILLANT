/*
Schedule:
 
Written By: Michael Huynh and Alan Au \\
Last Modified: 17 October 1997 \\
*/

MACHINE           
	Schedule

SEES	ControlDefs, RailSets, Bool_TYPE, SystemData, SectionSets

USES
	RailNet 

VARIABLES         
	timetable, schedule, cross_sched  	

INVARIANT  
	schedule <: SCHEDULE &       
	timetable : schedule --> iseq(station) &
	cross_sched : schedule --> iseq(crossover) & 

	/* Each crossover must follow on from previous crossover */
	!(sc, nn).(
		sc : schedule &
		nn: dom(cross_sched(sc)) & nn > 1 =>
			trk_elem(cross_from(cross_sched(sc)(nn))) =
			cross_to(cross_sched(sc)(nn - 1))
		)

INITIALISATION    
	schedule, timetable, cross_sched := {}, {}, {}

/*GM
DEFINITIONS
	extend_cross_schedule_pre1 == (cross /: ran(cross_sched(sch)));
	extend_cross_schedule_pre2 == (cross_sched(sch) /= <> => 
		  cross_to(last(cross_sched(sch))) = trk_elem(cross_from(cross)))
*/

OPERATIONS
	schd <-- new_schedule = 
	  PRE
	    schedule /= SCHEDULE
	  THEN
		ANY 
			oo 
		WHERE 
			oo : SCHEDULE - schedule 
		THEN
			schd := oo 
		||	schedule := schedule \/ {oo} 
		|| 	timetable(oo) := <> 
		||	cross_sched(oo) := <> 
		END 
 	  END; 

	extend_station_schedule(sch, stat)  = 
	PRE
		sch : schedule &
		stat : station &
 		stat /: ran(timetable(sch))		
	THEN 	
		IF timetable(sch) = <> THEN 
			timetable(sch) := [stat]
		ELSE 
			timetable(sch) := timetable(sch) <- stat 
		END 
	END;
	
	extend_cross_schedule(sch,cross) =  
	PRE
		sch: schedule &
		cross : crossover &
		cross /: ran(cross_sched(sch)) &
		(cross_sched(sch) /= <> => 
		  cross_to(last(cross_sched(sch))) = trk_elem(cross_from(cross)))
	THEN
		IF cross_sched(sch) = <> THEN
			cross_sched(sch) := [cross]
		ELSE 
			cross_sched(sch) := cross_sched(sch) <- cross 
		END 
	END;

	/*
	The following are operations added recently by Hong Chen, they are used 
	to check preconditions. 
	*/

	ok <-- more_scheds_query =
	  BEGIN
		ok := bool(schedule /= SCHEDULE)
	  END;

	ok <-- sched_exists_query(sch) =
	  PRE
	    sch : SCHEDULE
	  THEN
	    ok := bool(sch : schedule)
	  END;

	ok <-- stat_not_in_sched_query(sch, stat) =
	  PRE
	    sch : schedule &
	    stat : STATION
	  THEN
	    ok := bool(stat /: ran(timetable(sch)))
	  END;
/*GM
	ok <-- extend_cross_schedule_query(sch, cross) =
	  PRE
	    sch : schedule &
	    cross : crossover
	  THEN
	    ok := bool(extend_cross_schedule_pre1 & extend_cross_schedule_pre2)
	  END
*/
END






















