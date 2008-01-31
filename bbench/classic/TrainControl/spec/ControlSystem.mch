/*"
ControlSystem:
 
Written By: Michael Huynh and Alan Au \\
Last Modified: 3 October 1997 \\
"*/

MACHINE          
	ControlSystem(bubble_size, cross_speed)

DEFINITIONS

	approaching_train_this_track == (#(idd1).(
		idd1 : train_id & idd1 /= idd &
		trk_elem(position(idd1)) = trk & 
		off <= off_elem(position(idd1)) &
		((off_elem(position(idd1)) + min_dist_trav) <=
		  (off + crit_stop_dist + bubble_size)))
		);

	/*" "*/

	approaching_train_behind_cross == (
		#(idd1).(
			idd1 : train_id & idd1 /= idd &
			trk_elem(position(idd1)) = cross_to(next_cross(idd)) &
/*MG
			approaching_cross &
*/
			(((off_elem(position(idd1)) <=( 
			    off_conv(cross_to(next_cross(idd)), 
			      this_section, crossed_off)))
			)
			 &
			  ((off_elem(position(idd1)) + crit_stop_dist_idd1 
			   + bubble_size >= ( 
			    off_conv(cross_to(next_cross(idd)), 
			      this_section, crossed_off))))
			  )
			)
		);

	/*" "*/

	approaching_train_ahead_cross == (
		#(idd1).(
			idd1 : train_id & idd1 /= idd &
			trk_elem(position(idd1)) = cross_to(next_cross(idd)) &
/*MG
			approaching_cross &
*/
			(((off_elem(position(idd1)) >= (
			    off_conv(cross_to(next_cross(idd)), 
			      this_section, crossed_off)))
			)
			 &
			  ((off_elem(position(idd1)) + min_dist_trav <=(
			    off_conv(cross_to(next_cross(idd)), 
			      this_section, crossed_off) 
			    + bubble_size + ( 
			off + crit_stop_dist - 
			off_elem(cross_from(next_cross(idd)))
			)
		)))
			  )
			)
		);

	/*" "*/

	approaching_train_behind_cross1 == (
		#(idd1).(
			idd1 : train_id & idd1 /= idd &
			trk_elem(position(idd1)) = cross_to(nextcross) &
/*MG
			approaching_cross1 &
*/
			(((off_elem(position(idd1)) <= ( 
			    off_conv(cross_to(nextcross), 
			      this_section, crossed_off1)))
			)
			 &
			  ((off_elem(position(idd1)) + crit_stop_dist_idd1 
			   + bubble_size >= ( 
			    off_conv(cross_to(nextcross), 
			      this_section, crossed_off1))))
			  )
			)
		);

	/*" "*/

	approaching_train_ahead_cross1 == (
		#(idd1).(
			idd1 : train_id & idd1 /= idd &
			trk_elem(position(idd1)) = cross_to(nextcross) &
/*MG			approaching_cross1 & */
			(((off_elem(position(idd1)) >= (
			    off_conv(cross_to(nextcross), 
			      this_section, crossed_off1)))
			)
			 &
			  ((off_elem(position(idd1)) + min_dist_trav <= (
			    off_conv(cross_to(nextcross), 
			      this_section, crossed_off1) 
			    + bubble_size +  (
			off + crit_stop_dist - 
			off_elem(cross_from(nextcross))
			)
		)))
			  )
			)
		);

	/*" "*/

	approaching_crossover ==
		((trk = cross_trk) &
		 (cross_off <= off + cross_brake_dist));

	/*" "*/

	approaching_crossover1 ==
		((trk = cross_trk1) &
		 (cross_off1 <= off + cross_brake_dist));

	/*" "*/
	
	next_section_slower == (spd > speed_limit(next_section_def)); 

	/*" "*/
	
	approaching_slower == (crit_dist_limit >= dist_to_next_sect);

	/*" "*/

	approaching_end ==  
		((not(next_cross_exists)) &
		 (off + (spd * spd / (2 * max_acc(idd))) >=
		 track_length
		  ));

	/*" "*/
		
	about_to_cross ==
		 ((off + bubble_size) >=
			off_elem(cross_from(next_cross(idd))));

	/*" "*/
	
	about_to_cross1 ==
		((off + bubble_size) >=
			off_elem(cross_from(nextcross)));

	/*" "*/

	nextSectionExists == (
		size(track_sections(trk_elem(position(idd)))) >= 2 &
		off_elem(position(idd)) < last(track_offsets(trk_elem(position(idd))))	
	)
EXTENDS
	Schedule, 
	RailNet
		
SEES
	SystemData, ControlDefs, SectionSets, RailSets, Bool_TYPE

VARIABLES         
	speed, train_id, position, stand_acc, max_acc, sched, next_cross,
	cstate, target_speed, update_pending,
	cross_alert, end_alert, speed_alert, train_alert
	
INVARIANT         
	train_id <: TRAIN_ID &
	position : train_id --> (track * NAT) &
	speed : train_id --> NAT & 
	stand_acc : train_id --> NAT &
	max_acc : train_id --> NAT &
	sched : train_id --> schedule &
	target_speed : train_id --> NAT &
	cstate : train_id --> CSTATE &
	update_pending <: train_id &
	next_cross : train_id +-> crossover &
	train_alert <: train_id &
	speed_alert <: train_id &
	cross_alert <: train_id &
	end_alert <: train_id &

	/* For any trains who have a current next cross, that crossover should be in 
	the cross schedule of the train's schedule. */

        !(idd).(idd : dom(next_cross) =>
			next_cross(idd) : ran(cross_sched(sched(idd)))) &

	/* The trk that the train is on cannot be empty. */

	!(idd).(idd : train_id => 
			size(track_sections(trk_elem(position(idd)))) >= 1) &

	/* If there is a speed alert, that means a next section exists. */

	!(idd).(idd : speed_alert => nextSectionExists) &	

	!(idd).(idd : (end_alert \/ train_alert \/ cross_alert \/ speed_alert) & 
			idd : update_pending => cstate(idd) = deacc_override)

INITIALISATION    
	speed, train_id, position := {}, {}, {} ||
	stand_acc, max_acc, sched, next_cross := {}, {}, {}, {} ||
	target_speed, cstate, update_pending := {}, {}, {} ||
	train_alert, speed_alert, cross_alert, end_alert := {}, {}, {}, {}

OPERATIONS

	idd <-- register_train(trk, macc, sacc, schd) =
	PRE
		trk : track &
		macc : NAT &
		sacc : NAT &
		schd : schedule &
		size(track_sections(trk)) >= 1 &
		card(train_id) < maxtrain
	THEN
		ANY tt WHERE tt : TRAIN_ID - train_id THEN
			train_id := train_id \/ {tt} ||
			position(tt) := (trk |-> 0) ||
			speed(tt) := 0 ||
			target_speed(tt) := speed_limit(first(track_sections(trk))) ||
			max_acc(tt) := macc ||
			stand_acc(tt) := sacc ||
			sched(tt) := schd ||
			update_pending := update_pending \/ {tt} ||
			cstate(tt) := manual ||
			idd := tt ||

			IF cross_sched(schd) /= <> THEN
	      			next_cross(tt) := first(cross_sched(schd))
	  		END 
		END
	END;
	
	remove_train(idd) =
	  PRE
		idd  : train_id
	  THEN
		train_id := train_id - {idd} ||
		position := {idd} <<| position ||
		speed := {idd} <<| speed ||
		stand_acc := {idd} <<| stand_acc ||
		max_acc := {idd} <<| max_acc ||
		sched := {idd} <<| sched ||
		next_cross := {idd} <<| next_cross ||
		cross_alert := cross_alert - {idd} ||
		end_alert := end_alert - {idd} ||
		speed_alert := speed_alert - {idd} ||
		train_alert := train_alert - {idd} ||
		target_speed := {idd} <<| target_speed ||
		cstate := {idd} <<| cstate ||
		update_pending := update_pending - {idd}
	  END;

		
	spd, mde <-- issue_instruction(idd) =
	PRE
		idd : train_id &
		idd /: update_pending
	THEN
		LET trk, off BE
			trk : track &
			off : NAT & 
			(trk |-> off) = position(idd) 
		IN
			update_pending := update_pending \/ {idd} ||
			IF (idd : end_alert) or
		       	   (idd : train_alert)
			THEN
				cstate(idd) := deacc_override ||
				mde := deacc_override ||
				spd := 0 ||
				target_speed(idd) := 0
			ELSIF idd : speed_alert THEN
				cstate(idd) := deacc_override ||
				mde := deacc_override ||
				spd := speed_limit(next_section_def) ||
				target_speed(idd) := speed_limit(next_section_def)
		       	ELSIF idd : cross_alert THEN
				cstate(idd) := deacc_override ||
				mde := deacc_override ||
				spd := cross_speed ||
				target_speed(idd) := cross_speed		
			ELSE
				target_speed(idd) := speed_limit(this_section) ||
				cstate(idd) := manual ||
				spd := speed_limit(this_section) ||
				mde := manual	
			END 		
		   
	 	END
	END; 	
	
	update_control_system(idd,trk,off,spd) = 
	PRE
		idd: train_id &
		trk : track &
		off: NAT &
		off <= track_length & 
		spd: NAT &
		idd : update_pending &
		size(track_sections(trk)) >= 1
	THEN
		update_pending := update_pending - {idd} ||
		position(idd) := (trk |-> off) ||
		speed(idd) := spd ||
		
		IF approaching_end THEN
			end_alert := end_alert \/ {idd}
		ELSE
			end_alert := end_alert - {idd}
		END ||

		SELECT next_cross_exists & spd > cross_speed &
		  trk /= cross_to(next_cross(idd)) & 
		  approaching_crossover THEN
			cross_alert := cross_alert \/ {idd}
		WHEN  next_cross_exists & spd > cross_speed &
		  trk = cross_to(next_cross(idd)) &
		  approaching_crossover1 THEN
			cross_alert := cross_alert \/ {idd}
		ELSE 
			cross_alert := cross_alert - {idd}
		END ||

		IF next_section_exists & next_section_slower & 
		   approaching_slower THEN 
			speed_alert := speed_alert \/ {idd}
		ELSE
			speed_alert := speed_alert - {idd}
			
		END  ||

		SELECT approaching_train_this_track THEN
			train_alert := train_alert \/ {idd}
		WHEN  next_cross_exists &
		  trk /= cross_to(next_cross(idd)) &	
		  (approaching_train_behind_cross or
		  approaching_train_ahead_cross) THEN
			train_alert := train_alert \/ {idd}
		WHEN  next_cross_exists & 
		  trk = cross_to(next_cross(idd)) &	
		  (approaching_train_behind_cross1 or
		  approaching_train_ahead_cross1) THEN
			train_alert := train_alert \/ {idd}
		ELSE	
			train_alert := train_alert - {idd}
		END || 
		
		SELECT idd : dom(next_cross) & 
		  trk_elem(cross_from(next_cross(idd))) = trk & 
		  cross_from(next_cross(idd)) /: ran(cross_on) &
	          about_to_cross THEN
			connect_cross(next_cross(idd))
		WHEN cross_to(next_cross(idd)) = trk & next_cross_exists & 
		  cross_from(nextcross) /: ran(cross_on) &
		  about_to_cross1 THEN
			next_cross(idd) := nextcross ||	    
		        dc_connect_crosses(next_cross(idd), nextcross)
		WHEN cross_to(next_cross(idd)) = trk & next_cross_exists & 
		  (cross_from(nextcross) : ran(cross_on) or
		  not(about_to_cross1)) THEN
			next_cross(idd) := nextcross ||
			disconnect_cross(next_cross(idd))
		WHEN idd : dom(next_cross) & cross_to(next_cross(idd)) = trk & 
		  not(next_cross_exists) THEN
			disconnect_cross(next_cross(idd)) ||
			next_cross := {idd} <<| next_cross
		END  	
	END;
	 
	save = 
	BEGIN
		skip
	END;

	restore =
	BEGIN
		skip
	END;

	/*
	The following are operations added recently by Hong Chen, they are used 
	to check preconditions. 
	*/

	ok <-- valid_offset_query(trk, off) =
	    PRE
		trk : track &
		off : OFFSET
	    THEN
		ok := bool(off <= track_length)
	    END;

	ok <-- add_crossover_query(trk, off, end) =
	  PRE
	    trk : track &
	    off : OFFSET &
	    end : track &
	    size(track_sections(trk)) >= 1 &
	    off <= track_length
	  THEN
	    ok := bool(this_section : ran(track_sections(end)))
	  END;

	ok <-- more_trainid_query =
	  BEGIN
  		ok := bool(card(train_id) < maxtrain)
	  END;

	ok <-- trainid_exists_query(idd) =
	  PRE
	    idd : TRAIN_ID
	  THEN
	    ok := bool(idd : train_id)
	  END;

	idd <-- any_train =
	    BEGIN
		idd :: TRAIN_ID
	    END;

	ok <-- sstate_query(idd, state) =
	  PRE
	    idd : train_id &
	    state : SSTATE
	  THEN
	    IF state = instruction_issued THEN
		ok := bool(idd : update_pending)
	    ELSE
		ok := bool(idd /: update_pending)
	    END
	  END

END

/* Some comments on the train monitor and cross monitor:
   Written By: Hong Chen 1/3/02
   
   Currently, the train monitor that checks for trains that are on 
   the other side of a crossover and also the cross monitor that 
   checks the speed of the train to the cross speed does so with 
   the scheduled crossovers. 

   We want to continue doing this. But there is a problem. The problem 
   is what happens when there are two trains, both behind the position 
   of a cross-over. The second train is behind the first train. The 
   second train must cross that crossover because it's the next scheduled 
   cross for that train. And the second train is within the distance 
   such that the crossover will be turned on. But it's not the next 
   schedule cross for the first train! But once the cross-over is turned 
   on, the first train will cross! This will invalidate any further 
   monitors for the first train because it went off schedule. Also, the 
   first train crossing the crossover is already dangerous because the 
   monitors won't work on that crossover. We need to sort this out somehow.

   Currently, the suggestions is to have two invariants. Something similar 
   to the idea of below:

   For all trains, when they are close to a certain distance to their next 
   scheduled crossover such that usually the crossover will be turned on 
   (currently we use bubble_size, see the last SELECT-WHEN construct of 
   update_control_system), if there is another train between this train 
   and that crossover, that crossover should be off unless the next cross 
   is the same cross for that other train. Unless...

   The next invariant seems contradictory, we have to figure out the 
   right distances.

   unless for all trains, when it's close to a certain critical distance 
   to the next scheduled crossover, the crossover must be on. Now this distance 
   has to be small, to reduce the chances of another train in between. If 
   we have these two invariants, and keep these invariants true with guards, 
   the chances of trains going off their schedules is a lot less. Therefore, 
   the system would be a safer. 
   
   Other things to consider are: what about 
   after the train has crossed, the trains from behind shouldn't cross! 
   To do this, we need to make a monitor such that trains that closely 
   follow a train infront that crosses a crossover to slow down immediately 
   if that crossover is not its next scheduled crossover. 
 
   Due to lack of time, this was not completed during the summer project. 
   Therefore it's something that might be good to do for future students.
*/