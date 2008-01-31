MACHINE           ControlDefs0

DEFINITIONS
	
	

	accelerating_dist == (cur_spd * tme) + (
				cur_acc * tme * tme /2
			     );	

	/*" "*/

	crit_stop_dist == ((spd * spd)/(2 * max_acc(idd)));
	
	/*" "*/

	crit_stop_dist_idd1 == 
		((speed(idd1) * speed(idd1))/(2 * max_acc(idd1)));

	/*" "*/

	crit_stop_time == (min({(spd / max_acc(idd)), 
				(speed(idd1) / max_acc(idd1))}));

	/*crit_stop_time == (spd / max_acc(idd));*/

	/*" "*/

	cross_brake_dist == 
		((spd * spd - cross_speed * cross_speed) / (2 * max_acc(idd)));

	/*" "*/

	deaccelerating_dist == {acc, dist | acc : NAT & dist : NAT & 
				(cur_spd * tme) >= (acc * tme * tme /2) &
				dist = (cur_spd * tme) - (acc * tme * tme /2)};

	/*" "*/
/*MG
	minus == {(aa , bb), res | aa, bb : NAT * NAT & res : NAT & 
			aa >= bb & res = aa - bb}; 
*/
	/*" "*/

	next_cross_exists ==
		((idd : dom(next_cross)) &
		(trk = cross_to(next_cross(idd)) =>
			cross_sched(sched(idd))~(next_cross(idd)) /=
			size(cross_sched(sched(idd)))));

	/*" "*/ /* This definition is for the TrainComputer view. */ 

	nextCrossExists ==
		(({trk} <| ran(cross_on)) |> (off..off + dist) /= {});

	/*" "*/

	next_cross_off ==
		(min(ran(({trk} <| ran(cross_on)) |> (off..off + dist)))); 

	/*" "*/

	next_section_exists ==
		(size(track_sections(trk)) >= 2 &
		off < last(track_offsets(trk)));

	/*" "*/

	nextcross == 
		((cross_sched(sched(idd)))(
			(cross_sched(sched(idd))~(next_cross(idd))) + 1)
		);

	/*" "*/
/*MG
	off_conv == {(trk, sect, off), conv | 
			(trk, sect, off) : track * section * NAT & conv : NAT &
	               	conv = ((track_sections(trk)~);track_offsets(trk))(sect) + off
		};
*/
	/*" "*/	

	OFFSET == NAT;

	/*" "*/

	time_to_target == (train_target_speed - cur_spd) / cur_acc;

	/*" "*/

	time_to_zero == cur_spd / acc;

	/*" "*/

	this_section == last(
                (track_sections(trk)) /|\ max(dom((track_offsets(trk) |> (0..off))))
                );

	/*" "*/

	track_length == 
		last(track_offsets(trk)) + length(last(track_sections(trk)));

	/*" "*/

	track_length_a == last(track_offsets(station_track(sta))) + length(
			  last(track_sections(station_track(sta)))
	);

	/*" "*/

	track_length_on == last(track_offsets(on_track)) + 
				length(last(track_sections(on_track)))  

END
