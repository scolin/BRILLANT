MACHINE           AllDefs

DEFINITIONS
/*MG */
	approaching_cross ==
		 ((off + (spd * spd) / (2 *max_acc(idd))) >=
			prj2(track|->NAT)(cross_from(next_cross(idd))));

	approaching_cross1 ==
		 ((off + (spd * spd) / (2 *max_acc(idd))) >=
			prj2(track|->NAT)(cross_from(((cross_sched(sched(idd)))(
			(cross_sched(sched(idd))~(next_cross(idd))) + 1)
		))));
/* */
	crit_dist_limit == 
		(((spd *  spd)  - 
		  (
		   (speed_limit(track_sections(trk)(((
		track_sections(trk)~)(last
		(dom((track_offsets(trk) |> (0..off))) <| (track_sections(trk))
                ))) + 1
		)) *
			 speed_limit(track_sections(trk)(((
		track_sections(trk)~)(last
		(dom((track_offsets(trk) |> (0..off))) <| (track_sections(trk))
                ))) + 1
		)))))
		    / (2 * max_acc(idd))
		  );

	crit_stop_dist == ((spd * spd)/(2 * max_acc(idd)));

	crit_stop_dist_idd1 == 
		((speed(idd1) * speed(idd1))/(2 * max_acc(idd1)));

	crit_stop_time == (min({(spd / max_acc(idd)), 
				(speed(idd1) / max_acc(idd1))}));

	/*crit_stop_time == (spd / max_acc(idd));*/

	cross_brake_dist == 
		((spd * spd - cross_speed * cross_speed) / (2 * max_acc(idd)));

	cross_off ==
		(prj2(track|->NAT)(cross_from(next_cross(idd))));

	cross_off1 ==
		(prj2(track|->NAT)(cross_from(((cross_sched(sched(idd)))(
			(cross_sched(sched(idd))~(next_cross(idd))) + 1)
		))));

	cross_trk ==
		(prj1(track|->NAT)(cross_from(next_cross(idd))));

	cross_trk1 ==
		(prj1(track |-> NAT)(cross_from(((cross_sched(sched(idd)))(
			(cross_sched(sched(idd))~(next_cross(idd))) + 1)
		))));

	crossed_off ==
		((%(aa, bb).(aa : NAT & bb: NAT | aa - bb))
		   ((prj2(track |-> NAT)(cross_from(next_cross(idd)))), (
		   (((track_sections(prj1(track |-> NAT)(cross_from(next_cross(idd))))~);
		     (track_offsets(prj1(track |-> NAT)(cross_from(next_cross(idd))))))
		       (last(
                (track_sections(trk)) /|\ max(dom((track_offsets(trk) |> (0..off))))
                )))))
		);

	crossed_off1 ==
		((%(aa, bb).(aa : NAT & bb: NAT | aa - bb))
		   ((prj2(track |-> NAT)(cross_from(((cross_sched(sched(idd)))(
			(cross_sched(sched(idd))~(next_cross(idd))) + 1)
		)))), (
		   (((track_sections(prj1(track |-> NAT)(cross_from(((cross_sched(sched(idd)))(
			(cross_sched(sched(idd))~(next_cross(idd))) + 1)
		))))~);
		     (track_offsets(prj1(track |-> NAT)(cross_from(((cross_sched(sched(idd)))(
			(cross_sched(sched(idd))~(next_cross(idd))) + 1)
		))))))
		       (last(
                (track_sections(trk)) /|\ max(dom((track_offsets(trk) |> (0..off))))
                )))))
		);

	dist_to_next_sect == 
		(length(last(
                (track_sections(trk)) /|\ max(dom((track_offsets(trk) |> (0..off))))
                )) - (off - (
		((track_sections(trk)~);track_offsets(trk))((last(
		dom((track_offsets(trk) |> (0..off))) <| (track_sections(trk))
		)))
		)));

	min_dist_trav == (
		speed(idd1) * (min({(spd / max_acc(idd)), 
				(speed(idd1) / max_acc(idd1))})) - 
		(max_acc(idd1) * (min({(spd / max_acc(idd)), 
				(speed(idd1) / max_acc(idd1))})) * 
				(min({(spd / max_acc(idd)), 
				(speed(idd1) / max_acc(idd1))}))) / 2
		);

	next_cross_exists ==
		((idd : dom(next_cross)) &
		(trk = cross_to(next_cross(idd)) =>
			cross_sched(sched(idd))~(next_cross(idd)) /=
			size(cross_sched(sched(idd)))));
	
	next_section_def == track_sections(trk)(((
		track_sections(trk)~)(last(
                (track_sections(trk)) /|\ max(dom((track_offsets(trk) |> (0..off))))
                ))) + 1
		);
	
	next_section_exists ==
		(size(track_sections(trk)) >= 2 &
		off < last(track_offsets(trk)));

	nextcross == 
		((cross_sched(sched(idd)))(
			(cross_sched(sched(idd))~(next_cross(idd))) + 1)
		);

	off_conv == (%(trck, sect, off).(
		trck : track & sect : section & off : NAT | (
		  ((track_sections(trck)~);track_offsets(trck))(sect) + off
		)
		));
/*MG
	off_elem == prj2(track , NAT);
*/
	OFFSET == NAT;

	section_offset == (off - (
		((track_sections(trk)~);track_offsets(trk))(last(
                (track_sections(trk)) /|\ max(dom((track_offsets(trk) |> (0..off))))
                ))
		));
/*MG
	trk_elem == prj1(track |-> NAT);
*/
	this_section == last(
                (track_sections(trk)) /|\ max(dom((track_offsets(trk) |> (0..off))))
                );

	this_section_a == last(
                (track_sections(prj1(track |-> NAT)(cross_from(cross)))) /|\ 
		max(dom((track_offsets(prj1(track |-> NAT)(cross_from(cross))) |>
		 (0..prj2(track |-> NAT)(cross_from(cross))))))
		);

	track_length == 
		last(track_offsets(trk)) + length(last(track_sections(trk)));

	track_length_a == last(track_offsets(station_track(sta))) + length(
			  last(track_sections(station_track(sta))));

	track_length_b == last(track_offsets(prj1(track |-> NAT)(cross_from(cross)))) + 
			  length(
			  last(track_sections(prj1(track |-> NAT)(cross_from(cross))))
			  ) 
END