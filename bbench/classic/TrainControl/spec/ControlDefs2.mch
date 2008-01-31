MACHINE           ControlDefs2

INCLUDES	  ControlDefs1

DEFINITIONS

	approaching_cross ==
		 ((off + crit_stop_dist) >=
			off_elem(cross_from(next_cross(idd))));

	/*" "*/

	approaching_cross1 ==
		 ((off + crit_stop_dist) >=
			off_elem(cross_from(nextcross)));

	/*" "*/

	const_speed_dist == train_target_speed * const_time;

	/*" "*/
	
	crit_dist_limit == 
		(((spd *  spd)  - 
		  (
		   (speed_limit(next_section_def) *
			 speed_limit(next_section_def))))
		    / (2 * max_acc(idd))
		  );

	/*" "*/
		
	cross_off ==
		(off_elem(cross_from(next_cross(idd))));

	/*" "*/

	cross_off1 ==
		(off_elem(cross_from(nextcross)));

	/*" "*/

	cross_sect_off == (
                minus((off_elem(cross_from(nextCross))),(
                   (((track_sections(trk_elem(cross_from(nextCross)))~);
                     (track_offsets(trk_elem(cross_from(nextCross)))))
                       (thisSection(cross_from(nextCross)))))
                )
                );

	/*" "*/

	cross_trk ==
		(trk_elem(cross_from(next_cross(idd))));

	/*" "*/	

	cross_trk1 ==
		(trk_elem(cross_from(nextcross)));

	/*" "*/		

	crossed_off ==
		(minus((off_elem(cross_from(next_cross(idd)))), (
		   (((track_sections(trk_elem(cross_from(next_cross(idd))))~);
		     (track_offsets(trk_elem(cross_from(next_cross(idd))))))
		       (this_section))))
		);

	/*" "*/

	cross_track_length == last(track_offsets(cross_to(nextCross))) + 
			    length(
			    last(track_sections(cross_to(nextCross)))
			    );

	/*" "*/	

	crossed_off1 ==
		(minus((off_elem(cross_from(nextcross))), (
		   (((track_sections(trk_elem(cross_from(nextcross)))~);
		     (track_offsets(trk_elem(cross_from(nextcross)))))
		       (this_section))))
		);

	/*" "*/
		
	dist_to_next_sect == 
		(length(this_section) - section_offset);

	/* dist_to_next_sect == 
		(section_offset - length(this_section)) */

	/*" "*/

	min_dist_trav == (
		speed(idd1) * crit_stop_time - 
		(max_acc(idd1) * crit_stop_time * crit_stop_time) / 2
		);

	/*" "*/

	this_section_a == last(
                (track_sections(trk_elem(cross_from(cross)))) /|\ ( 
		max(dom((track_offsets(trk_elem(cross_from(cross))) |> (
		 (0..off_elem(cross_from(cross))))))
		)
		)
		);

	/*" "*/

	track_length_b == last(track_offsets(trk_elem(cross_from(cross)))) + 
			  length(
			  last(track_sections(trk_elem(cross_from(cross))))
			  )
			
END
