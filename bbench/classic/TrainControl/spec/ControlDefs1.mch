MACHINE           ControlDefs1

INCLUDES	  ControlDefs0

DEFINITIONS

	dist_to_target == (cur_spd * time_to_target) + (
				cur_acc * time_to_target * 
				time_to_target
			    )
			     / 2;

	/*" "*/

	dist_to_zero == {acc, dist | acc : NAT & dist : NAT &  
			(cur_spd * time_to_zero) >= 
				(acc * time_to_zero * time_to_zero) /2 &
			dist = (cur_spd * time_to_zero) - 
				(acc * time_to_zero * time_to_zero) /2} ;

	/*" "*/	

	const_time == tme - time_to_target;

	/*" "*/

	nextCross ==
		((cross_on~)(trk |-> next_cross_off));

	/*" "*/

	next_section_def == track_sections(trk)(((
		track_sections(trk)~)(this_section)) + 1
		);

	/*" "*/	
/*MG
	off_elem == prj2(track, NAT);
*/
	/*" "*/

	section_offset == (off - (
		((track_sections(trk)~);track_offsets(trk))(this_section)
		));
	
	/*" "*/ /* This is for the TrainComputer view */

	thisSection == {tts, oos, sec | tts : track & oos : OFFSET & 
			sec : section & track_sections(tts) /= <> & 
			sec = last((track_sections(tts)) /|\ 
				max(dom((track_offsets(tts) |> (0..oos)))))};

	/*" "*/
/*MG
	trk_elem == prj1(track, NAT)
	*/	   
END
