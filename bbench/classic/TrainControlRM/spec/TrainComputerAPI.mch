MACHINE           TrainComputerAPI(max_train_acc, stand_train_acc)

SEES		  SystemData, Time, SectionSets, RailSets, ControlDefs, Bool_TYPE, Responses

INCLUDES	  TrainComputer(max_train_acc, stand_train_acc)

PROMOTES	  return_speed, return_offset, return_track, 
		  return_acc, return_acc_sgn, return_control_mode

CONSTRAINTS
	max_train_acc > 0 & 
	stand_train_acc > 0

OPERATIONS
 
	response, sect <-- start_sectionR(grad, leng, spd) =
	    PRE
		grad : GRADIENT &
		leng : LENGTH &
		spd : SPEED
	    THEN
		IF card(section) < maxsection THEN
			sect <-- start_section(grad, leng, spd) ||
			response := OK
		ELSE
			sect :: SECTION || response :: REFUSED_RESPONSES
		END
	    END;

	response, sect <-- next_sectionR(p_sect, grad, leng, spd) =
	    PRE
		p_sect : SECTION &
		grad : GRADIENT &
		leng : LENGTH &
		spd : SPEED
	    THEN
		IF p_sect : section & card(section) < maxsection THEN
			sect <-- next_section(p_sect, grad, leng, spd) ||
			response := OK
		ELSE
			sect :: SECTION || response :: REFUSED_RESPONSES
		END
	    END;

	response, sect <-- merge_sectionR(p_sect1, p_sect2,  grad, leng, spd) =
	    PRE
		p_sect1 : SECTION &
		p_sect2 : SECTION &
		grad : GRADIENT &
		leng : LENGTH &
		spd : SPEED
	    THEN
		IF p_sect1 : section & p_sect2 : section &
		  card(section) < maxsection THEN
		    	sect <-- merge_section(p_sect1, p_sect2,  grad, leng, spd) ||
			response := OK
		ELSE
			sect :: SECTION || response :: REFUSED_RESPONSES 
		END
	    END;

	response, grad <-- section_gradientR(sect) =
	    PRE
		sect : SECTION 
	    THEN
		IF sect : section THEN
			grad <-- section_gradient(sect) ||
			response := OK
		ELSE
			grad :: GRADIENT || response :: REFUSED_RESPONSES
		END
	    END;

	response, leng <-- section_lengthR(sect) =
	    PRE
		sect : SECTION 
	    THEN
		IF sect : section THEN
			leng <-- section_length(sect) ||
			response := OK
		ELSE
			leng :: LENGTH || response :: REFUSED_RESPONSES
		END
	    END;

	response, spd <-- section_speedlimitR(sect) =
	    PRE
		sect : SECTION 
	    THEN
		IF sect : section THEN
			spd <-- section_speedlimit(sect) ||
			response := OK
		ELSE
			spd :: SPEED || response :: REFUSED_RESPONSES
		END
	    END;

	response, trck <-- new_trackR(dir) =
	    PRE
		dir : DIRECTION
	    THEN
		IF card(track) < maxtrack THEN
		    trck <-- new_track(dir) ||
		    response := OK
		ELSE
		    trck :: TRACK || response :: REFUSED_RESPONSES
		END
	    END;

	response <-- extend_trackR(trk, sect) =
	    PRE
		trk : TRACK &
		sect : SECTION
	    THEN
		IF trk : track &
		   sect : section &
		   sect /: ran(track_sections(trk)) &
		   (track_sections(trk) /= <> & track_dir(trk) = right =>
		        sect : next(last(track_sections(trk)))) &
		   (track_sections(trk) /= <> & track_dir(trk) = left =>
			last(track_sections(trk)) : next(sect))
		THEN
		    extend_track(trk, sect) ||
		    response := OK
		ELSE
		    response :: REFUSED_RESPONSES
		END
	    END;

	response, stat <-- new_stationR(trk, off) = 
	    PRE
		trk : TRACK &
		off : OFFSET
	    THEN
		IF trk : track &
		   off <= track_length &  
		   card(station) < maxstation
		THEN
		   stat <-- new_station(trk, off) ||
		   response := OK
		ELSE
		   stat :: STATION || response :: REFUSED_RESPONSES
		END
	    END;

	response, cross <-- add_crossoverR(trk, off, end) =
	    PRE
		trk : TRACK &
		off : OFFSET &
		end : TRACK
	    THEN
		IF trk : track &
		   end : track &
		   off < track_length & 
		   card(crossover) < maxcross &
		   trk /= end &
		   track_dir(trk) = track_dir(end) &
		   this_section : ran(track_sections(end))
		THEN
		   cross <-- add_crossover(trk, off, end) ||
		   response := OK
		ELSE
		   cross :: CROSSOVER || response :: REFUSED_RESPONSES
		END
	    END;

	response <-- connect_crossR(cross) =
	    PRE
		cross : CROSSOVER
	    THEN
		IF cross : crossover &
		   cross_from(cross) /: ran(cross_on) THEN
		    connect_cross(cross) ||
		    response := OK
		ELSE
		    response :: REFUSED_RESPONSES
		END
	    END;

	response <-- disconnect_crossR(cross) =
	    PRE
		cross : CROSSOVER
	    THEN
		IF cross : crossover THEN
		    disconnect_cross(cross) ||
		    response := OK
		ELSE
		    response :: REFUSED_RESPONSES
		END
	    END;

	response, sect, off <-- track_queryR(trk, ii) =
	    PRE
		trk : TRACK &
		ii : NAT1
	    THEN
		IF trk : track &
		   size(track_sections(trk)) >= ii
		THEN
		   sect, off <-- track_query(trk, ii) ||
		   response := OK
		ELSE
		   sect :: SECTION || off :: OFFSET || response :: REFUSED_RESPONSES
		END
	    END;

	response, new_trk, new_off <-- new_train_positionR(trk, off, dist) =
	    PRE
		trk : TRACK &
		off : NAT &
		dist : NAT
	    THEN
		IF trk : track &
		   off <= track_length &
		   size(track_sections(trk)) >= 1
		THEN
		   new_trk, new_off <-- new_train_position(trk, off, dist) ||
		   response := OK
		ELSE
		   new_trk :: TRACK || new_off :: OFFSET || response :: REFUSED_RESPONSES
		END
	    END;
  	
	response, send_trk, m_acc, s_acc <-- request_initR(trk) =
	    PRE
		trk : TRACK
	    THEN
		IF trk : track &
		   size(track_sections(trk)) >= 1 &
		   control_mode = begin 
		THEN
		   send_trk, m_acc, s_acc <-- request_init(trk) ||
		   response := OK
		ELSE
		   send_trk :: TRACK || m_acc :: NAT || 
		   s_acc :: NAT || response :: REFUSED_RESPONSES
		END
	    END;

	response <-- init_trainR(idd) =
	    PRE
		idd : TRAIN_ID
	    THEN
		IF control_mode = init_pending THEN
		   init_train(idd) ||
		   response := OK
		ELSE
		   response :: REFUSED_RESPONSES
		END
	    END;

	response <-- state_updateR(tme) = 
	    PRE
		tme : TIME
	    THEN
		IF control_mode : TRAIN_MODE THEN
		   state_update(tme) ||	
		   response := OK
		ELSE
		    response :: REFUSED_RESPONSES
		END
	    END;

	response <-- receive_instructionR(mode, spd) =
	    PRE
		mode : CSTATE &
		spd : NAT
	    THEN
		IF mode : TRAIN_MODE &
		   control_mode : TRAIN_MODE
		THEN
		   receive_instruction(mode, spd) ||
		   response := OK
		ELSE
		   response :: REFUSED_RESPONSES
		END
	    END;

	response, new_acc, new_sgn <-- computer_change_accR(acc, sgn) =
	    PRE
		acc : NAT &
		sgn : SIGN
	    THEN
		IF acc <= max_train_acc &
		   (sgn = zero => acc = 0) &
		   (sgn /= zero => acc > 0)
		THEN
		   new_acc, new_sgn <-- computer_change_acc(acc, sgn) ||
		   response := OK
		ELSE
		   new_acc :: NAT || new_sgn :: SIGN || response :: REFUSED_RESPONSES
		END
	    END   
END
