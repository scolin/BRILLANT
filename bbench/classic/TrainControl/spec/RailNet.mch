/*
RailNet: Models a railway network topology
 
Written By: Michael Huynh, Alan Au and Puneet Jaiswal
Last Modified: 11 October 1997
*/

MACHINE

	RailNet
	
SEES
	SystemData, Bool_TYPE, ControlDefs, /*  AllDefs, */  SectionSets, RailSets

EXTENDS
	
	Section
	
VARIABLES

	track, station, crossover, track_sections, track_offsets, 
	station_track, station_offset, cross_from, cross_to, cross_on, 
	track_dir 

INVARIANT

	track <: TRACK &
	station <: STATION &
	crossover <: CROSSOVER &	

	track_sections : track --> iseq(section) &
	track_offsets : track --> iseq(OFFSET) &	
	track_dir : track --> DIRECTION &

	station_track : station --> track & 
	station_offset : station --> OFFSET & 

	cross_from : crossover --> (track * OFFSET) &
	cross_to : crossover --> track &
	cross_on : crossover >+> (track * OFFSET)  &
	cross_on <: cross_from &

	/* crossover goes to a section that belongs to the destination track */
	!(cross).(
		cross : crossover =>
		this_section_a : 
		  ran(track_sections(cross_to(cross)))
	) &

	/* crossover joins track of same direction */
	!(cross).(
		cross : crossover =>
		track_dir(trk_elem(cross_from(cross))) = 
		  track_dir(cross_to(cross))
	) &

	/* The crossfrom and crossto track elements are different. */

	!(cross).(
		cross : crossover =>
		not(trk_elem(cross_from(cross)) = cross_to(cross))
	) &
		
	/* cross overs are on valid offsets of each track */
	!(cross).(
		cross : crossover =>
			off_elem(cross_from(cross)) < track_length_b
	) &

	/* stations are on valid offsets of each track */
	!(sta).(
		sta : station  =>
		station_offset(sta) <= track_length_a
	) &       

	/* each section starts at the end of the last section */
	!(tk, nn).(
		tk: track & nn: dom(track_sections(tk)) & nn > 1  =>	
		track_offsets(tk)(nn) = 
		track_offsets(tk)(nn - 1) + 
				length(track_sections(tk)(nn-1))
	)  &

	/* the first section of a track starts at 0 offset */
	!(tk).(
		tk : track & size(track_offsets(tk)) > 0 =>
			first(track_offsets(tk)) = 0
	) &
	
	/* each track section has exactly one track offset */
	!(tk).(
		tk: track =>
			size(track_sections(tk)) = size(track_offsets(tk))
	) 
	
INITIALISATION

    track, station, track_sections, track_offsets, station_track, station_offset, 
    cross_from, cross_to, cross_on, track_dir, crossover 
		:= {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}

DEFINITIONS	
	extend_track_pre1 == (track_sections(trk) /= <> & track_dir(trk) = right =>
		        	sect : next(last(track_sections(trk))));
	extend_track_pre2 == (track_sections(trk) /= <> & track_dir(trk) = left =>
				last(track_sections(trk)) : next(sect))

OPERATIONS

	trck <-- new_track(dir) =
	PRE 
		card(track) < maxtrack &
		dir : DIRECTION 
	THEN
		ANY oo WHERE oo : TRACK - track THEN
			track := track \/ {oo} ||
			track_sections(oo) := <> ||
			track_offsets(oo) := <> ||
			track_dir(oo) := dir || 
			trck := oo
		END
	END;

	extend_track(trk, sect) =
	PRE
		trk : track &
		sect : section &
		sect /: ran(track_sections(trk)) &
		(track_sections(trk) /= <> & track_dir(trk) = right =>
		        sect : next(last(track_sections(trk)))) &
		(track_sections(trk) /= <> & track_dir(trk) = left =>
			last(track_sections(trk)) : next(sect))
	THEN
		IF track_sections(trk) = <> THEN
			track_sections(trk) := [sect] ||
			track_offsets(trk) := [0]		
		ELSE
			track_sections(trk) := track_sections(trk) <- sect ||
			track_offsets(trk) := track_offsets(trk) <- track_length 
		END
	END;

	stat <-- new_station(trk, off) =
	PRE
		trk : track &
		off : OFFSET &
		off <= track_length &  
		card(station) < maxstation
	THEN
		ANY oo WHERE oo : STATION - station THEN
			station := station \/ {oo} ||
			station_track(oo) := trk  ||
			station_offset(oo) := off  || 
			stat := oo
		END
	END;

	cross <-- add_crossover(trk, off, end) =
	PRE
		trk : track &
		off : OFFSET &
		end : track &
		off < track_length & 
		card(crossover) < maxcross &
		trk /= end &
		track_dir(trk) = track_dir(end) &
		this_section : ran(track_sections(end))
	THEN
		ANY cc WHERE cc : CROSSOVER - crossover THEN
			crossover := crossover \/ {cc} ||
			cross_from(cc) := trk |-> off ||
			cross_to(cc) := end ||
			cross := cc
		END
	END;

	connect_cross(cross) =
	PRE
		cross : crossover &
		cross_from(cross) /: ran(cross_on)
	THEN
		cross_on := cross_on \/ {cross |-> cross_from(cross)}
	END;

	disconnect_cross(cross) =
	PRE
		cross : crossover
	THEN
		cross_on := {cross} <<| cross_on
	END;

	dc_connect_crosses(cross1, cross2) =
	  PRE
	      cross1 : crossover &
	      cross2 : crossover &
	      cross_from(cross2) /: ran(cross_on)
	  THEN
	      cross_on := ({cross1} <<| cross_on) \/ {cross2 |-> cross_from(cross2)}
	  END;

	sect, off <-- track_query(trk, ii) =
	PRE
		trk : track &
		ii: NAT1 &
		size(track_sections(trk)) >= ii	
	THEN
		sect := track_sections(trk)(ii) ||
		off := track_offsets(trk)(ii)
	END;

	save_railnet =
	BEGIN
		skip 
	END;

	restore_railnet = 
	BEGIN
		skip
	END;

	trk, off <-- cross_from_query(cross) = 	
	PRE
		cross: crossover 
	THEN
		trk := trk_elem(cross_from(cross)) || 
		off := off_elem(cross_from(cross))
	END;

	trk <-- cross_to_query(cross) = 
	PRE
		cross: crossover
	THEN
		trk := cross_to(cross) 	
	END;

	cstat <-- cross_stat_query(cross) =
	PRE
		cross: crossover 
	THEN
		IF cross : dom(cross_on) THEN	
		  cstat := c_on
		ELSE
		  cstat := c_off
		END  
	END;

	len <-- track_length_query(trk) =  
	PRE
		trk : track 
	THEN 
		len := track_length
	END;

	thissect <-- this_section_query(trk,off) =
	PRE
		trk: track &
		off : OFFSET &
		size(track_sections(trk)) >= 1 &
		off <= track_length
	THEN
		thissect := this_section 
	END;
	
	nextsect <-- next_section_query(trk,off) = 
	PRE	
		trk : track &
		off : OFFSET &
		size(track_sections(trk)) >= 2 &
		off < last(track_offsets(trk))
	THEN
		nextsect := next_section_def
	END;

	exists <-- nextsection_exists_query(trk, off) =
	    PRE
		trk : track &
		off : OFFSET
	    THEN
		exists := bool(next_section_exists)
	    END;
	
	sectoff <-- section_offset_query(trk,off) =
	PRE
		trk : track &
		off : OFFSET &
		size(track_sections(trk)) >= 1 &
		off <= track_length
	THEN	
		sectoff :=  section_offset
	END;

	trkoff <-- convert_offset(trk, sect, off) =
	PRE
		trk : track & 
		sect : section & 
		off : OFFSET &
		sect : ran(track_sections(trk))
	THEN 
		trkoff :=  off_conv(trk, sect, off)
	END;

	/* 
	The following operation is an extra operation from the TrainComputer 
	view. 
	*/ 

	new_trk, new_off <-- new_train_position(trk, off, dist) =
	PRE
		trk : track &
		off : NAT &
		off <= track_length &
		dist : NAT &
		size(track_sections(trk)) >= 1
	THEN
		IF nextCrossExists THEN
			new_trk := cross_to(nextCross) ||
			new_off := min({
				crossedOff + dist - (next_cross_off - off),
				cross_track_length
				})
		ELSE
			new_off := min({off + dist, track_length}) ||
			new_trk := trk
		END
	END;

	/*
	The following are operations added recently by Hong Chen, they are used 
	to check preconditions. 
	*/

	ok <-- more_tracks_query =
	  BEGIN
	    ok := bool(card(track) < maxtrack)
	  END;

	ok <-- track_exists_query(trk) =
		PRE
			trk : TRACK
		THEN
			ok := bool(trk : track)
		END;

	trk <-- any_track =
		BEGIN
			trk :: TRACK
		END;

	ok <-- extend_track_query(sect, trk) =
	    PRE
		sect : section &
		trk : track
	    THEN
		ok := bool(extend_track_pre1 & extend_track_pre2)
	    END;

	ok <-- more_stations_query =
	  BEGIN
	    ok := bool(card(station) < maxstation)
	  END;

	stat <-- any_station = 
	  BEGIN
		stat :: STATION
	  END;

	ok <-- more_crossovers_query =
	  BEGIN
	    ok := bool(card(crossover) < maxcross)
	  END;

	cross <-- any_crossover =
	  BEGIN
		cross :: CROSSOVER
	  END;

	ok <-- same_dir_query(trk1, trk2) =
	  PRE
	    trk1 : track &
	    trk2 : track
	  THEN
	    ok := bool(track_dir(trk1) = track_dir(trk2))
	  END;

	ok <-- tracksiz_query(trk, siz) =
	  PRE
	    trk : track &
	    siz : NAT
	  THEN
	    ok := bool(size(track_sections(trk)) >= siz)
	  END;

	ok <-- cross_exists_query(cross) =
		PRE
			cross : CROSSOVER
		THEN
			ok := bool(cross : crossover)
		END;

	ok <-- track_section_query(trk, sect) =
	  PRE
	    trk : track &
	    sect : SECTION
	  THEN
	    ok := bool(sect : ran(track_sections(trk)))
	  END;

	ok <-- stat_exists_query(stat) =
	  PRE
	    stat : STATION
	  THEN
	    ok := bool(stat : station)
	  END;

	ok <-- cross_follows_query(cross1, cross2) =
	  PRE
	    cross1 : crossover &
	    cross2 : crossover
	  THEN
	    ok := bool(cross_to(cross1) = trk_elem(cross_from(cross2)))
	  END;

	ok <-- connect_cross_query(cross) =
	  PRE
	    cross : crossover
	  THEN
	    ok := bool(cross_from(cross) /: ran(cross_on))
	  END

END