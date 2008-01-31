MACHINE           ControlDefs

INCLUDES	  ControlDefs2

DEFINITIONS
	
	crossedOff == (
       		(((track_sections(cross_to(nextCross))~);
			track_offsets(cross_to(nextCross)))
                        (thisSection(cross_from(nextCross)))) + cross_sect_off
                )	

END
