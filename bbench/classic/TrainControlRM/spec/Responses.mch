MACHINE           Responses

SETS		  RESPONSES = {OK, NoMoreSectionTokens, NoSuchPreviousSection,
		    NoSuchPreviousSection1, NoSuchPreviousSection2, NoSuchSection, 
		    NoMoreTrackTokens, NoSuchTrack, TrackNotLaidSection,
		    SectionsNotConnected, InvalidOffset, NoMoreStationTokens,
		    EmptyTrack, NoSuchEnd, NoMoreCrossTokens, ImpossibleCross,
		    DifferentDir, NoSuchCross, SequenceOutOfBounds, NoNextSection,
		    TrackAlreadyLaidSection, NoMoreSchedTokens, NoSuchSched, 
		    NoSuchStation, StatInSched, InvalidCross, NoMoreTrainTokens,
		    NoSuchTrain, Invalid_sstate, UnsafeToConnect, CrossToSameTrack, 
		    NotBeginMode, NotInitMode, NotTrainMode, ParamNotTrainMode, 
		    OverMaxAcc, SgnAccErr}

DEFINITIONS	  REFUSED_RESPONSES == RESPONSES - {OK}

END
