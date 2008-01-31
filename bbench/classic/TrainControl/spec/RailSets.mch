MACHINE           RailSets

SETS		  TRACK; 
		  STATION; 
		  CROSSOVER;
		  SCHEDULE;
		  TRAIN_ID

CONSTANTS	  maxtrack, 
		  maxstation,
		  maxcross,
		  maxtrain
		  
PROPERTIES
	maxtrack : NAT1 &
	maxstation : NAT1 &
	maxcross : NAT1 &
	maxtrain : NAT1 &
	card(TRACK) = maxtrack &
	card(STATION) = maxstation &
	card(CROSSOVER) = maxcross &
	card(TRAIN_ID) = maxtrain
		
END
