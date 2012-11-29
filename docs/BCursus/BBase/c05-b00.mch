MACHINE      AVIONS
SETS         AVION ; IDENTIFICATEUR
VARIABLES   avion,vol_id
INVARIANT
   avion <: AVION
&  vol_id : avion --> IDENTIFICATEUR

INITIALISATION
   avion, vol_id := {}, {}
END
