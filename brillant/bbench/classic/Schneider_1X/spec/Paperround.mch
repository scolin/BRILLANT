MACHINE           Paperround

ABSTRACT_VARIABLES papers , magazines

INVARIANT         papers <: 1 .. 163 & magazines <: papers & card ( papers ) <= 60

INITIALISATION    papers := {} || magazines := {}

OPERATIONS

addpaper ( hh ) =
  PRE hh : 1 .. 163 & card ( papers ) < 60
  THEN papers := papers \/ { hh }
  END ;


/* Boulanger JL
The variables hh is not correctly typed because 
it's become from a variable set.
We can add hh : 1..163 for concrete typing.
*/
addmagazine ( hh ) =
  PRE hh : 1 .. 163 & hh : papers

  THEN magazines := magazines \/ { hh }
  END ;

remove ( hh ) =
  PRE hh : 1 .. 163
  THEN papers := papers - { hh } || magazines := magazines - { hh }
  END

END
