/*? **************************************************************
 *
 * File : $Id: $
 *
 *
 * Object : Basic Machine
 * 
 * ---------------------------------------------------------------
 * Copyright (c) 1996 - GEC ALSTHOM Transport and STERIA - 
 * ---------------------------------------------------------------
 *
 * History : $Log: $
 *
 *****************************************************************?*/



MACHINE
        B_Delais

CONCRETE_VARIABLES
        delai                /* remaining time before the deadline */
,        fin_delai        /* equals TRUE if the deadline is over */

INVARIANT
        delai : NAT
&        fin_delai : BOOL
&        ( fin_delai = FALSE <=> ( 1 <= delai ) )

INITIALISATION
        delai := 0
||        fin_delai := TRUE

OPERATIONS

 /*?
  * set up a deadline to temps seconds
  ?*/
b_init_delai ( temps ) =
        PRE
                temps : NAT1
        THEN
                delai :: NAT1
        ||        fin_delai := FALSE
        END
;
 /*?
  * stop the current deadline
  ?*/
b_stopper_delai =
        BEGIN
                fin_delai := TRUE
        ||        delai := 0
        END
;
 /*?
  * operation called while time goes by,
  * return a boolean to indicate whether or not the deadline is reached
  ?*/
fin_del <-- b_delai_ecoule =
        PRE
                1 <= delai
        THEN
                ANY fin WHERE
                        fin : BOOL
                &        ( fin = FALSE <=> ( 1 < delai ) )
                THEN
                        fin_del := fin
                ||        fin_delai := fin
                ||        delai := delai - 1
                END
        END

END
