/* Modifu by Boulanger Jean-Louis */

MACHINE           Club ( capacity )

CONSTRAINTS       capacity : NAT1 & capacity <= 4096

SETS              REPORT = { yes , no } ; NAME

CONCRETE_CONSTANTS total

PROPERTIES
/*
 BJL : We can't use a machine parameter in Properties clause
card(NAME) > capacity &
*/
                  total : NAT1 & total > 4096

ABSTRACT_VARIABLES member , waiting

INVARIANT         member <: NAME & waiting <: NAME
                  & member /\ waiting = {}
                  & card ( member ) <= 4096
                  & card ( waiting ) <= total

INITIALISATION    member := {} || waiting := {}

OPERATIONS

  join ( nn ) =
  PRE nn : waiting & card ( member ) < capacity
  THEN member := member \/ { nn } || waiting := waiting - { nn }
  END ;

  join_queue ( nn ) =
  PRE nn : NAME & nn /: member & nn /: waiting
      & card ( waiting ) < total
  THEN waiting := waiting \/ { nn }
  END ;

  remove ( nn ) =
  PRE nn : member
  THEN member := member - { nn }
  END ;

  semi_reset = member , waiting := {} , member ;

ans <-- query_membership ( nn ) =
  PRE nn : NAME
  THEN
    IF nn : member
    THEN ans := yes
    ELSE ans := no
    END
  END

END
