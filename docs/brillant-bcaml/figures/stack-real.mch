MACHINE stack(stack_size)
CONSTRAINTS
  stack_size : NATURAL
& stack_size >= 1 
& stack_size <= MAXINT 
VARIABLES
  the_stack, stack_top
INVARIANT
  the_stack : (1..stack_size) --> NATURAL  
& stack_top : NATURAL 
& stack_top >= 0 
& stack_top <= stack_size
INITIALISATION
   the_stack :: (1..stack_size) --> NATURAL  
|| stack_top := 0
OPERATIONS

push(addval) == 
 PRE
   stack_top < stack_size
 & addval : NATURAL 
 THEN 
   stack_top := stack_top + 1 
 || the_stack(stack_top + 1) := addval
 END;
...
END
