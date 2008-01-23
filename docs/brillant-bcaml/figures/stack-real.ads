generic
  stack_size: natural;

package stack is
  function is_empty return boolean;
  procedure push(addval: in natural);
  procedure pop;
  function top return natural;
  function initialised return boolean;
end stack;
