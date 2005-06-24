(**Here are all type specific to the GOP
@author Samuel Colin*)

(**Exception returned by a PO-generating function that does not have create any PO*)
exception No_po


type components =
    Parameters of Blast.id
  | Sets of Blast.id
  | Constraints of Blast.id
  | Properties of Blast.id
  | Invariant of Blast.id
  | Assertions of Blast.id


type hypos = components list

(**Type destiné à représenter les PO*)
type t = {
  hypos : Blast.predicate option;
  goal : Blast.predicate;
  mutable trace : string;
  filename : string;
}
