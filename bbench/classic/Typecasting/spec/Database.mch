MACHINE Database
SETS
  Indices = {Uid, Value, Attribute}
VARIABLES
  table
INVARIANT
  table : Indices --> (NATURAL1 +-> NATURAL)
& dom(table(Uid)) = dom(table(Value)) 
& dom(table(Uid)) = dom(table(Attribute))
& table(Uid) : (NATURAL1 >+> NATURAL)
INITIALISATION
  table := { Uid |-> {}, Value |-> {}, Attribute |-> {} }
OPERATIONS

  add_row(uid, value, attr)=
    PRE
      uid : NATURAL
    & value : NATURAL
    & attr : NATURAL
    & !ii.((ii : dom(table(Uid))) => (uid /= table(Uid)(ii)))
    THEN
      ANY indice
      WHERE indice : NATURAL1 - dom(table(Uid))
      THEN
        table := table <+ { Uid |-> (table(Uid) <+ {indice |-> uid}), 
                           Value |-> (table(Value) <+ {indice |-> value}), 
                           Attribute |-> (table(Attribute) <+ {indice |-> attr})}
      END
    END;

  remove_row_uid(uid) =
    PRE
      uid : ran(table(Uid))
    THEN
      ANY indice
      WHERE indice : dom(table(Uid)) & table(Uid)(indice) = uid
      THEN
        table := table <+ { Uid |-> ( (dom(table(Uid)) - {indice}) <| table(Uid)),
                           Value |-> ( (dom(table(Value)) - {indice}) <| table(Value)),
                           Attribute |-> ( (dom(table(Attribute)) - {indice}) <| table(Attribute)) }
      END
    END;

  update_attribute(uid, new_attr) =
    PRE
      uid : ran(table(Uid))
    & new_attr : NATURAL
    THEN
      ANY indice
      WHERE indice : dom(table(Uid)) & table(Uid)(indice) = uid
      THEN
        table := table <+ { Attribute |-> (table(Attribute) <+ {indice |-> new_attr}) }
      END
    END

/*
  remove_row_type(type) =
    BEGIN skip END;

  remove_row_attribute(attr) =
    BEGIN skip END;

*/

END