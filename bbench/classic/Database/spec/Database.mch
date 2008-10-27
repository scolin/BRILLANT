MACHINE Database

SETS
  PSTRINGS /* To represent both the names of the fields and the names of the tables */

CONSTANTS
  ROWS, COLUMNS,
  FIELDS, TABLES, DATABASES,
  TABLE_NAMES, FIELD_NAMES
PROPERTIES
  ROWS <: NATURAL & card(ROWS) > 0 &
  TABLE_NAMES = PSTRINGS & /* Let us name everything */
  FIELD_NAMES = PSTRINGS &
  COLUMNS = FIELD_NAMES & 
  FIELDS = COLUMNS +-> NATURAL &
  TABLES = ROWS +-> FIELDS &
  DATABASES = TABLE_NAMES +-> TABLES

/* TODO: use concrete naturals (int32) for number of rows, number of tables */

/* A field can have an unlimited size, because it is a good enough
abstraction for strings */

VARIABLES tables, tables_keys, tables_constraints

INVARIANT
  tables : TABLE_NAMES +-> (ROWS +-> (COLUMNS +-> NATURAL)) &
  tables_keys : dom(tables) --> POW(FIELD_NAMES) &
  tables_constraints : dom(tables) --> (COLUMNS +-> NATURAL) &

/* We must have the same columns in all the rows of a table */
  !tid.( tid : dom(tables) => 
    tables(tid) : dom(tables(tid)) --> (dom(tables_constraints(tid)) --> NATURAL )
  ) &
 
/* Tables columns must always respect the constraints */
  !tid.( tid : dom(tables) => 
    !col.( col : dom(tables_constraints(tid)) =>
      !ii.( ii : dom(tables(tid)) =>
        tables(tid)(ii)(col) < tables_constraints(tid)(col)
      )
    )
  ) &
 
/* The key must be defined over the fields of the table */
  !tid.( tid : dom(tables) => tables_keys(tid) <: dom(tables_constraints(tid)) ) &

/* Key consistency : if two fields reduced to their keys are equal,
it means that they actually represent the same field. That means that
this key-restricting-field-indexing function is injective */
  !tid.( tid : dom(tables) => 
    !(ii,jj).( ii : ROWS & jj : ROWS => 
      ( (ii : dom(tables(tid)) & jj : dom(tables(tid))) => 
        ( tables_keys(tid) <| tables(tid)(ii) = tables_keys(tid) <| tables(tid)(jj) => ii = jj )
      )
    )
  )

  /* TODO : try with sequences */
ASSERTIONS
/* Another way of expressing that all columns in the rows of a table are the same,
   it might be useful for the key unicity proof of update_equal */

  !tid.( tid : dom(tables) => 
    !(ii,jj).( ii : dom(tables(tid)) & jj : dom(tables(tid)) =>
      dom(tables(tid)(ii)) = dom(tables(tid)(jj))
    )
  ) &
/* Useful for the constraint proof of update_equal */
  !tid.( tid : dom(tables) => 
    !rows.( rows <: tables(tid) =>
      !ii.( ii : dom(rows) =>
        rows(ii) = tables(tid)(ii)
      )
    )
  ) &
/* Other miscellaneous assertions */
  !tid.(tid : dom(tables) =>
    !subtable.(subtable <: tables(tid) =>
      !rows.(rows : dom(subtable) +-> (dom(tables_constraints(tid)) --> NATURAL) =>
        !ii.(ii : dom(tables(tid) <+ rows) =>
          ii : dom(rows) or ii : dom(tables(tid)) - dom(rows)
        )
      )
    )
  ) &
  !tid.(tid : dom(tables) =>
    !rows.( rows <: tables(tid) =>
      !ii.(ii : dom(tables(tid) - rows) => ii : dom(tables(tid)))
    )
  ) &
  !tid.(tid : dom(tables) =>
    !rows.( rows <: tables(tid) =>
      !ii.(ii : dom(rows) => ii : dom(tables(tid)))
    )
  ) 
INITIALISATION
  tables := {} ||
  tables_constraints := {} ||
  tables_keys := {}
OPERATIONS

/* Idea: define just one table by machine, and make the managing
machine include/create the single tables. It can not be done in B, but
can be in an extended B */


/* table_spec gives the limits of each of the field, key gives what fields constitute the key */
  result_id <-- create(table_spec, key) =
  PRE
    table_spec : COLUMNS +-> NATURAL & /* Basic typing */
    key <: FIELD_NAMES &
    table_spec : COLUMNS +-> (NATURAL1-{1}) & /* Each column has at least two values/states */
    key <: dom(table_spec)
  THEN
    ANY table_id
    WHERE table_id : TABLE_NAMES - (dom(tables))
    THEN
      tables := tables <+ {table_id |-> {}}
    || tables_constraints :=  tables_constraints <+ {table_id |-> table_spec}
    || tables_keys := tables_keys <+ {table_id |-> key}
    || result_id := table_id
    END
  END;


  /* You can drop something that does not exist */
  drop(table_id) =
  PRE
    table_id : TABLE_NAMES
  THEN
    tables := {table_id} <<| tables
  || tables_keys := {table_id} <<| tables_keys
  || tables_constraints := {table_id} <<| tables_constraints
  END;


  insert(table_id, row)=
  PRE
    table_id : dom(tables) &
    row : COLUMNS +-> NATURAL &
/*    card(dom(tables(table_id))) < card(ROWS) & */
    dom(row) = dom(tables_constraints(table_id)) &
    !col.( col : dom(row) =>
      row(col) < tables_constraints(table_id)(col)
    ) 
/*Key unicity */
    &
    !ii.(ii : dom(tables(table_id)) =>
      (tables_keys(table_id) <| tables(table_id)(ii)) /= (tables_keys(table_id) <| row)
    )

  THEN
    ANY new_row
    WHERE new_row : ROWS - dom(tables(table_id))
    THEN tables(table_id) := tables(table_id) <+ { new_row |-> row }
    END
  END;

/* Now for the interesting requests. The downside is, it might be
difficult to mix complex criteria for the request (for instance,
update rows where a column equals a given value and another is less
than another given value. It might be possible by enumerating the
kinds of possible criteria in an enumerated set,etc but it might make
the abstract machine's operations way more complex. */

/* TODO: instead of having an operation per criteria, have a function
as a parameter (which will be provided as a lambda-abstraction by the
user) */


  /* A delete with an equality criteria, specs might be unrealistic (hence no deletion) */
  delete_equal(table_id, col_specs) = 
  PRE
    table_id : dom(tables) &
    col_specs : COLUMNS +-> NATURAL &
    dom(col_specs) <: dom(tables_constraints(table_id))
  THEN
    ANY rows
    WHERE 
      rows <: (tables(table_id)) &
      !ii.(ii : dom(rows) => (dom(col_specs) <| rows(ii))=col_specs )
    THEN
      tables(table_id) := tables(table_id) - rows
    END
  END;


  /* A select with an equality criteria, specs might be unrealistic (hence empty result) */
  result <-- select_equal(table_id, col_specs) =
  PRE
    table_id : dom(tables) &
    col_specs : COLUMNS +-> NATURAL &
    dom(col_specs) <: dom(tables_constraints(table_id))
  THEN
    ANY rows
    WHERE 
      rows <: tables(table_id) &
      !ii.(ii : dom(rows) => (dom(col_specs) <| rows(ii))=col_specs )
    THEN
      result := rows /* Thus sends indices too, so there might be duplicates */
    END
  END;

  /* 
    An update with an equality criteria, specs might be unrealistic (hence no update)
    updates must fulfill the constraints of the table, and not break the key
    col_specs is the criterion for the matching columns
    col_update is by what (parts of) the matching columns will be replaced. 
  */
  
  update_equal(table_id, field_specs, field_updates) =
  PRE
    table_id : dom(tables) &
    field_specs : dom(tables_constraints(table_id)) +-> NATURAL &
    field_updates : dom(tables_constraints(table_id)) +-> NATURAL &
    !field.( field : dom(field_updates) =>
      field_updates(field) < tables_constraints(table_id)(field)
    ) &
    !(ii,jj).( ii : dom(tables(table_id)) & jj : dom(tables(table_id)) =>
    (
      (dom(field_specs) <| tables(table_id)(ii) ) = field_specs =>
      (
        (dom(field_specs) <| tables(table_id)(jj) ) = field_specs =>
          ( tables_keys(table_id) <| (tables(table_id)(ii) <+ field_updates) = tables_keys(table_id) <| (tables(table_id)(jj) <+ field_updates) => ii = jj )
        )
      &
        ( not ((dom(field_specs) <| tables(table_id)(jj))  = field_specs) =>
          ( tables_keys(table_id) <| (tables(table_id)(ii) <+ field_updates) = tables_keys(table_id) <| tables(table_id)(jj)  => ii = jj )
        )
      )
    )
  THEN
    ANY rows_selected
    WHERE 
     rows_selected <: tables(table_id) &
     !ii.(ii : dom(tables(table_id)) =>
       ( (dom(field_specs) <| tables(table_id)(ii)) = field_specs => (ii : dom(rows_selected)) )
     ) &
     !ii.(ii : dom(tables(table_id)) =>
       ( (ii : dom(rows_selected)) => (dom(field_specs) <| tables(table_id)(ii)) = field_specs )
     )
    THEN
      ANY rows_updated
      WHERE
        rows_updated : dom(rows_selected) --> (dom(tables_constraints(table_id)) --> NATURAL) &
        !ii.(ii : dom(rows_updated) => (rows_updated(ii) = rows_selected(ii) <+ field_updates) )
      THEN
	tables(table_id) := tables(table_id) <+ rows_updated
      END
    END
  END

END
/*
PO : 57
IPO : 12 (some really hard, especially for update_equal)  
OPO : 16

*****************

    AssertionLemmas :  .....
    Initialisation :  ........
    create :  ..........
    drop :  ..........
    insert :  ..........
    delete_equal :  ..........
    select_equal :  ..........
    update_equal :  .......... 
 
     57 proof obligations generated
 
     16 obvious proof obligations generated
 
 Normalizing... Merging... Done

*/