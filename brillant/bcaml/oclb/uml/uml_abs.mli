(* $Id$ *)

type uml_model = Model of name * uml_class list * association list
and name = string
and uml_class =
    Uml_class of name * multiplicity * association list * inheritance list *
      attribute list * uml_operation list * uml_constraint list *
      state_machine list
and inheritance = Generalization of parent
and parent = Parent of name
and attribute =
    Attribute of name * multiplicity * attribute_type * initial_value
and multiplicity = Multiplicity of range
and range = Range of lower * upper
and lower = string
and upper = string
and association = Association of name * role list
and role = Role of name * aggregation * multiplicity * role_type
and aggregation = Aggregate | Composite | Ass_end
and role_type = Role_type of name
and attribute_type =
    Str
  | Char
  | Integer
  | Real
  | Boolean
  | Undefined
  | Att_type of string
and initial_value = string
and uml_operation = Uml_operation of name * parameter list * parameter list
and uml_constraint = string
and parameter = Parameter of name * attribute_type
and state_machine = State_machine of name * state list * transition list
and state = Simplestate of name | Pseudostate of name | Finalstate of name
and transition =
    Transition of name * source * target * event * guard * action
and source = Source of state
and target = Target of state
and event = string
and guard = string
and action = string


val rename : string -> string

val class_name : uml_class -> name
val get_class : uml_model * name -> uml_class
val replace_class : uml_class list * uml_class -> uml_class list
val set_class : uml_model * uml_class -> uml_model
val new_class : name * uml_model -> uml_model


val attr_name : attribute -> name

val assoc_name : association -> name
val get_assoc : uml_model * name -> association
val replace_assoc : association list * association -> association list
val set_assoc : uml_model * association -> uml_model
val find_assoc : name * association list -> name * multiplicity

val new_attrib : name * lower * upper * string -> attribute
val set_attrib : attribute list * uml_class -> uml_class

val set_oper : uml_operation list * uml_class -> uml_class

val find_attrib1 : name * attribute list -> attribute
val find_attrib2 : name * uml_class list -> attribute
