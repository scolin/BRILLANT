(* $Id$ *)
(* UML Syntax *)

open Pn_exemple

type uml_model = Model of name * uml_class list * association list

and name = string

and uml_class = 
    Uml_class of name 
      * multiplicity 
      * association list (* new! *)
      * inheritance list 
      * attribute list 
      * uml_operation list 
      * uml_constraint list 
      * state_machine list

and inheritance = Generalization of parent

and parent = Parent of name

and attribute = Attribute of name * multiplicity * attribute_type * initial_value

and multiplicity = Multiplicity of range

and range = Range of lower * upper

and lower = string

and upper = string

and association = Association of name * role list

and role = Role of name * aggregation * multiplicity * role_type

and aggregation = Aggregate
                | Composite
		| Ass_end

and role_type = Role_type of name

and attribute_type = Str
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

and state = Simplestate of name
	  | Pseudostate of name
	  | Finalstate of name

and transition = Transition of name * source * target * event * guard * action

and source = Source of state

and target = Target of state

and event = string

and guard = string

and action = string
;;

(*******************************)

let rename a =
  match String.length(a) with
      1 -> a^a
    | _ -> a

let class_name (Uml_class(a, _, _, _, _, _, _, _)) = a
				    
let assoc_name (Association(a,_)) = a
				
let attr_name (Attribute(a, _ , _ , _)) = a

let rec get_class (Model(a,b,c),d) =
  match b with
      e::f -> if class_name(e)=d then e else get_class (Model(a,f,c),d)
    | _ -> Uml_class("", Multiplicity(Range("0","*")), [], [], [], [], [], [])

let rec get_assoc (Model(a,b,c),d) =
  match c with
      e::f -> 
	let Association(g,((Role(h1, i1, j1, Role_type k1))::(Role(h2, i2, j2, Role_type k2))::q))=e 
	in
	  if rename(g)=rename(d) or 
	    rename(h1)=rename(d) or 
	    rename(h2)=rename(d) or
	    rename(k1)=rename(d) or
            rename(k2)=rename(d)
	  then e
	  else get_assoc (Model(a,b,f),d)
    | [] -> Association("", [])

let rec replace_class (a,b) =
  match a with
      d::e -> 
	if class_name(d)=class_name(b) 
	then b::e 
	else d::replace_class(e,b)
    | [] -> [b]

let rec replace_assoc (a,b) =
  match a with
      d::e -> 
	if assoc_name(d)=assoc_name(b) 
	then b::e 
	else d::replace_assoc(e,b)
    | [] -> [b]

let set_class (Model(a,b,c),d) = Model(a,d::b,c)

let set_assoc (Model(a,b,c),d) = Model(a,b,d::c)

let new_class (a,b) = set_class(b, Uml_class(a, Multiplicity(Range("0","*")), [], [], [], [], [], []))

let new_attrib (a,b,c,d) = Attribute(a, Multiplicity(Range(b,c)),Att_type d, "")

let set_attrib(a,Uml_class(b,c,d,e,f,g,h,i)) = Uml_class(b,c,d,e,f@a,g,h,i)

let set_oper(a,Uml_class(b,c,d,e,f,g,h,i)) = Uml_class(b,c,d,e,f,g@a,h,i)

let rec find_assoc (a,b) =
  match b with
    Association(g,((Role(h1, i1, j1, Role_type k1))::(Role(h2, i2, j2, Role_type k2))::q))::i ->
	if a=h1 then begin print_string(h1);(h1,j1) end else
	  if a=h2 then begin print_string(h2);(h2,j2) end else
	     if a=k1 then begin print_string(g);(g,j1) end else
	        if a=k2 then begin print_string(g);(g^"~",j2) end else
		find_assoc(a,i)
    | [] -> ("",Multiplicity(Range("","")))

let rec find_attrib1 (a,b)=
  match b with
    Attribute(c,d,e,f)::g -> if rename(a)=rename(c) then Attribute(rename(c),d,e,f) else find_attrib1(a,g)
  | [] -> Attribute("",Multiplicity(Range("","")),Att_type "","")

let rec find_attrib2 (a,b)=
  match b with
    Uml_class(c,d,e,f,g,h,i,k)::j -> let x = find_attrib1(a,g) in
	begin match x with
	    Attribute("",_,_,_) -> find_attrib2(a,j)
	  | _ -> x
	end
    | [] -> Attribute("",Multiplicity(Range("","")),Att_type "", "")


