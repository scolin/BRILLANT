
(* UML Syntax *)

type uml_model = Model of name * uml_class list * association list

and name = string

and uml_class = Uml_class of name * multiplicity * inheritance list * attribute list * uml_operation list * uml_constraint list * state_machine list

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

let class_name (Uml_class(a, _, _, _, _, _, _)) = a
				    
let assoc_name (Association(a,_)) = a
				
let attr_name (Attribute(a, _ , _ , _)) = a

let rec get_class (Model(a,b,c),d) =
  match b with
      e::f -> if class_name(e)=d then e else get_class (Model(a,f,c),d)
    | _ -> Uml_class("", Multiplicity(Range("0","*")), [], [], [], [], [])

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

let new_class (a,b) = set_class(b, Uml_class(a, Multiplicity(Range("0","*")), [], [], [], [], []))

let new_attrib (a,b,c,d) = Attribute(a, Multiplicity(Range(b,c)),Att_type d, "")

let set_attrib(a,Uml_class(b,c,d,e,f,g,h)) = Uml_class(b,c,d,e@a,f,g,h)

let set_oper(a,Uml_class(b,c,d,e,f,g,h)) = Uml_class(b,c,d,e,f@a,g,h)

let rec find_assoc (a,b) =
  match b with
    Association(g,((Role(h1, i1, j1, Role_type k1))::(Role(h2, i2, j2, Role_type k2))::q))::i ->
	if a=k1 then begin print_string(k1);(k1,j1) end else
	  if a=k2 then begin print_string(k2);(k2,j2) end else
	     if a=h1 then begin print_string(g);(g,j1) end else
	        if a=h2 then begin print_string(g);(g^"~",j2) end else
		find_assoc(a,i)
    | [] -> ("",Multiplicity(Range("","")))

let rec find_attrib1 (a,b)=
  match b with
    Attribute(c,d,e,f)::g -> if rename(a)=rename(c) then Attribute(rename(c),d,e,f) else find_attrib1(a,g)
  | [] -> Attribute("",Multiplicity(Range("","")),Att_type "","")

let rec find_attrib2 (a,b)=
  match b with
    Uml_class(c,d,e,f,g,h,i)::j -> let x = find_attrib1(a,f) in
	begin match x with
	    Attribute("",_,_,_) -> find_attrib2(a,j)
	  | _ -> x
	end
    | [] -> Attribute("",Multiplicity(Range("","")),Att_type "", "")


(*
(***************************    EXAMPLE 1  (Geometric figures)  ******************************)
				   
let fi_classes = [
  Uml_class("Circle",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("radius",Multiplicity(Range("1","")),Real,"")],
	    [],
	    [],
	    []);
  Uml_class("Point",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("px",Multiplicity(Range("1","")),Real,""); Attribute("py",Multiplicity(Range("1","")),Real,"")],
	    [],
	    [],
	    []);
  Uml_class("Polygon",
	    Multiplicity(Range("0","50")),
	    [],
            [],
	    [],
	    [],
	    [])
]
		    
and fi_assocs = [
  Association("circle_point",[Role("point_circle",Ass_end,Multiplicity(Range("0","*")),Role_type "Circle");
			      Role("center",Ass_end,Multiplicity(Range("1","")),Role_type "Point")]);
  Association("polygon_point",[Role("point_polygon",Ass_end,Multiplicity(Range("0","*")),Role_type "Polygon");
			       Role("vertices",Ass_end,Multiplicity(Range("3","")),Role_type "Point")])
]

(***************************    EXAMPLE 2  (Documentation 1.4)  ******************************)

and ee_classes = [
  Uml_class("Person",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("isMarried",Multiplicity(Range("1","")),Boolean,"");
	     Attribute("isUnemployed",Multiplicity(Range("1","")),Att_type "Date","");
	     Attribute("birthDate",Multiplicity(Range("1","")),Att_type "Date","");
	     Attribute("sex",Multiplicity(Range("1","")),Att_type "Sex","");
	     Attribute("lastName",Multiplicity(Range("1","")),Str,"");
	     Attribute("firstName",Multiplicity(Range("1","")),Str,"");
	     Attribute("age",Multiplicity(Range("1","")),Integer,"")],
	    [],
	    [],
	    []);
  Uml_class("Company",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("name",Multiplicity(Range("1","")),Str,"");
	     Attribute("numberOfEmployees",Multiplicity(Range("1","")),Integer,"");
	     Attribute("stockPrice",Multiplicity(Range("1","")),Real,"")],
	    [],
	    [],
	    []);
  Uml_class("Job",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("title",Multiplicity(Range("1","")),Str,"");
	     Attribute("startDate",Multiplicity(Range("1","")),Att_type "Date","");
	     Attribute("salary",Multiplicity(Range("1","")),Integer,"")],
	    [],
	    [],
	    [])
]

and ee_assocs = [
  Association("job",[Role("employees",Ass_end,Multiplicity(Range("0","*")),Role_type "Person");
	       Role("employer",Ass_end,Multiplicity(Range("0","*")),Role_type "Company")]);
  Association("manager_managedCompanies",[Role("managedCompanies",Ass_end,Multiplicity(Range("0","*")),Role_type "Company");
				    Role("manager",Ass_end,Multiplicity(Range("1","")),Role_type "Person")]);
  Association("marriage",[Role("wife",Ass_end,Multiplicity(Range("0","1")),Role_type "Person");
		    Role("husband",Ass_end,Multiplicity(Range("0","1")),Role_type "Person")])
]

(***************************    EXAMPLE 3  (The Royal and Loyal)  ******************************)

and rl_classes = [
  Uml_class("Customer",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("name",Multiplicity(Range("1","")),Str,"");
	     Attribute("title",Multiplicity(Range("1","")),Str,"");
	     Attribute("isMale",Multiplicity(Range("1","")),Boolean,"");
	     Attribute("dateOfBirth",Multiplicity(Range("1","")),Att_type "Date","");
	     Attribute("age",Multiplicity(Range("1","")),Integer,"")],
	    [],
	    [],
	    []);
  Uml_class("LoyaltyProgram",
	    Multiplicity(Range("0","50")),
	    [],
	    [],
	    [],
	    [],
	    []);
  Uml_class("Membership",
	    Multiplicity(Range("0","50")),
	    [],
	    [],
	    [],
	    [],
	    []);
  Uml_class("CustomerCard",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("valid",Multiplicity(Range("1","")),Boolean,"");
	     Attribute("validFrom",Multiplicity(Range("1","")),Att_type "Date","");
	     Attribute("goodThru",Multiplicity(Range("1","")),Att_type "Date","");
	     Attribute("color",Multiplicity(Range("1","")),Att_type "enum{silver,gold}","");
	     Attribute("printedName",Multiplicity(Range("1","")),Str,"")],
	    [],
	    [],
	    []);
  Uml_class("LoyaltyAccount",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("points",Multiplicity(Range("1","")),Integer,"")],
	    [],
	    [],
	    []);
  Uml_class("Transaction",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("points",Multiplicity(Range("1","")),Integer,"");
	     Attribute("date",Multiplicity(Range("1","")),Att_type "Date","")],
	    [],
	    [],
	    [])
]
		   
and rl_assocs = [
  Association("membership",[Role("program",Ass_end,Multiplicity(Range("0","*")),Role_type "LoyaltyProgram");
			    Role("loyaltyProgram_customer",Ass_end,Multiplicity(Range("0","*")),Role_type "Customer")]);
  Association("customer_customerCard",[Role("owner",Ass_end,Multiplicity(Range("1","")),Role_type "Customer");
				       Role("cards",Ass_end,Multiplicity(Range("0","*")),Role_type "CustomerCard")]);
  Association("customerCard_transaction",[Role("card",Ass_end,Multiplicity(Range("1","")),Role_type "CustomerCard");
					  Role("transactions",Ass_end,Multiplicity(Range("0","*")),Role_type "Transaction")]);
  Association("loyaltyAccount_transaction",[Role("transaction_loyaltyAccount",Ass_end,Multiplicity(Range("1","")),Role_type "LoyaltyAccount");
					    Role("transactions",Ass_end,Multiplicity(Range("0","*")),Role_type "Transaction")]);
  Association("membership_customerCard",[Role("customerCard_membership",Ass_end,Multiplicity(Range("1","")),Role_type "Memebership");
					 Role("card",Ass_end,Multiplicity(Range("1","")),Role_type "CustomerCard")]);
  Association("membership_loyaltyAccount",[Role("loyaltyAccount_membership",Ass_end,Multiplicity(Range("1","")),Role_type "Memebership");
					   Role("membership_loyaltyAccount",Ass_end,Multiplicity(Range("0","1")),Role_type "LoyaltyAccount")])
]


(***************************    EXAMPLE 4  (Company model)  ******************************)

let co_classes = [
  Uml_class("Employee",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("eName",Multiplicity(Range("1","")),Str,"");
	     Attribute("salary",Multiplicity(Range("1","")),Integer,"")],
	    [],
	    [],
	    []);
  Uml_class("Department",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("dName",Multiplicity(Range("1","")),Str,"");
	     Attribute("location",Multiplicity(Range("1","")),Str,"");
	     Attribute("dBudget",Multiplicity(Range("1","")),Integer,"")],
	    [],
	    [],
	    []);
  Uml_class("Project",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("pName",Multiplicity(Range("1","")),Str,"");
	     Attribute("pBudget",Multiplicity(Range("1","")),Integer,"")],
	    [],
	    [],
	    []);
  Uml_class("Company",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("cName",Multiplicity(Range("1","")),Str,"");
	     Attribute("numberEmployees",Multiplicity(Range("1","")),Integer,"");
	     Attribute("stockPrice",Multiplicity(Range("1","")),Integer,"")],
	    [],
	    [],
	    []);
  Uml_class("Job",
	    Multiplicity(Range("0","50")),
	    [],
	    [Attribute("title",Multiplicity(Range("1","")),Str,"");
	     Attribute("startDate",Multiplicity(Range("1","")),Att_type "Date","");
	     Attribute("salary",Multiplicity(Range("1","")),Integer,"")],
	    [],
	    [],
	    [])
]
	    
and co_assocs = [
  Association("worksIn",[Role("unit",Ass_end,Multiplicity(Range("1","*")),Role_type "Department");
			 Role("depMember",Ass_end,Multiplicity(Range("0","*")),Role_type "Employee")]);
  Association("worksOn",[Role("task",Ass_end,Multiplicity(Range("0","*")),Role_type "Project");
			 Role("projMember",Ass_end,Multiplicity(Range("0","*")),Role_type "Employee")]);
  Association("controls",[Role("mission",Ass_end,Multiplicity(Range("0","*")),Role_type "Project");
			  Role("division",Ass_end,Multiplicity(Range("1","")),Role_type "Department")]);
  Association("job",[Role("employees",Ass_end,Multiplicity(Range("0","*")),Role_type "Employee");
		     Role("employer",Ass_end,Multiplicity(Range("0","*")),Role_type "Company")]);
  Association("companyDep",[Role("department_company",Ass_end,Multiplicity(Range("0","*")),Role_type "Company");
			    Role("area",Ass_end,Multiplicity(Range("0","*")),Role_type "Department")])
]


let model_classes = fi_classes@rl_classes@co_classes
let model_assocs = fi_assocs@rl_assocs@co_assocs
let model_sys = Model("fig",model_classes,model_assocs)
*)
