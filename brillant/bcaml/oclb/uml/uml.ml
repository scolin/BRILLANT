(*** $Id$ ***)



(** {5 Description du modèle UML }
@author 
@version 
*)





(*** DEFINITION DES TYPES ***)

(*** Types liés au modèle UML ***)

(** modèle UML, au sens d'un diagramme de classes *)
type model = Model of
  name               (* nom du modèle *)
  * uml_class list   (* classes du diagramme *)
  * association list (* associations du diagramme *)

(** classe d'un diagramme UML *)
and uml_class = Class of
  name                  (* nom de la classe *)
  * multiplicity        (* nb d'instances de la classe pouvant être créées *)
  * association list    (* ??? associations en rapport avec cette classe ??? *)
  * inheritance list    (* classes qui héritent de cette classe *)
  * attribute list      (* attributs de la classe *)
  * operation list      (* opérations de la classe *)
  * uml_constraint list (* contraintes OCL liées à cette classe *)
  * state_machine list  (* diagrammes d'états-transitions de cette classe *)

(** association de classes *)
and association = Association of
  name        (* nom de l'association *)
  * role list (* définition des rôles de l'association (liste de 2 éléments) *)



(*** Types liés au concept de classe ***)

(** une classe B hérite d'une classe A ssi A est une généralisation de B *)
and inheritance = Generalization of parent

(** ??? indique la classe de laquelle on hérite ??? *)
and parent = Parent of name

(** attribut d'une classe *)
and attribute = Attribute of
  name             (* nom de l'attribut *)
  * multiplicity   (* nb de valeurs que peut avoir l'attribut (en général: 1) *)
  * attribute_type (* type de l'attribut *)
  * initial_value  (* valeur de l'attribut à sa création *)

(** type d'un attribut *)
and attribute_type = Str
		   | Char
		   | Integer
		   | Real
		   | Boolean
		   | Undefined          (* type non défini *)
		   | Att_type of string (* type défini par l'utilisateur *)

(** valeur initiale d'un attribut *)
and initial_value = string

(** opération d'une classe *)
and operation = Operation of
  name             (* nom de l'opération *)
  * parameter list (* arguments de l'opération *)
  * parameter list (* valeurs de retour *)

(** un paramètre est défini par son nom et son type *)
and parameter = Parameter of
  name
  * attribute_type

(** contrainte OCL *)
and uml_constraint = string



(*** Types liés au concept d'association ***)

(** caractéristiques d'une extrémité d'association  *)
and role = Role of
  name           (* nom du rôle *)
  * aggregation  (* type d'association de cette extrémité *)
  * multiplicity (* multiplicité de cette extrémité de l'association *)
  * role_type    (* classe associée à ce rôle *)

(** type d'association, caractérisant une extrémité d'association *)
and aggregation =
    Aggregate (* agrégation: pour exprimer la notion d'appartenance *)
  | Composite (* composition: agrégation plus forte (un composant fait
			      partie d'un unique composé, et le composant est
			      créé et détruit au même moment que le composé) *)
  | Ass_end   (* association simple *)

(** type d'un rôle (classe associée à ce rôle) *)
and role_type = Role_type of name



(*** Types liés au concept d'automate à états-transitions ***)

(** diagramme d'états-transitions d'une classe *)
and state_machine = State_machine of
  name              (* nom du diagramme d'états-transitions *)
  * state list      (* ensemble des états de l'automate *)
  * transition list (* transitions *)

(** caractérisation d'un état de l'automate *)
and state = Simplestate of name (* ??? état atomique (non composé) ??? *)
	  | Pseudostate of name (* ??? ??? *)
	  | Finalstate of name  (* état final *)

(** transition entre 2 états de l'automate *)
and transition = Transition of
  name     (* nom de la transition *)
  * source (* état de départ *)
  * target (* état d'arrivée *)
  * event  (* stimulus qui déclenche la transition *)
  * guard  (* condition de déclenchement (contraint l'exécution de la transition) *)
  * action (* opération qui s'exécute au moment de la transition *)

(** état de départ d'une transition *)
and source = Source of state

(** état d'arrivée d'une transition *)
and target = Target of state

(** événement d'une transition (stimulus) *)
and event = string

(** condition de déclenchement d'une transition *)
and guard = string

(** opération accompagnant le déclenchement d'une transition *)
and action = string



(*** Types communs à tous les concepts ***)

and name = string

(** on définit la multiplicité comme un intervalle de valeurs possibles,
avec la convention: 0..* pour désigner n'importe qu'elle valeur *)
and multiplicity = Multiplicity of range

(** un intervalle est composé d'une borne inférieure et d'un borne supérieure *)
and range = Range of lower * upper

(** borne inférieure d'un intervalle *)
and lower = string

(** borne supérieure d'un intervalle *)
and upper = string
;;





(*** DEFINITION DES FONCTIONS ***)

(** fonction destinée à s'assurer qu'un identificateur a au moins 2 caractères
@param a une chaîne de caractères
@return aa si a fait 1 caractère, a sinon  *)
let rename a =
  match String.length(a) with
      1 -> a^a
    | _ -> a



(*** Fonctions qui renvoient le nom d'un objet ***)

(** renvoie le nom de la classe
@return le nom de la classe *)
let class_name (Class(a, _, _, _, _, _, _, _)) = a
				
(** renvoie le nom de l'association
@return le nom de l'association *)    
let assoc_name (Association(a,_)) = a
				
(** renvoie le nom de l'attribut
@return le nom de l'attribut *)
let attr_name (Attribute(a, _ , _ , _)) = a



(*** Fonctions qui cherchent un objet à partir de son nom ***)

(** cherche une classe dans un modèle UML
@param Model(a,b,c) un diagramme de classes
@param d un nom de classe 
@return la classe de nom d, si elle fait partie du diagramme de classes,
        ou une 'classe vide', sinon *)
let rec get_class (Model(a,b,c),d) =
  match b with
      e::f ->
	if class_name(e)=d
	then e
	else get_class (Model(a,f,c),d)
    | _ -> Class("", Multiplicity(Range("0","*")), [], [], [], [], [], [])

(** cherche une association dans un modèle UML
@param Model(a,b,c) un diagramme de classes
@param d un nom
@return l'association référencée par d (d désignant le nom, un rôle
        ou une classe de l'association), si elle fait partie du modèle,
        ou une 'association vide', sinon *)
let rec get_assoc (Model(a,b,c),d) =
  match c with
      (Association(g,((Role(h1, i1, j1, Role_type k1))::(Role(h2, i2, j2, Role_type k2))::q)) as e)::f ->
	  if rename(g)=rename(d) or (* d est le nom de l'association *)
	    rename(h1)=rename(d) or (* d est le nom du rôle n°1 *)
	    rename(h2)=rename(d) or (* d est le nom du rôle n°2 *)
	    rename(k1)=rename(d) or (* d est le nom de la classe n°1 *)
            rename(k2)=rename(d)    (* d est le nom de la classe n°2 *)
	  then e
	  else get_assoc (Model(a,b,f),d)
    | [] -> Association("", [])
    | _ -> failwith "get_assoc()"


(** cherche les caractéristiques d'une association dans une liste d'associations
@param a un nom
@param b une liste d'associations
@return si une association référencée par le nom a appartient à la liste :
        la fonction renvoit un couple composé de l'identificateur de l'association
        et de la multiplicité associée à cet identificateur, avec les règles suivantes :
        - si a est un nom de rôle, on garde ce nom comme identificateur
        - si a est un nom de classe, on prend comme identificateur 
          -- soit le nom de l'association, pour aller dans le sens rôle n°1 vers rôle n°2
          -- soit le nom de l'association + tilde (fct réciproque en B), pour aller dans l'autre sens
        - sinon, la fonction renvoit un couple ('association vide','multiplicité vide') *)
let rec find_assoc (a,b) =
  match b with
    Association(g,((Role(h1, i1, j1, Role_type k1))::(Role(h2, i2, j2, Role_type k2))::q))::i ->
	if a=h1
	then begin
	  print_string(h1);
	  (h1,j1)
	end
	else                       (* a est le nom du rôle n°1 *)
	  if a=h2
	  then begin
	    print_string(h2);
	    (h2,j2)
	  end
	  else                     (* a est le nom du rôle n°2 *)
	    if a=k1
	    then begin
	      print_string(g);
	      (g,j1)
	    end
	    else                   (* a est le nom de la classe n°1 *)
	      if a=k2
	      then begin
		print_string(g);
		(g^"~",j2)
	      end
	      else find_assoc(a,i) (* a est le nom de la classe n°2 *)
    | [] -> ("",Multiplicity(Range("","")))
    | _ -> failwith "find_assoc()"

(** cherche un attribut dans une liste d'attributs
@param a un nom d'attribut
@param b une liste d'attributs
@return l'attribut de nom a, s'il appartient à la liste b,
        ou un 'attribut vide', sinon *)
let rec find_attrib1 (a,b)=
  match b with
    Attribute(c,d,e,f)::g ->
      if rename(a)=rename(c)
      then Attribute(rename(c),d,e,f)
      else find_attrib1(a,g)
  | [] -> Attribute("",Multiplicity(Range("","")),Att_type "","")

(** cherche un attribut dans une liste de classes
@param a un nom d'attribut
@param b une liste de classes
@return l'attribut de nom a, s'il fait partie de l'une des classes de la liste b,
        ou un 'attribut vide', sinon *)
let rec find_attrib2 (a,b)=
  match b with
      Class(c,d,e,f,g,h,i,k)::j ->
      let x = find_attrib1(a,g) in          (* on cherche pour chaque classe de la liste *)
	begin match x with
	    Attribute("",_,_,_) -> find_attrib2(a,j) (* si l'attribut ne fait pas partie *)
	  | _ -> x             (* d'une classe donnée, alors on cherche dans la suivante *)
	end
    | [] -> Attribute("",Multiplicity(Range("","")),Att_type "", "")



(*** Fonctions qui ajoutent un objet ***)

(** ajoute une classe à un modèle UML *)
let set_class (Model(a,b,c),d) = Model(a,d::b,c)

(** ajoute une association à un modèle UML *)
let set_assoc (Model(a,b,c),d) = Model(a,b,d::c)

(** ajoute un attribut à une classe *)
let set_attrib(a,Class(b,c,d,e,f,g,h,i)) = Class(b,c,d,e,f@a,g,h,i)

(** ajoute une opération à une classe *)
let set_oper(a,Class(b,c,d,e,f,g,h,i)) = Class(b,c,d,e,f,g@a,h,i)


(** introduit/modifie une classe
@param a une liste de classes
@param b une classe
@return si la liste a possède une classe de même nom,
        ses propriétés sont remplacées par celles de b,
        sinon, b est ajoutée à la liste a *)
let rec replace_class (a,b) =
  match a with
      d::e -> 
	if class_name(d)=class_name(b) 
	then b::e 
	else d::replace_class(e,b)
    | [] -> [b]

(** introduit/modifie une association
@param a une liste d'associations
@param b une association
@return si la liste a possède une association de même nom,
        ses propriétés sont remplacées par celles de b,
        sinon, b est ajoutée à la liste a *)
let rec replace_assoc (a,b) =
  match a with
      d::e -> 
	if assoc_name(d)=assoc_name(b) 
	then b::e 
	else d::replace_assoc(e,b)
    | [] -> [b]



(*** Fonctions qui créent un nouvel objet ***)

(** ajoute une 'classe vide' à un modèle UML
@param a le nom de la nouvelle classe
@param b le modèle UML
*)
let new_class (a,b) = set_class(b, Class(a, Multiplicity(Range("0","*")), [], [], [], [], [], []))

(** renvoie un attribut
@param a nom de l'attribut à créer
@param b la cardinalité min de l'attribut
@param c la cardinalité max
@param d le type de l'attribut *)
let new_attrib (a,b,c,d) = Attribute(a, Multiplicity(Range(b,c)),Att_type d, "")

