open Bxml2blast

let displayOp op = match op with
| Ou -> print_string("Ou\n");
| And -> print_string("Et\n");
| Equal -> print_string("Egal\n")
| _ -> print_string("Opérateur inconnu\n");;

let displayId id = match id with
| Id x -> print_string("Id : "); Printf.printf "%d\n" x;;

let displayExpr expr = match expr with
| ExprId x -> displayId(x) 
| _ -> print_string("Opérateur inconnu\n");;

let rec displayIds ids = match ids with
| [] -> print_newline()
| t::q -> displayId(t);  displayIds(q);;

let rec displayBlast x = match x with
|  PredBin (op, pred1, pred2) -> displayOp(op); displayBlast(pred1); displayBlast(pred2);
|  PredAtom (op, pred1, pred2) ->displayOp(op); displayExpr(pred1); displayExpr(pred2);  
| _ -> print_string("Type inconnu\n");;

let rec displaySubst x = match x with
|  SubstSkip -> print_string("skip"); print_newline();
|  SubstAny (ids, pred, subst) -> print_string("Any"); print_newline(); displayIds(ids); displayBlast(pred); displaySubst(subst);
| _ -> print_string("Type inconnu\n");;

let blast = bxml2blast "test.xml";;

displaySubst(blast);;
