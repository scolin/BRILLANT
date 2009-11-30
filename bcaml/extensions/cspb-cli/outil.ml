  (**
   * nhnghia
   * Les outils 
   *)
let isExiste f lst = List.fold_right (fun x -> fun b -> (f x) or b) lst false
;;

let list2string spc funx lst = 
  let lst1 = List.map (fun x -> spc ^ (funx x)) lst in
  List.fold_left (^) "" lst1
;;
