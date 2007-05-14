type poidsclause = int
val ordrepoids : int -> int -> int
val initpoids : int option -> int
val taillecndats : int ref
val pdsmax_global : int ref
val pdsmax_cndats : int ref
val pds_res :
  n:int -> c1w:int -> nc1:int -> c2w:int -> nc2:int -> l:int -> int
val pds_rule : pds:int -> wr:int -> useagain:bool -> int
val affpds : int -> unit
