val xml : bool -> Po_adt.t -> Xml.element
val po_doc : Xml.element -> Xml.document
module OrderedString : sig type t = string val compare : 'a -> 'a -> int end
module StringMap :
  sig
    type key = OrderedString.t
    type 'a t = 'a Map.Make(OrderedString).t
    val empty : 'a t
    val is_empty : 'a t -> bool
    val add : key -> 'a -> 'a t -> 'a t
    val find : key -> 'a t -> 'a
    val remove : key -> 'a t -> 'a t
    val mem : key -> 'a t -> bool
    val iter : (key -> 'a -> unit) -> 'a t -> unit
    val map : ('a -> 'b) -> 'a t -> 'b t
    val mapi : (key -> 'a -> 'b) -> 'a t -> 'b t
    val fold : (key -> 'a -> 'b -> 'b) -> 'a t -> 'b -> 'b
    val compare : ('a -> 'a -> int) -> 'a t -> 'a t -> int
    val equal : ('a -> 'a -> bool) -> 'a t -> 'a t -> bool
  end
val unique_numbering : int StringMap.t ref
val get_number : StringMap.key -> int
val a_po : string -> bool -> Po_adt.t -> unit
