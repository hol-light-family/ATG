(* Pruned for this repository: none of the 4 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

type_invention_error := false;;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
type_invention_error := true;;

let nonarchabv_saved_interface = !the_interface;;
prioritize_real();;

the_interface := nonarchabv_saved_interface;;
