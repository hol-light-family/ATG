(* Pruned for this repository: none of the 3 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

let cbd_inert_defs_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "Algebra/completion.ml";;
type_invention_error := false;;
needs "ANT/dedekind_struct.ml";;
type_invention_error := false;;
needs "Algebra/matrix_modules.ml";;
needs "Library/rstc.ml";;
needs "Library/grouptheory.ml";;
needs "Library/isum.ml";;
type_invention_error := true;;

let cbd_inert_defs_saved_interface = !the_interface;;
prioritize_int();;
prioritize_num();;
prioritize_real();;

the_interface := cbd_inert_defs_saved_interface;;
type_invention_error := cbd_inert_defs_saved_tie;;
