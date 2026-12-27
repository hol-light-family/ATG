(* Pruned for this repository: none of the 30 theorems of this file is kept; *)
(* the file stays for what it loads and for the parser state that it sets.   *)

let cbd_rs_localwhittaker_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "ANT/valuation_ring.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Algebra/linear_groups.ml";;
needs "Multivariate/profinite_groups.ml";;
type_invention_error := true;;

let cbd_rs_localwhittaker_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

the_interface := cbd_rs_localwhittaker_saved_interface;;
type_invention_error := cbd_rs_localwhittaker_saved_tie;;
