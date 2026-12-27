(* Pruned for this repository: none of the 3 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

type_invention_error := false;;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;
