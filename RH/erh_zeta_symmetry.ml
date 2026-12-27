(* Pruned for this repository: none of the 3 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

type_invention_error := false;;
needs "RH/erh_dedekind_zeta.ml";;
needs "RH/erh_hecke_zeta.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;
