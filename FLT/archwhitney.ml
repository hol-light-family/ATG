(* Pruned for this repository: none of the 5 theorems of this file is kept;  *)
(* the file stays for what it loads and for the parser state that it sets.   *)

type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/lpspaces.ml";;
hide_constant "phi";;
needs "Autoformalization/fourier_transform.ml";;
unhide_constant "phi";;

needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Algebra/linear_groups.ml";;
type_invention_error := true;;
