(* ========================================================================= *)
(* A finite sum of summable families. If k is finite and each f i (i in k)   *)
(* sums to l i over s, in the sense of family_sums of                        *)
(* Multivariate/family_sums.ml, then x |-> vsum k (\i. f i x) sums to        *)
(* vsum k l over s (USUMS_VSUM).                                             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 34 theorems of this file is kept.    *)

needs "FLT/mf_eisdim.ml";;
needs "FLT/mf_weierstrass.ml";;
let mf_eis2_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Finite sums of summable families.                                         *)
(* ------------------------------------------------------------------------- *)

let USUMS_VSUM = prove
 (`!(k:B->bool) s (f:B->A->complex) l.
        FINITE k /\ (!i. i IN k ==> ((f i) family_sums (l i)) s)
        ==> ((\x. vsum k (\i. f i x)) family_sums (vsum k l)) s`,
  MATCH_ACCEPT_TAC FAMILY_SUMS_VSUM);;

the_interface := mf_eis2_saved_interface;;
