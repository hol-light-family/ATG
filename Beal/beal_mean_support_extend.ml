(* ========================================================================= *)
(* Library support of Beal/beal_mean_solve.ml: a statement about real vector *)
(* spaces of functions.                                                      *)
(*                                                                           *)
(*   BEAL_ASYM_SUPPORT_LINEAR_EXTENSION of                                   *)
(*   Beal/beal_asymptotic_support_extend.ml (this file loads that file and   *)
(*   has no theorem of its own)                                              *)
(*     a linear functional on a linear subspace W of the real functions on   *)
(*     a type extends to a linear functional on ALL functions.               *)
(*                                                                           *)
(* Used in Beal/beal_mean_solve.ml to extend the functional found on the     *)
(* bounded functions to all functions (a mean is linear on all functions).   *)
(* The same fact gives the linear standard part (Beal/beal_asymptotic.ml,    *)
(* BEAL_ASYM_ST_EXISTS: take W the convergent families and f the limit).     *)
(* Proof (in Beal/beal_asymptotic_support_extend.ml): by Zorn's lemma        *)
(* (ZL_SUBSETS_UNIONS_NONEMPTY) on the graphs of linear functionals on       *)
(* subspaces that contain the graph of f; a maximal graph is total, because  *)
(* a graph whose domain misses z extends by z |-> &0 to the span.            *)
(* LIB_RIESZ_HAHN_BANACH (Tensor/lib_riesz_extension.ml) does not give it:   *)
(* that theorem cannot do without the dominating functional.                 *)
(* Inputs: Beal/beal_asymptotic_support_extend.ml.                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_asymptotic_support_extend.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

type_invention_error := false;;
