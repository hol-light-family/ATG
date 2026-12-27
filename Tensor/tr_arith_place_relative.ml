(* ========================================================================= *)
(* Relative notions for an extension of number fields. This file binds no    *)
(* name: it loads Tensor/tr_arith_place_approx.ml for                        *)
(* Tensor/tr_arith_place_relative_lemmas.ml. Conventions: see the header of  *)
(* Tensor/tr_arith_place_defs.ml.                                            *)
(*                                                                           *)
(* No constant stands for a relative ramification index, inertia degree or   *)
(* local degree of a place. The relative degrees enter through the local     *)
(* degrees of the places, tr_arith_place_deg (ANT has the relative           *)
(* ramification indices and residue degrees: ramification_index and          *)
(* residue_degree along h).                                                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_arith_place_approx.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
