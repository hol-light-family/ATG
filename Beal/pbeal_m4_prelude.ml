(* ========================================================================= *)
(* Prerequisites of the files Beal/pbeal_m4_*.ml beyond the context of       *)
(* Beal/pbeal_prelude.ml.                                                    *)
(*                                                                           *)
(* Purpose: every file Beal/pbeal_m4_*.ml starts with                        *)
(*   needs "Beal/pbeal_prelude.ml";;  needs "Beal/pbeal_m4_prelude.ml";;     *)
(* so that all of them parse and prove against the same context. This file   *)
(* only loads library files; it defines nothing.                             *)
(*                                                                           *)
(* Contents, beyond Beal/pbeal_prelude.ml:                                   *)
(* - FLT/wittvectors.ml: only for its first section of general ring          *)
(*   lemmas (RING_FRESHMAN_DIVIDES, RING_POW_PRIME_POW_CONGRUENCE), used for *)
(*   the digits of the elements of A_inf. No Witt vectors are used in the    *)
(*   files Beal/pbeal_m4_*.ml.                                               *)
(* - ANT/valuation_rank_one.ml (ALGEBRAIC_VALUATION_SUBRING_ABSOLUTE_VALUE): *)
(*   an absolute value above p on the algebraic numbers, for every prime p.  *)
(* - FLT/abvcompletioncomplete.ml (ABV_COMPLETION_COE_APPROX,                *)
(*   ABV_COMPLETION_MCOMPLETE): the completion of a field for an absolute    *)
(*   value is complete and the field is dense in it. The construction        *)
(*   itself (FLT/abvcompletion.ml) is in the base context.                   *)
(* - FLT/padiccp.ml (ABV_COMPLETION_ALGEBRAICALLY_CLOSED): the               *)
(*   completion of an algebraically closed nonarchimedean field is           *)
(*   algebraically closed.                                                   *)
(* - FLT/hochschilddiscr.ml (with FLT/formalsmooth.ml):                      *)
(*   FINITE_SEPARABLE_EXTENSION_FORMALLY_SMOOTH and                          *)
(*   FORMALLY_SMOOTH_ALGEBRA_LIFT_EPIMORPHISM, the lifting of a number field *)
(*   along a square-zero extension, for the rules of the first-order         *)
(*   coefficient (Beal/pbeal_m4_del.ml).                                     *)
(*                                                                           *)
(* type_invention_error is cleared before each file, as in                   *)
(* Beal/pbeal_prelude.ml and Tensor/lib_prelude.ml. Priority at the end:     *)
(* num.                                                                      *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;

type_invention_error := false;;
needs "FLT/wittvectors.ml";;
type_invention_error := false;;
needs "ANT/valuation_rank_one.ml";;
type_invention_error := false;;
needs "FLT/abvcompletioncomplete.ml";;
type_invention_error := false;;
needs "FLT/padiccp.ml";;
type_invention_error := false;;
needs "FLT/hochschilddiscr.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;
