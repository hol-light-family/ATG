(* ========================================================================= *)
(* Interface for the end of section 4: residuals for the three entries give  *)
(* polynomial certificates (degree s^2 D, radius rho D, D = T p^(s-1)) for   *)
(* the reductions mod p of the integral probes abc_rational_form_s at the    *)
(* target.                                                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - No constant names this split lemma. It is stated and proved in one      *)
(*   piece as ABC_RATIONAL_SPLIT_LEMMA in ABC/abc_rational_split.ml          *)
(*   (encoding in the header of that file), which is cited directly where    *)
(*   the split lemma is used.                                                *)
(* - This file binds nothing. It loads what the statement is made of:        *)
(*   residuals (ABC/abc_rational_residual_condition.ml) and certificates     *)
(*   (ABC/abc_certificate.ml).                                               *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_certificate.ml";;
needs "ABC/abc_rational_residual_condition.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
