(* ========================================================================= *)
(* Three polynomial representatives of one jet (section 4.5): an auxiliary   *)
(* polynomial f of section 3, target-good (abc_vanishing_target_good) for    *)
(* the three coordinate changes abc_rational_from_dir and nonzero at the     *)
(* pair of values at the target, gives the residuals                         *)
(* abc_rational_has_residual, provided the three entry polynomials satisfy   *)
(* the addition relation at the label points and s rho <= eps / 2.           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - No constant names this residual lemma. It is stated and proved in one   *)
(*   piece as ABC_RATIONAL_RESIDUAL_OF_STABILITY in                          *)
(*   ABC/abc_rational_residual.ml (encoding in the header of that file),     *)
(*   which is cited directly where the residual lemma is used.               *)
(* - This file binds nothing. It loads what the statement is made of:        *)
(*   residuals (ABC/abc_rational_residual_condition.ml), the directions      *)
(*   abc_rational_from_dir (ABC/abc_rational_directions.ml) and              *)
(*   abc_vanishing_target_good (ABC/abc_vanishing_statement.ml).             *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_rational_residual_condition.ml";;
needs "ABC/abc_rational_directions.ml";;
needs "ABC/abc_vanishing_statement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
