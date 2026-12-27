(* ========================================================================= *)
(* Existence of the clock correction formula (one job at the formal          *)
(* level), combining the algebraic correction template with its efficient    *)
(* realization by represented formulas.                                      *)
(*                                                                           *)
(* Encoding. The statement is rh_clock_formula_thm cty rty of                *)
(* RH/rh_clock_formula_api.ml, polymorphic in the cell type C and the        *)
(* ring type R with phantom arguments; the theorem RH_CLOCK_FORMULA_THM      *)
(* holds for all of them. Proof: RH_CLOCK_FORMULA_OF_TEMPLATE                *)
(* (RH/rh_clock_formula_assemble.ml) applied to                              *)
(* RH_CLOCK_WINDOW_HAS_TEMPLATE (RH/rh_clock_window_template.ml).            *)
(*                                                                           *)
(* Priority: prioritize_real (stated in the preamble).                       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_clock_formula_api.ml";;
needs "RH/rh_clock_window_template.ml";;
needs "RH/rh_clock_formula_assemble.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_CLOCK_FORMULA_THM = prove
 (`!(cty:C->bool) (rty:R->bool). rh_clock_formula_thm cty rty`,
  ASM_SMT_TAC[RH_CLOCK_FORMULA_OF_TEMPLATE; RH_CLOCK_WINDOW_HAS_TEMPLATE]);;
