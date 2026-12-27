(* ========================================================================= *)
(* Beal's conjecture, the bridge: the numerical facts on the three fibre     *)
(* covers. NUMERICAL: the statements on expense and valid are inequalities   *)
(* between explicit real numbers (logarithms of rationals, and the score,    *)
(* which contains exp(-sigma/2) and two square roots); the values of         *)
(* beal_cyclic_fiber_d are 3, 4, 6 (BEAL_CYCLIC_FIBER_D_THREE, _D_FOUR,      *)
(* _D_SIX).                                                                  *)
(*                                                                           *)
(* Sizes (computed outside HOL), for BEAL_CYCLIC_FIBER_EXPENSE_SIX,          *)
(* _EXPENSE_FOUR, _EXPENSE_THREE and for the third clause of                 *)
(* BEAL_CYCLIC_FIBER_VALID_SIX, _VALID_FOUR, _VALID_THREE (twice the slope   *)
(* against the sum of the two unit gains; the other two clauses of each are  *)
(* comparisons of rationals):                                                *)
(*   expense six 1   = 3.001888...   <= 3.002     margin 1.1e-4              *)
(*   expense four 1  = 2.019688...   <= 2.020     margin 3.1e-4              *)
(*   expense three 1 = 1.585541...   <= 1.586     margin 4.6e-4              *)
(*   valid six 3 .40026:    .80052 <= .8005238...   margin 3.9e-6            *)
(*   valid four 4 .54638:  1.09276 <= 1.0927794...  margin 1.9e-5            *)
(*   valid three 7 .70260:  1.4052 <= 1.4052212...  margin 2.1e-5            *)
(*                                                                           *)
(* Proofs. The six statements on expense and valid have one proof, the       *)
(* tactic beal_cyclic_fiber_numbers_tac: the definitions of the fibre        *)
(* covers and of the shapes are unfolded, which leaves one closed            *)
(* inequality for an expense and three for a valid with log, exp, sqrt, max  *)
(* and rational constants, and BEAL_NUM_TAC of Beal/beal_numerics.ml         *)
(* encloses both sides of each in rational intervals (40 bits suffice for    *)
(* all).                                                                     *)
(*                                                                           *)
(* Inputs: Beal/beal_cyclic_fiber_global.ml (definitions),                   *)
(* Beal/beal_numerics.ml (the numeric tool).                                 *)
(* Priority: num (real quantities are annotated).                            *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_cyclic_cover.ml";;
needs "Beal/beal_cyclic_jets.ml";;
needs "Beal/beal_cyclic_local.ml";;
needs "Beal/beal_cyclic_global.ml";;
needs "Beal/beal_cyclic_fiber_local.ml";;
needs "Beal/beal_cyclic_fiber_global.ml";;
needs "Beal/beal_numerics.ml";;

prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The tactic for expense and valid: unfold, then enclose.                   *)
(* ------------------------------------------------------------------------- *)

let beal_cyclic_fiber_numbers_tac =
  REWRITE_TAC[beal_cyclic_fiber_expense; beal_cyclic_fiber_valid;
              beal_cyclic_fiber_total_loss; beal_cyclic_fiber_s;
              beal_cyclic_fiber_d; beal_cyclic_fiber_k; beal_cyclic_fiber_q;
              beal_cyclic_fiber_min_m; beal_cyclic_fiber_cap;
              beal_cyclic_fiber_same; beal_cyclic_fiber_unit_gain;
              BEAL_CYCLIC_FIBER_DISTINCT; beal_cyclic_shape_delta;
              beal_cyclic_shape_e; beal_cyclic_shape_n;
              beal_cyclic_shape_score; beal_cyclic_shape_weight_log;
              beal_cyclic_budget] THEN
  BEAL_NUM_TAC;;

let BEAL_CYCLIC_FIBER_EXPENSE_SIX = prove
 (`beal_cyclic_fiber_expense beal_cyclic_fiber_six 1 <= &3002 / &1000`,
  beal_cyclic_fiber_numbers_tac);;

let BEAL_CYCLIC_FIBER_VALID_SIX = prove
 (`beal_cyclic_fiber_valid beal_cyclic_fiber_six (&3) (&40026 / &100000)`,
  beal_cyclic_fiber_numbers_tac);;

let BEAL_CYCLIC_FIBER_EXPENSE_FOUR = prove
 (`beal_cyclic_fiber_expense beal_cyclic_fiber_four 1 <= &2020 / &1000`,
  beal_cyclic_fiber_numbers_tac);;

let BEAL_CYCLIC_FIBER_EXPENSE_THREE = prove
 (`beal_cyclic_fiber_expense beal_cyclic_fiber_three 1 <= &1586 / &1000`,
  beal_cyclic_fiber_numbers_tac);;

let BEAL_CYCLIC_FIBER_VALID_FOUR = prove
 (`beal_cyclic_fiber_valid beal_cyclic_fiber_four (&4) (&54638 / &100000)`,
  beal_cyclic_fiber_numbers_tac);;

let BEAL_CYCLIC_FIBER_VALID_THREE = prove
 (`beal_cyclic_fiber_valid beal_cyclic_fiber_three (&7) (&70260 / &100000)`,
  beal_cyclic_fiber_numbers_tac);;

let BEAL_CYCLIC_FIBER_D_THREE = prove
 (`beal_cyclic_fiber_d beal_cyclic_fiber_three = &3`,
  ASM_SMT_TAC[beal_cyclic_fiber_d; beal_cyclic_fiber_k; beal_cyclic_fiber_s;
    beal_cyclic_shape_n]);;

let BEAL_CYCLIC_FIBER_D_FOUR = prove
 (`beal_cyclic_fiber_d beal_cyclic_fiber_four = &4`,
  ASM_SMT_TAC[beal_cyclic_fiber_d; beal_cyclic_fiber_k; beal_cyclic_fiber_s;
    beal_cyclic_shape_n]);;

let BEAL_CYCLIC_FIBER_D_SIX = prove
 (`beal_cyclic_fiber_d beal_cyclic_fiber_six = &6`,
  ASM_SMT_TAC[beal_cyclic_fiber_d; beal_cyclic_fiber_k; beal_cyclic_fiber_s;
    beal_cyclic_shape_n]);;
