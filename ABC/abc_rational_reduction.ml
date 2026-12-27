(* ========================================================================= *)
(* Theorem A reduced to the finite obstruction: the finite obstruction       *)
(* implies the finite-list result ABC_RATIONAL_FORBIDDEN (through the        *)
(* integer obstruction, the target lemma from the auxiliary and bad-ratio    *)
(* bounds, the probe lemma, the residual lemma from stability and the        *)
(* split lemma), hence the abc conjecture.                                   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The finite obstruction is not a hypothesis: it is the theorem           *)
(*   ABC_FINITE_OBSTRUCTION of ABC/abc_assembly_assemble.ml (number fields   *)
(*   inside C, header of ABC/abc_obstruction.ml), cited inside the proof     *)
(*   of ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION               *)
(*   (ABC/abc_rational_transfer.ml). The conjecture is abc_conjecture        *)
(*   (ABC/abc_basic.ml); the finite-list result has no constant of its       *)
(*   own.                                                                    *)
(* - The finite-list result is the theorem ABC_RATIONAL_FORBIDDEN of         *)
(*   ABC/abc_rational_assembly.ml. The reduction is ABC_RATIONAL_REDUCTION,  *)
(*   which states abc_conjecture; it is proved in                            *)
(*   ABC/abc_rational_deduction.ml (ABC_RATIONAL_FORBIDDEN is cited inside   *)
(*   the proof of ABC_RATIONAL_DEDUCTION_EXCEPTIONAL_BOUND).                 *)
(* - The integer obstruction, the target lemma, the probe lemma, the         *)
(*   residual lemma and the split lemma                                      *)
(*   (ABC_RATIONAL_INTEGER_OBSTRUCTION_OF_FINITE_OBSTRUCTION,                *)
(*   ABC_VANISHING_TARGET_OF_AUX_BAD, ABC_RATIONAL_PROBE_LEMMA,              *)
(*   ABC_RATIONAL_RESIDUAL_OF_STABILITY, ABC_RATIONAL_SPLIT_LEMMA) are       *)
(*   cited inside the proofs of ABC/abc_rational_selection.ml and            *)
(*   ABC/abc_rational_assembly.ml; the theorems behind them are cited        *)
(*   inside the proofs as well: ABC_COUNT_AUX_BOUND and ABC_ZERO_BAD_BOUND   *)
(*   in the proof of ABC_VANISHING_TARGET_OF_AUX_BAD,                        *)
(*   ABC_VANISHING_STABILITY in the proof of                                 *)
(*   ABC_RESIDUAL_LOW_PENALIZED_LEMMA (ABC/abc_residual_extract.ml).         *)
(* - This file binds no name: it loads the files of the rational part for    *)
(*   ABC/abc_conjecture.ml.                                                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_count_main.ml";;
needs "ABC/abc_obstruction.ml";;
needs "ABC/abc_rational_assembly.ml";;
needs "ABC/abc_rational_deduction.ml";;
needs "ABC/abc_rational_list_bound.ml";;
needs "ABC/abc_rational_probes_main.ml";;
needs "ABC/abc_rational_residual.ml";;
needs "ABC/abc_rational_split.ml";;
needs "ABC/abc_rational_transfer.ml";;
needs "ABC/abc_vanishing_stability.ml";;
needs "ABC/abc_vanishing_target.ml";;
needs "ABC/abc_zero_main.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
