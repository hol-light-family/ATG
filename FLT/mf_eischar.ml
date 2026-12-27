(* ========================================================================= *)
(* A lemma on Dirichlet characters.                                          *)
(* DIRICHLET_CHARACTER_NORM_LE: the values of a Dirichlet character have     *)
(* norm at most 1.                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 43 theorems of this file is kept.    *)

needs "FLT/mf_heckesmall.ml";;
let mf_eischar_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The values of a Dirichlet character have norm at most 1.                  *)
(* ------------------------------------------------------------------------- *)

let DIRICHLET_CHARACTER_NORM_LE = prove
 (`!d c n. dirichlet_character d c ==> norm(c n) <= &1`,
  ASM_SMT_TAC[DIRICHLET_CHARACTER_NORM]);;

the_interface := mf_eischar_saved_interface;;
