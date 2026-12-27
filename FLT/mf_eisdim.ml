(* Pruned for this repository: 1 of the 47 theorems of this file is kept.    *)
(* The file stays for it, for what it loads and for the parser state that it *)
(* sets.                                                                     *)

needs "FLT/mf_eisbasis.ml";;
let mf_eisdim_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Counting the characters mod m by their primitive parts.                   *)
(* ------------------------------------------------------------------------- *)

let CARD_DIRICHLET_CHARACTERS_NZ = prove
 (`!d. ~(d = 0) ==> CARD {c | dirichlet_character d c} = phi d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:num`; `1`] DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_SUM_OVER_CHARACTERS_INEXPLICIT; CONG_REFL;
               ARITH_RULE `~(d = 0) ==> 1 <= d`] THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]);;

the_interface := mf_eisdim_saved_interface;;
