(* ========================================================================= *)
(* A link in the chain of loads: this file loads FLT/mf_ramanujan.ml. Its    *)
(* one theorem, CPOW_NUM_MUL, says that (m n)^s = m^s n^s for natural        *)
(* numbers m and n and complex s.                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 32 theorems of this file is kept.    *)

needs "FLT/mf_ramanujan.ml";;
let mf_lseries_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

let CPOW_NUM_MUL = prove
 (`!m n s. Cx(&(m * n)) cpow s = Cx(&m) cpow s * Cx(&n) cpow s`,
  ASM_SMT_TAC[REAL_OF_NUM_MUL; CX_MUL; CPOW_MUL_REAL; REAL_CX; RE_CX]);;

the_interface := mf_lseries_saved_interface;;
