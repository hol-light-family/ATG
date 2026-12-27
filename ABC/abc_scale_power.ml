(* ========================================================================= *)
(* Comparing powers at the master scale: a constant c <= 10^10 times S^a     *)
(* is at most S^b when a < b.                                                *)
(*                                                                           *)
(* Encoding: scales as in ABC/abc_scale.ml (s:real#num, abc_scale s).        *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_scale_bounds.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_SCALE_MUL_POWER_LE = prove
 (`!(s:real#num) (c:real) (a:num) (b:num).
        abc_scale s /\ c <= &10 pow 10 /\ a < b
        ==> c * abc_scale_s s pow a <= abc_scale_s s pow b`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abc_scale_s s pow (a + 1)` THEN
  ASM_SMT_TAC[REAL_POW_ADD; REAL_LE_RMUL;
    REAL_POW_LE; abc_scale;
    REAL_POW_MONO]);;
