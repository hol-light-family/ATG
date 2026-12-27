(* ========================================================================= *)
(* Width boxes, for K = Q: the width box rh_width_box h is the set of the    *)
(* integers x with rh_width_le x h (RH/rh_primes_digit_defs.ml); it is the   *)
(* segment of the integers from -N to N for a natural number N with          *)
(* N <= exp h (RH_WIDTH_BOX_EQ_SEG).                                         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Library/floor.ml";;
needs "RH/rh_primes_digit_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_width_box = new_definition
 `rh_width_box (h:real) = {x:int | rh_width_le x h}`;;

let RH_WIDTH_BOX_EQ_SEG = prove
 (`!h. ?N. rh_width_box h = {x:int | --(&N) <= x /\ x <= &N} /\ &N <= exp h`,
  GEN_TAC THEN MP_TAC(SPEC `exp h` FLOOR_POS) THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; rh_width_box; IN_ELIM_THM; rh_width_le] THEN
    X_GEN_TAC `x:int` THEN
    SUBGOAL_THEN `abs(real_of_int x) <= exp h <=> abs(real_of_int x) <= &N`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_LE_FLOOR; INTEGER_ABS; INTEGER_REAL_OF_INT];
      REWRITE_TAC[int_le; int_neg_th; int_of_num_th] THEN REAL_ARITH_TAC];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[FLOOR]]);;
