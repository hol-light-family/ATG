(* ========================================================================= *)
(* Beal's conjecture, signature (3,5,5): a primitive solution of             *)
(* x^5 + y^5 = z^3 has |x| + |y| >= 6954^3.                                  *)
(*                                                                           *)
(* This file has one statement, BEAL_PAIR_FIFTH_LOWER. It is proved from     *)
(* BEAL_PAIR_FIFTH_DESCENT (Beal/beal_pair_fifth_descent.ml), the five       *)
(* split theorems BEAL_PAIR_FIFTH_SPLIT00, _SPLIT01, _SPLIT02, _SPLIT10,     *)
(* _SPLIT12 (Beal/beal_pair_fifth_split.ml) and BEAL_PAIR_FIFTH_OTHER01,     *)
(* _OTHER11 (Beal/beal_pair_divisibility.ml): with the descent data b,       *)
(* d < 2, u < 3,                                                             *)
(*   (0,0): the product P = 2607646983940621856686351 of the ten wheel       *)
(*          primes divides x y, and 6954^6 < P;                              *)
(*   (0,1): 2, 3, 19, 61 divide b, so 6954 divides b and                     *)
(*          6954^3 <= |b|^3 <= |x + y|;                                      *)
(*   (1,0): 8401 = 31 * 271 divides b;                                       *)
(*   (0,2), (1,1), (1,2): impossible.                                        *)
(*                                                                           *)
(* The inequality is one of integers, with abs on the integers; the bounds   *)
(* from divisibility are by INT_DIVIDES_LE.                                  *)
(*                                                                           *)
(* Used in Beal/beal_pair.ml (BEAL_PAIR_TWO_FIFTH_SORTED cites the           *)
(* theorem).                                                                 *)
(* Priority: num (integer variables are annotated).                          *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_pair_fifth_base.ml";;
needs "Beal/beal_pair_fifth_ring.ml";;
needs "Beal/beal_pair_fifth_pid.ml";;
needs "Beal/beal_pair_fifth_units.ml";;
needs "Beal/beal_pair_fifth_descent.ml";;
needs "Beal/beal_pair_fifth_split.ml";;
needs "Beal/beal_pair_divisibility.ml";;

prioritize_real();;
prioritize_num();;

let BEAL_PAIR_FIFTH_LOWER = prove
 (`!(x:int) (y:int) (z:int).
        ~(x = &0) /\ ~(y = &0) /\ ~(z = &0) /\ coprime(x,y) /\
        x pow 5 + y pow 5 = z pow 3
        ==> &6954 pow 3 <= abs x + abs y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_DESCENT) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [beal_pair_fifth_conditions]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(b:int = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(x:int) pow 5 + y pow 5 = z pow 3` THEN
    UNDISCH_TAC `x + y:int = &25 pow d * &0 pow 3` THEN
    REWRITE_TAC[INT_POW_ZERO; ARITH_EQ; INT_MUL_RZERO] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP (INT_ARITH
     `x + y:int = &0 ==> y = --x`)) THEN
    ASM_SMT_TAC[INT_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&6954 <= abs(b:int) ==> &6954 pow 3 <= abs(x:int) + abs(y:int)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    TRANS_TAC INT_LE_TRANS `abs(b:int) pow 3` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_POW_LE2 THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC INT_LE_TRANS `abs(x + y:int)` THEN
    CONJ_TAC THENL [ALL_TAC; INT_ARITH_TAC] THEN
    ASM_REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM INT_MUL_LID] THEN
    ASM_SMT_TAC[INT_LE_RMUL; INT_POW_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d = 0 \/ d = 1) /\ (u = 0 \/ u = 1 \/ u = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl))) THENL
   [MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_SPLIT00) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN
    ASM_REWRITE_TAC[INT_ENTIRE; INT_ABS_MUL; INT_ABS_NUM] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs(x:int) * abs(y:int) <= &6954 pow 3 * &6954 pow 3`
    MP_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL2 THEN REPEAT CONJ_TAC THEN ASM_INT_ARITH_TAC;
      ASM_SMT_TAC[]];
    MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_OTHER01) THEN
    MP_TAC(SPEC_ALL BEAL_PAIR_FIFTH_SPLIT01) THEN
    ASM_REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE o
      beal_pair_fifth_product_rule o CONJUNCTS) THEN
    ASM_REWRITE_TAC[INT_ABS_NUM];
    ASM_MESON_TAC[BEAL_PAIR_FIFTH_SPLIT02];
    ASM_SMT_TAC[BEAL_PAIR_FIFTH_SPLIT10; INT_DIVIDES_LE];
    ASM_MESON_TAC[BEAL_PAIR_FIFTH_OTHER11];
    ASM_MESON_TAC[BEAL_PAIR_FIFTH_SPLIT12]]);;
