(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,k), k >= 11: the family of forms with   *)
(* leading coefficient zero (the axis). There the radial test with the       *)
(* witness (1,0) already excludes large discriminants, and the estimate is   *)
(* done once, symbolically: |disc| <= 204 b^2. This removes most of the      *)
(* enumeration in that family.                                               *)
(*                                                                           *)
(* Main results:                                                             *)
(*   BEAL_MORDELL_SCORE_UPPER  a case f m t has score(t) < (2^65)^3          *)
(*   BEAL_MORDELL_CASE_AXIS    a case (a,b,c,d,B) m t with a = 0 has         *)
(*                             |disc| <= 204 b^2                             *)
(*                                                                           *)
(* Proof of BEAL_MORDELL_CASE_AXIS: for a = 0 one has A = b^2, F(1,0) = 0,   *)
(* H(1,0) = A and score(1,0) = A^3. If |disc| > 204 A, then                  *)
(* BEAL_MORDELL_DET_CONGRUENCE with p = (1,0), n = F(t) = |disc|^m, k = 3    *)
(* gives 68^5 <= 3 |det|, so |det| >= 480000000; BEAL_MORDELL_SCORE_BOUND    *)
(* and BEAL_MORDELL_SCORE_UPPER then give                                    *)
(* (A 2^65)^3 <= (|disc| det^2)^3 <= A^3 score(t) < (A 2^65)^3.              *)
(* The closed numerical facts used: (2^64)^3 + 2^168 < (2^65)^3 and          *)
(* 2^65 <= 204 * 480000000^2.                                                *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   BEAL_MORDELL_AXIS_POW_SPLIT  x (x^m)^2 = x^(2m+1) over the integers     *)
(*   BEAL_MORDELL_AXIS_LEMMA      the arithmetic of BEAL_MORDELL_CASE_AXIS   *)
(*                                for integer variables A, Z, D, S (H(1,0),  *)
(*                                |disc|, det((1,0),t), score(t)): from      *)
(*                                0 < A, 5 <= m, D <> 0, 0 < Z,              *)
(*                                Z^m | 3 (3 A)^m D,                         *)
(*                                (Z D^2)^3 <= A^3 S and S < (2^65)^3        *)
(*                                follows Z <= 204 A                         *)
(*                                                                           *)
(* The cubic is a tuple, so the leading coefficient zero is the hypothesis   *)
(* a = &0 on the first component. The part of the proof of                   *)
(* BEAL_MORDELL_CASE_AXIS after the facts about the cubic (from              *)
(* 68^5 <= 3 |det| to the final chain) is done once for integer variables in *)
(* BEAL_MORDELL_AXIS_LEMMA, and the theorem is its instance with the         *)
(* identities BEAL_MORDELL_F_ONE, BEAL_MORDELL_H_ONE. The lemma uses         *)
(* INT_DIVIDES_LE, BEAL_MORDELL_BOUNDS_CUBE_MONO, INT_LE_MUL2 and            *)
(* BEAL_MORDELL_BOUNDS_DET_BOUND, and INT_ARITH on generalized terms.        *)
(*                                                                           *)
(* Needs: Beal/beal_mordell_cubic.ml, Beal/beal_mordell_equations.ml,        *)
(* Beal/beal_mordell_bounds.ml (beal_mordell_score,                          *)
(* BEAL_MORDELL_SCORE_BOUND, BEAL_MORDELL_BOUNDS_CUBE_MONO,                  *)
(* BEAL_MORDELL_BOUNDS_DET_BOUND), Beal/beal_mordell_congruence.ml           *)
(* (BEAL_MORDELL_DET_CONGRUENCE).                                            *)
(* Priority: num; integers annotated.                                        *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_mordell_cubic.ml";;
needs "Beal/beal_mordell_equations.ml";;
needs "Beal/beal_mordell_bounds.ml";;
needs "Beal/beal_mordell_congruence.ml";;

prioritize_real();;
prioritize_num();;

(* x (x^m)^2 = x^(2m+1) *)

let BEAL_MORDELL_AXIS_POW_SPLIT = prove
 (`!(x:int) m. x * (x pow m) pow 2 = x pow (2 * m + 1)`,
  ASM_SMT_TAC[INT_POW_ADD; INT_POW_POW]);;

let BEAL_MORDELL_SCORE_UPPER = prove
 (`!f m t. beal_mordell_case f m t
           ==> beal_mordell_score f t < (&2 pow 65) pow 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEAL_MORDELL_CASE_ALT] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_mordell_score] THEN
  SUBGOAL_THEN
   `abs(beal_mordell_disc f) * beal_mordell_fval f t pow 2 <= &2 pow 167`
  MP_TAC THENL
   [ASM_REWRITE_TAC[BEAL_MORDELL_AXIS_POW_SPLIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_mordell_disc f * beal_mordell_fval f t pow 2 <=
    abs(beal_mordell_disc f) * beal_mordell_fval f t pow 2`
  MP_TAC THENL
   [MATCH_MP_TAC INT_LE_RMUL THEN REWRITE_TAC[INT_ABS_LE; INT_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `beal_mordell_hval f t pow 3 <= (&2 pow 64) pow 3` MP_TAC THENL
   [MATCH_MP_TAC BEAL_MORDELL_BOUNDS_CUBE_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic of BEAL_MORDELL_CASE_AXIS for integer variables:           *)
(* A = b^2 = H(1,0), Z = |disc|, D = det((1,0),t), S = score(t), and         *)
(* F(t) = Z^m.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_MORDELL_AXIS_LEMMA = prove
 (`!m (A:int) Z D S.
        &0 < A /\ 5 <= m /\ ~(D = &0) /\ &0 < Z /\
        Z pow m divides &3 * (&3 * A) pow m * D /\
        (Z * D pow 2) pow 3 <= A pow 3 * S /\
        S < (&2 pow 65) pow 3
        ==> Z <= &204 * A`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&68:int) pow 5 <= &3 * abs D` ASSUME_TAC THENL
   [TRANS_TAC INT_LE_TRANS `(&68:int) pow m` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[INT_POW_MONO];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (Z:int) pow m /\ &0 < (&3 * A:int) pow m`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC INT_POW_LT THEN ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC INT_LE_RCANCEL_IMP THEN
    EXISTS_TAC `(&3 * A:int) pow m` THEN ASM_REWRITE_TAC[GSYM INT_POW_MUL] THEN
    TRANS_TAC INT_LE_TRANS `(Z:int) pow m` THEN ASM_SMT_TAC[INT_POW_LE2;
      INT_DIVIDES_LE; INT_ABS_MUL; INT_ENTIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&480000000:int) pow 2 <= D pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MORDELL_BOUNDS_DET_BOUND THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((A:int) * &2 pow 65) pow 3 <= (Z * D pow 2) pow 3`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MORDELL_BOUNDS_CUBE_MONO THEN
    TRANS_TAC INT_LE_TRANS `(&204 * A) * (&480000000:int) pow 2` THEN
    ASM_SMT_TAC[INT_LE_MUL2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A:int) pow 3 * S < (A * &2 pow 65) pow 3` MP_TAC THENL
   [ASM_SMT_TAC[INT_POW_MUL; INT_LT_LMUL; INT_POW_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BEAL_MORDELL_CASE_AXIS = prove
 (`!a b c d B m t.
        beal_mordell_case (a,b,c,d,B) m t /\ a = &0
        ==> abs(beal_mordell_disc (a,b,c,d,B)) <= &204 * b pow 2`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a:int`; `b:int`; `c:int`; `d:int`; `B:int`; `m:num`;
    `t1:int`; `t2:int`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_mordell_case]) THEN
  SUBGOAL_THEN `beal_mordell_hess_a (&0,b,c,d,B) = b pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[beal_mordell_hess_a] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_mordell_score (&0,b,c,d,B) (&1,&0) = ((b:int) pow 2) pow 3`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[beal_mordell_score; BEAL_MORDELL_F_ONE;
      BEAL_MORDELL_H_ONE] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_MORDELL_AXIS_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`m:num`; `beal_mordell_det (&1,&0) (t1,t2)`;
    `beal_mordell_score (&0,b,c,d,B) (t1,t2)`] THEN
  ASM_SMT_TAC[INT_POW_LT; beal_mordell_det; beal_mordell_fval;
    BEAL_MORDELL_DET_CONGRUENCE; BEAL_MORDELL_F_ONE; BEAL_MORDELL_H_ONE;
    INT_DIVIDES_REFL; INT_DIVIDES_0; int_divides; BEAL_MORDELL_SCORE_BOUND;
    BEAL_MORDELL_SCORE_UPPER; beal_mordell_normal]);;
