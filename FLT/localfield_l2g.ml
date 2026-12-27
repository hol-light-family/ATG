(* ========================================================================= *)
(* Local fields: the Gauss norm bound for the value of a polynomial at a     *)
(* nonarchimedean absolute value                                             *)
(* (NONARCHIMEDEAN_ABSOLUTE_VALUE_POLY_EVAL_LE_GAUSS).                       *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 50 theorems of this file is kept.    *)

needs "FLT/localfield_cyclo.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "FLT/infgalois.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/cyclotomic_integers.ml";;

(* The Gauss norm bound: for a nonarchimedean absolute value v, c >= 0 and   *)
(* v(z) <= c, v(p(z)) is at most every bound b of the v(coeff n p) * c^n     *)
(* (the Gauss norm of p, inlined as its least-bound property).               *)

let NONARCHIMEDEAN_ABSOLUTE_VALUE_POLY_EVAL_LE_GAUSS = prove
 (`!(r:A ring) (v:A->real) c p z b.
        nonarchimedean_absolute_value r v /\ &0 <= c /\
        p IN ring_carrier(poly_ring r (:1)) /\ z IN ring_carrier r /\
        v z <= c /\ (!n. v(coeff n p) * c pow n <= b)
        ==> v(poly_eval r p z) <= b`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  SUBGOAL_THEN `!i. coeff i p IN ring_carrier(r:A ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ring_carrier(poly_ring (r:A ring) (:1))` THEN
    SIMP_TAC[POLY_RING; IN_ELIM_THM; ring_polynomial; ring_powerseries;
             COEFF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (v:A->real)(ring_pow r z i) <= c pow i` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN ASM_CASES_TAC `ring_1 r:A = ring_0 r` THENL
     [SUBGOAL_THEN `ring_pow r (z:A) i = ring_0 r` SUBST1_TAC THENL
       [ASM_MESON_TAC[RING_POW; RING_MUL_LID; RING_MUL_LZERO]; ALL_TAC] THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_0; REAL_POW_LE];
      ASM_SIMP_TAC[ABSOLUTE_VALUE_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_MESON_TAC[ABSOLUTE_VALUE_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= b:real` ASSUME_TAC THENL
   [MP_TAC(ASSUME `!n. (v:A->real)(coeff n p) * c pow n <= b`) THEN
    DISCH_THEN(MP_TAC o SPEC `0:num`) THEN
    REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x:real ==> x <= b ==> &0 <= b`) THEN
    ASM_MESON_TAC[ABSOLUTE_VALUE_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[POLY_EVAL_EXPAND] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_POW] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(v:A->real)(coeff i p) * c pow i` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_MESON_TAC[ABSOLUTE_VALUE_POS]);;
