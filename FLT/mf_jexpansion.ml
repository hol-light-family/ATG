(* ========================================================================= *)
(* The q-expansion of the modular invariant j = E4^3/Delta                   *)
(* (JINV_QEXPANSION):                                                        *)
(*   q j(z) = sum_(n>=0) c(n) q^n   on the upper half-plane                  *)
(* with integer c(n) and c(0) = 1, c(1) = 744, c(2) = 196884,                *)
(* c(3) = 21493760, that is, j = 1/q + 744 + 196884 q + 21493760 q^2 + ...   *)
(* (QJ_INTEGRAL, QJ_COEFF_SMALL).                                            *)
(*                                                                           *)
(* q j has a width-1 q-expansion (QEXP1_QJ): it is holomorphic on the        *)
(* upper half-plane                                                          *)
(* (QJ_HOLOMORPHIC), has period 1 by the invariance of j under T, and is     *)
(* bounded at infinity (QJ_BOUNDED, from KLEIN_J_QSERIES of                  *)
(* Modular/klein_j.ml). Delta/q = sum tau(n+1) q^n                           *)
(* (QEXP1_DELTA_DIV_Q, from QEXPANSION_SHIFT) is a power series with integer *)
(* coefficients and constant term 1. Since (Delta/q) (q j) = E4^3 = E4 E8    *)
(* (EISNORM_4_SQUARED), the coefficients satisfy                             *)
(*   sum_(i<=n) tau(i+1) c(n-i) = a_(E4 E8)(n)                 (QJ_CAUCHY)   *)
(* and division by an integral power series with constant term 1 keeps       *)
(* multiples of m (ZMULTIPLE_UNIT_DIV of mf_sturmcong.ml, the general form   *)
(* of ZMULTIPLE_DELTA_DIV there). With m = 1 and the integrality             *)
(* of E4 E8 this gives QJ_INTEGRAL. The values follow from the relation at   *)
(* n = 0, ..., 3, with tau(1..4) = 1, -24, 252, -1472 (RTAU_3_4) and the     *)
(* coefficients 1, 240, 2160, 6720 of E4 and 1, 480, 61920, 1050240 of E8.   *)
(* ========================================================================= *)

needs "FLT/mf_sturmcong.ml";;
let mf_jexpansion_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Delta/q = sum tau(n+1) q^n, and q j = q E4^3/Delta has a q-expansion.     *)
(* ------------------------------------------------------------------------- *)

let QEXP1_DELTA_DIV_Q = prove
 (`qexp1 (\z. modular_discriminant z / nome (&1) z) /\
   qcoefficient (&1) (\z. modular_discriminant z / nome (&1) z) =
       \n. rtau(n + 1)`,
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\n. rtau(n + 1) * nome (&1) z pow n) sums
             (modular_discriminant z / nome (&1) z)) (from 0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`&1`; `modular_discriminant`; `rtau`; `1`] QEXPANSION_SHIFT)
    THEN
    REWRITE_TAC[REAL_LT_01; COMPLEX_POW_1; ARITH_RULE `n < 1 <=> n = 0`;
      FORALL_UNWIND_THM2; RTAU_0_1] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[rtau; REWRITE_RULE[qexp1] QEXP1_DELTA]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `qcoefficient (&1) (\z. modular_discriminant z / nome (&1) z) =
      \n. rtau(n + 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC QCOEFF_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[qexp1]);;

let QJ_HOLOMORPHIC = prove
 (`(\z. nome (&1) z * klein_j z) holomorphic_on upper_halfplane`,
  SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_NOME; HOLOMORPHIC_ON_KLEIN_J;
           ETA_AX]);;

let QJ_BOUNDED = prove
 (`bounded_at_infinity (\z. nome (&1) z * klein_j z)`,
  REWRITE_TAC[bounded_at_infinity] THEN MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
  MAP_EVERY EXISTS_TAC
   [`&1`; `qcoefficient (&1) (\z. nome (&1) z * klein_j z)`; `&0`] THEN
  SIMP_TAC[REAL_LT_01; GSYM IN_UPPER_HALFPLANE; KLEIN_J_QSERIES]);;

let QEXP1_QJ = prove
 (`qexp1 (\z. nome (&1) z * klein_j z)`,
  ASM_SMT_TAC[qexp1; QCOEFF; REAL_LT_01; QJ_HOLOMORPHIC; QJ_BOUNDED;
    KLEIN_J_FRACTIONAL_LINEAR; FRACTIONAL_LINEAR_T; MAT2_T_IN_SL2Z;
    QNOME_ADD_PERIOD]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of q j: integrality and the first values.                *)
(* ------------------------------------------------------------------------- *)

let QJ_CAUCHY = prove
 (`!n. vsum(0..n) (\i. rtau(i + 1) *
                       qcoefficient (&1) (\z. nome (&1) z * klein_j z) (n - i))
                           =
       qcoefficient (&1) (\z. eisenstein_e 4 z * eisenstein_e 8 z) n`,
  MP_TAC(ISPECL
         [`\z. modular_discriminant z / nome (&1) z`; `\z. nome (&1) z *
          klein_j z`]
         QEXP1_MUL) THEN
  REWRITE_TAC[QEXP1_DELTA_DIV_Q; QEXP1_QJ] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `qcoefficient (&1)
       (\z. modular_discriminant z / nome (&1) z * (nome (&1) z * klein_j z)) =
    qcoefficient (&1) (\z. eisenstein_e 4 z * eisenstein_e 8 z)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP EISNORM_4_SQUARED) THEN
    REWRITE_TAC[klein_j] THEN
    MP_TAC(SPECL [`&1`; `z:complex`] NOME_NZ) THEN
    MP_TAC(SPEC_ALL MODULAR_DISCRIMINANT_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let QJ_INTEGRAL = prove
 (`!n. ?x. integer x /\
  qcoefficient (&1) (\z. nome (&1) z * klein_j z) n = Cx x`,
  REWRITE_TAC[GSYM ZMULTIPLE_ONE] THEN GEN_TAC THEN
  MP_TAC(ISPECL [`&1:int`; `\i. rtau(i + 1)`;
                 `qcoefficient (&1) (\z. nome (&1) z * klein_j z)`; `n:num`]
         ZMULTIPLE_UNIT_DIV) THEN
  ASM_SMT_TAC[QJ_CAUCHY; RTAU_0_1; TAUZ; ZMULTIPLE_ONE;
    ZQEXP_QCOEFF; ZQEXP_MUL; ZQEXP_EISNORM_4; ZQEXP_EISNORM_8]);;

let VSUM_NUMSEG_3 = prove
 (`!f:num->real^N. vsum(0..3) f = f 0 + f 1 + f 2 + f 3`,
  ASM_SMT_TAC[VSUM_CLAUSES_NUMSEG; VSUM_NUMSEG_012; VECTOR_ADD_AC]);;

let RTAU_3_4 = prove
 (`rtau 3 = Cx(&252) /\ rtau 4 = --Cx(&1472)`,
  REWRITE_TAC[TAUZ; TAUZ_3; TAUZ_4; int_neg_th; int_of_num_th; CX_NEG]);;

let QJ_COEFF_SMALL = prove
 (`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 0 = Cx(&1) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 1 = Cx(&744) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 2 = Cx(&196884) /\
   qcoefficient (&1) (\z. nome (&1) z * klein_j z) 3 = Cx(&21493760)`,
  MP_TAC(SPEC `3` QJ_CAUCHY) THEN MP_TAC(SPEC `2` QJ_CAUCHY) THEN
  MP_TAC(SPEC `1` QJ_CAUCHY) THEN MP_TAC(SPEC `0` QJ_CAUCHY) THEN
  SIMP_TAC[QCOEFF_EISNORM_MUL; ARITH] THEN
  REWRITE_TAC[VSUM_NUMSEG_012; VSUM_NUMSEG_3] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EISNCOEFF_4_8; DIVISOR_SUM_1; DSIGMA_2; DSIGMA_3;
              RTAU_0_1; RTAU_2; RTAU_3_4] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 3`,`c3:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 2`,`c2:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 1`,`c1:complex`)
  THEN
  SPEC_TAC(`qcoefficient (&1) (\z. nome (&1) z * klein_j z) 0`,`c0:complex`)
  THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* j = 1/q + 744 + 196884 q + 21493760 q^2 + ... with integer coefficients.  *)
(* ------------------------------------------------------------------------- *)

let JINV_QEXPANSION = prove
 (`?c. (!n. integer(c n)) /\
       c 0 = &1 /\ c 1 = &744 /\ c 2 = &196884 /\ c 3 = &21493760 /\
       !z. z IN upper_halfplane
           ==> ((\n. Cx(c n) * nome (&1) z pow n) sums
                (nome (&1) z * klein_j z)) (from 0)`,
  MP_TAC QJ_INTEGRAL THEN REWRITE_TAC[SKOLEM_THM; FORALL_AND_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:num->real` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC QJ_COEFF_SMALL THEN ASM_REWRITE_TAC[CX_INJ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[REWRITE_RULE[qexp1] QEXP1_QJ]);;
the_interface := mf_jexpansion_saved_interface;;
