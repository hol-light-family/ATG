(* ========================================================================= *)
(* The derivative of Delta and Ramanujan's recursion for tau. From           *)
(* Delta' = 2 pi i E2 Delta (HAS_COMPLEX_DERIVATIVE_DELTA of mf_level1.ml):  *)
(*   D Delta = E2 Delta                                                      *)
(* (QDERIV_DELTA), and comparing the coefficients of q^n                     *)
(* (QEXP1_QDERIV, QEXP1_MUL, VSUM_CONV_ENDS, tau(0) = 0), for n >= 1         *)
(*   (n - 1) tau(n) = -24 sum_(m=1)^(n-1) sigma(m) tau(n-m)                  *)
(* (TAU_RECURSION for rtau, TAUZ_RECURSION for the integer values tauz).     *)
(* From tau(1) = 1 and tau(2) = -24 it gives tau(3) = 252 and tau(4) = -1472 *)
(* (TAUZ_3, TAUZ_4, with sigma_k(3) = 1 + 3^k, DSIGMA_3).                    *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

needs "FLT/mf_ramanujanode.ml";;
let mf_taurec_saved_interface = !the_interface;;
prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* D Delta = E2 Delta, and Ramanujan's recursion for tau.                    *)
(* ------------------------------------------------------------------------- *)

let QEXP1_DELTA = prove
 (`qexp1 modular_discriminant`,
  MATCH_MP_TAC QEXP1_GAMMA0 THEN MAP_EVERY EXISTS_TAC [`12`; `1`] THEN
  SIMP_TAC[GAMMA0_1; CUSP_FORM_IMP_MODULAR_FORM; DELTA_CUSP_FORM]);;

let QDERIV_DELTA = prove
 (`!z. z IN upper_halfplane
  ==> qderiv modular_discriminant z = mf_e2 z * modular_discriminant z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[qderiv] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE o
              MATCH_MP HAS_COMPLEX_DERIVATIVE_DELTA) THEN
  MP_TAC PI_NZ THEN MP_TAC II_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  CONV_TAC COMPLEX_FIELD);;

let TAU_RECURSION = prove
 (`!n. 1 <= n
       ==> Cx(&n - &1) * rtau n =
           --Cx(&24) *
           vsum (1..n-1) (\m. Cx(&(divisor_sum 1 m)) * rtau (n - m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `qcoefficient (&1) (qderiv modular_discriminant) n =
       qcoefficient (&1) (\z. mf_e2 z * modular_discriminant z) n`
  MP_TAC THENL
   [ASM_SMT_TAC[QCOEFFICIENT_EQ_ON_UPPER_HALFPLANE; QDERIV_DELTA];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QEXP1_QDERIV; QEXP1_MUL; QEXP1_DELTA; QEXP1_E2; QCOEFF_E2;
    GSYM rtau; VSUM_CONV_ENDS] THEN
  SUBGOAL_THEN
   `vsum (1..n-1) (\i. e2coeff i * rtau (n - i)) =
    --Cx(&24) * vsum (1..n-1) (\m. Cx(&(divisor_sum 1 m)) * rtau (n - m))`
  SUBST1_TAC THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(i = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[e2coeff] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[e2coeff; RTAU_0_1; CX_SUB] THEN
  CONV_TAC COMPLEX_RING);;

let TAUZ_RECURSION = prove
 (`!n. 1 <= n
       ==> (&n - &1) * real_of_int(tauz n) =
           -- &24 *
           sum (1..n-1) (\m. &(divisor_sum 1 m) * real_of_int(tauz (n - m)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `n:num` TAU_RECURSION) THEN ASM_REWRITE_TAC[TAUZ; GSYM CX_MUL;
    VSUM_CX; GSYM CX_NEG; CX_INJ]);;

let DSIGMA_3 = prove
 (`!k. divisor_sum k 3 = 1 + 3 EXP k`,
  GEN_TAC THEN
  ASSUME_TAC DIV3 THEN
  ASM_SIMP_TAC[divisor_sum; SET_RULE `{d:A | d = a \/ d = b} = {a,b}`;
    NSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
    ARITH_EQ; EXP_ONE; ADD_CLAUSES]);;

let TAUZ_1 = prove
 (`tauz 1 = &1`,
  ASM_SMT_TAC[TAUZ; RTAU_0_1; CX_INJ]);;

let TAUZ_3 = prove
 (`tauz 3 = &252`,
  MP_TAC(SPEC `3` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_TRIV_NUMSEG; ARITH] THEN
  ASM_SMT_TAC[DIVISOR_SUM_1; DSIGMA_2; TAUZ_1; TAUZ_2]);;

let TAUZ_4 = prove
 (`tauz 4 = -- &1472`,
  MP_TAC(SPEC `4` TAUZ_RECURSION) THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[SUM_CLAUSES_LEFT; SUM_TRIV_NUMSEG; ARITH] THEN
  ASM_SMT_TAC[DIVISOR_SUM_1; DSIGMA_2; DSIGMA_3; TAUZ_1; TAUZ_2; TAUZ_3]);;
the_interface := mf_taurec_saved_interface;;
