(* ========================================================================= *)
(* Scalar calculations for the Bose density: the projected density           *)
(* (rh_bose_measure_axis), the mass above a projection threshold             *)
(* (rh_bose_measure_tail) and the expected hinge at a threshold              *)
(* (rh_bose_measure_potential), their derivatives, limits at infinity, and   *)
(* the sharp bound rh_bose_measure_kernel t x <= 1 / (pi x^4) (from the      *)
(* hyperbolic Lazarevic inequality, RH_BOSE_LAZAREVIC).                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The kernel is rh_bose_measure_kernel of                                *)
(*    RH/rh_pressure_measure_defs.ml. The tree has no real hyperbolic        *)
(*    functions: sinh y is written (exp y - exp(--y)) / &2, as in the        *)
(*    kernel.                                                                *)
(*  - Derivatives are (f has_real_derivative d) (atreal x); the limits at    *)
(*    infinity are (f ---> &0) at_posinfinity.                               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 15 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_pressure_measure_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_bose_measure_axis = new_definition
 `rh_bose_measure_axis (t:real) (x:real) =
    &1 / (&4 * t pow 2 *
          ((exp(x / (&2 * t)) - exp(--(x / (&2 * t)))) / &2) pow 2)`;;

let rh_bose_measure_tail = new_definition
 `rh_bose_measure_tail (t:real) (x:real) = (&1 / (exp(x / t) - &1)) / t`;;

let rh_bose_measure_potential = new_definition
 `rh_bose_measure_potential (t:real) (x:real) =
    --log(&1 - exp(--(x / t)))`;;

let RH_BOSE_SINH_POS = prove
 (`!y. (&0 < y ==> &0 < (exp y - exp(--y)) / &2) /\
       (&0 <= y ==> &0 <= (exp y - exp(--y)) / &2) /\
       &0 < (exp y + exp(--y)) / &2`,
  GEN_TAC THEN
  REWRITE_TAC[REAL_ARITH `&0 < (a - b) / &2 <=> b < a`;
              REAL_ARITH `&0 <= (a - b) / &2 <=> b <= a`;
              REAL_EXP_MONO_LT; REAL_EXP_MONO_LE] THEN
  ASM_SMT_TAC[REAL_EXP_POS_LT]);;

let RH_BOSE_MEASURE_KERNEL_NONNEG = prove
 (`!t x. &0 < t /\ &0 <= x ==> &0 <= rh_bose_measure_kernel t x`,
  ASM_SMT_TAC[rh_bose_measure_kernel; RH_BOSE_SINH_POS; REAL_LE_DIV; REAL_LE_MUL;
    REAL_POW_LE; PI_POS]);;

let RH_BOSE_MEASURE_HAS_DERIV_AT_NEG_AXIS = prove
 (`!t x. &0 < t /\ &0 < x
         ==> ((\x. --(rh_bose_measure_axis t x)) has_real_derivative
              (&2 * pi * x * rh_bose_measure_kernel t x)) (atreal x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_measure_axis; rh_bose_measure_kernel] THEN
  REAL_DIFF_TAC THEN
  SUBGOAL_THEN `&0 < (exp(x / (&2 * t)) - exp(--(x / (&2 * t)))) / &2`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_SINH_POS; REAL_LT_DIV];
    ALL_TAC] THEN
  MP_TAC PI_POS THEN UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < x` THEN
  SPEC_TAC(`exp(x / (&2 * t))`,`ep:real`) THEN
  SPEC_TAC(`exp(--(x / (&2 * t)))`,`em:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC;
    REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD]);;

let RH_BOSE_MEASURE_HAS_DERIV_AT_NEG_TAIL = prove
 (`!t x. &0 < t /\ &0 < x
         ==> ((\x. --(rh_bose_measure_tail t x)) has_real_derivative
              rh_bose_measure_axis t x) (atreal x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_measure_axis; rh_bose_measure_tail] THEN
  REAL_DIFF_TAC THEN
  SUBGOAL_THEN `exp(x / t) = exp(x / (&2 * t)) pow 2 /\
                exp(--(x / (&2 * t))) = inv(exp(x / (&2 * t)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[REAL_EXP_NEG; GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 < exp(x / (&2 * t))` MP_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LT_1; REAL_LT_DIV];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < x` THEN
  SPEC_TAC(`exp(x / (&2 * t))`,`ep:real`) THEN
  REPEAT GEN_TAC THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&1 < ep pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[real_div] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let RH_BOSE_MEASURE_HAS_DERIV_AT_NEG_POTENTIAL = prove
 (`!t x. &0 < t /\ &0 < x
         ==> ((\x. --(rh_bose_measure_potential t x)) has_real_derivative
              rh_bose_measure_tail t x) (atreal x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_bose_measure_potential; rh_bose_measure_tail] THEN
  REAL_DIFF_TAC THEN
  REWRITE_TAC[REAL_EXP_NEG] THEN
  SUBGOAL_THEN `&1 < exp(x / t)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LT_1; REAL_LT_DIV];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < x` THEN
  SPEC_TAC(`exp(x / t)`,`ep:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `inv ep < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INV_LT_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let RH_BOSE_MEASURE_TENDSTO_AXIS = prove
 (`!t. &0 < t ==> (rh_bose_measure_axis t ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `&1 + &8 / e` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= x /\ &8 / e <= x` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= &8 / e` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `s = (exp(x / (&2 * t)) - exp(--(x / (&2 * t)))) / &2` THEN
  SUBGOAL_THEN `x / (&4 * t) <= s` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    MP_TAC(SPEC `x / (&2 * t)` REAL_EXP_LE_X) THEN
    SUBGOAL_THEN `exp(--(x / (&2 * t))) <= &1` MP_TAC THENL
     [ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE; REAL_LE_DIV];
      ALL_TAC] THEN
    SUBGOAL_THEN `x / (&4 * t) = (x / (&2 * t)) / &2` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_bose_measure_axis; REAL_SUB_RZERO] THEN
  SUBGOAL_THEN `&0 < &4 * t pow 2 * s pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_POW_LT; REAL_LT_DIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_ARITH `&0 < x ==> abs x = x`;
    REAL_LT_LDIV_EQ] THEN
  SUBGOAL_THEN `x pow 2 / &4 <= &4 * t pow 2 * s pow 2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&4 * t pow 2 * (x / (&4 * t)) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < t` THEN
      CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2; REAL_POW_LE2; REAL_LT_DIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&8 * x <= e * x pow 2` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(e * x) * x` THEN ASM_SMT_TAC[REAL_LE_LDIV_EQ;
      REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `e * (x pow 2 / &4) <= e * (&4 * t pow 2 * s pow 2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_BOSE_MEASURE_TENDSTO_TAIL = prove
 (`!t. &0 < t ==> (rh_bose_measure_tail t ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `&2 / e` THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &2 / e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x / t <= exp(x / t) - &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `x / t` REAL_EXP_LE_X) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x / t` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[rh_bose_measure_tail; REAL_SUB_RZERO] THEN
  SUBGOAL_THEN `&0 < exp(x / t) - &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_ARITH `&0 < x ==> abs x = x`;
    REAL_LT_LDIV_EQ] THEN
  TRANS_TAC REAL_LTE_TRANS `e * (x / t) * t` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `e * (x / t) * t = e * x` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    SUBGOAL_THEN `e * (x / t) * t = (e * t) * (x / t)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL]]);;

let RH_BOSE_MEASURE_TENDSTO_POTENTIAL = prove
 (`!t. &0 < t ==> (rh_bose_measure_potential t ---> &0) at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `&2 * t + (&4 * t) / e` THEN X_GEN_TAC `x:real` THEN
  REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (&4 * t) / e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * t <= x /\ (&4 * t) / e <= x /\ &0 < x` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `u = exp(--(x / t))` THEN
  SUBGOAL_THEN `&0 < u /\ u <= t / x` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_EXP_NEG; REAL_INV_DIV; REAL_LE_INV2;
     REAL_LT_DIV; REAL_EXP_LE_X];
    ALL_TAC] THEN
  SUBGOAL_THEN `t / x <= &1 / &2 /\ &2 * (t / x) < e` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_bose_measure_potential; REAL_SUB_RZERO] THEN
  SUBGOAL_THEN `&0 < &1 - u /\ &1 - u <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(&1 - u) <= &0` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_1; LOG_MONO_LE_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `--log(&1 - u) <= u / (&1 - u)` ASSUME_TAC THENL
   [SUBGOAL_THEN `--log(&1 - u) = log(&1 + u / (&1 - u))` SUBST1_TAC THENL
     [SUBGOAL_THEN `&1 + u / (&1 - u) = inv(&1 - u)` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < &1 - u` THEN CONV_TAC REAL_FIELD;
        ASM_SIMP_TAC[LOG_INV]];
      ASM_SMT_TAC[LOG_LE_STRONG; REAL_LE_DIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `u / (&1 - u) <= &2 * u` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `u <= &1 / &2` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ASSUME `&0 < u`) THEN
    REWRITE_TAC[REAL_ARITH `u <= (&2 * u) * (&1 - u) <=> &2 * u * u <= u`] THEN
    REPEAT DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS `&2 * u * &1 / &2` THEN ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_BOSE_LAZAREVIC_DERIV = prove
 (`!x. ((\x. ((exp x - exp(--x)) / &2) /
             (((exp x + exp(--x)) / &2) rpow (&1 / &3)) - x)
        has_real_derivative
        ((((exp x + exp(--x)) / &2) rpow (&1 / &3)) pow 2 - &1) pow 2 *
        (&2 * (((exp x + exp(--x)) / &2) rpow (&1 / &3)) pow 2 + &1) /
        (&3 * (((exp x + exp(--x)) / &2) rpow (&1 / &3)) pow 4)) (atreal x)`,
  GEN_TAC THEN REAL_DIFF_TAC THEN
  SUBGOAL_THEN `&0 < (exp x + exp(--x)) / &2` ASSUME_TAC THENL
   [REWRITE_TAC[RH_BOSE_SINH_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
  SUBGOAL_THEN
   `(((exp x + exp(--x)) / &2) rpow (&1 / &3)) pow 3 =
    (exp x + exp(--x)) / &2`
  MP_TAC THENL
   [ASM_SMT_TAC[RPOW_POW; RPOW_RPOW];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(exp x + exp(--x)) / &2`; `&1 / &3`] RPOW_POS_LT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `x:real` REAL_EXP_NEG_MUL) THEN
  UNDISCH_TAC `&0 < (exp x + exp(--x)) / &2` THEN
  SPEC_TAC(`((exp x + exp(--x)) / &2) rpow (&1 / &3)`,`r:real`) THEN
  SPEC_TAC(`exp(--x)`,`em:real`) THEN SPEC_TAC(`exp(x)`,`ep:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let RH_BOSE_LAZAREVIC = prove
 (`!y. &0 <= y
       ==> y pow 3 * ((exp y + exp(--y)) / &2) <=
           ((exp y - exp(--y)) / &2) pow 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. ((exp x - exp(--x)) / &2) /
         (((exp x + exp(--x)) / &2) rpow (&1 / &3)) - x`;
    `\x. ((((exp x + exp(--x)) / &2) rpow (&1 / &3)) pow 2 - &1) pow 2 *
         (&2 * (((exp x + exp(--x)) / &2) rpow (&1 / &3)) pow 2 + &1) /
         (&3 * (((exp x + exp(--x)) / &2) rpow (&1 / &3)) pow 4)`;
    `(:real)`; `&0`; `y:real`] HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  ASM_REWRITE_TAC[IS_REALINTERVAL_UNIV; IN_UNIV] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; RH_BOSE_LAZAREVIC_DERIV;
     REAL_LE_MUL; REAL_LE_POW_2; REAL_LE_DIV; REAL_POW_LE; RPOW_POS_LT;
       RH_BOSE_SINH_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_NEG_0; REAL_SUB_REFL; real_div;
              REAL_MUL_LZERO] THEN
  REWRITE_TAC[GSYM real_div] THEN
  SUBGOAL_THEN
   `(((exp y + exp(--y)) / &2) rpow (&1 / &3)) pow 3 =
    (exp y + exp(--y)) / &2`
  MP_TAC THENL
   [ASM_SMT_TAC[RPOW_POW; RPOW_RPOW; RH_BOSE_SINH_POS];
    ALL_TAC] THEN
  ASM_SMT_TAC[RPOW_POS_LT; REAL_LE_RDIV_EQ; REAL_POW_LE2; REAL_LE_MUL;
    REAL_POW_MUL; RH_BOSE_SINH_POS]);;

let RH_BOSE_MEASURE_KERNEL_LE = prove
 (`!t x. &0 < t /\ &0 < x
         ==> rh_bose_measure_kernel t x <= &1 / (pi * x pow 4)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bose_measure_kernel] THEN
  ABBREV_TAC `y = x / (&2 * t)` THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x = &2 * t * y` SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC `y:real` RH_BOSE_LAZAREVIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(SPEC `y:real` RH_BOSE_SINH_POS) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC PI_POS THEN
  SPEC_TAC(`(exp y + exp(--y)) / &2`,`c:real`) THEN
  SPEC_TAC(`(exp y - exp(--y)) / &2`,`s:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &8 * pi * t pow 3 * (&2 * t * y) * s pow 3 /\
                &0 < pi * (&2 * t * y) pow 4` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_MUL; REAL_POW_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `&1 / (pi * (&2 * t * y) pow 4) *
                (&8 * pi * t pow 3 * (&2 * t * y) * s pow 3) =
                s pow 3 / y pow 3`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < y` THEN UNDISCH_TAC `&0 < t` THEN MP_TAC PI_POS THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT] THEN ASM_REAL_ARITH_TAC);;
