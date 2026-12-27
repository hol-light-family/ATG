(* ========================================================================= *)
(* Logarithmic intervals: small distances between logarithms control         *)
(* distances multiplicatively, and conversely.                               *)
(*                                                                           *)
(* The statements assume that the arguments of log are positive, or have     *)
(* it in the conclusion (RH_ACTIVATION_MEM_LOG_ICC).                         *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_LOG_INTERVAL_EXP_LEMMA = prove
 (`!x. abs x <= &1 ==> abs(exp x - &1) <= &2 * abs x`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `x:real` REAL_EXP_LE_X) THEN
  ASM_CASES_TAC `&0 <= x` THENL
   [SUBGOAL_THEN `exp x <= &1 + &2 * x` MP_TAC THENL
     [MP_TAC(SPEC `(:real)` REAL_CONVEX_ON_EXP) THEN
      REWRITE_TAC[real_convex_on; IN_UNIV] THEN
      DISCH_THEN(MP_TAC o SPECL [`&0`; `&1`; `&1 - x`; `x:real`]) THEN
      REWRITE_TAC[REAL_EXP_0; REAL_MUL_RZERO; REAL_ADD_LID; REAL_MUL_RID] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC EXP_1_LE_3 THEN
      MP_TAC(SPECL [`x:real`; `exp(&1)`; `&3`] REAL_LE_LMUL) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `exp x <= &1` MP_TAC THENL
     [ASM_SMT_TAC[REAL_EXP_0; REAL_EXP_MONO_LE];
      ASM_REAL_ARITH_TAC]]);;

let RH_ACTIVATION_MEM_LOG_ICC = prove
 (`!s z r.
        s IN real_interval[exp(z - r),exp(z + r)] <=>
        &0 < s /\ abs(log s - z) <= r`,
  ASM_SMT_TAC[IN_REAL_INTERVAL; EXP_LOG; REAL_EXP_MONO_LE; REAL_EXP_POS_LT]);;

let RH_ACTIVATION_ABS_SUB_LE_OF_LOG_CLOSE = prove
 (`!s t r.
        &0 < s /\ &0 < t /\ r <= &1 /\ abs(log s - log t) <= r
        ==> abs(s - t) <= &2 * r * s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t = s * exp(log t - log s)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_EXP_SUB; EXP_LOG] THEN
    UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC `log t - log s` RH_ACTIVATION_LOG_INTERVAL_EXP_LEMMA) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `abs(s - s * exp(log t - log s)) =
                s * abs(exp(log t - log s) - &1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ARITH `s - s * e = --(s * (e - &1))`; REAL_ABS_NEG;
                REAL_ABS_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `&2 * r * s = s * (&2 * r)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC);;

let RH_ACTIVATION_LE_ABS_SUB_OF_LOG_FAR = prove
 (`!s t r.
        &0 < s /\ &0 < t /\ r <= &1 /\ r <= abs(log s - log t)
        ==> r * s <= &2 * abs(s - t)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `r <= &0` THENL
   [MP_TAC(SPECL [`--r`; `s:real`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `r:real` REAL_EXP_LE_X) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(r <= log s - log t ==> (&1 + r) * t <= s) /\
                (r <= log t - log s ==> (&1 + r) * s <= t)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_SUB; EXP_LOG; REAL_EXP_MONO_LE;
      REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
   `r <= abs(x - y) ==> r <= x - y \/ r <= y - x`)) THENL
   [
    MP_TAC(SPECL [`&1 - r`; `s - t`] REAL_LE_MUL) THEN
    MP_TAC(SPECL [`r:real`; `t:real`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[]]);;
