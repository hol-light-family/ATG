(* ========================================================================= *)
(* Digit index and precision: the cutoff N = m b^2 for sharing, the digits   *)
(* j with m <= j < N, low digits, the precision base r, the precision R =    *)
(* r^20 and the test depth tau = 1 / r^10, with their bounds; the precision  *)
(* tends to infinity uniformly in the digit.                                 *)
(*                                                                           *)
(* Encoding. Scales are those of RH/rh_primes_scale.ml: a scale is           *)
(* s:rh_scale with rh_primes_scale q sa s. The cutoff N is                   *)
(* rh_primes_scale_n s. A digit is a natural j in the set rh_digit s (a      *)
(* natural j with m <= j and j < N); the set is finite (RH_DIGIT_FINITE).    *)
(* That a digit is low, its precision base r, its precision R and its test   *)
(* depth tau are rh_digit_low s j, rh_digit_r s j, rh_digit_big_r s j,       *)
(* rh_digit_tau s j. Since r and R have the same systematic name, the        *)
(* names for R use BIG_R: rh_digit_big_r, RH_DIGIT_BIG_R_LOW, _LOWER,        *)
(* _UPPER, _POS, RH_DIGIT_ONE_LE_BIG_R, RH_DIGIT_ONE_LE_LOG_BIG_R and        *)
(* RH_DIGIT_EVENTUALLY_BIG_R_GE. For all large scales is                     *)
(* rh_primes_scale_large.                                                    *)
(*                                                                           *)
(* The bounds assume rh_primes_scale q sa s and j IN rh_digit s;             *)
(* RH_DIGIT_R_LOW, RH_DIGIT_BIG_R_LOW, RH_DIGIT_R_HIGH and RH_DIGIT_TAU_SQ   *)
(* hold without them.                                                        *)
(*                                                                           *)
(* Priority: prioritize_real; naturals are typed.                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The cutoff for sharing, in digits.                                        *)
(* ------------------------------------------------------------------------- *)

let rh_primes_scale_n = new_definition
 `rh_primes_scale_n (s:rh_scale) = rh_primes_scale_m s * rh_primes_scale_b s EXP 2`;;

let RH_DIGIT_SCALE_FACTS = prove
 (`!q sa s. rh_primes_scale q sa s
            ==> 2 <= rh_primes_scale_m s /\ 1 <= rh_primes_scale_b s /\
                rh_primes_scale_b s <= rh_primes_scale_m s`,
  ASM_SMT_TAC[RH_PRIMES_SCALE_M_GE; RH_PRIMES_SCALE_B_POS; RH_PRIMES_SCALE_B_LE_M]);;

let RH_DIGIT_LOG_LE_SUB1 = prove
 (`!x. &0 < x ==> log x <= x - &1`,
  ASM_SMT_TAC[LOG_LE_STRONG]);;

let RH_PRIMES_SCALE_M_LE_N = prove
 (`!q sa s. rh_primes_scale q sa s
            ==> rh_primes_scale_m s <= rh_primes_scale_n s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_SCALE_FACTS) THEN
  REWRITE_TAC[rh_primes_scale_n] THEN
  GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `m = m * 1`] THEN
  ASM_SMT_TAC[LE_MULT_LCANCEL; EXP_EQ_0]);;

let RH_PRIMES_SCALE_N_LE = prove
 (`!q sa s. rh_primes_scale q sa s
            ==> &(rh_primes_scale_n s) <= &(rh_primes_scale_m s) pow 3`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_SCALE_FACTS) THEN
  REWRITE_TAC[rh_primes_scale_n; REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
  SUBGOAL_THEN `rh_primes_scale_m s EXP 3 =
                rh_primes_scale_m s * rh_primes_scale_m s EXP 2`
  SUBST1_TAC THENL [REWRITE_TAC[num_CONV `3`; EXP]; ALL_TAC] THEN
  ASM_SMT_TAC[LE_MULT_LCANCEL; EXP_MONO_LE_IMP]);;

(* ------------------------------------------------------------------------- *)
(* Digits, low digits, precision base, precision and test depth.             *)
(* ------------------------------------------------------------------------- *)

let rh_digit = new_definition
 `rh_digit (s:rh_scale) =
        {j:num | rh_primes_scale_m s <= j /\ j < rh_primes_scale_n s}`;;

let RH_DIGIT_FINITE = prove
 (`!s. FINITE(rh_digit s)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{j:num | j < rh_primes_scale_n s}` THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; rh_digit; SUBSET; IN_ELIM_THM]);;

let rh_digit_low = new_definition
 `rh_digit_low (s:rh_scale) (j:num) <=> 2 * j < rh_primes_scale_n s`;;

let rh_digit_r = new_definition
 `rh_digit_r (s:rh_scale) (j:num) =
        if rh_digit_low s j then &(rh_primes_scale_m s) pow 5
        else &(rh_primes_scale_n s) - &j + log(&(rh_primes_scale_m s))`;;

let rh_digit_big_r = new_definition
 `rh_digit_big_r (s:rh_scale) (j:num) = rh_digit_r s j pow 20`;;

let rh_digit_tau = new_definition
 `rh_digit_tau (s:rh_scale) (j:num) = inv(rh_digit_r s j pow 10)`;;

(* ------------------------------------------------------------------------- *)
(* Bounds.                                                                   *)
(* ------------------------------------------------------------------------- *)

let RH_DIGIT_R_LOW = prove
 (`!s j. rh_digit_low s j ==> rh_digit_r s j = &(rh_primes_scale_m s) pow 5`,
  SIMP_TAC[rh_digit_r]);;

let RH_DIGIT_BIG_R_LOW = prove
 (`!s j. rh_digit_low s j
         ==> rh_digit_big_r s j = &(rh_primes_scale_m s) pow 100`,
  SIMP_TAC[rh_digit_big_r; RH_DIGIT_R_LOW; REAL_POW_POW] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let RH_DIGIT_R_HIGH = prove
 (`!s j. ~rh_digit_low s j
         ==> rh_digit_r s j =
             &(rh_primes_scale_n s) - &j + log(&(rh_primes_scale_m s))`,
  SIMP_TAC[rh_digit_r]);;

let RH_DIGIT_R_LOWER = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> &1 + log(&(rh_primes_scale_m s)) <= rh_digit_r s j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_digit; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_SCALE_FACTS) THEN
  SUBGOAL_THEN `&2 <= &(rh_primes_scale_m s)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  REWRITE_TAC[rh_digit_r] THEN COND_CASES_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(rh_primes_scale_m s)` THEN CONJ_TAC THENL
     [MP_TAC(SPEC `&(rh_primes_scale_m s)` RH_DIGIT_LOG_LE_SUB1) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REAL_ARITH_TAC];
    ASM_SMT_TAC[]]);;

let RH_DIGIT_R_UPPER = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> rh_digit_r s j <= &(rh_primes_scale_m s) pow 5`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_SCALE_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_N_LE) THEN
  UNDISCH_TAC `j IN rh_digit s` THEN REWRITE_TAC[rh_digit; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&2 <= &(rh_primes_scale_m s)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  REWRITE_TAC[rh_digit_r] THEN
  MP_TAC(SPEC `&(rh_primes_scale_m s)` RH_DIGIT_LOG_LE_SUB1) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `&(rh_primes_scale_m s) <= &j` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&(rh_primes_scale_m s) pow 3 <= &(rh_primes_scale_m s) pow 5`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let RH_DIGIT_ONE_LE_R = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> &1 <= rh_digit_r s j`,
  ASM_SMT_TAC[RH_DIGIT_R_LOWER; RH_DIGIT_SCALE_FACTS; LOG_POS]);;

let RH_DIGIT_R_POS = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> &0 < rh_digit_r s j`,
  MESON_TAC[RH_DIGIT_ONE_LE_R; REAL_ARITH `&1 <= x ==> &0 < x`]);;

let RH_DIGIT_BIG_R_LOWER = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> (&1 + log(&(rh_primes_scale_m s))) pow 20 <=
                  rh_digit_big_r s j`,
  ASM_SMT_TAC[rh_digit_big_r; REAL_POW_LE2; RH_DIGIT_R_LOWER; RH_DIGIT_SCALE_FACTS;
    LOG_POS]);;

let RH_DIGIT_BIG_R_UPPER = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> rh_digit_big_r s j <= &(rh_primes_scale_m s) pow 100`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_digit_big_r] THEN
  ASM_SMT_TAC[REAL_POW_LE2; RH_DIGIT_R_UPPER; RH_DIGIT_R_POS;
    REAL_LT_IMP_LE]);;

let RH_DIGIT_ONE_LE_BIG_R = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> &1 <= rh_digit_big_r s j`,
  MESON_TAC[rh_digit_big_r; REAL_POW_LE_1; RH_DIGIT_ONE_LE_R]);;

let RH_DIGIT_BIG_R_POS = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> &0 < rh_digit_big_r s j`,
  MESON_TAC[RH_DIGIT_ONE_LE_BIG_R; REAL_ARITH `&1 <= x ==> &0 < x`]);;

let RH_DIGIT_ONE_LE_LOG_BIG_R = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> &1 <= log(rh_digit_big_r s j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_DIGIT_R_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_DIGIT_R_LOWER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_DIGIT_SCALE_FACTS o CONJUNCT1) THEN
  ASM_SIMP_TAC[rh_digit_big_r; LOG_POW] THEN
  SUBGOAL_THEN `&1 / &2 <= log(&(rh_primes_scale_m s))` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&2)` THEN
   ASM_SMT_TAC[REAL_EXP_MONO_LE; EXP_LOG; REAL_EXP_BOUND_LEMMA; LOG_MONO_LE_IMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &20 <= log(rh_digit_r s j)` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC[EXP_LOG] THEN
    MP_TAC(SPEC `&1 / &20` REAL_EXP_BOUND_LEMMA) THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let RH_DIGIT_TAU_POS = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> &0 < rh_digit_tau s j`,
  ASM_SIMP_TAC[rh_digit_tau; REAL_LT_INV_EQ; REAL_POW_LT; RH_DIGIT_R_POS]);;

let RH_DIGIT_TAU_LE_ONE = prove
 (`!q sa s j. rh_primes_scale q sa s /\ j IN rh_digit s
              ==> rh_digit_tau s j <= &1`,
  ASM_SMT_TAC[rh_digit_tau; REAL_INV_LE_1; REAL_POW_LE_1; RH_DIGIT_ONE_LE_R]);;

let RH_DIGIT_TAU_SQ = prove
 (`!s j. rh_digit_tau s j pow 2 = inv(rh_digit_big_r s j)`,
  REWRITE_TAC[rh_digit_tau; rh_digit_big_r; REAL_POW_INV; REAL_POW_POW] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let RH_DIGIT_EVENTUALLY_BIG_R_GE = prove
 (`!q sa x. rh_primes_scale_large q sa
              (\s. !j. j IN rh_digit s ==> x <= rh_digit_big_r s j)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC RH_PRIMES_SCALE_LARGE_MONO THEN
  EXISTS_TAC `\s. exp x <= &(rh_primes_scale_m s)` THEN
  REWRITE_TAC[RH_PRIMES_SCALE_TENDSTO_M_REAL] THEN
  X_GEN_TAC `s:rh_scale` THEN STRIP_TAC THEN X_GEN_TAC `j:num` THEN
  SUBGOAL_THEN `x <= log(&(rh_primes_scale_m s))` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_MONO_LE; EXP_LOG; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_DIGIT_R_LOWER) THEN
  ASM_SMT_TAC[RH_DIGIT_ONE_LE_R; rh_digit_big_r; REAL_POW_MONO]);;
