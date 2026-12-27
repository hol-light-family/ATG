(* ========================================================================= *)
(* Scalar estimates for accumulating digits: the extra digits and the        *)
(* slack, the credit schedule 2 / (N - j + 1) with its increments paying     *)
(* the per-digit losses, the output and accumulator log widths, the fitting  *)
(* conditions and their eventual validity at large scales.                   *)
(*                                                                           *)
(* Encoding (K = Q). A digit prime is a natural q with rh_digit_prime q      *)
(* (RH/rh_primes_digit_defs.ml); its constants c and C are                   *)
(* rh_digit_prime_c q and rh_digit_prime_cc q. Scales and digits are those   *)
(* of RH/rh_primes_scale.ml and RH/rh_comparison_digit_index.ml: a scale     *)
(* is s:rh_scale with rh_primes_scale q sa s, the cutoff N is                *)
(* rh_primes_scale_n s, a digit is a natural j in rh_digit s, and that it    *)
(* is low, its precision R and its test depth tau are rh_digit_low s j,      *)
(* rh_digit_big_r s j, rh_digit_tau s j. For all large scales is             *)
(* rh_primes_scale_large; eventually for natural numbers is written out      *)
(* (?M. !m. M <= m ==> ..).                                                  *)
(*  - The number of extra digits is                                          *)
(*    rh_digit_sum_extra m = num_of_int(int_of_real(floor(sqrt(log(&m)))));  *)
(*    the slack, the credit and the output and accumulator log widths are    *)
(*    rh_digit_sum_slack, rh_digit_sum_credit,                               *)
(*    rh_digit_sum_output_width q m, rh_digit_sum_acc_width q s j (q         *)
(*    explicit).                                                             *)
(*  - The fitting conditions are rh_digit_sum_fits q D s, the conjunction    *)
(*    of the initial condition and the step condition (for every digit j).   *)
(*                                                                           *)
(* log 0 is unspecified: RH_DIGIT_SUM_SLACK_NONNEG assumes 0 < m. The        *)
(* theorems with a digit prime assume rh_digit_prime q, those with a scale   *)
(* rh_primes_scale q sa s and j IN rh_digit s. RH_DIGIT_SUM_EXTRA says       *)
(* that rh_digit_sum_extra m is the floor of the square root of log m, for   *)
(* 0 < m.                                                                    *)
(*                                                                           *)
(* Auxiliary lemmas: RH_DIGIT_SUM_CREDIT_STEP and RH_DIGIT_SUM_ADD_EXP_LE;   *)
(* RH_DIGIT_SUM_LOW_BOUND and RH_DIGIT_SUM_HIGH_BOUND (the per-digit log     *)
(* estimates); helpers RH_DIGIT_SUM_LOG_NONNEG, RH_DIGIT_SUM_POLYLOG         *)
(* (polylog below a small multiple of the square root, from                  *)
(* LOG_POW_LE_SQRT of Sieve/nt.ml), RH_DIGIT_SUM_LE_SQRT,                    *)
(* RH_DIGIT_SUM_EVENTUALLY_LOG, RH_DIGIT_SUM_EVENTUALLY_SQRT_LOG,            *)
(* RH_DIGIT_SUM_SCALE_FACTS, RH_DIGIT_SUM_SQRT_LE_SELF (sqrt x <= x for      *)
(* &1 <= x).                                                                 *)
(* RH_DIGIT_SUM_OUTPUT_WIDTH_BOUND and RH_DIGIT_SUM_FITS_OF_OUTPUT_WIDTH are *)
(* the two eventual estimates for any positive constant c and any output     *)
(* width (RH/erh_digit_sum_estimates.ml uses them for a number field).       *)
(*                                                                           *)
(* Priority: prioritize_real; naturals are typed.                            *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_digit_index.ml";;
needs "RH/rh_primes_digit_defs.ml";;
needs "RH/rh_primes_digit_basic.ml";;
needs "Sieve/nt.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Extra digits, slack and credits.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_digit_sum_extra = new_definition
 `rh_digit_sum_extra (m:num) = num_of_int(int_of_real(floor(sqrt(log(&m)))))`;;

let rh_digit_sum_slack = new_definition
 `rh_digit_sum_slack (m:num) = sqrt(sqrt(log(&m)))`;;

let rh_digit_sum_credit = new_definition
 `rh_digit_sum_credit (N:num) (j:num) = &2 / ((&N - &j) + &1)`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary: logarithms of naturals, the floor, RH_DIGIT_SUM_CREDIT_STEP    *)
(* and RH_DIGIT_SUM_ADD_EXP_LE, and polylogarithm against square root.       *)
(* ------------------------------------------------------------------------- *)

let RH_DIGIT_SUM_LOG_NONNEG = prove
 (`!m. 0 < m ==> &0 <= log(&m)`,
  ASM_SMT_TAC[LOG_POS]);;

let RH_DIGIT_SUM_EXTRA = prove
 (`!m. 0 < m
       ==> &(rh_digit_sum_extra m) <= sqrt(log(&m)) /\
           sqrt(log(&m)) < &(rh_digit_sum_extra m) + &1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt(log(&m))` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_SIMP_TAC[RH_DIGIT_SUM_LOG_NONNEG];
    ALL_TAC] THEN
  ASM_SMT_TAC[FLOOR_POS; FLOOR; rh_digit_sum_extra; int_of_num_th; int_abstr;
    NUM_OF_INT_OF_NUM]);;

let RH_DIGIT_SUM_SLACK_NONNEG = prove
 (`!m. 0 < m ==> &0 <= rh_digit_sum_slack m`,
  ASM_SMT_TAC[rh_digit_sum_slack; SQRT_POS_LE; RH_DIGIT_SUM_LOG_NONNEG]);;

let RH_DIGIT_SUM_CREDIT_NONNEG = prove
 (`!N j. j <= N ==> &0 <= rh_digit_sum_credit N j`,
  ASM_SMT_TAC[rh_digit_sum_credit; REAL_LE_DIV]);;

let RH_DIGIT_SUM_CREDIT_END = prove
 (`!N. rh_digit_sum_credit N N = &2`,
  REWRITE_TAC[rh_digit_sum_credit; REAL_SUB_REFL; REAL_ADD_LID] THEN
  REAL_ARITH_TAC);;

let RH_DIGIT_SUM_CREDIT_STEP = prove
 (`!N j. j < N
         ==> rh_digit_sum_credit N j + &1 / (&N - &j) pow 2 <=
             rh_digit_sum_credit N (j + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_digit_sum_credit] THEN
  SUBGOAL_THEN `&1 <= &N - &j` MP_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD;
              REAL_ARITH `(n - (j + &1)) + &1 = n - j`] THEN
  SPEC_TAC(`&N - &j`,`k:real`) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 / k - (&2 / (k + &1) + &1 / k pow 2) =
                (k - &1) / (k pow 2 * (k + &1))` MP_TAC THENL
   [UNDISCH_TAC `&1 <= k` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_MUL; REAL_LE_POW_2]);;

let RH_DIGIT_SUM_CREDIT_STEP_TAU = prove
 (`!q sa s j.
        rh_primes_scale q sa s /\ j IN rh_digit s
        ==> rh_digit_sum_credit (rh_primes_scale_n s) j + rh_digit_tau s j <=
            rh_digit_sum_credit (rh_primes_scale_n s) (j + 1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[rh_digit; IN_ELIM_THM]) THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `rh_digit_sum_credit (rh_primes_scale_n s) j + &1 /
    (&(rh_primes_scale_n s) - &j) pow 2` THEN
  ASM_SIMP_TAC[RH_DIGIT_SUM_CREDIT_STEP; REAL_LE_LADD] THEN
  SUBGOAL_THEN `&1 <= &(rh_primes_scale_n s) - &j` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(rh_primes_scale_n s) - &j <= rh_digit_r s j` ASSUME_TAC THENL
   [REWRITE_TAC[rh_digit_r] THEN COND_CASES_TAC THENL
     [MP_TAC(SPEC_ALL RH_PRIMES_SCALE_N_LE) THEN
      MP_TAC(SPECL [`q:num`; `sa:num#real`; `s:rh_scale`]
        RH_PRIMES_SCALE_M_POS) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `&(rh_primes_scale_m s) pow 3 <=
                    &(rh_primes_scale_m s) pow 5` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
        ASM_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= &j` MP_TAC THENL [REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[LOG_POS; RH_PRIMES_SCALE_M_POS]];
    ALL_TAC] THEN
  REWRITE_TAC[rh_digit_tau; real_div; REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_digit_r s j pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ARITH_TAC]]);;

let RH_DIGIT_SUM_ADD_EXP_LE = prove
 (`!N j w z. j < N /\ z + log((&N - &j) pow 2) <= w
             ==> exp(w + rh_digit_sum_credit N j) + exp z <=
                 exp(w + rh_digit_sum_credit N (j + 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &N - &j` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= rh_digit_sum_credit N j` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_DIGIT_SUM_CREDIT_NONNEG THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_CREDIT_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < (&N - &j) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / (&N - &j) pow 2 = exp(--(log((&N - &j) pow 2)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_EXP_NEG; EXP_LOG; real_div; REAL_MUL_LID];
    ALL_TAC] THEN
  UNDISCH_TAC `z + log((&N - &j) pow 2) <= w` THEN
  UNDISCH_TAC `&0 <= rh_digit_sum_credit N j` THEN
  SPEC_TAC(`log((&N - &j) pow 2)`,`a:real`) THEN
  SPEC_TAC(`rh_digit_sum_credit N j`,`c0:real`) THEN
  SPEC_TAC(`rh_digit_sum_credit N (j + 1)`,`c1:real`) THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `exp(w + c0) + exp(w + c0) * exp(--a)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `y <= z ==> x + y <= x + z`) THEN
    REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `exp(w + c0) * exp(exp(--a))` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `x + x * t = x * (&1 + t)`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X];
    REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC]);;

let RH_DIGIT_SUM_POLYLOG = prove
 (`!D C e. &0 <= C /\ &0 < e
           ==> ?Y. &1 <= Y /\
                   !y. Y <= y ==> C * log y pow D <= e * sqrt y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = C * &2 pow D * (&2 * &D) pow D` THEN
  EXISTS_TAC `max (&1) ((K / e) pow 4)` THEN
  REWRITE_TAC[REAL_LE_MAX] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= sqrt y /\ &0 <= sqrt(sqrt y)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_1; SQRT_MONO_LE; SQRT_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `K / e <= sqrt(sqrt y)` ASSUME_TAC THENL
   [ASM_SMT_TAC[POW_2_SQRT; REAL_POW_LE; SQRT_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `log y = &2 * log(sqrt y)` SUBST1_TAC THENL
   [ASM_SMT_TAC[SQRT_POW_2; LOG_POW];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  TRANS_TAC REAL_LE_TRANS `K * sqrt(sqrt y)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_POW_LE; LOG_POW_LE_SQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt y = sqrt(sqrt y) * sqrt(sqrt y)` (fun th ->
     GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
   [ASM_SMT_TAC[SQRT_POW_2];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_LE_LDIV_EQ]);;

let RH_DIGIT_SUM_LE_SQRT = prove
 (`!Y y. &0 <= Y /\ Y pow 2 <= y ==> Y <= sqrt y`,
  ASM_SMT_TAC[POW_2_SQRT; SQRT_MONO_LE]);;

let RH_DIGIT_SUM_EVENTUALLY_LOG = prove
 (`!A. ?M. 1 <= M /\ !m. M <= m ==> A <= log(&m)`,
  GEN_TAC THEN MP_TAC(SPEC `exp A` REAL_ARCH_SIMPLE) THEN
  ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; REAL_EXP_POS_LT]);;

let RH_DIGIT_SUM_EVENTUALLY_SQRT_LOG = prove
 (`!K. ?M. 1 <= M /\ !m. M <= m ==> K <= sqrt(log(&m))`,
  GEN_TAC THEN
  MP_TAC(SPEC `max (&0) K pow 2` RH_DIGIT_SUM_EVENTUALLY_LOG) THEN
  ASM_SMT_TAC[POW_2_SQRT; SQRT_MONO_LE]);;

(* ------------------------------------------------------------------------- *)
(* Log widths and the fitting conditions.                                    *)
(* ------------------------------------------------------------------------- *)

let rh_digit_sum_output_width = new_definition
 `rh_digit_sum_output_width (q:num) (m:num) =
        (&m + &(rh_digit_sum_extra m)) * rh_digit_prime_c q +
        &2 * rh_digit_prime_cc q + log(&2)`;;

let rh_digit_sum_acc_width = new_definition
 `rh_digit_sum_acc_width (q:num) (s:rh_scale) (j:num) =
        &(rh_primes_scale_n s) * rh_digit_prime_c q +
        rh_digit_sum_slack (rh_primes_scale_m s) +
        rh_digit_sum_credit (rh_primes_scale_n s) j`;;

let rh_digit_sum_fits = new_definition
 `rh_digit_sum_fits (q:num) (D:num) (s:rh_scale) <=>
        rh_digit_sum_output_width q (rh_primes_scale_m s) <=
        rh_digit_sum_acc_width q s (rh_primes_scale_m s) /\
        (!j. j IN rh_digit s
             ==> exp(rh_digit_sum_acc_width q s j) +
                 exp(&j * rh_digit_prime_c q +
                     (if rh_digit_low s j then &(rh_primes_scale_m s) else &1) *
                     log(rh_digit_big_r s j) pow D) <=
                 exp(rh_digit_sum_acc_width q s (j + 1)))`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary: the scale identities and the per-digit log estimates.          *)
(* ------------------------------------------------------------------------- *)

let RH_DIGIT_SUM_SCALE_FACTS = prove
 (`!q sa s. rh_primes_scale q sa s
            ==> &(rh_primes_scale_b s) pow rh_primes_scale_params_j sa *
                &(rh_primes_scale_b s) pow 2 = &(rh_primes_scale_n s) /\
                &(rh_primes_scale_b s) pow rh_primes_scale_params_j sa =
                &(rh_primes_scale_m s) /\
                &4 * &(rh_primes_scale_m s) <= &(rh_primes_scale_n s)`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[rh_primes_scale; rh_primes_scale_n;
    REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_LE; MULT_SYM; LE_MULT_LCANCEL;
    EXP_MONO_LE_IMP]);;

let RH_DIGIT_SUM_SQRT_LE_SELF = prove
 (`!x. &1 <= x ==> sqrt x <= x`,
  ASM_SMT_TAC[REAL_LE_LSQRT; REAL_LE_LMUL]);;

let RH_DIGIT_SUM_LOW_BOUND = prove
 (`!D c J. &0 < c
           ==> ?B0. &2 <= B0 /\
                    !b k. B0 <= b /\ b pow J * b pow 2 <= &2 * k
                          ==> b pow J * log((b pow J) pow 100) pow D +
                              log(k pow 2) <= c * k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:num`; `(&100 * &J) pow D`; `c / &8`] RH_DIGIT_SUM_POLYLOG) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
                    ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`1`; `&2`; `c / &4`] RH_DIGIT_SUM_POLYLOG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max (&2) (max Y1 Y2)` THEN
  REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= b pow J` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b <= b pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `b pow 2 <= b pow J * b pow 2` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `b <= k` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * b <= b pow 2` MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW_2; REAL_LE_RMUL];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < b /\ &0 < b pow J /\ &0 < k` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_POW] THEN
  SUBGOAL_THEN `(&100 * &J * log b) pow D = (&100 * &J) pow D * log b pow D`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL; REAL_MUL_ASSOC]; ALL_TAC] THEN
  MP_TAC(SPEC `b:real` (ASSUME
    `!y. Y1 <= y ==> (&100 * &J) pow D * log y pow D <= c / &8 * sqrt y`)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(SPEC `k:real` (ASSUME
    `!y. Y2 <= y ==> &2 * log y pow 1 <= c / &4 * sqrt y`)) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_POW_1] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `sqrt b <= b pow 2 /\ sqrt k <= k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_DIGIT_SUM_SQRT_LE_SELF];
    ALL_TAC] THEN
  SUBGOAL_THEN `b pow J * (&100 * &J) pow D * log b pow D <=
                b pow J * (c / &8 * b pow 2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN `c / &4 * sqrt k <= c / &4 * k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c / &8 * (b pow J * b pow 2) <= c / &8 * (&2 * k)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

let RH_DIGIT_SUM_HIGH_BOUND = prove
 (`!D c. &0 < c
         ==> ?Y0. &2 <= Y0 /\
                  !y k. Y0 <= y /\ &1 <= k
                        ==> log((k + y) pow 20) pow D + log(k pow 2) <=
                            c * k + sqrt(sqrt y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`D:num`; `&40 pow D`; `c / &2`] RH_DIGIT_SUM_POLYLOG) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
                    ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y3:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`1`; `&2`; `c / &2`] RH_DIGIT_SUM_POLYLOG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y4:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`D:num`; `&80 pow D`; `&1 / &2`] RH_DIGIT_SUM_POLYLOG) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
                    REAL_ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y5:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`1`; `&4`; `&1 / &2`] RH_DIGIT_SUM_POLYLOG) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y6:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max (&2) (max Y3 (max Y4 (max (Y5 pow 2) (Y6 pow 2))))` THEN
  REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Y5 <= sqrt y /\ Y6 <= sqrt y` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RH_DIGIT_SUM_LE_SQRT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < k + y /\ &1 <= k + y` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_POW; REAL_ARITH `&1 <= k ==> &0 < k`] THEN
  SUBGOAL_THEN `&0 <= log(k + y)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt(sqrt y)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LE]; ALL_TAC] THEN
  ASM_CASES_TAC `y <= k` THENL
   [SUBGOAL_THEN `log(k + y) <= &2 * log k` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `log(k pow 2)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[REAL_POW_2] THEN
        SUBGOAL_THEN `&2 * k <= k * k` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC LOG_POW THEN
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&20 * log(k + y)) pow D <= &40 pow D * log k pow D`
    ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `k:real` RH_DIGIT_SUM_SQRT_LE_SELF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `c * sqrt k <= c * k` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(k + y) <= &2 * log y /\ log k <= log y`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `log(y pow 2)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[REAL_POW_2] THEN
        SUBGOAL_THEN `&2 * y <= y * y` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        ASM_SMT_TAC[LOG_POW]];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `log y = &2 * log(sqrt y)` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POW_2; LOG_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&20 * log(k + y)) pow D <=
                &80 pow D * log(sqrt y) pow D` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_MUL; REAL_POW_LE2];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Eventual estimates.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The two eventual estimates over the things in which the fields differ:    *)
(* a positive constant c and a constant cc of the output width, and the      *)
(* output width ow itself.                                                   *)

let RH_DIGIT_SUM_OUTPUT_WIDTH_BOUND = prove
 (`!c cc C. &0 < c /\ c < C
            ==> ?M. !m. M <= m
                        ==> (&m + &(rh_digit_sum_extra m)) * c +
                            &2 * cc + log(&2) <=
                            &m * c + C * sqrt(log(&m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `(&2 * cc + log(&2)) / (C - c)`
    RH_DIGIT_SUM_EVENTUALLY_SQRT_LOG) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN STRIP_TAC THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `0 < m /\ &0 < C - c` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&(rh_digit_sum_extra m) * c <= sqrt(log(&m)) * c` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LT_IMP_LE; RH_DIGIT_SUM_EXTRA];
    ASM_REAL_ARITH_TAC]);;

let RH_DIGIT_SUM_EVENTUALLY_OUTPUT_WIDTH_LE = prove
 (`!q C. rh_digit_prime q /\ rh_digit_prime_c q < C
         ==> ?M. !m. M <= m
                     ==> rh_digit_sum_output_width q m <=
                         &m * rh_digit_prime_c q + C * sqrt(log(&m))`,
  ASM_SIMP_TAC[rh_digit_sum_output_width; RH_DIGIT_SUM_OUTPUT_WIDTH_BOUND;
    RH_DIGIT_PRIME_C_POS]);;

(* The fitting conditions hold at all large scales, for any positive         *)
(* constant c and any output width ow that is eventually at most             *)
(* &m * c + (&2 * c) * sqrt(log(&m)).                                        *)

let RH_DIGIT_SUM_FITS_OF_OUTPUT_WIDTH = prove
 (`!c (ow:num->real) q sa D.
        &0 < c /\
        (?M. !m. M <= m ==> ow m <= &m * c + (&2 * c) * sqrt(log(&m)))
        ==> rh_primes_scale_large q sa
             (\s. ow (rh_primes_scale_m s) <=
                  &(rh_primes_scale_n s) * c +
                  rh_digit_sum_slack (rh_primes_scale_m s) +
                  rh_digit_sum_credit (rh_primes_scale_n s)
                    (rh_primes_scale_m s) /\
                  (!j. j IN rh_digit s
                       ==> exp(&(rh_primes_scale_n s) * c +
                               rh_digit_sum_slack (rh_primes_scale_m s) +
                               rh_digit_sum_credit (rh_primes_scale_n s) j) +
                           exp(&j * c +
                               (if rh_digit_low s j
                                then &(rh_primes_scale_m s) else &1) *
                               log(rh_digit_big_r s j) pow D) <=
                           exp(&(rh_primes_scale_n s) * c +
                               rh_digit_sum_slack (rh_primes_scale_m s) +
                               rh_digit_sum_credit (rh_primes_scale_n s)
                                 (j + 1))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `M1:num` (LABEL_TAC "out"))) THEN
  MP_TAC(SPECL [`D:num`; `c:real`; `rh_primes_scale_params_j sa`]
    RH_DIGIT_SUM_LOW_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "low"))) THEN
  MP_TAC(SPEC_ALL RH_DIGIT_SUM_HIGH_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Y0:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "high"))) THEN
  MP_TAC(SPEC `Y0:real` RH_DIGIT_SUM_EVENTUALLY_LOG) THEN
  DISCH_THEN(X_CHOOSE_THEN `M2:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "log"))) THEN
  MP_TAC(SPEC `B0:real` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `M3:num`) THEN
  REWRITE_TAC[rh_primes_scale_large] THEN
  EXISTS_TAC `MAX M1 (MAX M2 M3)` THEN X_GEN_TAC `s:rh_scale` THEN
  REWRITE_TAC[ARITH_RULE
    `MAX a (MAX b c) <= x <=> a <= x /\ b <= x /\ c <= x`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_B_LE_M) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_M_LE_N) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRIMES_SCALE_M_POS) THEN
  REWRITE_TAC[rh_digit; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&(rh_primes_scale_m s) * c +
      (&2 * c) * sqrt(log(&(rh_primes_scale_m s)))` THEN
    CONJ_TAC THENL
     [USE_THEN "out" MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(MATCH_MP RH_DIGIT_SUM_SCALE_FACTS
      (ASSUME `rh_primes_scale q sa s`)) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= &(rh_primes_scale_m s)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(log(&(rh_primes_scale_m s))) <= &(rh_primes_scale_m s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LSQRT THEN REWRITE_TAC[REAL_POS] THEN
      TRANS_TAC REAL_LE_TRANS `&(rh_primes_scale_m s) - &1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RH_DIGIT_LOG_LE_SUB1 THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `&(rh_primes_scale_m s) * &1 <=
                      &(rh_primes_scale_m s) * &(rh_primes_scale_m s)`
        MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MP_TAC(SPEC `rh_primes_scale_m s` RH_DIGIT_SUM_SLACK_NONNEG) THEN
    MP_TAC(SPECL [`rh_primes_scale_n s`; `rh_primes_scale_m s`]
      RH_DIGIT_SUM_CREDIT_NONNEG) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `(&2 * c) *
                  sqrt(log(&(rh_primes_scale_m s))) <=
                  (&2 * c) * &(rh_primes_scale_m s)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&4 * &(rh_primes_scale_m s)) * c <=
                  &(rh_primes_scale_n s) * c`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ADD_ASSOC] THEN
  MATCH_MP_TAC RH_DIGIT_SUM_ADD_EXP_LE THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `x + l <= c * (n - j) + s ==> (j * c + x) + l <= n * c + s`) THEN
  ASM_CASES_TAC `rh_digit_low s j` THEN ASM_SMT_TAC[RH_DIGIT_BIG_R_LOW;
    RH_DIGIT_SUM_SCALE_FACTS; rh_digit_low;
    RH_DIGIT_SUM_SLACK_NONNEG; rh_digit_big_r; rh_digit_sum_slack;
    RH_DIGIT_R_HIGH]);;

let RH_DIGIT_SUM_EVENTUALLY_FITS = prove
 (`!q sa D. rh_digit_prime q
            ==> rh_primes_scale_large q sa (\s. rh_digit_sum_fits q D s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_digit_sum_fits; rh_digit_sum_acc_width] THEN
  MATCH_MP_TAC RH_DIGIT_SUM_FITS_OF_OUTPUT_WIDTH THEN
  ASM_SMT_TAC[RH_DIGIT_PRIME_C_POS; RH_DIGIT_SUM_EVENTUALLY_OUTPUT_WIDTH_LE]);;

let RH_DIGIT_SUM_EVENTUALLY_EXTRA_DOMINATES = prove
 (`!r t v. &0 < v
           ==> ?M. !m. M <= m
                       ==> r + t * rh_digit_sum_slack m <=
                           v * &(rh_digit_sum_extra m)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Z = max (&1) ((abs r + abs t + v) / v)` THEN
  MP_TAC(SPEC `Z pow 2` RH_DIGIT_SUM_EVENTUALLY_SQRT_LOG) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:num` THEN STRIP_TAC THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC `m:num` RH_DIGIT_SUM_EXTRA) THEN
  STRIP_TAC THEN
  REWRITE_TAC[rh_digit_sum_slack] THEN
  ABBREV_TAC `z = sqrt(sqrt(log(&m)))` THEN
  SUBGOAL_THEN `sqrt(log(&m)) = z pow 2` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[SQRT_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= z` ASSUME_TAC THENL
   [ASM_SMT_TAC[SQRT_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `Z <= z` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    UNDISCH_TAC `Z pow 2 <= z pow 2` THEN REWRITE_TAC[REAL_NOT_LE] THEN
    MATCH_MP_TAC REAL_POW_LT2 THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(abs r + abs t + v) * z <= v * z pow 2` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_2; REAL_MUL_ASSOC; REAL_LE_RMUL; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `t * z <= abs t * z /\ v * (z pow 2 - &1) <=
                v * &(rh_digit_sum_extra m)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs r * &1 <= abs r * z /\ v * &1 <= v * z` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `(abs r + abs t + v) * z <= v * z pow 2` THEN
  REAL_ARITH_TAC);;
