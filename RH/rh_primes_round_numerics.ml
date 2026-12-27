(* ========================================================================= *)
(* Parameters for finite sampling at the prime scale X = m^2 b^100 with      *)
(* period B: sample size at most U = X b^2, weights at most M = b^3 / X,     *)
(* n = m^2 b^104 mesh cells and log trim delta = 1 / m^32. The numerical     *)
(* requirements are collected in rh_primes_round_fits and checked by         *)
(* comparing logarithms of both sides.                                       *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - rh_primes_round_fits is a conjunction of sixteen conditions.           *)
(*  - The comparison of logarithms is LOG_MONO_LT_REV and LOG_MONO_LE_REV    *)
(*    of Multivariate/transcendentals.ml followed by rewriting with LOG_MUL, *)
(*    LOG_DIV and                                                            *)
(*    LOG_POW and linear arithmetic.                                         *)
(*  - RH_PRIMES_ROUND_EVENTUALLY_FITS (the requirements hold for all large   *)
(*    b) is stated with an explicit threshold b0 on the natural number b;    *)
(*    that log b is small against b is used in the form                      *)
(*    RH_PRIMES_ROUND_LOG_MUL_LE (c log x <= x when 4 c <= log x).           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
needs "RH/rh_primes_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The requirements of the finite sampling argument.                         *)
(* ------------------------------------------------------------------------- *)

let rh_primes_round_fits = new_definition
 `rh_primes_round_fits (B:real) (b:real) (m:real) (U:real) (M:real) (n:real)
                       (delta:real) <=>
        &1 < b /\ &0 < m /\ &0 < n /\ &0 < delta /\
        log U <= b /\
        &4 * B <= log b /\
        &2 * (B / n) < &1 / U /\
        &6 * delta < &1 / U /\
        n * (U * U) * (&18 * delta) <= (B / n / &2) / n /\
        m * M <= &1 /\
        &2 * log b / delta + &1 <= exp(m * (b / m / &2) - n * (m * M) pow 2) /\
        &2 * log b / B * M + U * (M * (&2 * (B / n))) <= b / m / &2 /\
        n <= m pow 100 /\
        &2 * delta < B / n / &2 /\
        &1 / m pow 100 < delta * (&1 / b) /\
        n * (&2 * delta) <= &1 / m pow 3`;;

(* ------------------------------------------------------------------------- *)
(* The numerical requirements from logarithmic data.                         *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_FIT = prove
 (`!B b m U M n delta.
        &0 < B /\ &1 < b /\ &0 < m /\ &0 < U /\ &0 < M /\ &0 < n /\ &0 < delta /\
        &4 * B <= log b /\ --log b <= log B /\ &100 <= log b /\
        &1000 * log b <= log m /\ &1000 * log m <= b /\
        log U = &2 * log m + &102 * log b /\
        log M = --(&2 * log m + &97 * log b) /\
        log n = &2 * log m + &104 * log b /\
        log delta = --(&32 * log m)
        ==> rh_primes_round_fits B b m U M n delta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `log b` LOG_LT_X) THEN MP_TAC(SPEC `B:real` LOG_LT_X) THEN
  MP_TAC(SPEC `&2` LOG_LT_X) THEN MP_TAC(SPEC `&4` LOG_LT_X) THEN
  MP_TAC(SPEC `&6` LOG_LT_X) THEN MP_TAC(SPEC `&18` LOG_LT_X) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[rh_primes_round_fits] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    ASM_SIMP_TAC[REAL_FIELD `~(m = &0) ==> m * (b / m / &2) = b / &2`;
                 REAL_LT_IMP_NZ] THEN
    SUBGOAL_THEN `n * (m * M) pow 2 <= &1` ASSUME_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_REV THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; REAL_LT_01; LOG_MUL; LOG_POW; LOG_1] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `exp(b / &2 - &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= e / &2 /\ &1 <= e / &2 ==> x + &1 <= e`) THEN
      CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_REV THEN
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_EXP_POS_LT; REAL_OF_NUM_LT; ARITH;
        LOG_MUL; LOG_DIV; LOG_EXP; LOG_1] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 < M * (&2 * (B / n))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= e / &2 /\ y <= e / &2 ==> x + y <= e`) THEN
    CONJ_TAC THEN MATCH_MP_TAC LOG_MONO_LE_REV THEN
    ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH;
                 LOG_MUL; LOG_DIV] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  (MATCH_MP_TAC LOG_MONO_LT_REV ORELSE MATCH_MP_TAC LOG_MONO_LE_REV) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_POW_LT;
               REAL_OF_NUM_LT; ARITH; LOG_MUL; LOG_DIV; LOG_POW; LOG_1] THEN
  ASM_REAL_ARITH_TAC);;

let RH_PRIMES_ROUND_INSTANTIATE = prove
 (`!B b m.
        &0 < B /\ &1 < b /\ &0 < m /\ &4 * B <= log b /\ --log b <= log B /\
        &100 <= log b /\ &1000 * log b <= log m /\ &1000 * log m <= b
        ==> rh_primes_round_fits B b m ((m pow 2 * b pow 100) * b pow 2)
                                 (b pow 3 / (m pow 2 * b pow 100))
                                 (m pow 2 * b pow 104) (&1 / m pow 32)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC RH_PRIMES_ROUND_FIT THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; REAL_POW_LT; REAL_LT_01;
               LOG_MUL; LOG_DIV; LOG_POW; LOG_1] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The requirements hold for all large b with m = b^J.                       *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_LOG_MUL_LE = prove
 (`!c x. &0 <= c /\ &0 < x /\ &4 * c <= log x ==> c * log x <= x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= log x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(log x / &2) pow 2 <= x` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `exp(log x / &2) pow 2` THEN
    ASM_SMT_TAC[REAL_POW_LE2; REAL_EXP_LE_X; REAL_EXP_N; EXP_LOG];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&4 * c`; `log x`; `log x`] REAL_LE_RMUL) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let RH_PRIMES_ROUND_EVENTUALLY_FITS = prove
 (`!B J. &0 < B /\ 100000 <= J
         ==> ?b0. !b. b0 <= b
                      ==> ?N delta.
                            rh_primes_round_fits B (&b) (&(b EXP J))
                              (rh_primes_xval b (b EXP J) * &b pow 2)
                              (&b pow 3 / rh_primes_xval b (b EXP J)) (&N) delta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `exp(&4 * B) + exp(--log B) + exp(&100) +
               exp(&4 * (&1000 * &J)) + &2` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:num`) THEN EXISTS_TAC `b0:num` THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`(b EXP J) EXP 2 * b EXP 104`; `&1 / (&(b EXP J)) pow 32`] THEN
  REWRITE_TAC[rh_primes_xval; GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  SUBGOAL_THEN
   `exp(&4 * B) + exp(--log B) + exp(&100) + exp(&4 * (&1000 * &J)) + &2 <= &b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `&4 * B` REAL_EXP_POS_LT) THEN
  MP_TAC(SPEC `--log B` REAL_EXP_POS_LT) THEN
  MP_TAC(SPEC `&100` REAL_EXP_POS_LT) THEN
  MP_TAC(SPEC `&4 * (&1000 * &J)` REAL_EXP_POS_LT) THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!t. exp t <= &b ==> t <= log(&b)` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE; REAL_EXP_POS_LT]; ALL_TAC] THEN
  MATCH_MP_TAC RH_PRIMES_ROUND_INSTANTIATE THEN
  ASM_SIMP_TAC[REAL_POW_LT; LOG_POW] THEN ASM_SMT_TAC[REAL_LE_RMUL;
    RH_PRIMES_ROUND_LOG_MUL_LE]);;
