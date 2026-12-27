(* ========================================================================= *)
(* The partial summation that turns the prime number theorem with remainder  *)
(* for theta into the estimate of the sums of log p / p over intervals of    *)
(* the logarithmic scale and the existence of primes in short intervals; the *)
(* theorem                                                                   *)
(*   BEAL_PE_RESULT : |- (the three estimates)                               *)
(* (no constant names the statement; the head comment of                     *)
(* Beal/beal_prime_estimate_error_term.ml describes it), and behind it the   *)
(* three estimates one by one and what the files above use of them.          *)
(*                                                                           *)
(* BEAL_PE_RESULT is proved here from the theorem                            *)
(*   PNT_THETA_ERROR (Sieve/pnt_error.ml): for every A there is Cb with      *)
(*     abs(sum {p | prime p /\ &p <= x} (\p. log(&p)) - x)                   *)
(*       <= Cb * x / log x pow A        for all x >= 2,                      *)
(* with the majorant t^(-A), for every natural A.                            *)
(*                                                                           *)
(*   beal_pe_th x                the sum of log p over the primes p with     *)
(*                               log p <= x (BEAL_PE_TH_EQ: theta at exp x;  *)
(*                               BEAL_PE_TH_MONO)                            *)
(*   BEAL_PE_PNT                 for every A, eventually                     *)
(*                               abs(th x - exp x) <= exp x / x pow A        *)
(*   beal_pe_lp p, beal_pe_wt p  log p and the weight log p / p              *)
(*                               (BEAL_PE_PP, _LP_POS, _WT_NONNEG, _WT_MONO) *)
(*   beal_pe_e t                 the error function th t * exp(-t) - 1       *)
(*                               (BEAL_PE_E_II; BEAL_PE_E_INTEGRAL: its      *)
(*                               integral over [0,x])                        *)
(*   beal_pe_step p t            the step of the prime p                     *)
(*                               (BEAL_PE_STEP_DERIV, _STEP_INTEGRAL,        *)
(*                               _STEP_SUM)                                  *)
(*   BEAL_PE_CUM                 the cumulative sum of the weights           *)
(*   beal_pe_delta A t           inv(t pow A) (BEAL_PE_DELTA_POS,            *)
(*                               _DELTA_CONT)                                *)
(*   beal_pe_major A t           beal_pe_delta A t * (&A / (&2 * t)), the    *)
(*                               majorant (BEAL_PE_MAJORANT,                 *)
(*                               _MAJORANT_ARITH, _MAJOR_II, _MAJOR_DERIV;   *)
(*                               BEAL_PE_MAJOR_INTEGRAL: its integral over   *)
(*                               [x,y])                                      *)
(*   beal_pe_interval x y        the primes p with x < log p <= y            *)
(*                               (BEAL_PE_INTERVAL_MEM, _FINITE_INTERVAL)    *)
(*   BEAL_PE_MERTENS_INTERVAL, BEAL_PE_MERTENS                               *)
(*                               the sums of the weights over intervals      *)
(*   BEAL_PE_RESULT              the three estimates                         *)
(*   BEAL_PE_RESULT_THETA, _MERTENS, _EXISTS_PRIME                           *)
(*                               the three estimates one by one              *)
(*   BEAL_PE_RESULT_THETA_LIMIT, _PRIME_GAP, _MERTENS_RATE,                  *)
(*   _CLEAR_RATE                 what the files above use of them ((i) to    *)
(*                               (iii) in the head comment of                *)
(*                               Beal/beal_prime_estimate_error_term.ml)     *)
(* The three cite BEAL_PE_RESULT and the five cite the three; no theorem has *)
(* the estimates as a hypothesis.                                            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A prime is p:num with prime p; beal_pe_lp, beal_pe_wt, beal_pe_step are *)
(*   functions of p:num, used for primes only (hypothesis prime p, or p in a *)
(*   set of primes). A finite set of primes is a set s with FINITE s and     *)
(*   !p. p IN s ==> prime p (BEAL_PE_WT_MONO, BEAL_PE_MERTENS).              *)
(* - Integrals are real_integral (real_interval[a,b]) with a <= b,           *)
(*   integrability is f real_integrable_on real_interval[a,b], derivatives   *)
(*   are (f has_real_derivative f') (atreal t). BEAL_PE_STEP_INTEGRAL is     *)
(*   stated with has_real_integral (the integrability is part of the         *)
(*   statement).                                                             *)
(* - Eventually in x is eventually (\x. ...) at_posinfinity.                 *)
(* - beal_pe_major A is the derivative of -(beal_pe_delta A / 2)             *)
(*   (BEAL_PE_MAJOR_DERIV). BEAL_PE_MERTENS_INTERVAL and BEAL_PE_MERTENS     *)
(*   hold for every A, BEAL_PE_MAJORANT for every A > 0                      *)
(*   (beal_pe_major 0 t = 0); BEAL_PE_DELTA_CONT holds at t > 0 only (the    *)
(*   proof of BEAL_PE_MERTENS uses the continuity at points x > 0 only).     *)
(* Proofs. BEAL_PE_PNT comes from PNT_THETA_ERROR at exp x with the exponent *)
(* A + 1. BEAL_PE_MAJORANT uses BEAL_PE_PNT with the exponent A + 2.         *)
(* BEAL_PE_MERTENS_INTERVAL for A uses the majorant for A + 1, so that it    *)
(* holds for A = 0 too. In BEAL_PE_MERTENS the two one-sided limits are      *)
(* explicit choices of a point close to the endpoint. The third estimate for *)
(* A comes from BEAL_PE_MERTENS for A + 1.                                   *)
(* Inputs: Beal/beal_prime_estimate_error_term.ml (beal_pe_primes);          *)
(* Beal/beal_rate.ml through it (the two statements about rates);            *)
(* Sieve/pnt_error.ml (PNT_THETA_ERROR; a library file that is not in        *)
(* Beal/beal_prelude.ml).                                                    *)
(* Used in Beal/beal_spectral_bound_prime_errors.ml,                         *)
(* Beal/beal_spectral_bound_global_estimate.ml,                              *)
(* Beal/beal_neutral_substitution_denominators.ml and                        *)
(* Beal/beal_neutral_substitution_periods.ml (each cites one of the five     *)
(* theorems).                                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 41 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
type_invention_error := false;;
needs "Sieve/pnt_error.ml";;
type_invention_error := false;;
needs "Beal/beal_prime_estimate_error_term.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The function th and the prime number theorem.                             *)
(* ------------------------------------------------------------------------- *)

let beal_pe_th = new_definition
 `beal_pe_th (x:real) = sum (beal_pe_primes x) (\p. log(&p))`;;

(* th x is theta(exp x) *)
let BEAL_PE_TH_EQ = prove
 (`!x. beal_pe_th x = sum {p | prime p /\ &p <= exp x} (\p. log(&p))`,
  GEN_TAC THEN REWRITE_TAC[beal_pe_th; beal_pe_primes] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  MESON_TAC[BEAL_PE_PRIME_LOG_LE]);;

let BEAL_PE_TH_MONO = prove
 (`!x y. x <= y ==> beal_pe_th x <= beal_pe_th y`,
  ASM_SMT_TAC[beal_pe_th; SUM_SUBSET_SIMPLE; BEAL_PE_FINITE_PRIMES;
    BEAL_PE_MEM_PRIMES; PRIME_GE_2; LOG_POS]);;

(* The prime number theorem for th, with the error of PNT_THETA_ERROR *)
let BEAL_PE_PNT = prove
 (`!A. eventually (\x. abs(beal_pe_th x - exp x) <= exp x / x pow A)
                  at_posinfinity`,
  GEN_TAC THEN X_CHOOSE_TAC `Cb:real` (SPEC `A + 1` PNT_THETA_ERROR) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  EXISTS_TAC `max (&1) Cb` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `exp x`) THEN ANTS_TAC THENL
   [MP_TAC(SPEC `x:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM BEAL_PE_TH_EQ; LOG_EXP] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  SUBGOAL_THEN `&0 < x /\ &0 < x pow A` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_POW_LT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Cb * exp x / x pow (A + 1) = exp x / x pow A * (Cb / x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < x`; `&0 < x pow A`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_DIV; REAL_EXP_POS_LE;
    REAL_LE_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Weights, the error function e, steps, the cumulative sum.                 *)
(* ------------------------------------------------------------------------- *)

let beal_pe_lp = new_definition
 `beal_pe_lp (p:num) = log(&p)`;;

let beal_pe_wt = new_definition
 `beal_pe_wt (p:num) = beal_pe_lp p / &p`;;

let BEAL_PE_PP = prove
 (`!p. prime p ==> &0 < &p`,
  ASM_SMT_TAC[PRIME_GE_2]);;

let BEAL_PE_LP_POS = prove
 (`!p. prime p ==> &0 < beal_pe_lp p`,
  ASM_SMT_TAC[PRIME_GE_2; beal_pe_lp; LOG_POS_LT]);;

let BEAL_PE_WT_NONNEG = prove
 (`!p. prime p ==> &0 <= beal_pe_wt p`,
  ASM_SMT_TAC[beal_pe_wt; REAL_LE_DIV; BEAL_PE_LP_POS]);;

let beal_pe_e = new_definition
 `beal_pe_e (t:real) = beal_pe_th t * exp(--t) - &1`;;

let BEAL_PE_E_II = prove
 (`!a b. beal_pe_e real_integrable_on real_interval[a,b]`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `beal_pe_e = \t. (\t. beal_pe_th t * (\t. exp(--t)) t) t - (\t. &1) t`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_pe_e]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN
  REWRITE_TAC[REAL_INTEGRABLE_CONST] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_INCREASING_PRODUCT THEN
  SIMP_TAC[BEAL_PE_TH_MONO] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  SUBGOAL_THEN `(\t. exp(--t)) = exp o (\t. --t)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_CONTINUOUS_ON_COMPOSE; REAL_CONTINUOUS_ON_EXP;
    REAL_CONTINUOUS_ON_NEG; REAL_CONTINUOUS_ON_ID]);;

let beal_pe_step = new_definition
 `beal_pe_step (p:num) (t:real) =
    if beal_pe_lp p <= t then beal_pe_lp p * exp(--t) else &0`;;

(* the antiderivative used in BEAL_PE_STEP_INTEGRAL *)
let BEAL_PE_STEP_DERIV = prove
 (`!l t. ((\t. --(l * exp(--t))) has_real_derivative l * exp(--t))
         (atreal t)`,
  REPEAT GEN_TAC THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC);;

let BEAL_PE_STEP_INTEGRAL = prove
 (`!p x. p IN beal_pe_primes x
         ==> (beal_pe_step p has_real_integral
              (beal_pe_wt p - beal_pe_lp p * exp(--x)))
             (real_interval[&0,x])`,
  REWRITE_TAC[BEAL_PE_MEM_PRIMES; GSYM beal_pe_lp] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PE_LP_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PE_PP) THEN
  ABBREV_TAC `l = beal_pe_lp p` THEN
  MP_TAC(ISPECL [`\t. --(l * exp(--t))`; `\t. l * exp(--t)`; `l:real`;
                 `x:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; BEAL_PE_STEP_DERIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `--(l * exp(--x)) - --(l * exp(--l)) = beal_pe_wt p - l * exp(--x)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_pe_wt; beal_pe_lp; REAL_EXP_NEG; EXP_LOG; real_div];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(INST [`beal_pe_wt p - l * exp(--x)`,`i:real`]
   (ISPECL [`\t. l * exp(--t)`; `real_interval[l,x]`;
            `real_interval[&0,x]`] HAS_REAL_INTEGRAL_RESTRICT)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[HAS_REAL_INTEGRAL_EQ; IN_REAL_INTERVAL; beal_pe_step]);;

let BEAL_PE_STEP_SUM = prove
 (`!x t. t <= x
         ==> beal_pe_th t * exp(--t) =
             sum (beal_pe_primes x) (\p. beal_pe_step p t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pe_step; beal_pe_th; GSYM SUM_RMUL; GSYM SUM_RESTRICT_SET;
    beal_pe_lp] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_PE_MEM_PRIMES]);;

(* the integral of e over [0,x] *)
let BEAL_PE_E_INTEGRAL = prove
 (`!x. &0 <= x
       ==> (beal_pe_e has_real_integral
            (sum (beal_pe_primes x) beal_pe_wt - (beal_pe_e x + &1) - x))
           (real_interval[&0,x])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`\p. beal_pe_wt p - beal_pe_lp p * exp(--x)`,`i:num->real`]
   (ISPECL [`beal_pe_step`; `real_interval[&0,x]`; `beal_pe_primes x`]
     HAS_REAL_INTEGRAL_SUM)) THEN
  REWRITE_TAC[BEAL_PE_FINITE_PRIMES] THEN
  ANTS_TAC THENL [SIMP_TAC[BEAL_PE_STEP_INTEGRAL]; ALL_TAC] THEN
  MP_TAC(SPECL [`&0`; `x:real`; `&1`] HAS_REAL_INTEGRAL_CONST) THEN
  ASM_REWRITE_TAC[IMP_IMP] THEN ONCE_REWRITE_TAC[CONJ_SYM] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_SUB) THEN
  SUBGOAL_THEN
   `sum (beal_pe_primes x) (\p. beal_pe_wt p - beal_pe_lp p * exp(--x)) -
    &1 * (x - &0) =
    sum (beal_pe_primes x) beal_pe_wt - (beal_pe_e x + &1) - x`
  SUBST1_TAC THENL
   [SIMP_TAC[SUM_SUB; BEAL_PE_FINITE_PRIMES; SUM_RMUL] THEN
    ASM_SMT_TAC[beal_pe_e; beal_pe_th; FUN_EQ_THM; beal_pe_lp];
    ALL_TAC] THEN
  ASM_SMT_TAC[HAS_REAL_INTEGRAL_EQ; IN_REAL_INTERVAL;
    BEAL_PE_STEP_SUM; beal_pe_e]);;

let BEAL_PE_CUM = prove
 (`!x. &0 <= x
       ==> sum (beal_pe_primes x) beal_pe_wt =
           x + &1 + beal_pe_e x +
           real_integral (real_interval[&0,x]) beal_pe_e`,
  ASM_SMT_TAC[BEAL_PE_E_INTEGRAL; REAL_INTEGRAL_UNIQUE]);;

(* ------------------------------------------------------------------------- *)
(* The majorant.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The A-th inverse power *)
let beal_pe_delta = new_definition
 `beal_pe_delta (A:num) (t:real) = inv(t pow A)`;;

(* The majorant: the derivative of -(beal_pe_delta A / 2) *)
let beal_pe_major = new_definition
 `beal_pe_major (A:num) (t:real) = beal_pe_delta A t * (&A / (&2 * t))`;;

let BEAL_PE_DELTA_POS = prove
 (`!A t. &0 < t ==> &0 < beal_pe_delta A t`,
  SIMP_TAC[beal_pe_delta; REAL_LT_INV_EQ; REAL_POW_LT]);;

(* beal_pe_delta A is continuous at t > 0 *)
let BEAL_PE_DELTA_CONT = prove
 (`!A t. &0 < t ==> beal_pe_delta A real_continuous atreal t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_pe_delta A = \t. inv((\t. t pow A) t)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_pe_delta]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_INV_ATREAL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_POW THEN REWRITE_TAC[REAL_CONTINUOUS_AT_ID];
    REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC]);;

(* the arithmetic of BEAL_PE_MAJORANT *)
let BEAL_PE_MAJORANT_ARITH = prove
 (`!u v a. &0 < u /\ &0 < v /\ v <= &1 / &2 /\ &1 <= a
           ==> u * v * v <= u * (a / &2 * v) /\ u * v * v <= u / &2`,
  REPEAT STRIP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL];
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    TRANS_TAC REAL_LE_TRANS `&1 / &2 * &1 / &2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      CONV_TAC REAL_RAT_REDUCE_CONV]]);;

(* The majorant bounds the error function, for every A > 0 *)
let BEAL_PE_MAJORANT = prove
 (`!A. 0 < A
       ==> eventually
            (\t. &0 < t /\
                 abs(beal_pe_e t) <= beal_pe_major A t /\
                 abs(beal_pe_e t) <= beal_pe_delta A t / &2)
            at_posinfinity`,
  GEN_TAC THEN DISCH_TAC THEN MP_TAC(SPEC `A + 2` BEAL_PE_PNT) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `max b (&2)` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `abs(beal_pe_e t) <= beal_pe_delta A t * inv t * inv t`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `beal_pe_e t = (beal_pe_th t - exp t) * exp(--t)` SUBST1_TAC THENL
     [REWRITE_TAC[beal_pe_e; REAL_SUB_RDISTRIB; GSYM REAL_EXP_ADD;
                  REAL_ADD_RINV; REAL_EXP_0];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `exp t / t pow (A + 2) * exp(--t)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
      ALL_TAC] THEN
    REWRITE_TAC[beal_pe_delta; REAL_POW_ADD; REAL_POW_2; REAL_INV_MUL;
                real_div] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MP_TAC(SPEC `t:real` REAL_EXP_NEG_MUL) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`beal_pe_delta A t`; `inv t`; `&A`]
    BEAL_PE_MAJORANT_ARITH) THEN
  ASM_SIMP_TAC[BEAL_PE_DELTA_POS; REAL_LT_INV_EQ; REAL_OF_NUM_LE;
               ARITH_RULE `1 <= A <=> 0 < A`] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[beal_pe_major; real_div; REAL_INV_MUL] THEN
  ASM_REAL_ARITH_TAC);;

let BEAL_PE_MAJOR_II = prove
 (`!A x y. &0 < x /\ x <= y
           ==> beal_pe_major A real_integrable_on real_interval[x,y]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pe_major A =
    \t. beal_pe_delta A t * (\t. &A * (\t. inv((\t. &2 * t) t)) t) t`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_pe_major; real_div]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN
  ASM_SIMP_TAC[BEAL_PE_DELTA_CONT; ETA_AX] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN
  MATCH_MP_TAC REAL_CONTINUOUS_INV_ATREAL THEN ASM_SMT_TAC[REAL_CONTINUOUS_LMUL;
    REAL_CONTINUOUS_AT_ID]);;

let BEAL_PE_MAJOR_DERIV = prove
 (`!A t. &0 < t
         ==> ((\t. --(beal_pe_delta A t / &2)) has_real_derivative
              beal_pe_major A t) (atreal t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pe_major; beal_pe_delta] THEN
  REAL_DIFF_TAC THEN
  SUBGOAL_THEN `&0 < t pow A` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC)
   (SPEC `A:num` num_CASES) THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUC_SUB1; real_pow] THEN
  SUBGOAL_THEN `&0 < t pow n` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SPEC_TAC(`t pow n`,`u:real`) THEN GEN_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;

(* the integral of the majorant over [x,y] *)
let BEAL_PE_MAJOR_INTEGRAL = prove
 (`!A x y. &0 < x /\ x <= y
           ==> (beal_pe_major A has_real_integral
                (beal_pe_delta A x / &2 - beal_pe_delta A y / &2))
               (real_interval[x,y])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. --(beal_pe_delta A t / &2)`; `beal_pe_major A`;
                 `x:real`; `y:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ASM_SMT_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; BEAL_PE_MAJOR_DERIV]);;

(* ------------------------------------------------------------------------- *)
(* Sums over intervals of the logarithmic scale.                             *)
(* ------------------------------------------------------------------------- *)

let beal_pe_interval = new_definition
 `beal_pe_interval (x:real) (y:real) = beal_pe_primes y DIFF beal_pe_primes x`;;

let BEAL_PE_INTERVAL_MEM = prove
 (`!x y p. p IN beal_pe_interval x y <=>
           prime p /\ beal_pe_lp p <= y /\ x < beal_pe_lp p`,
  ASM_SMT_TAC[beal_pe_interval; BEAL_PE_MEM_PRIMES; beal_pe_lp]);;

(* beal_pe_interval x y is finite *)
let BEAL_PE_FINITE_INTERVAL = prove
 (`!x y. FINITE (beal_pe_interval x y)`,
  SIMP_TAC[beal_pe_interval; FINITE_DIFF; BEAL_PE_FINITE_PRIMES]);;

(* The sum of the weights over beal_pe_interval x y, for every A *)
let BEAL_PE_MERTENS_INTERVAL = prove
 (`!A. ?a. !x y. a <= x /\ x <= y
                 ==> abs(sum (beal_pe_interval x y) beal_pe_wt - (y - x)) <=
                     beal_pe_delta A x`,
  GEN_TAC THEN MP_TAC(SPEC `A + 1` BEAL_PE_MAJORANT) THEN
  REWRITE_TAC[ARITH_RULE `0 < A + 1`; EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `max b (&1)` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < x /\ &0 <= x /\ &0 <= y /\ &1 <= x /\ b <= x /\ b <= y`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_pe_interval; SUM_DIFF; BEAL_PE_FINITE_PRIMES;
    BEAL_PE_PRIMES_MONO; BEAL_PE_CUM; GSYM REAL_INTEGRAL_COMBINE;
    BEAL_PE_E_II] THEN
  MP_TAC(ISPECL [`beal_pe_e`; `beal_pe_major (A + 1)`; `real_interval[x,y]`]
    REAL_INTEGRAL_ABS_BOUND_INTEGRAL) THEN
  ASM_SIMP_TAC[BEAL_PE_E_II; BEAL_PE_MAJOR_II] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`A + 1`; `x:real`; `y:real`] BEAL_PE_MAJOR_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `beal_pe_delta (A + 1) x <= beal_pe_delta A x` MP_TAC THENL
   [ASM_SMT_TAC[beal_pe_delta; REAL_LE_INV2; REAL_POW_MONO];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

let BEAL_PE_WT_MONO = prove
 (`!s t. FINITE t /\ (!p. p IN t ==> prime p) /\ s SUBSET t
         ==> sum s beal_pe_wt <= sum t beal_pe_wt`,
  ASM_SMT_TAC[SUM_SUBSET_SIMPLE; BEAL_PE_WT_NONNEG]);;

(* The sum of the weights over a set s of primes between x and y *)
let BEAL_PE_MERTENS = prove
 (`!A. eventually
        (\x. !y s. x <= y /\ FINITE s /\ (!p. p IN s ==> prime p) /\
                   (!p. prime p /\ x < beal_pe_lp p /\ beal_pe_lp p < y
                        ==> p IN s) /\
                   (!p. p IN s ==> x <= beal_pe_lp p /\ beal_pe_lp p <= y)
                   ==> abs(sum s beal_pe_wt - (y - x)) <= beal_pe_delta A x)
        at_posinfinity`,
  GEN_TAC THEN
  X_CHOOSE_THEN `a:real` (LABEL_TAC "MI")
   (SPEC `A:num` BEAL_PE_MERTENS_INTERVAL) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  EXISTS_TAC `max a (&0) + &1` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "PR") (CONJUNCTS_THEN2 (LABEL_TAC "IN")
     (LABEL_TAC "OUT"))))) THEN
  SUBGOAL_THEN `a < x /\ &0 < x` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `W = sum s beal_pe_wt` THEN
  REWRITE_TAC[REAL_ARITH
   `abs(w - d) <= e <=> --e <= w - d /\ w - d <= e`] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!t. x <= t /\ t < y ==> --(beal_pe_delta A x) <= W - (t - x)`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
      REMOVE_THEN "MI" (MP_TAC o SPECL [`x:real`; `t:real`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`beal_pe_interval x t`; `s:num->bool`]
        BEAL_PE_WT_MONO) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; BEAL_PE_INTERVAL_MEM] THEN
        ASM_SMT_TAC[];
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_CASES_TAC `x:real = y` THENL
     [ASM_SMT_TAC[SUM_POS_LE; BEAL_PE_WT_NONNEG; BEAL_PE_DELTA_POS];
      FIRST_X_ASSUM(MP_TAC o SPEC
       `max x (y - (--(beal_pe_delta A x) - (W - (y - x))) / &2)`) THEN
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN
     `!t. a <= t /\ t < x ==> W - (y - t) <= beal_pe_delta A t`
    ASSUME_TAC THENL
     [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
      REMOVE_THEN "MI" (MP_TAC o SPECL [`t:real`; `y:real`]) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`s:num->bool`; `beal_pe_interval t y`]
        BEAL_PE_WT_MONO) THEN
      ASM_SMT_TAC[BEAL_PE_FINITE_INTERVAL; BEAL_PE_INTERVAL_MEM];
      ALL_TAC] THEN
    MP_TAC(SPECL [`A:num`; `x:real`] BEAL_PE_DELTA_CONT) THEN
    ASM_REWRITE_TAC[real_continuous_atreal] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(W - (y - x) - beal_pe_delta A x) / &2`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC
     `m = min (d / &2)
              (min ((W - (y - x) - beal_pe_delta A x) / &2) (x - a))` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x - m:real`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x - m:real`) THEN
    ASM_REAL_ARITH_TAC]);;

(* The prime number theorem estimates used for Beal *)
let BEAL_PE_RESULT = prove
 (`(!A. eventually
          (\x. abs(sum (beal_pe_primes x) (\p. log(&p)) - exp x) <=
               exp x / x pow A)
          at_posinfinity) /\
    (!A. eventually
          (\x. !y s. x <= y /\ FINITE s /\ (!p. p IN s ==> prime p) /\
                     (!p. prime p /\ x < log(&p) /\ log(&p) < y ==> p IN s) /\
                     (!p. p IN s ==> x <= log(&p) /\ log(&p) <= y)
                     ==> abs(sum s (\p. log(&p) / &p) - (y - x)) <=
                         inv(x pow A))
          at_posinfinity) /\
    (!A. eventually
          (\x. ?p. prime p /\ x < log(&p) /\ log(&p) < x + inv(x pow A))
          at_posinfinity)`,
  SUBGOAL_THEN
   `!A. eventually
          (\x. !y s. x <= y /\ FINITE s /\ (!p. p IN s ==> prime p) /\
                     (!p. prime p /\ x < log(&p) /\ log(&p) < y ==> p IN s) /\
                     (!p. p IN s ==> x <= log(&p) /\ log(&p) <= y)
                     ==> abs(sum s (\p. log(&p) / &p) - (y - x)) <=
                         inv(x pow A))
          at_posinfinity`
  ASSUME_TAC THENL
   [MP_TAC BEAL_PE_MERTENS THEN
    SUBGOAL_THEN `beal_pe_wt = \p. log(&p) / &p` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; beal_pe_wt; beal_pe_lp]; ALL_TAC] THEN
    REWRITE_TAC[beal_pe_lp; beal_pe_delta];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM beal_pe_th; BEAL_PE_PNT] THEN
  X_GEN_TAC `A:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `A + 1`) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `max b (&2)` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`x + inv(x pow A)`; `{}:num->bool`]) THEN
  REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; SUM_CLAUSES] THEN
  SUBGOAL_THEN
   `&0 < inv(x pow A) /\ inv(x pow (A + 1)) < inv(x pow A)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < x pow A` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
    ASM_REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The three estimates one by one (see the head comment of                   *)
(* Beal/beal_prime_estimate_error_term.ml).                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_PE_RESULT_THETA = prove
 (`!A. eventually
            (\x. abs(sum (beal_pe_primes x) (\p. log(&p)) - exp x) <=
                 exp x / x pow A)
            at_posinfinity`,
  SIMP_TAC[BEAL_PE_RESULT]);;

let BEAL_PE_RESULT_MERTENS = prove
 (`!A. eventually
            (\x. !y s. x <= y /\ FINITE s /\ (!p. p IN s ==> prime p) /\
                       (!p. prime p /\ x < log(&p) /\ log(&p) < y
                            ==> p IN s) /\
                       (!p. p IN s ==> x <= log(&p) /\ log(&p) <= y)
                       ==> abs(sum s (\p. log(&p) / &p) - (y - x)) <=
                           inv(x pow A))
            at_posinfinity`,
  SIMP_TAC[BEAL_PE_RESULT]);;

let BEAL_PE_RESULT_EXISTS_PRIME = prove
 (`!A. eventually
            (\x. ?p. prime p /\ x < log(&p) /\ log(&p) < x + inv(x pow A))
            at_posinfinity`,
  SIMP_TAC[BEAL_PE_RESULT]);;

(* ------------------------------------------------------------------------- *)
(* The forms of the estimates that the files above use.                      *)
(* ------------------------------------------------------------------------- *)

(* (i) for Beal/beal_neutral_substitution_denominators.ml *)
let BEAL_PE_RESULT_THETA_LIMIT = prove
 (`((\x. sum (beal_pe_primes (log x)) (\p. log(&p)) / x) ---> &1)
       at_posinfinity`,
  MP_TAC(SPEC `1` BEAL_PE_RESULT_THETA) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; REALLIM_AT_POSINFINITY; real_ge;
              REAL_POW_1] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `exp(max b (inv e + &1))` THEN X_GEN_TAC `X:real` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `max b (inv e + &1) <= log X` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_EXP; LOG_MONO_LE_IMP; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `log X`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN
  ABBREV_TAC `S = sum (beal_pe_primes (log X)) (\p. log(&p))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `S / X - &1 = (S - X) / X` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_ABS_DIV; REAL_LT_LDIV_EQ; REAL_LET_TRANS; real_div;
    REAL_LT_LMUL; REAL_LT_LINV]);;

(* (ii) for Beal/beal_neutral_substitution_periods.ml *)
let BEAL_PE_RESULT_PRIME_GAP = prove
 (`!e. &0 < e
           ==> eventually
                (\x. ?p. prime p /\ x < log(&p) /\ log(&p) < x + e)
                at_posinfinity`,
  MP_TAC(SPEC `1` BEAL_PE_RESULT_EXISTS_PRIME) THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge; REAL_POW_1] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `max b (inv e)` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
  ASM_SMT_TAC[REAL_INV_INV; REAL_LE_INV2]);;

(* the second estimate against a rate: beyond the k-th power of the base the *)
(* error is below any fixed integer power of the base                        *)
let BEAL_PE_RESULT_MERTENS_RATE = prove
 (`!k m. &0 < k
             ==> ?g0. !g. beal_rate_le g0 g
                          ==> !x y s.
                                 beal_rate_r g k <= x /\ x <= y /\
                                 FINITE s /\ (!p. p IN s ==> prime p) /\
                                 (!p. prime p /\ x < log(&p) /\ log(&p) < y
                                      ==> p IN s) /\
                                 (!p. p IN s
                                      ==> x <= log(&p) /\ log(&p) <= y)
                                 ==> abs(sum s (\p. log(&p) / &p) -
                                         (y - x)) <=
                                     beal_rate_r g m`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `num_of_int(abs m)` BEAL_PE_RESULT_MERTENS) THEN
  ABBREV_TAC `A = num_of_int(abs m)` THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY; real_ge] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  MP_TAC(SPEC `max b (&1)` BEAL_RATE_BIG_R) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `g0:beal_rate` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `g:beal_rate` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_rate_r g (&1) <= beal_rate_r g k` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_RATE_R_MONOTONE THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `inv(x pow A)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `inv(beal_rate_r g k pow A)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_INV2; REAL_POW_LT; REAL_POW_LE2];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_RATE_R_POW; GSYM BEAL_RATE_R_NEG] THEN
  MATCH_MP_TAC BEAL_RATE_R_MONOTONE THEN
  SUBGOAL_THEN `&A:int = abs m` SUBST1_TAC THENL
   [EXPAND_TAC "A" THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1:int`; `k:int`; `abs m:int`] INT_LE_RMUL) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; INT_ARITH_TAC]);;

(* (iii) for Beal/beal_spectral_bound_global_estimate.ml: for all large      *)
(* rates g, beyond beal_rate_r g (&48000) the error is at most               *)
(* beal_rate_r g (-- &1000000)                                               *)
let BEAL_PE_RESULT_CLEAR_RATE = prove
 (`?g0. !g. beal_rate_le g0 g
                ==> !x y. beal_rate_r g (&48000) <= x /\ x <= y
                          ==> abs(sum {p | prime p /\ x <= log(&p) /\
                                           log(&p) < y}
                                      (\p. log(&p) / &p) - (y - x)) <=
                              beal_rate_r g (-- &1000000)`,
  MP_TAC(SPECL [`&48000:int`; `-- &1000000:int`]
    BEAL_PE_RESULT_MERTENS_RATE) THEN
  ANTS_TAC THENL [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[IN_ELIM_THM;
    BEAL_PE_FINITE_HALF_OPEN; REAL_LT_IMP_LE]);;

type_invention_error := false;;
