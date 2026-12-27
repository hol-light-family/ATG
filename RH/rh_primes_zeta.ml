(* ========================================================================= *)
(* The prime series for K = Q. The series D(z) = sum over primes p of        *)
(* rh_primes_d_log p p^(1 - z) continues to Re z > 1/2 with at most simple   *)
(* poles: at 1 (residue 1) and at the zeros rho of zeta (residue minus the   *)
(* order of the zero). Over Q the Frobenius and Hecke decompositions reduce  *)
(* to the single identity                                                    *)
(*   D(z) = 1/(z - 1) - xi'/xi(z) + xi'/xi(z + 1) - 1/z - E(z) + E(z + 1)    *)
(* where xi(s) = (s - 1) zeta(s) is rh_zeta_continuation and                 *)
(* E(z) = sum over n of Lambda2(n) n^-z is the Dirichlet series of the       *)
(* proper prime powers (Lambda2 = mangoldt minus its prime part), which is   *)
(* holomorphic on Re z > 1/2 (RH_PRIMES_ZETA_TAIL_HOLOMORPHIC).              *)
(*                                                                           *)
(* Main results:                                                             *)
(*  - rh_primes_zeta_fn (the continuation F), rh_primes_zeta_res (the        *)
(*    residue function r), rh_primes_zeta_order (the order of a zero of xi). *)
(*  - RH_PRIMES_ZETA_SUMS: F z is the sum over primes for Re z > 1.          *)
(*  - RH_PRIMES_ZETA_FN_DIFFERENTIABLE, RH_PRIMES_ZETA_FN_RESIDUE: F is      *)
(*    differentiable off the poles and (s - z) F(s) tends to r z at z.       *)
(*  - RH_PRIMES_ZETA_RES_EQ_0, _RES_REAL, _RES_CNJ, _RES_FINITE: r z = 0     *)
(*    exactly off 1 and the zeros of zeta; no real poles in (1/2,1); the     *)
(*    conjugation symmetry; finitely many poles in compacts.                 *)
(*  - RH_PRIMES_ZETA_ABS_SUMMABLE: absolute convergence of the weights.      *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)
(* Pruned for this repository: 45 of the 53 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Library/prime.ml";;
needs "Examples/mangoldt.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/zeta.ml";;
needs "100/pnt.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/zeta_window.ml";;
needs "RH/rh_rational.ml";;
needs "RH/rh_primes_frob_api.ml";;
needs "RH/rh_zeta_riemann_real.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

let rh_primes_zeta_lam2 = new_definition
 `rh_primes_zeta_lam2 (n:num) =
        mangoldt n - (if prime n then log(&n) else &0)`;;

let RH_PRIMES_ZETA_LAM2_PRIME_POW = prove
 (`!p k. prime p /\ 2 <= k ==> rh_primes_zeta_lam2 (p EXP k) = log(&p)`,
  ASM_SMT_TAC[rh_primes_zeta_lam2; MANGOLDT_PRIMEPOW; PRIME_EXP]);;

let RH_PRIMES_ZETA_LAM2_ZERO = prove
 (`!n. ~(?p k. prime p /\ 2 <= k /\ n = p EXP k)
       ==> rh_primes_zeta_lam2 n = &0`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_primes_zeta_lam2] THEN
  ASM_SMT_TAC[MANGOLDT_PRIMEPOW; mangoldt; EXP_1]);;

let RH_PRIMES_ZETA_LAM2_NONNEG = prove
 (`!n. &0 <= rh_primes_zeta_lam2 n`,
  ASM_SMT_TAC[RH_PRIMES_ZETA_LAM2_PRIME_POW; LOG_POS; PRIME_GE_2; RH_PRIMES_ZETA_LAM2_ZERO]);;

let RH_PRIMES_ZETA_CPOW_NUM = prove
 (`!n t. 1 <= n ==> Cx(&n) cpow Cx t = Cx(exp(t * log(&n)))`,
  ASM_SMT_TAC[CPOW_REAL_REAL; REAL_CX; RE_CX]);;

let RH_PRIMES_ZETA_LOG_SUMMABLE = prove
 (`!t. &1 < t ==> real_summable (from 1) (\n. log(&n) * exp(--t * log(&n)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_SUMMABLE_COMPLEX; o_DEF] THEN
  MP_TAC(ISPECL [`\n. Cx(log(&n))`; `&1`; `1`; `Cx t`] DSERIES_ABS_SUMMABLE) THEN
  ASM_SMT_TAC[RE_CX; COMPLEX_NORM_CX; LOG_POS; SUMMABLE_EQ; IN_FROM;
    RH_PRIMES_ZETA_CPOW_NUM; CX_DIV; REAL_EXP_NEG; real_div]);;

let RH_PRIMES_ZETA_GEO = prove
 (`!x N. &0 <= x /\ x < &1 ==> sum(2..N) (\k. x pow k) <= x pow 2 / (&1 - x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUM_GP] THEN
  ASM_SMT_TAC[REAL_LE_DIV; REAL_POW_LE]);;

let RH_PRIMES_ZETA_INNER = prove
 (`!s p N. &0 < s /\ prime p
           ==> sum(2..N) (\k. log(&p) * exp(--s * log(&(p EXP k)))) <=
               log(&p) * exp(--(&2 * s) * log(&p)) *
               inv(&1 - exp(--s * log(&2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. exp(--s * log(&(p EXP k))) = exp(--s * log(&p)) pow k`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[REAL_OF_NUM_POW; LOG_POW; REAL_EXP_N; PRIME_GE_2]; ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ABBREV_TAC `x = exp(--s * log(&p))` THEN
  SUBGOAL_THEN `&0 < x /\ x <= exp(--s * log(&2))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[REAL_EXP_POS_LT; REAL_EXP_MONO_LE;
      REAL_ARITH `--s * a <= --s * b <=> s * b <= s * a`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; LOG_MONO_LE_IMP; PRIME_GE_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--s * log(&2)) < &1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN
    ASM_SMT_TAC[REAL_LT_MUL; LOG_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(&2 * s) * log(&p)) = x pow 2` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_N]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_TRANS; RH_PRIMES_ZETA_GEO; real_div; REAL_LE_LMUL; REAL_POW_LE;
    REAL_LE_INV2; LOG_POS; PRIME_GE_2]);;

let RH_PRIMES_ZETA_LAM2_PARTIAL = prove
 (`!s N. &1 / &2 < s
         ==> sum(1..N) (\n. rh_primes_zeta_lam2 n * exp(--s * log(&n))) <=
             inv(&1 - exp(--s * log(&2))) *
             real_infsum (from 1) (\n. log(&n) * exp(--(&2 * s) * log(&n)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g = \n. rh_primes_zeta_lam2 n * exp(--s * log(&n))` THEN
  SUBGOAL_THEN `!n. &0 <= (g:num->real) n` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; RH_PRIMES_ZETA_LAM2_NONNEG; REAL_EXP_POS_LE]; ALL_TAC] THEN
  ABBREV_TAC `P = {p | prime p /\ p <= N}` THEN
  SUBGOAL_THEN `FINITE(P:num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `0..N` THEN REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_ELIM_THM;
                                       IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Q = {(p:num),(k:num) | p IN P /\ k IN 2..N}` THEN
  SUBGOAL_THEN `FINITE(Q:num#num->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT; FINITE_NUMSEG];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (IMAGE (\(p,k). p EXP k) Q) (g:num->real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET THEN ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; IN_DIFF] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    EXPAND_TAC "g" THEN
    SUBGOAL_THEN `rh_primes_zeta_lam2 n = &0`
      (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_LE_REFL]) THEN
    MATCH_MP_TAC RH_PRIMES_ZETA_LAM2_ZERO THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)) THEN
    UNDISCH_TAC `~(n IN IMAGE (\(p,k). p EXP k) (Q:num#num->bool))` THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `(p:num,k:num)` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[IN_ELIM_PAIR_THM; IN_ELIM_THM; IN_NUMSEG] THEN
    UNDISCH_TAC `n IN 1..N` THEN ASM_REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
    SUBGOAL_THEN `p <= p EXP k /\ k < p EXP k` MP_TAC THENL
     [CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM EXP_1] THEN REWRITE_TAC[LE_EXP] THEN
        ASM_ARITH_TAC;
        TRANS_TAC LTE_TRANS `2 EXP k` THEN
        ASM_SMT_TAC[LT_POW2_REFL; EXP_MONO_LE_IMP; PRIME_GE_2]];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum Q ((g:num->real) o (\(p,k). p EXP k))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_IMAGE_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum Q ((g:num->real) o (\(p,k). p EXP k)) =
    sum P (\p. sum(2..N) (\k. log(&p) * exp(--s * log(&(p EXP k)))))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUM_SUM_PRODUCT; FINITE_NUMSEG] THEN EXPAND_TAC "Q" THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_IN_GSPEC; o_DEF] THEN
    REPEAT GEN_TAC THEN EXPAND_TAC "P" THEN
    ASM_SMT_TAC[IN_NUMSEG; RH_PRIMES_ZETA_LAM2_PRIME_POW];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum P (\p. log(&p) * exp(--(&2 * s) * log(&p)) * inv(&1 - exp(--s *
    log(&2))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN
    EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC RH_PRIMES_ZETA_INNER THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC; SUM_RMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_SUB_LE; GSYM REAL_EXP_0; REAL_EXP_MONO_LE;
      REAL_ARITH `--s * l <= &0 <=> &0 <= s * l`] THEN
    ASM_SMT_TAC[REAL_LE_MUL; LOG_POS];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum(1..N) (\n. log(&n) * exp(--(&2 * s) * log(&n)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN
      MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= p ==> 1 <= p`];
      ASM_SMT_TAC[IN_NUMSEG; REAL_LE_MUL; REAL_EXP_POS_LE; LOG_POS]];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_PARTIAL_SUMS_LE_INFSUM; FROM_INTER_NUMSEG; IN_FROM; REAL_LE_MUL;
              REAL_EXP_POS_LE; LOG_POS; RH_PRIMES_ZETA_LOG_SUMMABLE]);;

let RH_PRIMES_ZETA_LAM2_SUMMABLE = prove
 (`!s. &1 / &2 < s
       ==> real_summable (from 1) (\n. rh_primes_zeta_lam2 n * exp(--s * log(&n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. rh_primes_zeta_lam2 n * exp(--s * log(&n))`; `1`;
                 `inv(&1 - exp(--s * log(&2))) *
                  real_infsum (from 1) (\n. log(&n) * exp(--(&2 * s) * log(&n)))`]
    REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
  ASM_SMT_TAC[RH_PRIMES_ZETA_LAM2_PARTIAL; REAL_LE_MUL; RH_PRIMES_ZETA_LAM2_NONNEG;
              REAL_EXP_POS_LE]);;

let RH_PRIMES_ZETA_TERM_NORM = prove
 (`!n z. 1 <= n
         ==> norm(Cx(rh_primes_zeta_lam2 n) / Cx(&n) cpow z) =
             rh_primes_zeta_lam2 n * exp(--(Re z) * log(&n))`,
  ASM_SMT_TAC[REAL_OF_NUM_LT; COMPLEX_NORM_DIV; NORM_CPOW_NUM; COMPLEX_NORM_CX; rpow;
    real_abs; RH_PRIMES_ZETA_LAM2_NONNEG; REAL_MUL_LNEG; REAL_EXP_NEG; real_div]);;

let RH_PRIMES_ZETA_TAIL_SUMS = prove
 (`!z. &1 / &2 < Re z
       ==> ((\n. Cx(rh_primes_zeta_lam2 n) / Cx(&n) cpow z) sums
            dseries (\n. Cx(rh_primes_zeta_lam2 n)) z) (from 1)`,
  ASM_SMT_TAC[dseries; SUMS_INFSUM; SUMMABLE_COMPARISON; REAL_SUMMABLE;
    RH_PRIMES_ZETA_LAM2_SUMMABLE; RH_PRIMES_ZETA_TERM_NORM]);;

let RH_PRIMES_ZETA_TAIL_HOLOMORPHIC = prove
 (`dseries (\n. Cx(rh_primes_zeta_lam2 n)) holomorphic_on {z | &1 / &2 < Re z}`,
  MP_TAC(ISPECL
   [`\n:num z:complex. Cx(rh_primes_zeta_lam2 n) / Cx(&n) cpow z`;
    `\n:num z:complex. --(Cx(log(&n)) * Cx(rh_primes_zeta_lam2 n)) / Cx(&n) cpow z`;
    `{z | &1 / &2 < Re z}`; `from 1`] SERIES_AND_DERIVATIVE_COMPARISON_COMPLEX) THEN
  REWRITE_TAC[IN_FROM; IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_RE_GT];
      ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DSERIES_TERM];
      X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
      EXISTS_TAC `(Re x - &1 / &2) / &2` THEN
      EXISTS_TAC `\n. Cx(rh_primes_zeta_lam2 n *
                         exp(--(Re x - (Re x - &1 / &2) / &2) * log(&n)))` THEN
      EXISTS_TAC `1` THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MP_TAC(SPEC `Re x - (Re x - &1 / &2) / &2` RH_PRIMES_ZETA_LAM2_SUMMABLE) THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_SUMMABLE_COMPLEX; o_DEF]];
        ASM_SMT_TAC[REAL_CX; RE_CX; REAL_LE_MUL; RH_PRIMES_ZETA_LAM2_NONNEG;
                    REAL_EXP_POS_LE];
        REPEAT GEN_TAC THEN
        REWRITE_TAC[IN_BALL] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[RH_PRIMES_ZETA_TERM_NORM; COMPLEX_NORM_CX] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= y /\ &0 <= x ==> x <= abs y`) THEN
        ASM_SMT_TAC[RH_PRIMES_ZETA_LAM2_NONNEG; REAL_EXP_MONO_LE; REAL_LE_RMUL;
          COMPLEX_NORM_GE_RE_IM; dist; RE_SUB; LOG_POS; REAL_LE_MUL;
          REAL_EXP_POS_LE]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->complex` (X_CHOOSE_TAC `g':complex->complex`)) THEN
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN EXISTS_TAC `g:complex->complex` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SERIES_UNIQUE; RH_PRIMES_ZETA_TAIL_SUMS];
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; GSYM real_gt; OPEN_HALFSPACE_RE_GT] THEN
    REWRITE_TAC[real_gt; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let RH_PRIMES_ZETA_XI_EQ = prove
 (`!w. ~(w = Cx(&1)) ==> rh_zeta_continuation w = (w - Cx(&1)) * riemann_zeta w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_zeta_continuation] THEN
  POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD);;

let RH_PRIMES_ZETA_XI_HOLOMORPHIC = prove
 (`rh_zeta_continuation holomorphic_on (:complex)`,
  MP_TAC RH_IS_CONTINUATION_ZETA_CONTINUATION THEN
  SIMP_TAC[rh_is_continuation]);;

let RH_PRIMES_ZETA_XI_ONE = prove
 (`rh_zeta_continuation(Cx(&1)) = Cx(&1)`,
  REWRITE_TAC[rh_zeta_continuation; COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_LID]);;

let RH_PRIMES_ZETA_XI_ZERO = prove
 (`!w. ~(w = Cx(&1))
       ==> (rh_zeta_continuation w = Cx(&0) <=> riemann_zeta w = Cx(&0))`,
  SIMP_TAC[RH_PRIMES_ZETA_XI_EQ; COMPLEX_ENTIRE; COMPLEX_SUB_0]);;

let RH_PRIMES_ZETA_XI_NONZERO = prove
 (`!w. &1 <= Re w ==> ~(rh_zeta_continuation w = Cx(&0))`,
  ASM_SMT_TAC[RH_PRIMES_ZETA_XI_ONE; CX_INJ; RH_PRIMES_ZETA_XI_ZERO; ZETA_NONZERO]);;

let RH_PRIMES_ZETA_XI_DERIVATIVE = prove
 (`!w. (rh_zeta_continuation has_complex_derivative
        complex_derivative rh_zeta_continuation w) (at w)`,
  ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT;
    OPEN_UNIV; RH_PRIMES_ZETA_XI_HOLOMORPHIC]);;

let RH_PRIMES_ZETA_LOGDERIV = prove
 (`!s. &1 < Re s
       ==> complex_derivative riemann_zeta s / riemann_zeta s =
           complex_derivative rh_zeta_continuation s / rh_zeta_continuation s -
           Cx(&1) / (s - Cx(&1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(s = Cx(&1))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RE_CX]; ALL_TAC] THEN
  SUBGOAL_THEN `~(rh_zeta_continuation s = Cx(&0))` ASSUME_TAC THENL
   [MATCH_MP_TAC RH_PRIMES_ZETA_XI_NONZERO THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `complex_derivative riemann_zeta s =
    complex_derivative (\w. rh_zeta_continuation w / (w - Cx(&1))) s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `{w:complex | Re w > &1}` THEN
    ASM_REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[HOLOMORPHIC_ON_RIEMANN_ZETA; RE_CX];
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[HOLOMORPHIC_ON_SUBSET; RH_PRIMES_ZETA_XI_HOLOMORPHIC];
        SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST];
        ASM_SMT_TAC[COMPLEX_SUB_0; RE_CX]];
      X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(w = Cx(&1))` ASSUME_TAC THENL
       [ASM_SMT_TAC[RE_CX];
        ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ] THEN
        UNDISCH_TAC `~(w = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rh_zeta_continuation`;
                 `complex_derivative rh_zeta_continuation s`;
                 `\w:complex. w - Cx(&1)`; `Cx(&1)`; `s:complex`]
    HAS_COMPLEX_DERIVATIVE_DIV_AT) THEN
  ASM_REWRITE_TAC[RH_PRIMES_ZETA_XI_DERIVATIVE; COMPLEX_SUB_0] THEN
  ANTS_TAC THENL
   [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
  SUBGOAL_THEN `riemann_zeta s = rh_zeta_continuation s / (s - Cx(&1))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RH_PRIMES_ZETA_XI_EQ] THEN
    UNDISCH_TAC `~(s = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  UNDISCH_TAC `~(s = Cx(&1))` THEN
  UNDISCH_TAC `~(rh_zeta_continuation s = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let rh_primes_zeta_xi_ld = new_definition
 `rh_primes_zeta_xi_ld (z:complex) =
        complex_derivative rh_zeta_continuation z / rh_zeta_continuation z`;;

let rh_primes_zeta_tail = new_definition
 `rh_primes_zeta_tail (z:complex) = dseries (\n. Cx(rh_primes_zeta_lam2 n)) z`;;

let rh_primes_zeta_fn = new_definition
 `rh_primes_zeta_fn (z:complex) =
        Cx(&1) / (z - Cx(&1)) - rh_primes_zeta_xi_ld z +
        rh_primes_zeta_xi_ld (z + Cx(&1)) - Cx(&1) / z -
        rh_primes_zeta_tail z + rh_primes_zeta_tail (z + Cx(&1))`;;

let RH_PRIMES_ZETA_PRIME_SUMS = prove
 (`!s. &1 < Re s
       ==> ((\p. Cx(log(&p)) / Cx(&p) cpow s) sums
            (Cx(&1) / (s - Cx(&1)) - rh_primes_zeta_xi_ld s -
             rh_primes_zeta_tail s)) {p | prime p}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. Cx(mangoldt n)`; `&1`; `1`; `s:complex`] DSERIES_SUMS_ABS) THEN
  ASM_REWRITE_TAC[REAL_POW_1; REAL_MUL_LID; COMPLEX_NORM_CX] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[MANGOLDT_LE_LOG; MANGOLDT_POS_LE]; ALL_TAC] THEN
  ASM_SIMP_TAC[DSERIES_MANGOLDT_ZETA; RH_PRIMES_ZETA_LOGDERIV] THEN
  MP_TAC(SPEC `s:complex` RH_PRIMES_ZETA_TAIL_SUMS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM rh_primes_zeta_tail; GSYM rh_primes_zeta_xi_ld; IMP_IMP] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN DISCH_THEN(MP_TAC o MATCH_MP SERIES_SUB) THEN
  ONCE_REWRITE_TAC[GSYM SERIES_RESTRICT] THEN MATCH_MP_TAC EQ_IMP THEN
  AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_FROM; IN_ELIM_THM] THEN X_GEN_TAC `n:num` THEN
    ASM_CASES_TAC `prime n` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `1 <= n` ASSUME_TAC THENL
       [ASM_MESON_TAC[PRIME_GE_2; ARITH_RULE `2 <= n ==> 1 <= n`]; ALL_TAC] THEN
      ASM_REWRITE_TAC[rh_primes_zeta_lam2; CX_SUB] THEN CONV_TAC COMPLEX_FIELD;
      ASM_SMT_TAC[rh_primes_zeta_lam2; COMPLEX_SUB_REFL; COMPLEX_VEC_0]];
    CONV_TAC COMPLEX_FIELD]);;

let RH_PRIMES_ZETA_TERM = prove
 (`!p z. prime p
         ==> Cx(rh_primes_d_log p) * cexp((Cx(&1) - z) * Cx(log(&p))) =
             Cx(log(&p)) / Cx(&p) cpow z -
             Cx(log(&p)) / Cx(&p) cpow (z + Cx(&1))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[cpow; CX_INJ; REAL_LT_IMP_NZ; GSYM CX_LOG; REAL_OF_NUM_LT; PRIME_IMP_NZ; LT_NZ;
    COMPLEX_SUB_RDISTRIB; COMPLEX_ADD_RDISTRIB; CEXP_SUB; CEXP_ADD; COMPLEX_MUL_LID;
    GSYM CX_EXP; EXP_LOG; rh_primes_d_log; CX_MUL; CX_DIV; CX_SUB; CX_POW] THEN
  SUBGOAL_THEN `~(Cx(&p) = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ; REAL_OF_NUM_LT; PRIME_IMP_NZ; LT_NZ]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

let RH_PRIMES_ZETA_SUMS = prove
 (`!z. &1 < Re z
       ==> ((\p. Cx(rh_primes_d_log p) * cexp((Cx(&1) - z) * Cx(log(&p)))) sums
            rh_primes_zeta_fn z) {p | prime p}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\p. Cx(log(&p)) / Cx(&p) cpow z -
                  Cx(log(&p)) / Cx(&p) cpow (z + Cx(&1))` THEN
  CONJ_TAC THENL
   [SIMP_TAC[IN_ELIM_THM; RH_PRIMES_ZETA_TERM]; ALL_TAC] THEN
  MP_TAC(SPEC `z:complex` RH_PRIMES_ZETA_PRIME_SUMS) THEN
  MP_TAC(SPEC `z + Cx(&1)` RH_PRIMES_ZETA_PRIME_SUMS) THEN
  ASM_REWRITE_TAC[RE_ADD; RE_CX] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN
  ONCE_REWRITE_TAC[CONJ_SYM] THEN DISCH_THEN(MP_TAC o MATCH_MP SERIES_SUB) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[];
    REWRITE_TAC[rh_primes_zeta_fn; COMPLEX_RING `(z + Cx(&1)) - Cx(&1) = z`] THEN
    CONV_TAC COMPLEX_FIELD]);;

let rh_primes_zeta_order = new_definition
 `rh_primes_zeta_order (p:complex) =
        @n. ((\z. (z - p) * complex_derivative rh_zeta_continuation z /
                  rh_zeta_continuation z) --> Cx(&n)) (at p)`;;

let RH_PRIMES_ZETA_ORDER = prove
 (`!p. ?d. &0 < d /\
           (!z. z IN ball(p,d) /\ ~(z = p) ==> ~(rh_zeta_continuation z = Cx(&0))) /\
           ((\z. (z - p) * complex_derivative rh_zeta_continuation z /
                 rh_zeta_continuation z) --> Cx(&(rh_primes_zeta_order p))) (at p) /\
           (rh_primes_zeta_order p = 0 <=> ~(rh_zeta_continuation p = Cx(&0)))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`rh_zeta_continuation`; `(:complex)`; `p:complex`]
    LOG_DERIVATIVE_SIMPLE_POLE) THEN
  ASM_SMT_TAC[OPEN_UNIV; CONNECTED_UNIV; RH_PRIMES_ZETA_XI_HOLOMORPHIC; RH_PRIMES_ZETA_XI_ONE;
              CX_INJ; rh_primes_zeta_order; LIM_UNIQUE; TRIVIAL_LIMIT_AT]);;

let rh_primes_zeta_res = new_definition
 `rh_primes_zeta_res (z:complex) =
        if z = Cx(&1) then Cx(&1) else --Cx(&(rh_primes_zeta_order z))`;;

let RH_PRIMES_ZETA_XI_LD_DIFFERENTIABLE = prove
 (`!z. ~(rh_zeta_continuation z = Cx(&0))
       ==> rh_primes_zeta_xi_ld complex_differentiable at z`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN REWRITE_TAC[rh_primes_zeta_xi_ld] THEN
  ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_DIV_AT; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UNIV;
              HOLOMORPHIC_COMPLEX_DERIVATIVE; RH_PRIMES_ZETA_XI_HOLOMORPHIC]);;

let RH_PRIMES_ZETA_G_DIFFERENTIABLE = prove
 (`!z. &1 / &2 < Re z
       ==> (\s. rh_primes_zeta_xi_ld (s + Cx(&1)) - Cx(&1) / s -
                rh_primes_zeta_tail s + rh_primes_zeta_tail (s + Cx(&1)))
           complex_differentiable at z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!w. &1 / &2 < Re w ==> rh_primes_zeta_tail complex_differentiable at w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `{z | &1 / &2 < Re z}` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; GSYM real_gt; OPEN_HALFSPACE_RE_GT] THEN
    ASM_SMT_TAC[FUN_EQ_THM; rh_primes_zeta_tail; RH_PRIMES_ZETA_TAIL_HOLOMORPHIC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[RE_CX]; ALL_TAC] THEN
  REPEAT((MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_ADD ORELSE
          MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_SUB) THEN CONJ_TAC) THENL
   [ONCE_REWRITE_TAC[GSYM o_DEF] THEN
    REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] COMPLEX_DIFFERENTIABLE_COMPOSE_AT) THEN
    SIMP_TAC[COMPLEX_DIFFERENTIABLE_ADD; COMPLEX_DIFFERENTIABLE_ID;
             COMPLEX_DIFFERENTIABLE_CONST] THEN
    ASM_SMT_TAC[RH_PRIMES_ZETA_XI_LD_DIFFERENTIABLE; RH_PRIMES_ZETA_XI_NONZERO; RE_ADD;
                RE_CX];
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_DIV_AT THEN
    ASM_REWRITE_TAC[COMPLEX_DIFFERENTIABLE_CONST; COMPLEX_DIFFERENTIABLE_ID];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REWRITE_RULE[o_DEF] COMPLEX_DIFFERENTIABLE_COMPOSE_AT) THEN
    SIMP_TAC[COMPLEX_DIFFERENTIABLE_ADD; COMPLEX_DIFFERENTIABLE_ID;
             COMPLEX_DIFFERENTIABLE_CONST] THEN
    ASM_SMT_TAC[RE_ADD; RE_CX]]);;

let RH_PRIMES_ZETA_FN_SPLIT = prove
 (`rh_primes_zeta_fn =
   \s. (Cx(&1) / (s - Cx(&1)) - rh_primes_zeta_xi_ld s) +
       (\s. rh_primes_zeta_xi_ld (s + Cx(&1)) - Cx(&1) / s -
            rh_primes_zeta_tail s + rh_primes_zeta_tail (s + Cx(&1))) s`,
  REWRITE_TAC[FUN_EQ_THM; rh_primes_zeta_fn] THEN CONV_TAC COMPLEX_RING);;

let RH_PRIMES_ZETA_FN_DIFFERENTIABLE = prove
 (`!z. &1 / &2 < Re z /\ ~(z = Cx(&1)) /\ ~(rh_zeta_continuation z = Cx(&0))
       ==> rh_primes_zeta_fn complex_differentiable at z`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[RH_PRIMES_ZETA_FN_SPLIT] THEN
  MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_ADD THEN
  ASM_SIMP_TAC[RH_PRIMES_ZETA_G_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_SUB;
    RH_PRIMES_ZETA_XI_LD_DIFFERENTIABLE; COMPLEX_DIFFERENTIABLE_DIV_AT; COMPLEX_SUB_0;
    COMPLEX_DIFFERENTIABLE_CONST; COMPLEX_DIFFERENTIABLE_ID]);;

let RH_PRIMES_ZETA_FN_RESIDUE = prove
 (`!z. &1 / &2 < Re z
       ==> ((\s. (s - z) * rh_primes_zeta_fn s) --> rh_primes_zeta_res z) (at z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `G = \s. rh_primes_zeta_xi_ld (s + Cx(&1)) - Cx(&1) / s -
                      rh_primes_zeta_tail s + rh_primes_zeta_tail (s + Cx(&1))` THEN
  SUBGOAL_THEN `(G:complex->complex) continuous at z` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT; RH_PRIMES_ZETA_G_DIFFERENTIABLE];
    ALL_TAC] THEN
  X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC (SPEC `z:complex` RH_PRIMES_ZETA_ORDER) THEN
  SUBGOAL_THEN `((\s:complex. s - z) --> Cx(&0)) (at z)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`at (z:complex)`; `\s:complex. s`; `\s:complex. (z:complex)`;
                   `z:complex`; `z:complex`] LIM_SUB) THEN
    REWRITE_TAC[LIM_AT_ID; LIM_CONST; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. (s - z) / (s - Cx(&1)) -
          (s - z) * complex_derivative rh_zeta_continuation s /
                    rh_zeta_continuation s +
          (s - z) * (G:complex->complex) s) -->
     ((if z = Cx(&1) then Cx(&1) else Cx(&0)) -
      Cx(&(rh_primes_zeta_order z)) + Cx(&0) * G z)) (at z)`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        MATCH_MP_TAC LIM_TRANSFORM_AT THEN
        MAP_EVERY EXISTS_TAC [`\s:complex. Cx(&1)`; `&1`] THEN
        REWRITE_TAC[LIM_CONST; REAL_LT_01; GSYM DIST_NZ] THEN
        X_GEN_TAC `w:complex` THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
        CONV_TAC COMPLEX_FIELD;
        MP_TAC(ISPECL [`at (z:complex)`; `\s:complex. s - z`;
                       `\s:complex. s - Cx(&1)`; `Cx(&0)`; `z - Cx(&1)`]
          LIM_COMPLEX_DIV) THEN
        ASM_SIMP_TAC[COMPLEX_SUB_0; complex_div; COMPLEX_MUL_LZERO; LIM_SUB; LIM_AT_ID;
          LIM_CONST]];
      ASM_SIMP_TAC[LIM_COMPLEX_MUL; GSYM CONTINUOUS_AT]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RH_PRIMES_ZETA_FN_SPLIT] THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[rh_primes_zeta_xi_ld] THEN CONV_TAC COMPLEX_FIELD;
    ASM_SMT_TAC[rh_primes_zeta_res; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_SUB_LZERO;
      RH_PRIMES_ZETA_XI_ONE; CX_INJ; COMPLEX_SUB_RZERO]]);;

let RH_PRIMES_ZETA_RES_EQ_0 = prove
 (`!z. rh_primes_zeta_res z = Cx(&0) <=>
       ~(z = Cx(&1)) /\ ~(riemann_zeta z = Cx(&0))`,
  ASM_SMT_TAC[rh_primes_zeta_res; CX_INJ; COMPLEX_NEG_EQ_0; RH_PRIMES_ZETA_ORDER;
    RH_PRIMES_ZETA_XI_ZERO]);;

let RH_PRIMES_ZETA_RES_REAL = prove
 (`!x. &1 / &2 < x /\ x < &1 ==> rh_primes_zeta_res(Cx x) = Cx(&0)`,
  ASM_SMT_TAC[RH_PRIMES_ZETA_RES_EQ_0; CX_INJ; RH_RIEMANN_ZETA_REAL_NE_ZERO]);;

let RH_PRIMES_ZETA_XI_ZEROS_FINITE = prove
 (`!k. compact k ==> FINITE {z | z IN k /\ rh_zeta_continuation z = Cx(&0)}`,
  ASM_SMT_TAC[INFINITE; COMPACT_EQ_BOLZANO_WEIERSTRASS; ANALYTIC_CONTINUATION; OPEN_UNIV;
    CONNECTED_UNIV; SUBSET_UNIV; RH_PRIMES_ZETA_XI_HOLOMORPHIC; RH_PRIMES_ZETA_XI_ONE;
      CX_INJ]);;

let RH_PRIMES_ZETA_RES_FINITE = prove
 (`!k. compact k
       ==> FINITE {z | z IN k /\ ~(rh_primes_zeta_res z = Cx(&0))}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `Cx(&1) INSERT {z | z IN k /\ rh_zeta_continuation z = Cx(&0)}` THEN
  ASM_SMT_TAC[FINITE_INSERT; RH_PRIMES_ZETA_XI_ZEROS_FINITE; RH_PRIMES_ZETA_RES_EQ_0;
              RH_PRIMES_ZETA_XI_ZERO]);;

let RH_PRIMES_ZETA_ABS_SUMMABLE = prove
 (`real_summable {p | prime p} (\p. abs(rh_primes_d_log p) / &p)`,
  MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\p. log(&p) * exp(--(&2) * log(&p))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_SUMMABLE_SUBSET THEN EXISTS_TAC `from 1` THEN
    ASM_SMT_TAC[IN_FROM; PRIME_GE_2; REAL_SUMMABLE_COMPARISON; RH_PRIMES_ZETA_LOG_SUMMABLE;
      REAL_LE_MUL; REAL_EXP_POS_LE; LOG_POS];
    ALL_TAC] THEN
  EXISTS_TAC `0` THEN REWRITE_TAC[IN_ELIM_THM; GE; LE_0] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 <= (&p:real)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_GE_2; REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < rh_primes_d_log p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_PRIMES_D_LOG_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < rh_primes_d_log p / &p` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; REAL_ARITH `--(&2) * l = --(&2 * l)`;
    REAL_EXP_NEG] THEN
  SUBGOAL_THEN `exp(&2 * log(&p)) = &p pow 2` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_N; EXP_LOG]; ALL_TAC] THEN
  REWRITE_TAC[rh_primes_d_log] THEN
  SUBGOAL_THEN `&0 <= log(&p)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((&p - &1) / &p pow 2 * log(&p)) / &p =
                log(&p) * ((&p - &1) / &p pow 3)` SUBST1_TAC THENL
   [UNDISCH_TAC `&2 <= (&p:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < (&p:real) pow 3 /\ &0 < (&p:real) pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `inv(&p pow 2) * &p pow 3 = &p:real` SUBST1_TAC THENL
   [UNDISCH_TAC `&2 <= (&p:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_PRIMES_ZETA_XI_CNJ = prove
 (`!s. rh_zeta_continuation(cnj s) = cnj(rh_zeta_continuation s)`,
  REWRITE_TAC[rh_zeta_continuation; CNJ_ADD; CNJ_MUL; CNJ_SUB; CNJ_INV; CNJ_CX;
              CNJ_RIEMANN_ZETA]);;

let RH_PRIMES_ZETA_HAS_DERIVATIVE_CNJ_CNJ = prove
 (`!f f' z. (f has_complex_derivative f') (at (cnj z))
            ==> ((\w. cnj(f(cnj w))) has_complex_derivative cnj f') (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\u:complex. f(--u):complex`; `--f':complex`; `z:complex`]
    HAS_COMPLEX_DERIVATIVE_CNJ_NEG_CNJ) THEN
  REWRITE_TAC[COMPLEX_NEG_NEG; CNJ_NEG] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `(\u:complex. f(--u):complex) = f o (\u. --u)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `--f' = f' * --Cx(&1)` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN
  ASM_REWRITE_TAC[COMPLEX_NEG_NEG] THEN
  COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING);;

let RH_PRIMES_ZETA_XI_DERIV_CNJ = prove
 (`!s. complex_derivative rh_zeta_continuation (cnj s) =
       cnj(complex_derivative rh_zeta_continuation s)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`rh_zeta_continuation`;
                 `complex_derivative rh_zeta_continuation (cnj s)`; `s:complex`]
    RH_PRIMES_ZETA_HAS_DERIVATIVE_CNJ_CNJ) THEN
  ASM_SMT_TAC[RH_PRIMES_ZETA_XI_DERIVATIVE; FUN_EQ_THM; RH_PRIMES_ZETA_XI_CNJ; CNJ_CNJ;
    HAS_COMPLEX_DERIVATIVE_DERIVATIVE]);;

let RH_PRIMES_ZETA_ORDER_CNJ = prove
 (`!p. rh_primes_zeta_order(cnj p) = rh_primes_zeta_order p`,
  GEN_TAC THEN
  X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC (SPEC_ALL RH_PRIMES_ZETA_ORDER) THEN
  X_CHOOSE_THEN `d':real` STRIP_ASSUME_TAC
    (SPEC `cnj p` RH_PRIMES_ZETA_ORDER) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN
  MATCH_MP_TAC(ISPEC `at (cnj p)` LIM_UNIQUE) THEN
  EXISTS_TAC `\z. (z - cnj p) * complex_derivative rh_zeta_continuation z /
                  rh_zeta_continuation z` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT] THEN
  UNDISCH_TAC
   `((\z. (z - p) * complex_derivative rh_zeta_continuation z /
          rh_zeta_continuation z) --> Cx(&(rh_primes_zeta_order p))) (at p)` THEN
  REWRITE_TAC[LIM_AT] THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[dist; COMPLEX_NORM_CNJ; CNJ_SUB; CNJ_CNJ; CNJ_MUL;
    CNJ_DIV; CNJ_CX; RH_PRIMES_ZETA_XI_CNJ; RH_PRIMES_ZETA_XI_DERIV_CNJ]);;

let RH_PRIMES_ZETA_RES_CNJ = prove
 (`!z. rh_primes_zeta_res(cnj z) = cnj(rh_primes_zeta_res z)`,
  ASM_SMT_TAC[rh_primes_zeta_res; RH_PRIMES_ZETA_ORDER_CNJ; CNJ_CNJ; CNJ_CX; CNJ_NEG]);;

let RH_PRIMES_ZETA_RES_RIGHT = prove
 (`!z. &1 <= Re z /\ ~(z = Cx(&1)) ==> rh_primes_zeta_res z = Cx(&0)`,
  ASM_SMT_TAC[RH_PRIMES_ZETA_RES_EQ_0; ZETA_NONZERO]);;
