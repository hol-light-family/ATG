(* ========================================================================= *)
(* Prime excess from a strip zero off the line (the prime excess lemma,      *)
(* RH_PRIMES_PRIME_TARGET), for the Riemann zeta function: the case K = Q    *)
(* (the general version is RH/erh_primes_theorem.ml).                        *)
(*                                                                           *)
(* Route: a zero of zeta with 1/2 < Re rho < 1 (by reflection,               *)
(* RH_PRIMES_THEOREM_VIOLATING_ZERO) is a pole of the continuation           *)
(* rh_primes_zeta_fn of the prime Dirichlet series                           *)
(* D(z) = sum over primes p of rh_primes_d_log p p^(1 - z)                   *)
(* (RH/rh_primes_zeta.ml); the Gaussian explicit formula                     *)
(* (RH_PRIMES_GAUSSIAN_EXPLICIT), the selection of a dominant pole           *)
(* (RH_PRIMES_SELECTS) and the rounding to regular bands                     *)
(* (RH_PRIMES_ROUND_STATEMENT) give the frequent excess along scales with b  *)
(* a power of q.                                                             *)
(*                                                                           *)
(* Encoding: see RH/rh_primes_target.ml (K = Q, no Galois element, the       *)
(* Chebotarev input is RH_PRIMES_CHEBOTAREV). The residues of D are given    *)
(* directly by rh_primes_zeta_res, so the lemmas                             *)
(* ERH_PRIMES_VIOLATING_FIELD, ERH_PRIMES_EXISTS_TOP_FIELD,                  *)
(* ERH_PRIMES_RESIDUE_SUM_ZERO_IFF and ERH_PRIMES_EXCESS_OF_ZERO of the      *)
(* general version are not needed for K = Q.                                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Multivariate/zeta_functional_equation.ml";;
needs "RH/rh_primes_target.ml";;
needs "RH/rh_primes_zeta.ml";;
needs "RH/rh_primes_gaussian_proof.ml";;
needs "RH/rh_primes_select_proof.ml";;
needs "RH/rh_primes_round_proof.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRIMES_THEOREM_VIOLATING_ZERO = prove
 (`~rh_riemann_hypothesis
   ==> ?rho. riemann_zeta rho = Cx(&0) /\ &1 / &2 < Re rho /\ Re rho < &1`,
  ASM_SMT_TAC[rh_riemann_hypothesis; RE_SUB; RE_CX;
    RIEMANN_ZETA_FUNCTIONAL_EQUATION; RE_NEG; CGAMMA_NONZERO_RE_POS; RE_DIV_CX;
    CPOW_EQ_0; PI_NZ; COMPLEX_ENTIRE]);;

let RH_PRIMES_THEOREM_POW_GE = prove
 (`!q t. 2 <= q ==> t <= q EXP t`,
  MESON_TAC[LT_POW2_REFL; EXP_MONO_LE; LE_TRANS; LT_IMP_LE]);;

let RH_PRIMES_PRIME_TARGET = prove
 (`~rh_riemann_hypothesis
        ==> !q. prime q
                ==> ?P. rh_primes_scale_params P /\
                        rh_primes_scale_frequently q P
                          (\s. rh_primes_scale_excess q s)`,
  DISCH_TAC THEN
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `rho:complex` STRIP_ASSUME_TAC o
    MATCH_MP RH_PRIMES_THEOREM_VIOLATING_ZERO) THEN
  MP_TAC RH_PRIMES_SELECTS THEN REWRITE_TAC[rh_primes_selects] THEN
  DISCH_THEN(MP_TAC o SPECL [`rh_primes_prime_weight`; `rh_primes_zeta_res`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_EXPLICIT; RH_PRIMES_ZETA_RES_CNJ;
                rh_primes_zeta_res; RH_PRIMES_ZETA_RES_REAL;
                RH_PRIMES_ZETA_RES_EQ_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `J0:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `MAX J0 100000`) THEN
  REWRITE_TAC[ARITH_RULE `J0 <= MAX J0 100000`] THEN
  DISCH_THEN(MP_TAC o SPEC `q:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_TAC `b0:num`))) THEN
  MP_TAC RH_PRIMES_ROUND_STATEMENT THEN REWRITE_TAC[rh_primes_round_statement] THEN
  DISCH_THEN(MP_TAC o SPECL [`q:num`; `MAX J0 100000`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `b1:num`)] THEN
  EXISTS_TAC `(MAX J0 100000,c:real)` THEN
  ASM_REWRITE_TAC[rh_primes_scale_params; rh_primes_scale_params_j;
    rh_primes_scale_params_c; ARITH_RULE `100000 <= MAX J0 100000`;
    rh_primes_scale_frequently] THEN X_GEN_TAC `N:num` THEN
  ABBREV_TAC `t = MAX N (MAX b0 (MAX b1 2))` THEN
  ABBREV_TAC `b = q EXP t` THEN
  SUBGOAL_THEN `N <= b /\ b0 <= b /\ b1 <= b /\ 2 <= b` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_THEOREM_POW_GE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:num` o check (fun th ->
    can (find_term ((=) `rh_primes_smoothed`)) (concl th) &&
    not (can (find_term ((=) `rh_primes_band_excess`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:real#real->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`H:real#real->bool`; `1`; `rh_primes_prime_weight`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RH_PRIMES_PRIME_WEIGHT_NONNEG; RH_PRIMES_PRIME_WEIGHT_LE] THEN
    ASM_MESON_TAC[rh_primes_regular_h];
    DISCH_THEN(X_CHOOSE_THEN `L:real#real->bool`
      (X_CHOOSE_THEN `core:real#real->bool` STRIP_ASSUME_TAC))] THEN
  EXISTS_TAC `rh_primes_scale_mk b (b EXP (MAX J0 100000))
                (t * MAX J0 100000) L core H` THEN
  ASM_SMT_TAC[rh_primes_scale; rh_primes_scale_excess; rh_primes_scale_b;
              rh_primes_scale_m; rh_primes_scale_u; rh_primes_scale_l;
              rh_primes_scale_core; rh_primes_scale_h; rh_primes_scale_params;
              rh_primes_scale_params_j; rh_primes_scale_params_c; EXP_EXP]);;
