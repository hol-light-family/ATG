(* ========================================================================= *)
(* The Gaussian finite-height explicit formula                               *)
(* (RH_PRIMES_GAUSSIAN_EXPLICIT) for the prime weight of Q, with the         *)
(* continuation rh_primes_zeta_fn of the prime Dirichlet series and its      *)
(* residues rh_primes_zeta_res (RH/rh_primes_zeta.ml): choose a common       *)
(* rectangle around the pole, check the good box and apply the smoothed      *)
(* contour estimate.                                                         *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - K = Q: RH_PRIMES_GAUSSIAN_EXPLICIT is the case                         *)
(*    w = rh_primes_prime_weight, r = rh_primes_zeta_res (the general        *)
(*    version, for a finite family of weights, is                            *)
(*    RH/erh_primes_gaussian_proof.ml), using the continuation               *)
(*    rh_primes_zeta_fn directly (the local finiteness of the poles is       *)
(*    RH_PRIMES_ZETA_RES_FINITE).                                            *)
(*  - RH_PRIMES_GAUSSIAN_ZETA_GOOD_BOX has the pole set Cx(&1) INSERT S.     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
needs "RH/rh_primes_gaussian_spec.ml";;
needs "RH/rh_primes_gaussian_smoothing.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Dirichlet series of the prime weight on the line Re z = 2.            *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_ZETA_AT_TWO = prove
 (`rh_primes_gaussian_at_two rh_primes_zeta_fn rh_primes_prime_weight`,
  ASM_SMT_TAC[rh_primes_gaussian_at_two; SUMS_EQ; RH_PRIMES_PRIME_WEIGHT_EQ;
    RH_PRIMES_ZETA_SUMS]);;

let RH_PRIMES_GAUSSIAN_ZETA_MASS_SUMMABLE = prove
 (`real_summable {p | prime p}
     (\p. abs(rh_primes_prime_weight p) * exp(--log(&p)))`,
  ASM_SMT_TAC[REAL_SUMMABLE_EQ; RH_PRIMES_ZETA_ABS_SUMMABLE;
    RH_PRIMES_PRIME_WEIGHT_EQ; REAL_EXP_NEG; PRIME_IMP_NZ; EXP_LOG; real_div]);;

(* ------------------------------------------------------------------------- *)
(* Choice of the rectangle using only local finiteness of the poles: the     *)
(* case of ERH_PRIMES_GAUSSIAN_RECTANGLE                                     *)
(* (RH/rh_primes_gaussian_smoothing.ml) for the set of the poles of          *)
(* rh_primes_zeta_fn, which RH_PRIMES_ZETA_RES_FINITE makes locally finite.  *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_RECTANGLE = prove
 (`!delta c rho.
        &0 < delta /\ &0 < c
        ==> ?a H S. &1 / &2 < a /\ a < &1 / &2 + delta /\ abs(Im rho) < H /\
                    &32 <= c * H pow 2 /\ FINITE S /\
                    (!z. z IN S ==> a < Re z /\ abs(Im z) < H) /\
                    (!z. z IN S <=>
                         a <= Re z /\ Re z < &1 /\ abs(Im z) <= H /\
                         ~(rh_primes_zeta_res z = Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z | ~(rh_primes_zeta_res z = Cx(&0))}`; `rho:complex`;
    `delta:real`; `c:real`] ERH_PRIMES_GAUSSIAN_RECTANGLE) THEN
  ASM_SIMP_TAC[INTER; IN_ELIM_THM; RH_PRIMES_ZETA_RES_FINITE]);;

(* ------------------------------------------------------------------------- *)
(* The good box for the prime Dirichlet series of Q.                         *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_ZETA_FN_DIFF_RES0 = prove
 (`!z. &1 / &2 < Re z /\ rh_primes_zeta_res z = Cx(&0)
       ==> rh_primes_zeta_fn complex_differentiable at z`,
  ASM_SMT_TAC[RH_PRIMES_ZETA_FN_DIFFERENTIABLE; RH_PRIMES_ZETA_RES_EQ_0;
    RH_PRIMES_ZETA_XI_ZERO]);;

let RH_PRIMES_GAUSSIAN_ZETA_GOOD_BOX = prove
 (`!delta c a H S.
        &1 / &2 < a /\ a < &1 / &2 + delta /\ delta < &1 / &1000 /\
        &0 < H /\ &32 <= c * H pow 2 /\
        FINITE S /\
        (!z. z IN S ==> a < Re z /\ abs(Im z) < H) /\
        (!z. z IN S <=> a <= Re z /\ Re z < &1 /\ abs(Im z) <= H /\
                        ~(rh_primes_zeta_res z = Cx(&0)))
        ==> rh_primes_gaussian_good_box rh_primes_zeta_fn rh_primes_zeta_res
              (Cx(&1) INSERT S) delta c a H`,
  ASM_SMT_TAC[rh_primes_gaussian_good_box; FINITE_INSERT; RE_CX; IM_CX;
    RH_PRIMES_GAUSSIAN_ZETA_FN_DIFF_RES0; RH_PRIMES_ZETA_RES_RIGHT;
    RH_PRIMES_ZETA_FN_RESIDUE]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian finite-height explicit formula.                              *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_KERNEL_SPEC_FORM = prove
 (`!c tt u z. rh_primes_gaussian_kernel (c * tt) (tt - u) z =
              cexp((z - Cx(&1)) * (Cx tt - Cx u) +
                   Cx c * Cx tt / Cx(&2) * (z - Cx(&1)) pow 2)`,
  REWRITE_TAC[rh_primes_gaussian_kernel; CX_SUB; CX_MUL] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_FIELD);;

let RH_PRIMES_GAUSSIAN_RE_MUL_CX_RIGHT = prove
 (`!z x. Re(z * Cx x) = x * Re z`,
  REWRITE_TAC[complex_mul; RE; RE_CX; IM_CX] THEN REAL_ARITH_TAC);;

let RH_PRIMES_GAUSSIAN_EXPLICIT = prove
 (`rh_primes_gaussian_explicit rh_primes_prime_weight rh_primes_zeta_res`,
  REWRITE_TAC[rh_primes_gaussian_explicit] THEN
  X_GEN_TAC `delta:real` THEN STRIP_TAC THEN
  X_GEN_TAC `rho:complex` THEN STRIP_TAC THEN
  EXISTS_TAC `delta pow 2 / &10 pow 12` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT]; ALL_TAC] THEN
  X_GEN_TAC `c:real` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PRIMES_GAUSSIAN_RECTANGLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `H:real`
    (X_CHOOSE_THEN `S:complex->bool` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `S:complex->bool` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[RE_CNJ; IM_CNJ; REAL_ABS_NEG; RH_PRIMES_ZETA_RES_CNJ;
                    CNJ_EQ_0];
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  EXISTS_TAC `rh_primes_gaussian_interval_factor b` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_NE_ZERO];
    REWRITE_TAC[RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_CNJ];
    ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_POS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`rh_primes_zeta_fn`; `rh_primes_prime_weight`;
                `rh_primes_zeta_res`; `Cx(&1) INSERT S`; `delta:real`;
                `c:real`; `a:real`; `H:real`; `b:real`]
    RH_PRIMES_GAUSSIAN_GOOD_BOX_SMOOTHED) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_ZETA_AT_TWO;
                RH_PRIMES_GAUSSIAN_ZETA_MASS_SUMMABLE;
                RH_PRIMES_GAUSSIAN_ZETA_GOOD_BOX];
    DISCH_THEN(X_CHOOSE_TAC `T0:real`)] THEN
  EXISTS_TAC `max T0 (inv c)` THEN X_GEN_TAC `tt:real` THEN
  REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= c * tt` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_MUL_RINV]; ALL_TAC] THEN
  EXISTS_TAC `rh_primes_gaussian_weight b (c * tt)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_PRIMES_GAUSSIAN_WEIGHT_NONNEG];
    REPEAT GEN_TAC THEN
    MP_TAC(SPECL [`b:real`; `c * tt:real`; `x:real`; `y:real`]
      RH_PRIMES_GAUSSIAN_WEIGHT_LIPSCHITZ) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    REPEAT GEN_TAC THEN MATCH_MP_TAC RH_PRIMES_GAUSSIAN_WEIGHT_PERIODIC_SUM THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `tt:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`u:real`; `R:real`]) THEN ASM_SIMP_TAC[SUM_CLAUSES;
    RE_CX; RH_PRIMES_GAUSSIAN_INTERVAL_FACTOR_ONE; RH_PRIMES_GAUSSIAN_KERNEL_ONE;
    COMPLEX_MUL_RID] THEN
  REWRITE_TAC[RH_PRIMES_GAUSSIAN_KERNEL_SPEC_FORM;
              RH_PRIMES_GAUSSIAN_RE_MUL_CX_RIGHT] THEN
  REAL_ARITH_TAC);;
