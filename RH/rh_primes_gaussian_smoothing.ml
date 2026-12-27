(* ========================================================================= *)
(* Smoothing and truncation: integrate the pure Gaussian estimate over an    *)
(* interval of length b of log dilations, with a single finite prime cutoff. *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - For all sufficiently large T is an explicit threshold:                 *)
(*    ?T0. !tt. T0 <= tt ==> ... (tt is the log scale T).                    *)
(*  - The sum over the primes of w(p) times the cut-off weight is the        *)
(*    finite sum over {p | prime p /\ abs(log p - tt + u) <= R}.             *)
(*  - At the end of the file: the choice of the rectangle around the pole    *)
(*    for any set of poles that is finite in every compact part of the       *)
(*    half-plane Re z > 1/2 (ERH_PRIMES_GAUSSIAN_AVOID,                      *)
(*    ERH_PRIMES_GAUSSIAN_RECTANGLE); RH/rh_primes_gaussian_proof.ml and     *)
(*    RH/erh_primes_gaussian_proof.ml both use it.                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_gaussian_contour.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Integrating the pure Gaussian estimate over an interval.                  *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_INTEGRATE = prove
 (`!w r S s v t E b.
        FINITE S /\ FINITE s /\ &0 <= b /\
        (!y. y IN real_interval[&0,b]
             ==> sum S (\z. Re(r z * rh_primes_gaussian_kernel v (t + y) z)) <=
                 sum s (\p. w p * rh_primes_gaussian_density v (log(&p) - (t + y))) +
                 E)
        ==> sum S (\z. Re(r z * rh_primes_gaussian_interval_factor b z *
                          rh_primes_gaussian_kernel v t z)) <=
            sum s (\p. w p * rh_primes_gaussian_weight b v (log(&p) - t)) + b * E`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LE THEN
  MAP_EVERY EXISTS_TAC
   [`\y. sum S (\z. Re(r z * rh_primes_gaussian_kernel v (t + y) z))`;
    `\y. sum s (\p. w p * rh_primes_gaussian_density v (log(&p) - (t + y))) + E`;
    `real_interval[&0,b]`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[HAS_REAL_INTEGRAL_SUM; RH_PRIMES_GAUSSIAN_RESIDUE_KERNEL_INTEGRAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `b * E = E * (b - &0)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN
  ASM_SIMP_TAC[HAS_REAL_INTEGRAL_CONST] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
  REWRITE_TAC[REAL_ARITH `x - (t + y) = (x - t) - y`] THEN
  MATCH_MP_TAC RH_PRIMES_GAUSSIAN_WEIGHT_EQ THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many primes in a logarithmic window.                             *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_FINITE_CUTOFF = prove
 (`!x R. FINITE {p | prime p /\ abs(log(&p) - x) <= R}`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `exp(R + x)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p:num | p <= N}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LE; SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  TRANS_TAC REAL_LE_TRANS `exp(R + x)` THEN
  ASM_SMT_TAC[PRIME_IMP_NZ; EXP_LOG; REAL_EXP_MONO_LE]);;

(* ------------------------------------------------------------------------- *)
(* The error is absorbed for large T.                                        *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_ABSORB = prove
 (`!delta b C.
        &0 < delta
        ==> ?T0. !tt. T0 <= tt
                      ==> b * (C * rh_primes_gaussian_err delta tt) <=
                          exp((--(&1) / &2 + &5 * delta) * tt)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `abs(b * C) / (&2 * delta)` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_primes_gaussian_err; REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN `(--(&1) / &2 + &5 * delta) * tt =
                &2 * delta * tt + (--(&1) / &2 + &3 * delta) * tt`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_EXP_ADD; REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_EXP_LE_X;
    REAL_LE_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The smoothed explicit formula on a good box.                              *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_GAUSSIAN_GOOD_BOX_SMOOTHED = prove
 (`!D w r S delta c a H b.
        rh_primes_gaussian_good_box D r S delta c a H /\
        rh_primes_gaussian_at_two D w /\
        real_summable {p | prime p} (\p. abs(w p) * exp(--log(&p))) /\
        &0 < delta /\ delta < &1 / &1000 /\ &0 < c /\
        c <= delta pow 2 / &10 pow 12 /\ &0 < b
        ==> ?T0. !tt. T0 <= tt
                ==> !u R. abs u <= delta * tt /\ delta * tt / &10000 <= R
                    ==> sum S (\z. Re(r z * rh_primes_gaussian_interval_factor b z *
                                      rh_primes_gaussian_kernel (c * tt) (tt - u) z)) -
                        exp((--(&1) / &2 + &5 * delta) * tt) <=
                        sum {p | prime p /\ abs(log(&p) - tt + u) <= R}
                            (\p. w p * rh_primes_gaussian_weight b (c * tt)
                                         (log(&p) - tt + u))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_PRIMES_GAUSSIAN_GOOD_BOX_LOWER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MP_TAC(SPEC_ALL RH_PRIMES_GAUSSIAN_ABSORB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `T1:real`) THEN
  EXISTS_TAC `max T1 (max (&2 / c) ((&20000 * b) / delta))` THEN
  X_GEN_TAC `tt:real` THEN REWRITE_TAC[REAL_MAX_LE] THEN STRIP_TAC THEN
  X_GEN_TAC `u:real` THEN X_GEN_TAC `R:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `tt:real`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [rh_primes_gaussian_good_box]) THEN
  MP_TAC(ISPECL
   [`w:num->real`; `r:complex->complex`; `S:complex->bool`;
    `{p | prime p /\ abs(log(&p) - tt + u) <= R}`; `c * tt:real`; `tt - u:real`;
    `C * rh_primes_gaussian_err delta tt`; `b:real`] RH_PRIMES_GAUSSIAN_INTEGRATE) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; RH_PRIMES_GAUSSIAN_FINITE_CUTOFF;
               REAL_ARITH `x - tt + u = x - (tt - u)`] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `y:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[RH_PRIMES_GAUSSIAN_FINITE_CUTOFF; SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[rh_primes_gaussian_window; REAL_LE_LDIV_EQ];
    MATCH_MP_TAC(REAL_ARITH `y <= e ==> x <= s + y ==> x - e <= s`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Avoiding a finite set in an open interval.                                *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_GAUSSIAN_AVOID = prove
 (`!s x y. FINITE s /\ x < y ==> ?z. x < z /\ z < y /\ ~(z IN s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real | x < z /\ z < y}`; `s:real->bool`] FINITE_SUBSET) THEN
  ASM_REWRITE_TAC[FINITE_REAL_INTERVAL; GSYM REAL_NOT_LT; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Choice of the rectangle using only local finiteness of the poles.         *)
(* ------------------------------------------------------------------------- *)

let ERH_PRIMES_GAUSSIAN_RECTANGLE = prove
 (`!(s:complex->bool) (rho:complex) (delta:real) (c:real).
        &0 < delta /\ &0 < c /\
        (!k. compact k /\ (!z. z IN k ==> &1 / &2 < Re z)
             ==> FINITE (k INTER s))
        ==> ?a H S. &1 / &2 < a /\ a < &1 / &2 + delta /\ abs(Im rho) < H /\
                    &32 <= c * H pow 2 /\ FINITE S /\
                    (!z. z IN S ==> a < Re z /\ abs(Im z) < H) /\
                    (!z. z IN S <=>
                         a <= Re z /\ Re z < &1 /\ abs(Im z) <= H /\ z IN s)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `x = &1 / &2 + delta / &2` THEN
  ABBREV_TAC `L = max (abs(Im rho)) (sqrt(&32 / c))` THEN
  ABBREV_TAC
   `P = interval[Cx x + ii * Cx(--(L + &1)),Cx(&1) + ii * Cx(L + &1)] INTER
        (s:complex->bool)` THEN
  SUBGOAL_THEN `FINITE(P:complex->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPACT_INTERVAL; IN_INTERVAL_CX_II];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE Re P`; `x:real`; `&1 / &2 + delta`]
    ERH_PRIMES_GAUSSIAN_AVOID) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN ANTS_TAC THENL
   [EXPAND_TAC "x" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`IMAGE (\z. abs(Im z)) P`; `L:real`; `L + &1`]
    ERH_PRIMES_GAUSSIAN_AVOID) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; REAL_ARITH `L < L + &1`] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`a:real`; `H:real`;
    `{z | a <= Re z /\ Re z < &1 /\ abs(Im z) <= H /\
          z IN (s:complex->bool)}`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `!z. a <= Re z /\ Re z < &1 /\ abs(Im z) <= H /\ z IN (s:complex->bool)
        ==> z IN P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_INTERVAL_CX_II];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `c * sqrt(&32 / c) pow 2` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SQRT_POW_2; REAL_LE_DIV; REAL_LT_IMP_LE;
                   REAL_ARITH `&0 <= &32`] THEN
      UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD;
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2; SQRT_POS_LE;
        REAL_LE_DIV]];
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `P:complex->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM];
    ASM_SMT_TAC[IN_IMAGE]]);;
