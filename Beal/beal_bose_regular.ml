(* ========================================================================= *)
(* Regularity of a radial potential: convergence of derivatives of convex    *)
(* functions by secant squeezing (BEAL_LM_BOSE_IMPL_DERIV_LIMIT), the        *)
(* predicate beal_lm_bose_impl_radial (zero on the nonpositive reals,        *)
(* convex, differentiable, with x |-> real_derivative ff (exp x) 1-Lipschitz *)
(* from above), and the criterion BEAL_LM_BOSE_IMPL_RADIAL_OF_CONVEX: a      *)
(* function ff that is zero on the nonpositive reals has this regularity as  *)
(* soon as ff and x |-> beal_bose_cost x (&1) - ff x are convex.             *)
(*                                                                           *)
(*   beal_lm_bose_impl_radial ff  the regularity (four conditions)           *)
(*   beal_lm_bose_impl_cost x     the Bose cost at score 1:                  *)
(*                                beal_bose_cost x (&1)                      *)
(*   beal_lm_bose_impl_q x        exp(--(inv x))                             *)
(*   beal_lm_bose_impl_d x        the derivative of beal_lm_bose_impl_cost   *)
(*                                at x > 0 (BEAL_LM_BOSE_IMPL_DC)            *)
(*                                                                           *)
(* Under beal_lm_bose_impl_radial ff: the four conditions                    *)
(* (BEAL_LM_BOSE_IMPL_RADIAL_NONPOS, _CONVEX, _DIFF, _BOUND); ff has the     *)
(* derivative real_derivative ff x at x (_HAS_DERIV); the derivative is      *)
(* monotone (_MONO_DERIV), continuous (_CONT_DERIV), zero on the nonpositive *)
(* reals (_DERIV_ZERO) and nonnegative (_DERIV_NONNEG).                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The derivative is real_derivative ff, an unspecified number where ff    *)
(*   has no derivative. In this file real_derivative ff occurs only under    *)
(*   beal_lm_bose_impl_radial ff, whose third conjunct makes ff              *)
(*   differentiable everywhere, and inside the definition of that predicate, *)
(*   where the same conjunct stands beside it.                               *)
(* - The logarithm in beal_lm_bose_impl_d is lib_rlog; beal_bose_cost is     *)
(*   defined with lib_rlog.                                                  *)
(* - In BEAL_LM_BOSE_IMPL_DERIV_LIMIT the limits are taken along a net       *)
(*   l:(Z)net; for all t in a neighbourhood of x (the point included; atreal *)
(*   x is punctured) is written out:                                         *)
(*   ?e. &0 < e /\ !t. abs(t - x) < e ==> ...                                *)
(* - The function variables are ff, gg (F is a constant of HOL).             *)
(* - No statement needs a typing hypothesis (all variables are real numbers, *)
(*   real functions or nets).                                                *)
(*                                                                           *)
(* Inputs: Beal/beal_bose_cost.ml (beal_bose_cost and its theorems);         *)
(* Beal/beal_bose_support_convex.ml (one-sided derivatives of convex         *)
(* functions on the line); Multivariate/realanalysis.ml (real_convex_on,     *)
(* has_real_derivative, the mean value theorems) and Tensor/lib_real_log.ml  *)
(* through the preludes.                                                     *)
(* Proofs: BEAL_LM_BOSE_IMPL_DIFF_OF_SUM from the one-sided derivatives of   *)
(* the support file; BEAL_LM_BOSE_IMPL_DERIV_LIMIT by the two secants at     *)
(* x - h and x + h (REAL_CONVEX_ON_DERIVATIVE_SECANT_IMP, REALLIM_DIV);      *)
(* BEAL_LM_BOSE_IMPL_RADIAL_CONT_DERIV from BEAL_LM_BOSE_IMPL_DERIV_LIMIT    *)
(* along atreal x; BEAL_LM_BOSE_IMPL_DC, _DD by REAL_DIFF_TAC and            *)
(* REAL_FIELD; BEAL_LM_BOSE_IMPL_BOUND_DD from REAL_LE_X_SINH;               *)
(* BEAL_LM_BOSE_IMPL_COST_DIFF at 0 from BEAL_BOSE_COST_SCALE and            *)
(* BEAL_BOSE_COST_TENDSTO_AT_TOP; BEAL_LM_BOSE_IMPL_RADIAL_OF_CONVEX from    *)
(* REAL_CONVEX_ON_DERIVATIVE_INCREASING.                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 22 of the 23 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose_cost.ml";;
needs "Beal/beal_bose_support_convex.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Differentiability of a convex summand; convergence of derivatives.        *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_DIFF_OF_SUM = prove
 (`!ff gg. ff real_convex_on (:real) /\ gg real_convex_on (:real) /\
           (!x. (\t. ff t + gg t) real_differentiable atreal x)
           ==> !x. ff real_differentiable atreal x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP BEAL_BOSE_SUPPORT_CONVEX_ONE_SIDED)
   (CONJUNCTS_THEN2
     (MP_TAC o MATCH_MP BEAL_BOSE_SUPPORT_CONVEX_ONE_SIDED)
     (LABEL_TAC "diff"))) THEN
  DISCH_THEN(X_CHOOSE_THEN `lg:real->real`
   (X_CHOOSE_THEN `rg:real->real` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `lf:real->real`
   (X_CHOOSE_THEN `rf:real->real` STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `x:real` THEN
  REMOVE_THEN "diff" (MP_TAC o SPEC `x:real`) THEN
  REWRITE_TAC[real_differentiable] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:real` MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [BEAL_BOSE_SUPPORT_DERIVATIVE_LEFT_RIGHT] THEN
  STRIP_TAC THEN EXISTS_TAC `(lf:real->real) x` THEN
  ASM_REWRITE_TAC[BEAL_BOSE_SUPPORT_DERIVATIVE_LEFT_RIGHT] THEN
  SUBGOAL_THEN `(lf:real->real) x = rf x` (fun th -> ASM_REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`\t:real. (ff:real->real) t + gg t`; `dd:real`;
                 `(lf:real->real) x + lg x`; `x:real`]
    BEAL_BOSE_SUPPORT_DERIVATIVE_UNIQUE_LEFT) THEN
  MP_TAC(ISPECL [`\t:real. (ff:real->real) t + gg t`; `dd:real`;
                 `(rf:real->real) x + rg x`; `x:real`]
    BEAL_BOSE_SUPPORT_DERIVATIVE_UNIQUE_RIGHT) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ADD] THEN
  ASM_SMT_TAC[]);;

(* Convergence of derivatives by secant squeezing *)
let BEAL_LM_BOSE_IMPL_DERIV_LIMIT = prove
 (`!(l:(Z)net) f d y ff a x.
        eventually (\i. f i real_convex_on (:real) /\
                        (f i has_real_derivative d i) (atreal (y i))) l /\
        (ff has_real_derivative a) (atreal x) /\
        (?e. &0 < e /\
             !t. abs(t - x) < e ==> ((\i. f i t) ---> ff t) l) /\
        (y ---> x) l /\
        ((\i. f i (y i)) ---> ff x) l
        ==> (d ---> a) l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC)
     STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL; REALLIM_ATREAL] THEN
  DISCH_THEN(LABEL_TAC "der") THEN
  SUBGOAL_THEN
   `!t e. &0 < abs(t - x) /\ abs(t - x) < e0 /\ &0 < e
          ==> eventually
               (\i:Z. abs((f i t - f i (y i)) / (t - y i) -
                          (ff t - ff x) / (t - x)) < e /\
                      abs(y i - x) < abs(t - x) /\
                      d i * (t - y i) <= f i t - f i (y i)) l`
  (LABEL_TAC "lem") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[EVENTUALLY_AND] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`l:(Z)net`; `\i:Z. (f:Z->real->real) i t - f i (y i)`;
        `\i:Z. t - (y:Z->real) i`; `(ff:real->real) t - ff x`; `t - x:real`]
       REALLIM_DIV) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REALLIM_SUB THEN ASM_SIMP_TAC[];
          MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[REALLIM_CONST];
          ASM_REAL_ARITH_TAC];
        ASM_SMT_TAC[tendsto_real]];
      ASM_SMT_TAC[tendsto_real];
      ASM_SMT_TAC[EVENTUALLY_MONO;
        REAL_CONVEX_ON_DERIVATIVE_SECANT_IMP; WITHINREAL_UNIV]];
    ALL_TAC] THEN
  REWRITE_TAC[tendsto_real] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REMOVE_THEN "der" (MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `h = min dl e0 / &2` THEN
  SUBGOAL_THEN `&0 < h /\ h < dl /\ h < e0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "lem" (MP_TAC o SPECL [`x + h:real`; `e / &2`]) THEN
  USE_THEN "lem" (MP_TAC o SPECL [`x - h:real`; `e / &2`]) THEN
  REWRITE_TAC[REAL_ARITH `(x + h) - x = h /\ (x - h) - x = --h`;
              REAL_ABS_NEG] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < h ==> abs h = h`; REAL_HALF] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:Z` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x + h:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x - h:real`) THEN
  ASM_SIMP_TAC[REAL_ARITH `(x + h) - x = h /\ (x - h) - x = --h`; REAL_ABS_NEG;
    REAL_ARITH `&0 < h ==> abs h = h`] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(d:Z->real) i <= (f i (x + h) - f i (y i)) / ((x + h) - y i) /\
    (f i (x - h) - f i (y i)) / ((x - h) - y i) <= d i`
  MP_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `&0 < (x + h) - (y:Z->real) i` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_RDIV_EQ]];
      MATCH_MP_TAC(prove
       (`!n z dd. z < &0 /\ dd * z <= n ==> n / z <= dd`,
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `n / z = (--n) / (--z)` SUBST1_TAC THENL
         [REWRITE_TAC[real_div; REAL_INV_NEG] THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `z < &0 ==> &0 < --z`] THEN
        ASM_REAL_ARITH_TAC)) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Radial potentials.                                                        *)
(* ------------------------------------------------------------------------- *)

(* Regularity of a radial potential (as a function of height at score 1)     *)
let beal_lm_bose_impl_radial = new_definition
 `beal_lm_bose_impl_radial (ff:real->real) <=>
    (!x. x <= &0 ==> ff x = &0) /\
    ff real_convex_on (:real) /\
    (!x. ff real_differentiable atreal x) /\
    (!x y. x <= y
           ==> real_derivative ff (exp y) - real_derivative ff (exp x) <=
               y - x)`;;

let BEAL_LM_BOSE_IMPL_RADIAL_NONPOS = prove
 (`!ff x. beal_lm_bose_impl_radial ff /\ x <= &0 ==> ff x = &0`,
  SIMP_TAC[beal_lm_bose_impl_radial]);;

let BEAL_LM_BOSE_IMPL_RADIAL_CONVEX = prove
 (`!ff. beal_lm_bose_impl_radial ff ==> ff real_convex_on (:real)`,
  SIMP_TAC[beal_lm_bose_impl_radial]);;

let BEAL_LM_BOSE_IMPL_RADIAL_DIFF = prove
 (`!ff x. beal_lm_bose_impl_radial ff ==> ff real_differentiable atreal x`,
  SIMP_TAC[beal_lm_bose_impl_radial]);;

let BEAL_LM_BOSE_IMPL_RADIAL_BOUND = prove
 (`!ff x y.
        beal_lm_bose_impl_radial ff /\ x <= y
        ==> real_derivative ff (exp y) - real_derivative ff (exp x) <= y - x`,
  SIMP_TAC[beal_lm_bose_impl_radial]);;

(* Differentiability in the form with has_real_derivative *)
let BEAL_LM_BOSE_IMPL_RADIAL_HAS_DERIV = prove
 (`!ff x. beal_lm_bose_impl_radial ff
          ==> (ff has_real_derivative real_derivative ff x) (atreal x)`,
  SIMP_TAC[HAS_REAL_DERIVATIVE_DIFFERENTIABLE; beal_lm_bose_impl_radial]);;

let BEAL_LM_BOSE_IMPL_RADIAL_MONO_DERIV = prove
 (`!ff. beal_lm_bose_impl_radial ff
        ==> !x y. x <= y ==> real_derivative ff x <= real_derivative ff y`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ff:real->real`; `real_derivative ff`; `(:real)`]
    REAL_CONVEX_ON_DERIVATIVE_INCREASING) THEN
  ASM_SMT_TAC[IS_REALINTERVAL_UNIV; WITHINREAL_UNIV;
    BEAL_LM_BOSE_IMPL_RADIAL_HAS_DERIV; BEAL_LM_BOSE_IMPL_RADIAL_CONVEX]);;

let BEAL_LM_BOSE_IMPL_RADIAL_CONT_DERIV = prove
 (`!ff. beal_lm_bose_impl_radial ff
        ==> real_derivative ff real_continuous_on (:real)`,
  GEN_TAC THEN DISCH_TAC THEN
  SIMP_TAC[REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT; REAL_OPEN_UNIV;
           IN_UNIV] THEN
  X_GEN_TAC `x:real` THEN REWRITE_TAC[REAL_CONTINUOUS_ATREAL] THEN
  MATCH_MP_TAC BEAL_LM_BOSE_IMPL_DERIV_LIMIT THEN
  MAP_EVERY EXISTS_TAC
   [`\i:real. (ff:real->real)`; `\t:real. t`; `ff:real->real`; `x:real`] THEN
  REWRITE_TAC[REALLIM_ATREAL_ID; REALLIM_CONST] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_HAS_DERIV;
               BEAL_LM_BOSE_IMPL_RADIAL_CONVEX; EVENTUALLY_TRUE] THEN
  ASM_SMT_TAC[REAL_LT_01; ETA_AX; REAL_CONTINUOUS_ATREAL;
    REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL;
    BEAL_LM_BOSE_IMPL_RADIAL_DIFF]);;

let BEAL_LM_BOSE_IMPL_RADIAL_DERIV_ZERO = prove
 (`!ff x. beal_lm_bose_impl_radial ff /\ x <= &0
          ==> real_derivative ff x = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:real` o
    MATCH_MP BEAL_LM_BOSE_IMPL_RADIAL_HAS_DERIV) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL; REALLIM_ATREAL] THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `~(&0 < abs a) ==> a = &0`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `abs(real_derivative ff x)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x - d / &2`) THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RADIAL_NONPOS]);;

(* The derivative is nonnegative (monotone, and zero at 0) *)
let BEAL_LM_BOSE_IMPL_RADIAL_DERIV_NONNEG = prove
 (`!ff x. beal_lm_bose_impl_radial ff ==> &0 <= real_derivative ff x`,
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RADIAL_DERIV_ZERO;
    BEAL_LM_BOSE_IMPL_RADIAL_MONO_DERIV]);;

(* ------------------------------------------------------------------------- *)
(* The Bose cost at score 1 and its first two derivatives.                   *)
(* ------------------------------------------------------------------------- *)

let beal_lm_bose_impl_cost = new_definition
 `beal_lm_bose_impl_cost (x:real) = beal_bose_cost x (&1)`;;

let beal_lm_bose_impl_q = new_definition
 `beal_lm_bose_impl_q (x:real) = exp(--(inv x))`;;

let beal_lm_bose_impl_d = new_definition
 `beal_lm_bose_impl_d (x:real) =
    --(lib_rlog(&1 - beal_lm_bose_impl_q x)) +
    beal_lm_bose_impl_q x / (x * (&1 - beal_lm_bose_impl_q x))`;;

let BEAL_LM_BOSE_IMPL_GAP = prove
 (`!x. &0 < x ==> &0 < &1 - beal_lm_bose_impl_q x`,
  ASM_SMT_TAC[beal_lm_bose_impl_q; REAL_SUB_LT; REAL_EXP_0; REAL_EXP_MONO_LT;
    REAL_LT_INV_EQ]);;

let BEAL_LM_BOSE_IMPL_DC = prove
 (`!x. &0 < x
       ==> (beal_lm_bose_impl_cost has_real_derivative beal_lm_bose_impl_d x)
           (atreal x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC
   [`\t. --t * log(&1 - exp(--(inv t)))`; `x:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[beal_lm_bose_impl_cost; BEAL_BOSE_COST_OF_NONNEG;
     LIB_RLOG_POS; BEAL_LM_BOSE_IMPL_GAP; beal_lm_bose_impl_q];
    ALL_TAC] THEN
  REAL_DIFF_TAC THEN
  MP_TAC(SPEC `x:real` BEAL_LM_BOSE_IMPL_GAP) THEN
  ASM_REWRITE_TAC[beal_lm_bose_impl_d; beal_lm_bose_impl_q] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; LIB_RLOG_POS] THEN
  UNDISCH_TAC `&0 < &1 - exp(--inv x)` THEN UNDISCH_TAC `&0 < x` THEN
  SPEC_TAC(`log(&1 - exp(--inv x))`,`lg:real`) THEN
  SPEC_TAC(`exp(--inv x)`,`q:real`) THEN
  CONV_TAC REAL_FIELD);;

let BEAL_LM_BOSE_IMPL_DD = prove
 (`!x. &0 < x
       ==> (beal_lm_bose_impl_d has_real_derivative
            (beal_lm_bose_impl_q x /
             (x pow 3 * (&1 - beal_lm_bose_impl_q x) pow 2))) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC
   [`\t. --(log(&1 - exp(--(inv t)))) +
         exp(--(inv t)) / (t * (&1 - exp(--(inv t))))`; `x:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_GAP; beal_lm_bose_impl_d;
     beal_lm_bose_impl_q; LIB_RLOG_POS];
    ALL_TAC] THEN
  REAL_DIFF_TAC THEN
  MP_TAC(SPEC `x:real` BEAL_LM_BOSE_IMPL_GAP) THEN
  ASM_REWRITE_TAC[beal_lm_bose_impl_q] THEN
  UNDISCH_TAC `&0 < x` THEN
  SPEC_TAC(`exp(--inv x)`,`q:real`) THEN
  CONV_TAC REAL_FIELD);;

let BEAL_LM_BOSE_IMPL_BOUND_DD = prove
 (`!x. &0 < x
       ==> beal_lm_bose_impl_q x /
           (x pow 3 * (&1 - beal_lm_bose_impl_q x) pow 2) * x <= &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` BEAL_LM_BOSE_IMPL_GAP) THEN
  ASM_REWRITE_TAC[beal_lm_bose_impl_q] THEN DISCH_TAC THEN
  ABBREV_TAC `e = exp(--(inv x / &2))` THEN
  SUBGOAL_THEN `exp(--inv x) = e pow 2` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_N];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `e <= x * (&1 - e pow 2)` ASSUME_TAC THENL
   [MP_TAC(SPEC `inv x / &2` REAL_LE_X_SINH) THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_POS];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM REAL_EXP_NEG] THEN
    SUBGOAL_THEN `exp(inv x / &2) = inv e` SUBST1_TAC THENL
     [EXPAND_TAC "e" THEN REWRITE_TAC[REAL_EXP_NEG; REAL_INV_INV];
      ALL_TAC] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `e = (x * e) * (&2 * (inv x / &2))` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN
     `x * (&1 - ((x * e) * &2 * inv x / &2) pow 2) = (x * e) * (inv e - e)`
    SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&0 < e` THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `e pow 2 / (x pow 3 * (&1 - e pow 2) pow 2) * x =
    e pow 2 / (x * (&1 - e pow 2)) pow 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&0 < &1 - e pow 2` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_POW_LT; REAL_LE_LDIV_EQ; REAL_MUL_LID;
    REAL_POW_LE2]);;

let BEAL_LM_BOSE_IMPL_MONO_D = prove
 (`!x y. x <= y
         ==> x - beal_lm_bose_impl_d (exp x) <=
             y - beal_lm_bose_impl_d (exp y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. x - beal_lm_bose_impl_d (exp x)`;
    `\x. &1 - beal_lm_bose_impl_q (exp x) /
              (exp x pow 3 * (&1 - beal_lm_bose_impl_q (exp x)) pow 2) *
              exp x`;
    `(:real)`; `x:real`; `y:real`] HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  ASM_REWRITE_TAC[IS_REALINTERVAL_UNIV; IN_UNIV; WITHINREAL_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN
    MP_TAC(ISPECL
     [`exp`; `beal_lm_bose_impl_d`; `exp t`;
      `beal_lm_bose_impl_q (exp t) /
       (exp t pow 3 * (&1 - beal_lm_bose_impl_q (exp t)) pow 2)`; `t:real`]
     REAL_DIFF_CHAIN_ATREAL) THEN
    SIMP_TAC[HAS_REAL_DERIVATIVE_EXP; BEAL_LM_BOSE_IMPL_DD; REAL_EXP_POS_LT;
             o_DEF];
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_BOUND_DD; REAL_EXP_POS_LT]]);;

let BEAL_LM_BOSE_IMPL_COST_DIFF = prove
 (`!x. beal_lm_bose_impl_cost real_differentiable atreal x`,
  X_GEN_TAC `x:real` THEN REWRITE_TAC[real_differentiable] THEN
  REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
   (REAL_ARITH `x < &0 \/ x = &0 \/ &0 < x`)
  THENL
   [EXISTS_TAC `&0` THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\t:real. &0`; `--x`] THEN
    ASM_SMT_TAC[HAS_REAL_DERIVATIVE_CONST; beal_lm_bose_impl_cost;
      BEAL_BOSE_COST_OF_NONPOS];
    EXISTS_TAC `&0` THEN
    ASM_REWRITE_TAC[BEAL_BOSE_SUPPORT_DERIVATIVE_LEFT_RIGHT] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_WITHINREAL; REALLIM_WITHINREAL;
                IN_ELIM_THM; REAL_SUB_RZERO; beal_lm_bose_impl_cost;
                BEAL_BOSE_COST_ZERO_LEFT] THEN
    CONJ_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THENL
     [EXISTS_TAC `&1` THEN ASM_SMT_TAC[BEAL_BOSE_COST_OF_NONPOS];
      ALL_TAC] THEN
    MP_TAC(SPEC `&1` BEAL_BOSE_COST_TENDSTO_AT_TOP) THEN
    REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO; real_ge] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
    EXISTS_TAC `inv(max b (&1))` THEN
    SUBGOAL_THEN `&0 < max b (&1)` ASSUME_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`t:real`; `&1`; `inv t`] BEAL_BOSE_COST_SCALE) THEN
    ASM_SIMP_TAC[REAL_MUL_RID; REAL_MUL_RINV;
                 REAL_LT_IMP_NZ] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[REAL_FIELD `&0 < t ==> (t * c) / t = c`] THEN
    ASM_SMT_TAC[REAL_INV_INV; REAL_LE_INV2];
    ASM_MESON_TAC[BEAL_LM_BOSE_IMPL_DC]]);;

(* ------------------------------------------------------------------------- *)
(* The criterion.                                                            *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_RADIAL_OF_CONVEX = prove
 (`!ff. (!x. x <= &0 ==> ff x = &0) /\
        ff real_convex_on (:real) /\
        (\x. beal_bose_cost x (&1) - ff x) real_convex_on (:real)
        ==> beal_lm_bose_impl_radial ff`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. ff real_differentiable atreal x` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_LM_BOSE_IMPL_DIFF_OF_SUM THEN
    EXISTS_TAC `\x. beal_bose_cost x (&1) - ff x` THEN
    ASM_REWRITE_TAC[REAL_ARITH `f + (c - f) = c`; GSYM beal_lm_bose_impl_cost;
      ETA_AX; BEAL_LM_BOSE_IMPL_COST_DIFF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_lm_bose_impl_radial] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\x. beal_bose_cost x (&1) - ff x`;
    `\x. real_derivative beal_lm_bose_impl_cost x - real_derivative ff x`;
    `(:real)`] REAL_CONVEX_ON_DERIVATIVE_INCREASING) THEN
  REWRITE_TAC[IS_REALINTERVAL_UNIV; IN_UNIV; WITHINREAL_UNIV] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `t:real` THEN ASM_SIMP_TAC[GSYM beal_lm_bose_impl_cost;
      HAS_REAL_DERIVATIVE_SUB; HAS_REAL_DERIVATIVE_DIFFERENTIABLE;
      BEAL_LM_BOSE_IMPL_COST_DIFF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`exp a`; `exp b`]) THEN
  ASM_REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN
   `!t. real_derivative beal_lm_bose_impl_cost (exp t) =
        beal_lm_bose_impl_d (exp t)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_DERIVATIVE THEN
    MATCH_MP_TAC BEAL_LM_BOSE_IMPL_DC THEN REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a:real`; `b:real`] BEAL_LM_BOSE_IMPL_MONO_D) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

type_invention_error := false;;
