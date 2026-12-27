(* ========================================================================= *)
(* Support file of Beal/beal_bose.ml and Beal/beal_bose_measure.ml: the      *)
(* notions that these use beyond Beal/beal_lib_meas.ml (the derivative as a  *)
(* total function, the Stieltjes measure of a function, the images of a      *)
(* measure under three maps).                                                *)
(*                                                                           *)
(*   beal_stieltjes_deriv f x        the derivative of f at x, 0 where f     *)
(*                                   has none                                *)
(*   beal_stieltjes_density G rho    rho is a density of the Stieltjes       *)
(*                                   measure of G                            *)
(*   beal_stieltjes_measure G        the Stieltjes measure of G, as a        *)
(*                                   density                                 *)
(*   the image of the measure with density rho under                         *)
(*     x |-> b / x, 0 < b            \r. rho (b / r) * b / r pow 2           *)
(*     x |-> lib_rlog (x / b), 0 < b \y. (rho (b * exp y) +                  *)
(*                                        rho (--(b * exp y))) * b * exp y   *)
(*     x |-> exp (-x)                \r. if &0 < r                           *)
(*                                       then rho (--log r) / r else &0      *)
(*                                                                           *)
(* Encoding and junk values.                                                 *)
(* - beal_stieltjes_deriv f x is the derivative of f at x where f is         *)
(*   differentiable and 0 elsewhere (real_derivative is an unspecified       *)
(*   number there).                                                          *)
(* - A measure on the line is its density with respect to Lebesgue measure   *)
(*   (Beal/beal_lib_meas.ml). The Stieltjes measure of G has a density       *)
(*   exactly when some rho with beal_meas rho gives every interval           *)
(*   {r | x < r /\ r <= y}, x <= y, the finite measure G y - G x (the        *)
(*   measure is determined by its values on these intervals:                 *)
(*   BEAL_STIELTJES_EXT_OF_IOC). beal_stieltjes_measure G is such a density, *)
(*   chosen by @ (determined up to beal_meas_eq:                             *)
(*   BEAL_STIELTJES_DENSITY_UNIQUE); when there is none (G not               *)
(*   nondecreasing, or its measure has a singular part) it is the zero       *)
(*   function. So beal_meas (beal_stieltjes_measure G) holds for EVERY G     *)
(*   (BEAL_STIELTJES_MEASURE_MEAS), and the constant is the Stieltjes        *)
(*   measure of G whenever that measure has a density at all.                *)
(* - The density is not taken to be real_derivative of the distribution      *)
(*   function: that is not a measure in general (the derivative of a         *)
(*   Lipschitz function exists almost everywhere only, and real_derivative   *)
(*   is unspecified, possibly negative, elsewhere); hence the choice by @.   *)
(* - The image of a measure with density rho under one of the three maps is  *)
(*   written out as a density (table above; the point 0, a null set, goes    *)
(*   to a point: b / &0 = &0 and lib_rlog (&0) = &0). The statements         *)
(*   BEAL_STIELTJES_MAP_INV, _MAP_LOG, _MAP_NEG_EXP give the integrability   *)
(*   and the integral of a function f with respect to the image over a       *)
(*   Lebesgue measurable set s (the measure of s is the case f = \r. &1).    *)
(*                                                                           *)
(* The proofs. BEAL_STIELTJES_DENSITY_LIPSCHITZ rests on                     *)
(* BEAL_BOSE_SUPPORT_STIELTJES of Beal/beal_bose_support_weak.ml.            *)
(* BEAL_STIELTJES_EXT_OF_IOC is from                                         *)
(* INTEGRAL_ZERO_ON_SUBINTERVALS_IMP_ZERO_AE_ALT, _MEASURE_IIC by monotone   *)
(* convergence, _LAYER_CAKE by Fubini on the plane for the kernel            *)
(* 0 < t <= f x (FUBINI_TONELLI, FUBINI_ABSOLUTELY_INTEGRABLE and            *)
(* LEBESGUE_MEASURABLE_FUNCTION_ORDINATE_SET_LE of Multivariate/measure.ml), *)
(* _MAP_INV_MEAS, _MAP_INV, _MAP_LOG, _MAP_NEG_EXP by the change of          *)
(* variables (HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1_ALT and            *)
(* LEBESGUE_MEASURABLE_DIFFERENTIABLE_IMAGE).                                *)
(* The lemmas for them (all BEAL_STIELTJES_...): _ZERO_AE, _IOC_SPIKE,       *)
(* _FUBINI (Fubini for a function of two real variables), _IOC_INTEGRAL,     *)
(* _IOC_INTEGRABLE, _LAYER_MEASURABLE, _CHANGE_VAR (the substitution         *)
(* y = g x in a real integral), _DIFFERENTIABLE_IMAGE, _MEASURABLE_COMPOSE,  *)
(* _CONGR, _MAP_GEN (the image of a measure with density under an injective  *)
(* differentiable map), _MEASURABLE_NZ, _INV_DERIV, _INV_IMAGE,              *)
(* _INV_IMAGE2, _SPIKE_NZ, _RLOG, _LOG_IMAGE, _EXP_DERIV,                    *)
(* _EXP_IMAGE_MEASURABLE, _EXP_MEAS, _SPLIT_SIGN, _RESTRICT_EQ, _SUPPORT,    *)
(* _MEASURABLE_POS.                                                          *)
(* Inputs: Beal/beal_lib_meas.ml (the measure vocabulary),                   *)
(* Beal/beal_bose_support_weak.ml (BEAL_BOSE_SUPPORT_STIELTJES).             *)
(* Used in Beal/beal_bose.ml (the definitions of beal_bose_cdf and           *)
(* beal_bose_zoom), Beal/beal_bose_measure.ml and Beal/beal_bose_zoom.ml.    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 41 of the 49 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_meas.ml";;
needs "Beal/beal_bose_support_weak.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The derivative of f at x, 0 where f has none *)
let beal_stieltjes_deriv = new_definition
 `beal_stieltjes_deriv (f:real->real) (x:real) =
    if f real_differentiable atreal x then real_derivative f x else &0`;;

(* rho is a density of the Stieltjes measure of G: the measure of every      *)
(* interval {r | x < r /\ r <= y} is finite and equal to G y - G x           *)
let beal_stieltjes_density = new_definition
 `beal_stieltjes_density (G:real->real) (rho:real->real) <=>
    beal_meas rho /\
    !x y. x <= y
          ==> beal_meas_finite rho {r | x < r /\ r <= y} /\
              beal_meas_real rho {r | x < r /\ r <= y} = G y - G x`;;

(* The Stieltjes measure of G as a density; the zero measure when the        *)
(* Stieltjes measure of G has no density                                     *)
let beal_stieltjes_measure = new_definition
 `beal_stieltjes_measure (G:real->real) =
    if ?rho. beal_stieltjes_density G rho
    then @rho. beal_stieltjes_density G rho
    else (\r. &0)`;;

(* ------------------------------------------------------------------------- *)
(* The Stieltjes measure as a density.                                       *)
(* ------------------------------------------------------------------------- *)

(* the density is a measure, for every G *)
let BEAL_STIELTJES_MEASURE_MEAS = prove
 (`!G. beal_meas (beal_stieltjes_measure G)`,
  GEN_TAC THEN REWRITE_TAC[beal_stieltjes_measure] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN
    SIMP_TAC[beal_stieltjes_density];
    MATCH_MP_TAC BEAL_MEAS_CONST THEN REWRITE_TAC[REAL_LE_REFL]]);;

(* beal_stieltjes_measure G is a density of G, when there is one             *)
let BEAL_STIELTJES_MEASURE = prove
 (`!G. (?rho. beal_stieltjes_density G rho)
       ==> beal_stieltjes_density G (beal_stieltjes_measure G)`,
  GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[beal_stieltjes_measure] THEN
  FIRST_X_ASSUM(ACCEPT_TAC o SELECT_RULE));;

(* a function whose integral over every interval is 0 vanishes almost        *)
(* everywhere (the real form of                                              *)
(* INTEGRAL_ZERO_ON_SUBINTERVALS_IMP_ZERO_AE_ALT)                            *)
let BEAL_STIELTJES_ZERO_AE = prove
 (`!f. (!a b. a < b ==> (f has_real_integral &0) (real_interval[a,b]))
       ==> real_negligible {x | ~(f x = &0)}`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[real_negligible] THEN
  MP_TAC(ISPEC `lift o (f:real->real) o drop`
    INTEGRAL_ZERO_ON_SUBINTERVALS_IMP_ZERO_AE_ALT) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:real^1`; `b:real^1`] THEN
    ASM_CASES_TAC `drop a < drop b` THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`drop a`; `drop b`]) THEN
      ASM_REWRITE_TAC[HAS_REAL_INTEGRAL; LIFT_DROP; LIFT_NUM];
      MATCH_MP_TAC HAS_INTEGRAL_NULL THEN
      REWRITE_TAC[CONTENT_EQ_0_1] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; o_THM; GSYM LIFT_NUM;
                LIFT_EQ] THEN
    MESON_TAC[LIFT_DROP]]);;

(* a half-open and a closed interval differ by a null set                    *)
let BEAL_STIELTJES_IOC_SPIKE = prove
 (`!a b. real_negligible
          (({r | a < r /\ r <= b} DIFF real_interval[a,b]) UNION
           (real_interval[a,b] DIFF {r | a < r /\ r <= b}))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `{a:real}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
              IN_REAL_INTERVAL; IN_SING] THEN
  REAL_ARITH_TAC);;

(* two measures that are finite and equal on the intervals                   *)
(* {r | x < r /\ r <= y} are equal                                           *)
let BEAL_STIELTJES_EXT_OF_IOC = prove
 (`!rho nu.
        beal_meas rho /\ beal_meas nu /\
        (!x y. x < y
               ==> beal_meas_finite rho {r | x < r /\ r <= y} /\
                   beal_meas_finite nu {r | x < r /\ r <= y} /\
                   beal_meas_real rho {r | x < r /\ r <= y} =
                   beal_meas_real nu {r | x < r /\ r <= y})
        ==> beal_meas_eq rho nu`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_meas_eq] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `x:real = y <=> x - y = &0`] THEN
  MATCH_MP_TAC(BETA_RULE(ISPEC `\r:real. (rho:real->real) r - nu r`
    BEAL_STIELTJES_ZERO_AE)) THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `b:real`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:real`; `b:real`]) THEN
  ASM_REWRITE_TAC[beal_meas_finite; beal_meas_real; beal_meas_integral_on] THEN
  REWRITE_TAC[beal_meas_integrable_on; REAL_MUL_LID; ETA_AX] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`\r:real. (rho:real->real) r - nu r`;
                 `{r | a < r /\ r <= b}`; `real_interval[a,b]`; `&0`]
    HAS_REAL_INTEGRAL_SPIKE_SET_EQ) THEN
  REWRITE_TAC[BEAL_STIELTJES_IOC_SPIKE] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 = real_integral {r | a < r /\ r <= b} rho -
         real_integral {r | a < r /\ r <= b} nu`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN
  ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL;
               ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

(* two densities of one Stieltjes measure are equal as measures *)
let BEAL_STIELTJES_DENSITY_UNIQUE = prove
 (`!G rho nu.
        beal_stieltjes_density G rho /\ beal_stieltjes_density G nu
        ==> beal_meas_eq rho nu`,
  REWRITE_TAC[beal_stieltjes_density] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BEAL_STIELTJES_EXT_OF_IOC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

(* densities of sums *)
let BEAL_STIELTJES_DENSITY_ADD = prove
 (`!G H rho nu.
        beal_stieltjes_density G rho /\ beal_stieltjes_density H nu
        ==> beal_stieltjes_density (\x. G x + H x) (\r. rho r + nu r)`,
  REWRITE_TAC[beal_stieltjes_density] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_MEAS_ADD] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `y:real`])) THEN
  ASM_REWRITE_TAC[beal_meas_finite; beal_meas_real] THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_ADD_MEAS];
    MP_TAC(ISPECL [`rho:real->real`; `nu:real->real`;
                   `{r:real | x < r /\ r <= y}`; `\r:real. &1`]
      BEAL_MEAS_INTEGRAL_ADD_MEAS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* the same for a finite sum (used in Beal/beal_bose_measure.ml) *)
let BEAL_STIELTJES_DENSITY_SUM = prove
 (`!(k:K->bool) G rho.
        FINITE k /\ (!i. i IN k ==> beal_stieltjes_density (G i) (rho i))
        ==> beal_stieltjes_density (\x. sum k (\i. G i x))
                                   (\r. sum k (\i. rho i r))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; FORALL_IN_INSERT] THEN CONJ_TAC THENL
   [REWRITE_TAC[beal_stieltjes_density] THEN
    SIMP_TAC[BEAL_MEAS_CONST; REAL_LE_REFL] THEN
    REWRITE_TAC[beal_meas_finite; beal_meas_real; beal_meas_integral_on;
                beal_meas_integrable_on; REAL_MUL_RZERO;
                ABSOLUTELY_REAL_INTEGRABLE_0; REAL_INTEGRAL_0] THEN
    REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(G:K->real->real) x`;
                   `\y. sum k (\i. (G:K->real->real) i y)`;
                   `(rho:K->real->real) x`;
                   `\r. sum k (\i. (rho:K->real->real) i r)`]
      BEAL_STIELTJES_DENSITY_ADD) THEN
    ASM_SIMP_TAC[]]);;

(* a nondecreasing function with increments below those of the identity has  *)
(* a Stieltjes density below Lebesgue measure (from                          *)
(* BEAL_BOSE_SUPPORT_STIELTJES of Beal/beal_bose_support_weak.ml)            *)
let BEAL_STIELTJES_DENSITY_LIPSCHITZ = prove
 (`!G. (!x y. x <= y ==> &0 <= G y - G x /\ G y - G x <= y - x)
       ==> ?rho. beal_stieltjes_density G rho /\ beal_meas_le rho (\r. &1)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP BEAL_BOSE_SUPPORT_STIELTJES) THEN
  REWRITE_TAC[beal_stieltjes_density] THEN MESON_TAC[]);;

(* the measure of {r | r <= x} when G tends to l at minus infinity *)
let BEAL_STIELTJES_MEASURE_IIC = prove
 (`!G rho l x.
        beal_stieltjes_density G rho /\ (G ---> l) at_neginfinity
        ==> beal_meas_finite rho {r | r <= x} /\
            beal_meas_real rho {r | r <= x} = G x - l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_stieltjes_density]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_meas]) THEN
  SUBGOAL_THEN
   `!n. (\r. if x - &n < r then rho r else &0) real_integrable_on {r | r <= x} /\
        real_integral {r | r <= x} (\r. if x - &n < r then rho r else &0) =
        G x - G (x - &n)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x - &n`; `x:real`]) THEN
    REWRITE_TAC[REAL_ARITH `x - &n <= x <=> &0 <= &n`; REAL_POS] THEN
    REWRITE_TAC[beal_meas_finite; beal_meas_real; beal_meas_integral_on] THEN
    REWRITE_TAC[beal_meas_integrable_on; REAL_MUL_LID; ETA_AX] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE) THEN
    ONCE_REWRITE_TAC[GSYM REAL_INTEGRABLE_RESTRICT_UNIV] THEN
    ONCE_REWRITE_TAC[GSYM REAL_INTEGRAL_RESTRICT_UNIV] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(\r. if r <= x then if x - &n < r then rho r else &0 else &0) =
      (\r. if x - &n < r /\ r <= x then (rho:real->real) r else &0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `r:real` THEN
      ASM_CASES_TAC `r <= x` THEN ASM_REWRITE_TAC[];
      SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n r. if x - &n < r then (rho:real->real) r else &0`;
    `rho:real->real`; `{r:real | r <= x}`]
   REAL_MONOTONE_CONVERGENCE_INCREASING) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((\n. (G:real->real) (x - &n)) ---> l) sequentially`
  ASSUME_TAC THENL
   [UNDISCH_TAC `((G:real->real) ---> l) at_neginfinity` THEN
    REWRITE_TAC[REALLIM_AT_NEGINFINITY; REALLIM_SEQUENTIALLY] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `e:real` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
    MP_TAC(SPEC `x - b:real` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`n:num`; `r:real`] THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL]) THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC REALLIM_EVENTUALLY THEN
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      MP_TAC(SPEC `x - r + &1:real` REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      X_GEN_TAC `n:num` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN DISCH_TAC THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      FIRST_ASSUM(MP_TAC o MATCH_MP REAL_CONVERGENT_IMP_BOUNDED) THEN
      REWRITE_TAC[REAL_BOUNDED_POS; FORALL_IN_IMAGE; FORALL_IN_GSPEC; IN_UNIV] THEN
      DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `abs((G:real->real) x) + B` THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `rho absolutely_real_integrable_on {r | r <= x}` ASSUME_TAC THENL
   [MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_meas_finite; beal_meas_real; beal_meas_integral_on;
                  beal_meas_integrable_on; REAL_MUL_LID; ETA_AX] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\n. (G:real->real) x - G (x - &n)` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[REALLIM_CONST]);;

(* Fubini for a measurable function of two real variables whose sections in  *)
(* the second variable are all integrable: the sections in the first are     *)
(* integrable for almost all t and the iterated integrals agree              *)
let BEAL_STIELTJES_FUBINI = prove
 (`!h:real->real->real.
        (\z:real^(1,1)finite_sum. lift(h (drop(fstcart z)) (drop(sndcart z))))
        measurable_on (:real^(1,1)finite_sum) /\
        (!x. (\t. h x t) absolutely_real_integrable_on (:real)) /\
        (\x. real_integral (:real) (\t. abs(h x t))) real_integrable_on (:real)
        ==> real_negligible
              {t | ~((\x. h x t) absolutely_real_integrable_on (:real))} /\
            ((\t. real_integral (:real) (\x. h x t)) has_real_integral
             real_integral (:real) (\x. real_integral (:real) (\t. h x t)))
            (:real)`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `G = \z:real^(1,1)finite_sum.
          lift((h:real->real->real) (drop(fstcart z)) (drop(sndcart z)))` THEN
  SUBGOAL_THEN
   `!x:real^1.
        (\y:real^1. (G:real^(1,1)finite_sum->real^1) (pastecart x y))
        absolutely_integrable_on (:real^1) /\
        integral (:real^1) (\y. G(pastecart x y)) =
        lift(real_integral (:real) (\t. h (drop x) t)) /\
        integral (:real^1) (\y. lift(norm(G(pastecart x y)))) =
        lift(real_integral (:real) (\t. abs(h (drop x) t)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; NORM_LIFT] THEN
    FIRST_X_ASSUM(ASSUME_TAC o SPEC `drop x` o check (is_forall o concl)) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_ABS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
    ASM_SIMP_TAC[REAL_INTEGRAL; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
                 LIFT_DROP; IMAGE_LIFT_UNIV; o_DEF] THEN
    UNDISCH_TAC
     `(\t. (h:real->real->real) (drop x) t) absolutely_real_integrable_on
      (:real)` THEN
    REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_ON; IMAGE_LIFT_UNIV; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(G:real^(1,1)finite_sum->real^1) absolutely_integrable_on
    (:real^(1,1)finite_sum)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FUBINI_TONELLI th]) THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; NEGLIGIBLE_EMPTY] THEN
    UNDISCH_TAC
     `(\x. real_integral (:real) (\t. abs((h:real->real->real) x t)))
      real_integrable_on (:real)` THEN
    REWRITE_TAC[REAL_INTEGRABLE_ON; IMAGE_LIFT_UNIV; o_DEF];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE_ALT) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `real_integral (:real)
      (\x. real_integral (:real) (\t. (h:real->real->real) x t)) =
    drop(integral (:real^(1,1)finite_sum) G)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    ASM_REWRITE_TAC[has_real_integral; IMAGE_LIFT_UNIV; o_DEF; LIFT_DROP];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  SUBGOAL_THEN
   `!y:real^1.
       (\x:real^1. lift((h:real->real->real) (drop x) (drop y)))
       absolutely_integrable_on (:real^1) <=>
       (\x. h x (drop y)) absolutely_real_integrable_on (:real)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_ON; IMAGE_LIFT_UNIV; o_DEF];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE lift
      {t | ~((\x. (h:real->real->real) x t) absolutely_real_integrable_on
             (:real))} =
    {y | ~((\x. h x (drop y)) absolutely_real_integrable_on (:real))}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[LIFT_DROP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[real_negligible; has_real_integral; IMAGE_LIFT_UNIV;
                  LIFT_DROP] THEN
  MATCH_MP_TAC HAS_INTEGRAL_SPIKE THEN
  EXISTS_TAC
   `\y:real^1. integral (:real^1)
      (\x. lift((h:real->real->real) (drop x) (drop y)))` THEN
  EXISTS_TAC
   `{y:real^1 | ~((\x. (h:real->real->real) x (drop y))
                  absolutely_real_integrable_on (:real))}` THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; IN_ELIM_THM; o_THM] THEN
  X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_INTEGRAL; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
               LIFT_DROP; IMAGE_LIFT_UNIV; o_DEF]);;

(* the integral of a constant over {t | &0 < t /\ t <= c}                    *)
let BEAL_STIELTJES_IOC_INTEGRAL = prove
 (`!a c. ((\t. if &0 < t /\ t <= c then a else &0) has_real_integral
          a * max c (&0)) (:real)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\t:real. a:real`; `{t | &0 < t /\ t <= c}`;
                 `a * max c (&0)`] HAS_REAL_INTEGRAL_RESTRICT_UNIV) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`&0`; `c:real`] BEAL_BOSE_SUPPORT_LEBESGUE_IOC) THEN
  REWRITE_TAC[beal_meas_finite; beal_meas_real; beal_meas_integral_on;
              beal_meas_integrable_on; REAL_MUL_LID; REAL_SUB_RZERO] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`\r:real. &1`; `real_integral {r | &0 < r /\ r <= c} (\r. &1)`;
                 `{r | &0 < r /\ r <= c}`; `a:real`]
    HAS_REAL_INTEGRAL_LMUL) THEN
  ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL; REAL_MUL_RID;
               ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

let BEAL_STIELTJES_IOC_INTEGRABLE = prove
 (`!a c. (\t. if &0 < t /\ t <= c then a else &0)
         absolutely_real_integrable_on (:real) /\
         real_integral (:real) (\t. if &0 < t /\ t <= c then a else &0) =
         a * max c (&0) /\
         real_integral (:real) (\t. abs(if &0 < t /\ t <= c then a else &0)) =
         abs a * max c (&0)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\t. abs(if &0 < t /\ t <= c then a else &0)) =
    (\t. if &0 < t /\ t <= c then abs a else &0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_ABS_NUM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[absolutely_real_integrable_on] THEN
  MESON_TAC[BEAL_STIELTJES_IOC_INTEGRAL; real_integrable_on;
            REAL_INTEGRAL_UNIQUE]);;

(* the kernel of the layer cake formula is measurable on the plane           *)
let BEAL_STIELTJES_LAYER_MEASURABLE = prove
 (`!rho f. rho real_measurable_on (:real) /\ f real_measurable_on (:real)
           ==> (\z:real^(1,1)finite_sum.
                   lift(if &0 < drop(sndcart z) /\
                           drop(sndcart z) <= f(drop(fstcart z))
                        then rho(drop(fstcart z)) else &0))
               measurable_on (:real^(1,1)finite_sum)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:real^(1,1)finite_sum.
        lift(if &0 < drop(sndcart z) /\ drop(sndcart z) <= f(drop(fstcart z))
             then rho(drop(fstcart z)) else &0)) =
    (\z. if z IN {pastecart (x:real^1) (y:real^1) |
                  y$1 <= ((\x. lift(f(drop x))) x)$1} DIFF
                 {pastecart (x:real^1) (y:real^1) |
                  y$1 <= ((\x. vec 0:real^1) x)$1}
         then (\z. lift(rho(drop(fstcart z)))) z else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PASTECART; IN_DIFF; IN_ELIM_PASTECART_THM;
                FSTCART_PASTECART; SNDCART_PASTECART; GSYM drop; LIFT_DROP;
                DROP_VEC; REAL_NOT_LE] THEN
    MAP_EVERY X_GEN_TAC [`x:real^1`; `y:real^1`] THEN
    ASM_CASES_TAC `&0 < drop y` THEN ASM_REWRITE_TAC[LIFT_NUM] THEN
    COND_CASES_TAC THEN REWRITE_TAC[LIFT_NUM];
    MATCH_MP_TAC MEASURABLE_ON_RESTRICT THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `\x:real^1. lift(rho(drop x))`
        (INST_TYPE [`:1`,`:N`] MEASURABLE_ON_COMPOSE_FSTCART)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `rho real_measurable_on (:real)` THEN
      REWRITE_TAC[real_measurable_on; IMAGE_LIFT_UNIV; o_DEF];
      MATCH_MP_TAC LEBESGUE_MEASURABLE_DIFF THEN CONJ_TAC THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_FUNCTION_ORDINATE_SET_LE THEN
      REWRITE_TAC[MEASURABLE_ON_CONST] THEN
      UNDISCH_TAC `f real_measurable_on (:real)` THEN
      REWRITE_TAC[real_measurable_on; IMAGE_LIFT_UNIV; o_DEF]]]);;

(* the layer cake formula (one use: BEAL_LM_BOSE_IMPL_RADIAL_HINGE_EQ of     *)
(* Beal/beal_bose_measure.ml)                                                *)
let BEAL_STIELTJES_LAYER_CAKE = prove
 (`!rho f M.
        beal_meas rho /\ f real_measurable_on (:real) /\
        beal_meas_integrable_on rho (:real) f /\
        beal_meas_ae rho (\x. &0 <= f x) /\
        beal_meas_ae rho (\x. f x <= M)
        ==> beal_meas_integral_on rho (:real) f =
            real_integral {t | &0 < t /\ t <= M}
                          (\t. beal_meas_real rho {x | t <= f x})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_meas]) THEN
  MP_TAC(ISPEC `\x t. if &0 < t /\ t <= f x then (rho:real->real) x else &0`
    BEAL_STIELTJES_FUBINI) THEN
  REWRITE_TAC[BEAL_STIELTJES_IOC_INTEGRABLE] THEN
  ASM_SIMP_TAC[BEAL_STIELTJES_LAYER_MEASURABLE;
               REAL_ARITH `&0 <= r ==> abs r = r`] THEN
  SUBGOAL_THEN
   `(\x. rho x * max (f x) (&0)) absolutely_real_integrable_on (:real)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `beal_meas_integrable_on rho (:real) f` THEN
    REWRITE_TAC[beal_meas_integrable_on] THEN
    DISCH_THEN(MP_TAC o SPEC `\x:real. &0` o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] ABSOLUTELY_REAL_INTEGRABLE_MAX)) THEN
    REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_0] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
    DISJ_CASES_TAC(REAL_ARITH `f x <= &0 \/ &0 <= (f:real->real) x`) THENL
     [SUBGOAL_THEN `&0 <= --((f:real->real) x) * (rho:real->real) x` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_ARITH `f <= &0 ==> max f (&0) = &0`] THEN
        REAL_ARITH_TAC];
      SUBGOAL_THEN `&0 <= (f:real->real) x * (rho:real->real) x` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[REAL_ARITH `&0 <= f ==> max f (&0) = f`] THEN
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[beal_meas_integral_on] THEN
  SUBGOAL_THEN
   `real_integral (:real) (\r. f r * rho r) =
    real_integral (:real) (\x. rho x * max (f x) (&0))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN
    EXISTS_TAC `{r | ~(rho r = &0) /\ ~(&0 <= (f:real->real) r)}` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `beal_meas_ae rho (\x. &0 <= f x)` THEN
      REWRITE_TAC[beal_meas_ae];
      ALL_TAC] THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_ELIM_THM] THEN X_GEN_TAC `x:real` THEN
    ASM_CASES_TAC `(rho:real->real) x = &0` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[REAL_ARITH `&0 <= f ==> max f (&0) = f`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  ONCE_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN
  EXISTS_TAC
   `\t. real_integral (:real)
          (\x. if &0 < t /\ t <= f x then (rho:real->real) x else &0)` THEN
  EXISTS_TAC
   `{t | ~((\x. if &0 < t /\ t <= f x then (rho:real->real) x else &0)
           absolutely_real_integrable_on (:real))}` THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; IN_ELIM_THM] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `&0 < t` THENL
   [ALL_TAC; ASM_REWRITE_TAC[REAL_INTEGRAL_0]] THEN
  UNDISCH_TAC
   `(\x. if &0 < t /\ t <= f x then (rho:real->real) x else &0)
    absolutely_real_integrable_on (:real)` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x. if t <= f x then rho x else &0) =
    (\x. if x IN {x | t <= f x} then (rho:real->real) x else &0)`
  SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV;
              REAL_INTEGRAL_RESTRICT_UNIV] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_meas_finite rho {x | t <= f x} /\
    beal_meas_real rho {x | t <= f x} = real_integral {x | t <= f x} rho`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_meas_finite; beal_meas_real; beal_meas_integral_on;
                    beal_meas_integrable_on; REAL_MUL_LID; ETA_AX];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`rho:real->real`; `{x:real | t <= f x}`]
    BEAL_MEAS_REAL_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[beal_meas_ae; IN_ELIM_THM] THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `{r | ~(rho r = &0) /\ ~((f:real->real) r <= M)}` THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `beal_meas_ae rho (\x. f x <= M)` THEN
    REWRITE_TAC[beal_meas_ae];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The three image measures, for Lebesgue measurable sets.                   *)
(* ------------------------------------------------------------------------- *)

(* the substitution y = g x in an absolutely convergent integral over a      *)
(* measurable set on which g is injective and differentiable (the real form  *)
(* of HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1; no hypothesis on h)       *)
let BEAL_STIELTJES_CHANGE_VAR = prove
 (`!g g' s h.
        real_lebesgue_measurable s /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y) /\
        (!x. x IN s ==> (g has_real_derivative g' x) (atreal x within s))
        ==> ((\x. abs(g' x) * h (g x)) absolutely_real_integrable_on s <=>
             h absolutely_real_integrable_on IMAGE g s) /\
            (h absolutely_real_integrable_on IMAGE g s
             ==> real_integral s (\x. abs(g' x) * h (g x)) =
                 real_integral (IMAGE g s) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lift o (h:real->real) o drop`; `lift o (g:real->real) o drop`;
                 `g':real->real`; `IMAGE lift s`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1_ALT) THEN
  ASM_REWRITE_TAC[GSYM REAL_LEBESGUE_MEASURABLE; GSYM IMAGE_o;
                  IMAGE_LIFT_DROP] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX; FORALL_IN_IMAGE; IMP_CONJ;
              RIGHT_FORALL_IMP_THM; LIFT_EQ] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^1. abs (g' (drop x)) % lift (h ((g:real->real) (drop x)))) =
    lift o (\x. abs(g' x) * h (g x)) o drop`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^1. lift ((h:real->real) (drop x))) = lift o h o drop`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x. lift (g x)) s = IMAGE lift (IMAGE (g:real->real) s)`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM IMAGE_o; o_DEF]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_ON] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
   `(!b:real^1. (A:bool) /\ (i:real^1) = b <=> B /\ j = b)
    ==> (A <=> B) /\ (B ==> i = j)`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. abs(g' x) * h ((g:real->real) x)) absolutely_real_integrable_on s`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* the image of a Lebesgue measurable set under a differentiable function    *)
let BEAL_STIELTJES_DIFFERENTIABLE_IMAGE = prove
 (`!f s. f real_differentiable_on s /\ real_lebesgue_measurable s
         ==> real_lebesgue_measurable (IMAGE f s)`,
  REWRITE_TAC[REAL_LEBESGUE_MEASURABLE; REAL_DIFFERENTIABLE_ON] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE lift (IMAGE (f:real->real) s) =
    IMAGE (lift o f o drop) (IMAGE lift s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC LEBESGUE_MEASURABLE_DIFFERENTIABLE_IMAGE THEN
  ASM_REWRITE_TAC[LE_REFL]);;

(* a measurable function composed with a map g that has a differentiable     *)
(* left inverse h on its image is measurable                                 *)
let BEAL_STIELTJES_MEASURABLE_COMPOSE = prove
 (`!f g h s.
        f real_measurable_on (:real) /\ real_lebesgue_measurable s /\
        real_lebesgue_measurable (IMAGE g s) /\
        h real_differentiable_on (IMAGE g s) /\
        (!x. x IN s ==> h (g x) = x)
        ==> (\x. if x IN s then f (g x) else &0) real_measurable_on (:real)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_LT] THEN
  X_GEN_TAC `a:real` THEN
  SUBGOAL_THEN
   `{x | (if x IN s then f ((g:real->real) x) else &0) < a} =
    IMAGE h ({y | f y < a} INTER IMAGE g s) UNION
    (if &0 < a then (:real) DIFF s else {})`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real` THEN ASM_CASES_TAC `(x:real) IN s` THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[IN_DIFF; NOT_IN_EMPTY; IN_UNIV] THEN ASM_SMT_TAC[];
    MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_UNION THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_STIELTJES_DIFFERENTIABLE_IMAGE THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_SUBSET THEN
        EXISTS_TAC `IMAGE (g:real->real) s` THEN
        ASM_REWRITE_TAC[INTER_SUBSET];
        MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_INTER THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_LT]];
      COND_CASES_TAC THEN
      ASM_SIMP_TAC[REAL_LEBESGUE_MEASURABLE_DIFF; REAL_LEBESGUE_MEASURABLE_UNIV;
                   REAL_LEBESGUE_MEASURABLE_EMPTY]]]);;

(* integrals of functions that agree on the set                              *)
let BEAL_STIELTJES_CONGR = prove
 (`!f g s. (!x. x IN s ==> f x = g x)
           ==> (f absolutely_real_integrable_on s <=>
                g absolutely_real_integrable_on s) /\
               real_integral s f = real_integral s g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
  ONCE_REWRITE_TAC[GSYM REAL_INTEGRAL_RESTRICT_UNIV] THEN
  SUBGOAL_THEN
   `(\x. if x IN s then (f:real->real) x else &0) =
    (\x. if x IN s then g x else &0)`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* the image under g of the measure rho on s is the measure nu on IMAGE g s  *)
(* when abs(g' x) * nu (g x) = rho x, for a differentiable injective g       *)
let BEAL_STIELTJES_MAP_GEN = prove
 (`!g g' s rho nu f.
        real_lebesgue_measurable s /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y) /\
        (!x. x IN s ==> (g has_real_derivative g' x) (atreal x within s)) /\
        (!x. x IN s ==> abs(g' x) * nu (g x) = rho x)
        ==> (beal_meas_integrable_on nu (IMAGE g s) f <=>
             beal_meas_integrable_on rho s (\x. f (g x))) /\
            beal_meas_integral_on nu (IMAGE g s) f =
            beal_meas_integral_on rho s (\x. f (g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[beal_meas_integral_on; beal_meas_integrable_on] THEN
  MP_TAC(ISPECL [`g:real->real`; `g':real->real`; `s:real->bool`;
                 `\y:real. (f:real->real) y * nu y`]
    BEAL_STIELTJES_CHANGE_VAR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\x:real. abs(g' x) * (f:real->real) (g x) * nu (g x)`;
    `\x:real. (f:real->real) (g x) * rho x`; `s:real->bool`]
   BEAL_STIELTJES_CONGR) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let BEAL_STIELTJES_MEASURABLE_NZ = prove
 (`real_lebesgue_measurable {x | ~(x = &0)}`,
  SUBGOAL_THEN `{x | ~(x = &0)} = (:real) DIFF {&0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING];
    SIMP_TAC[REAL_LEBESGUE_MEASURABLE_DIFF; REAL_LEBESGUE_MEASURABLE_UNIV;
             REAL_LEBESGUE_MEASURABLE_CLOSED; REAL_CLOSED_SING]]);;

let BEAL_STIELTJES_INV_DERIV = prove
 (`!b x s. ~(x = &0)
           ==> ((\x. b / x) has_real_derivative --(b / x pow 2))
               (atreal x within s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD);;

let BEAL_STIELTJES_INV_IMAGE = prove
 (`!b s. &0 < b
         ==> IMAGE (\x. b / x) {x | ~(x = &0) /\ x IN s} =
             {x | ~(x = &0) /\ b / x IN s}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:real` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(b / x = &0) /\ b / (b / x) = x`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `~(x = &0)` THEN UNDISCH_TAC `&0 < b` THEN
    CONV_TAC REAL_FIELD;
    STRIP_TAC THEN EXISTS_TAC `b / y:real` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(y = &0)` THEN UNDISCH_TAC `&0 < b` THEN
    CONV_TAC REAL_FIELD]);;

(* the image under x |-> b / x is a measure *)
let BEAL_STIELTJES_MAP_INV_MEAS = prove
 (`!rho b. beal_meas rho /\ &0 < b
           ==> beal_meas (\r. rho (b / r) * b / r pow 2)`,
  REWRITE_TAC[beal_meas] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`rho:real->real`; `\x:real. b / x`; `\x:real. b / x`;
                   `{x:real | ~(x = &0) /\ x IN (:real)}`]
      BEAL_STIELTJES_MEASURABLE_COMPOSE) THEN
    ASM_SIMP_TAC[BEAL_STIELTJES_INV_IMAGE] THEN
    REWRITE_TAC[IN_UNIV; IN_ELIM_THM; BEAL_STIELTJES_MEASURABLE_NZ] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[real_differentiable_on; IN_ELIM_THM] THEN
        MESON_TAC[BEAL_STIELTJES_INV_DERIV];
        UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD];
      DISCH_TAC] THEN
    SUBGOAL_THEN
     `(\r. rho (b / r) * b / r pow 2) =
      (\x. (if ~(x = &0) then rho (b / x) else &0) * b / x pow 2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
      ASM_CASES_TAC `x = &0` THEN
      ASM_REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_INV_0; REAL_MUL_RZERO;
                      REAL_ARITH `&0 pow 2 = &0`];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_DIV THEN
    REWRITE_TAC[REAL_MEASURABLE_ON_CONST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_REAL_MEASURABLE_ON THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID];
      MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0}` THEN
      REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_ELIM_THM; IN_SING;
                  REAL_POW_EQ_0] THEN
      SIMP_TAC[]];
    REWRITE_TAC[real_div] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_INV_EQ; REAL_LE_POW_2]]);;

let BEAL_STIELTJES_INV_IMAGE2 = prove
 (`!b s. &0 < b
         ==> IMAGE (\x. b / x) {x | ~(x = &0) /\ b / x IN s} =
             {x | ~(x = &0) /\ x IN s}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `y:real` THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(x = &0)` THEN UNDISCH_TAC `&0 < b` THEN
    CONV_TAC REAL_FIELD;
    STRIP_TAC THEN EXISTS_TAC `b / y:real` THEN
    SUBGOAL_THEN `~(b / y = &0) /\ b / (b / y) = y`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNDISCH_TAC `~(y = &0)` THEN UNDISCH_TAC `&0 < b` THEN
    CONV_TAC REAL_FIELD]);;

(* the point 0 does not matter                                               *)
let BEAL_STIELTJES_SPIKE_NZ = prove
 (`!rho P f.
        (beal_meas_integrable_on rho {x | ~(x = &0) /\ P x} f <=>
         beal_meas_integrable_on rho {x | P x} f) /\
        beal_meas_integral_on rho {x | ~(x = &0) /\ P x} f =
        beal_meas_integral_on rho {x | P x} f`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC BEAL_MEAS_INTEGRAL_SPIKE_SET THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM;
              IN_SING] THEN
  MESON_TAC[]);;

(* the image under x |-> b / x *)
let BEAL_STIELTJES_MAP_INV = prove
 (`!rho b s f.
        beal_meas rho /\ &0 < b /\ real_lebesgue_measurable s
        ==> (beal_meas_integrable_on (\r. rho (b / r) * b / r pow 2) s f <=>
             beal_meas_integrable_on rho {x | b / x IN s} (\x. f (b / x))) /\
            beal_meas_integral_on (\r. rho (b / r) * b / r pow 2) s f =
            beal_meas_integral_on rho {x | b / x IN s} (\x. f (b / x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real. b / x`; `\x:real. --(b / x pow 2)`;
                 `{x | ~(x = &0) /\ b / x IN s}`; `rho:real->real`;
                 `\r. (rho:real->real) (b / r) * b / r pow 2`; `f:real->real`]
    BEAL_STIELTJES_MAP_GEN) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM BEAL_STIELTJES_INV_IMAGE] THEN
      MATCH_MP_TAC BEAL_STIELTJES_DIFFERENTIABLE_IMAGE THEN CONJ_TAC THENL
       [REWRITE_TAC[real_differentiable_on; IN_ELIM_THM] THEN
        MESON_TAC[BEAL_STIELTJES_INV_DERIV];
        SUBGOAL_THEN `{x | ~(x = &0) /\ x IN s} = {x | ~(x = &0)} INTER s`
        SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM];
          ASM_SIMP_TAC[REAL_LEBESGUE_MEASURABLE_INTER;
                       BEAL_STIELTJES_MEASURABLE_NZ]]];
      MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN STRIP_TAC THEN
      UNDISCH_TAC `b / x = b / y` THEN UNDISCH_TAC `~(x = &0)` THEN
      UNDISCH_TAC `~(y = &0)` THEN UNDISCH_TAC `&0 < b` THEN
      CONV_TAC REAL_FIELD;
      SIMP_TAC[BEAL_STIELTJES_INV_DERIV];
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      SUBGOAL_THEN `b / (b / x) = x` SUBST1_TAC THENL
       [UNDISCH_TAC `~(x = &0)` THEN UNDISCH_TAC `&0 < b` THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_DIV; REAL_ABS_POW; REAL_POW2_ABS] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`] THEN
      UNDISCH_TAC `~(x = &0)` THEN UNDISCH_TAC `&0 < b` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_STIELTJES_INV_IMAGE2] THEN
  REWRITE_TAC[BEAL_STIELTJES_SPIKE_NZ] THEN
  REWRITE_TAC[SET_RULE `{x | x IN s} = (s:real->bool)`]);;

let BEAL_STIELTJES_RLOG = prove
 (`!b y. &0 < b
         ==> lib_rlog ((b * exp y) / b) = y /\
             lib_rlog (--(b * exp y) / b) = y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(b * exp y) / b = exp y /\ --(b * exp y) / b = --exp y`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[lib_rlog; REAL_NEG_EQ_0; REAL_EXP_NZ; REAL_ABS_NEG;
              REAL_ABS_EXP; LOG_EXP]);;

let BEAL_STIELTJES_LOG_IMAGE = prove
 (`!b s. &0 < b
         ==> IMAGE (\y. b * exp y) s =
             {x | &0 < x /\ lib_rlog (x / b) IN s} /\
             IMAGE (\y. --(b * exp y)) s =
             {x | x < &0 /\ lib_rlog (x / b) IN s}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `x:real` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:real` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[BEAL_STIELTJES_RLOG] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    STRIP_TAC THEN EXISTS_TAC `lib_rlog (x / b)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < x / b` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
    ASM_SIMP_TAC[lib_rlog; REAL_LT_IMP_NZ; EXP_LOG;
                 REAL_ARITH `&0 < z ==> abs z = z`] THEN
    UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD;
    DISCH_THEN(X_CHOOSE_THEN `y:real` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[BEAL_STIELTJES_RLOG] THEN
    REWRITE_TAC[REAL_ARITH `--x < &0 <=> &0 < x`] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    STRIP_TAC THEN EXISTS_TAC `lib_rlog (x / b)` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < --(x / b)` ASSUME_TAC THENL
     [REWRITE_TAC[real_div; GSYM REAL_MUL_LNEG] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[lib_rlog; EXP_LOG;
                 REAL_ARITH `&0 < --z ==> ~(z = &0) /\ abs z = --z`] THEN
    UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD]);;

let BEAL_STIELTJES_EXP_DERIV = prove
 (`!b y s. ((\y. b * exp y) has_real_derivative b * exp y)
           (atreal y within s) /\
           ((\y. --(b * exp y)) has_real_derivative --(b * exp y))
           (atreal y within s)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  REAL_DIFF_TAC THEN REAL_ARITH_TAC);;

let BEAL_STIELTJES_EXP_IMAGE_MEASURABLE = prove
 (`!b s. real_lebesgue_measurable s
         ==> real_lebesgue_measurable (IMAGE (\y. b * exp y) s) /\
             real_lebesgue_measurable (IMAGE (\y. --(b * exp y)) s)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_STIELTJES_DIFFERENTIABLE_IMAGE THEN
  ASM_REWRITE_TAC[real_differentiable_on] THEN
  MESON_TAC[BEAL_STIELTJES_EXP_DERIV]);;

let BEAL_STIELTJES_EXP_MEAS = prove
 (`!rho b. beal_meas rho /\ &0 < b
           ==> beal_meas (\y. rho (b * exp y) * b * exp y) /\
               beal_meas (\y. rho (--(b * exp y)) * b * exp y)`,
  REWRITE_TAC[beal_meas] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\y. b * exp y) real_measurable_on (:real)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_REAL_MEASURABLE_ON THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_EXP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. &0 < b * exp y` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_MEASURABLE_ON_MUL THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`rho:real->real`; `\y:real. b * exp y`;
                   `\x:real. log x - log b`; `(:real)`]
      BEAL_STIELTJES_MEASURABLE_COMPOSE);
    MP_TAC(ISPECL [`rho:real->real`; `\y:real. --(b * exp y)`;
                   `\x:real. log (--x) - log b`; `(:real)`]
      BEAL_STIELTJES_MEASURABLE_COMPOSE)] THEN
  ASM_REWRITE_TAC[IN_UNIV; REAL_LEBESGUE_MEASURABLE_UNIV] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[BEAL_STIELTJES_EXP_IMAGE_MEASURABLE;
           REAL_LEBESGUE_MEASURABLE_UNIV] THEN
  ASM_SIMP_TAC[REAL_NEG_NEG; LOG_MUL; REAL_EXP_POS_LT; LOG_EXP;
               REAL_ARITH `(a + b) - a:real = b`] THEN
  REWRITE_TAC[real_differentiable_on; FORALL_IN_IMAGE; IN_UNIV] THEN
  X_GEN_TAC `y:real` THENL
   [EXISTS_TAC `inv (b * exp y)`;
    EXISTS_TAC `inv (b * exp y) * -- &1`] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  REAL_DIFF_TAC THEN ASM_REWRITE_TAC[REAL_NEG_NEG] THEN REAL_ARITH_TAC);;

(* a set integral is the sum of the integrals over its positive and its      *)
(* negative part                                                             *)
let BEAL_STIELTJES_SPLIT_SIGN = prove
 (`!rho P f.
      real_lebesgue_measurable {x | &0 < x /\ P x} /\
      real_lebesgue_measurable {x | x < &0 /\ P x}
      ==> (beal_meas_integrable_on rho {x | P x} f <=>
           beal_meas_integrable_on rho {x | &0 < x /\ P x} f /\
           beal_meas_integrable_on rho {x | x < &0 /\ P x} f) /\
          (beal_meas_integrable_on rho {x | P x} f
           ==> beal_meas_integral_on rho {x | P x} f =
               beal_meas_integral_on rho {x | &0 < x /\ P x} f +
               beal_meas_integral_on rho {x | x < &0 /\ P x} f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT
   `(a ==> b /\ c) /\ (b /\ c ==> a /\ e)
    ==> (a <=> b /\ c) /\ (a ==> e)`) THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THEN MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUBSET THEN
    EXISTS_TAC `{x:real | P x}` THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    STRIP_TAC THEN
    MP_TAC(ISPECL [`rho:real->real`; `{x:real | &0 < x /\ P x}`;
                   `{x:real | x < &0 /\ P x}`; `f:real->real`]
      BEAL_MEAS_INTEGRAL_UNION) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `{x | &0 < x /\ P x} INTER {x | x < &0 /\ P x} = {} /\
      {x | &0 < x /\ P x} UNION {x | x < &0 /\ P x} =
      {x:real | ~(x = &0) /\ P x}`
     (CONJUNCTS_THEN SUBST1_TAC)
    THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_UNION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      CONJ_TAC THEN X_GEN_TAC `x:real` THEN
      ASM_CASES_TAC `(P:real->bool) x` THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[REAL_NEGLIGIBLE_EMPTY; BEAL_STIELTJES_SPIKE_NZ]]]);;

(* the image under x |-> log (x / b), with the logarithm lib_rlog (log of    *)
(* the absolute value, 0 at 0)                                               *)
let BEAL_STIELTJES_MAP_LOG = prove
 (`!rho b s f.
        beal_meas rho /\ &0 < b /\ real_lebesgue_measurable s
        ==> (beal_meas_integrable_on
               (\y. (rho (b * exp y) + rho (--(b * exp y))) * b * exp y) s f <=>
             beal_meas_integrable_on rho {x | lib_rlog (x / b) IN s}
               (\x. f (lib_rlog (x / b)))) /\
            beal_meas_integral_on
               (\y. (rho (b * exp y) + rho (--(b * exp y))) * b * exp y) s f =
            beal_meas_integral_on rho {x | lib_rlog (x / b) IN s}
               (\x. f (lib_rlog (x / b)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rho:real->real`; `b:real`] BEAL_STIELTJES_EXP_MEAS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!y. &0 < b * exp y` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real. b * exp y`; `\y:real. b * exp y`; `s:real->bool`;
                 `\y. (rho:real->real) (b * exp y) * b * exp y`;
                 `rho:real->real`;
                 `\x. (f:real->real) (lib_rlog (x / b))`]
    BEAL_STIELTJES_MAP_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_STIELTJES_EXP_DERIV] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
      ASM_SIMP_TAC[REAL_EQ_NEG2; REAL_EQ_MUL_LCANCEL; REAL_LT_IMP_NZ;
                   REAL_EXP_INJ] THEN
      SIMP_TAC[];
      ASM_SIMP_TAC[REAL_ARITH `&0 < z ==> abs z = z`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real. --(b * exp y)`; `\y:real. --(b * exp y)`;
                 `s:real->bool`;
                 `\y. (rho:real->real) (--(b * exp y)) * b * exp y`;
                 `rho:real->real`;
                 `\x. (f:real->real) (lib_rlog (x / b))`]
    BEAL_STIELTJES_MAP_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_STIELTJES_EXP_DERIV] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x:real`; `y:real`] THEN
      ASM_SIMP_TAC[REAL_EQ_NEG2; REAL_EQ_MUL_LCANCEL; REAL_LT_IMP_NZ;
                   REAL_EXP_INJ] THEN
      SIMP_TAC[];
      ASM_SIMP_TAC[REAL_ABS_NEG; REAL_ARITH `&0 < z ==> abs z = z`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_STIELTJES_LOG_IMAGE; BEAL_STIELTJES_RLOG; ETA_AX] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(ISPECL [`rho:real->real`; `\x:real. lib_rlog (x / b) IN s`;
                 `\x. (f:real->real) (lib_rlog (x / b))`]
    BEAL_STIELTJES_SPLIT_SIGN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`b:real`; `s:real->bool`]
      BEAL_STIELTJES_EXP_IMAGE_MEASURABLE) THEN
    ASM_SIMP_TAC[BEAL_STIELTJES_LOG_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sum")) THEN
  SUBGOAL_THEN
   `(\y. (rho (b * exp y) + rho (--(b * exp y))) * b * exp y) =
    (\y. (\y. rho (b * exp y) * b * exp y) y +
         (\y. rho (--(b * exp y)) * b * exp y) y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y. (rho:real->real) (b * exp y) * b * exp y`;
    `\y. (rho:real->real) (--(b * exp y)) * b * exp y`;
    `s:real->bool`; `f:real->real`] BEAL_MEAS_INTEGRABLE_ADD_MEAS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC
   `beal_meas_integrable_on rho {x | lib_rlog (x / b) IN s}
      (\x. f (lib_rlog (x / b)))`
  THENL
   [REMOVE_THEN "sum" (fun th -> FIRST_ASSUM(SUBST1_TAC o MATCH_MP th)) THEN
    MP_TAC(ISPECL
     [`\y. (rho:real->real) (b * exp y) * b * exp y`;
      `\y. (rho:real->real) (--(b * exp y)) * b * exp y`;
      `s:real->bool`; `f:real->real`] BEAL_MEAS_INTEGRAL_ADD_MEAS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[];
    REWRITE_TAC[beal_meas_integral_on] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_SMT_TAC[]]);;

(* integrals over two sets outside whose intersection the function vanishes  *)
let BEAL_STIELTJES_RESTRICT_EQ = prove
 (`!h s t. (!x. (x IN s <=> ~(x IN t)) ==> h x = &0)
           ==> (h absolutely_real_integrable_on s <=>
                h absolutely_real_integrable_on t) /\
               real_integral s h = real_integral t h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
  ONCE_REWRITE_TAC[GSYM REAL_INTEGRAL_RESTRICT_UNIV] THEN
  SUBGOAL_THEN
   `(\x. if x IN s then (h:real->real) x else &0) =
    (\x. if x IN t then h x else &0)`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
  ASM_CASES_TAC `(x:real) IN s` THEN ASM_CASES_TAC `(x:real) IN t` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let BEAL_STIELTJES_SUPPORT = prove
 (`!nu s t f.
        (!r. (r IN s <=> ~(r IN t)) ==> nu r = &0)
        ==> (beal_meas_integrable_on nu s f <=>
             beal_meas_integrable_on nu t f) /\
            beal_meas_integral_on nu s f = beal_meas_integral_on nu t f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_meas_integral_on; beal_meas_integrable_on] THEN
  MP_TAC(ISPECL [`\r:real. (f:real->real) r * nu r`; `s:real->bool`;
                 `t:real->bool`] BEAL_STIELTJES_RESTRICT_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_RZERO];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN REWRITE_TAC[]]);;

let BEAL_STIELTJES_MEASURABLE_POS = prove
 (`real_lebesgue_measurable {r | &0 < r} /\
   real_lebesgue_measurable {r | r < &0}`,
  CONJ_TAC THEN MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_OPEN THEN
  REWRITE_TAC[REAL_OPEN_HALFSPACE_LT;
              REWRITE_RULE[real_gt] REAL_OPEN_HALFSPACE_GT]);;

(* the image under x |-> exp (-x) *)
let BEAL_STIELTJES_MAP_NEG_EXP = prove
 (`!rho s f.
        beal_meas rho /\ real_lebesgue_measurable s
        ==> (beal_meas_integrable_on
               (\r. if &0 < r then rho (--log r) / r else &0) s f <=>
             beal_meas_integrable_on rho {x | exp (--x) IN s}
               (\x. f (exp (--x)))) /\
            beal_meas_integral_on
               (\r. if &0 < r then rho (--log r) / r else &0) s f =
            beal_meas_integral_on rho {x | exp (--x) IN s}
               (\x. f (exp (--x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\r. --log r) {r | &0 < r /\ r IN s} = {x | exp (--x) IN s} /\
    IMAGE (\x. exp (--x)) {x | exp (--x) IN s} = {r | &0 < r /\ r IN s}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THEN
    X_GEN_TAC `y:real` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC[REAL_NEG_NEG; EXP_LOG];
      DISCH_TAC THEN EXISTS_TAC `exp(--y)` THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP; REAL_NEG_NEG];
      DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      STRIP_TAC THEN EXISTS_TAC `--log y` THEN
      ASM_SIMP_TAC[REAL_NEG_NEG; EXP_LOG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real. exp(--x)`; `\x:real. --exp(--x)`;
                 `{x | exp (--x) IN s}`; `rho:real->real`;
                 `\r. if &0 < r then (rho:real->real) (--log r) / r else &0`;
                 `f:real->real`]
    BEAL_STIELTJES_MAP_GEN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (fun th -> is_eq(concl th) && can (find_term (fun t -> t = `log`))
                                          (concl th))) THEN
      MATCH_MP_TAC BEAL_STIELTJES_DIFFERENTIABLE_IMAGE THEN CONJ_TAC THENL
       [REWRITE_TAC[real_differentiable_on; IN_ELIM_THM] THEN
        X_GEN_TAC `r:real` THEN STRIP_TAC THEN EXISTS_TAC `--inv r` THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
        REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        SUBGOAL_THEN `{r | &0 < r /\ r IN s} = {r | &0 < r} INTER s`
        SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM];
          ASM_SIMP_TAC[REAL_LEBESGUE_MEASURABLE_INTER;
                       BEAL_STIELTJES_MEASURABLE_POS]]];
      REWRITE_TAC[REAL_EXP_INJ; REAL_EQ_NEG2] THEN SIMP_TAC[];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      REAL_DIFF_TAC THEN REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_EXP_POS_LT; LOG_EXP; REAL_NEG_NEG; REAL_ABS_NEG;
                  REAL_ABS_EXP] THEN
      SIMP_TAC[REAL_DIV_LMUL; REAL_EXP_NZ]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC BEAL_STIELTJES_SUPPORT THEN
  X_GEN_TAC `r:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

type_invention_error := false;;
