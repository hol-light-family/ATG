(* ========================================================================= *)
(* The logarithmic measure dr / r on the positive reals, the measures of     *)
(* intervals, invariance under r |-> a * r and r |-> 1 / r, the integrals    *)
(* of 1 / r over half lines and intervals.                                   *)
(*                                                                           *)
(*   beal_prof_log_haar          the density of the logarithmic measure      *)
(*                                                                           *)
(* Theorems (BEAL_PROF_LOG_HAAR_...):                                        *)
(*   _CLOSED_INTERVAL, _ICO                                                  *)
(*                               the measure of an interval with endpoints   *)
(*                               a, b > 0 is finite and is                   *)
(*                               max (log b - log a) (&0)                    *)
(*   _REAL_ICO                   it is log b - log a for a <= b              *)
(*   _INTEGRAL_MUL, _INTEGRABLE_MUL                                          *)
(*                               invariance under r |-> a * r, 0 < a         *)
(*   _INV                        invariance under r |-> 1 / r                *)
(*   _INTEGRABLE_ON_IOI_INV, _INTEGRAL_IOI_INV, _INTEGRABLE_ON_ICI_INV,      *)
(*   _INTEGRAL_ICC_INV           1 / r is integrable over the half lines     *)
(*                               r > a and r >= a, 0 < a; its integral over  *)
(*                               r > a is 1 / a, over [a,b] 1 / a - 1 / b    *)
(*                                                                           *)
(* Encoding (Beal/beal_lib_meas.ml).                                         *)
(* - A measure on the line is its density for Lebesgue measure:              *)
(*   beal_prof_log_haar is the function r |-> 1 / r for 0 < r and 0          *)
(*   elsewhere. That the measure is the image of Lebesgue measure under exp  *)
(*   is the statement BEAL_PROF_LOG_HAAR_MAP_EXP: integrals against it are   *)
(*   Lebesgue integrals after the substitution r = exp x.                    *)
(* - That the measure of s is a finite number c is the pair                  *)
(*   beal_meas_finite beal_prof_log_haar s /\                                *)
(*   beal_meas_real beal_prof_log_haar s = c.                                *)
(*   The positive part of x is max x (&0). Lebesgue measure is the density   *)
(*   \r. &1.                                                                 *)
(* - Intervals (ICC, IOC, ICO, IOI, ICI in the names): [a,b] is              *)
(*   real_interval[a,b], (a,b) is real_interval(a,b), the half-open ones     *)
(*   are {r | a < r /\ r <= b} and {r | a <= r /\ r < b}, the half lines     *)
(*   {r | a < r} and {r | a <= r}; the preimage of s under r |-> a * r is    *)
(*   {r | a * r IN s}.                                                       *)
(* - The function r |-> 1 / r is the constant inv.                           *)
(* - A measurable embedding g is the conjunction of: g injective, g          *)
(*   real_measurable_on (:real), preimages and images of Lebesgue measurable *)
(*   sets are Lebesgue measurable (BEAL_PROF_EXP_MEASURABLE_EMBEDDING for    *)
(*   exp, BEAL_PROF_MUL_ME for r |-> a * r).                                 *)
(* - Invariance under r |-> a * r: the densities are EQUAL                   *)
(*   (BEAL_PROF_LOG_HAAR_MAP_MUL), and BEAL_PROF_LOG_HAAR_INTEGRAL_MUL_ON    *)
(*   is the form for integrals over sets.                                    *)
(* - Invariance under r |-> 1 / r (BEAL_PROF_LOG_HAAR_INV):                  *)
(*   Beal/beal_lib_meas.ml has no image of a measure under inversion; the    *)
(*   statement is the one for integrals over sets (integrability and the     *)
(*   value; for f = 1 it is the equality of the measures of all sets).       *)
(* - The statements about a set variable s (BEAL_PROF_LOG_HAAR_INV,          *)
(*   _MAP_EXP) have no measurability hypothesis: by the change of variables  *)
(*   theorem (HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1_ALT, an            *)
(*   equivalence without hypothesis on the integrand) both sides are         *)
(*   integrable together. For a set that is not Lebesgue measurable both     *)
(*   sides are not finite and 0.                                             *)
(* - Points are null sets: BEAL_PROF_LOG_HAAR_NULL_SINGLETON.                *)
(* Also: BEAL_PROF_LOG_HAAR_MEAS (it is a measure), BEAL_PROF_LOG_HAAR_AE    *)
(* (almost everywhere for the logarithmic measure is almost everywhere on    *)
(* the positive reals), BEAL_PROF_MEASURABLE_ICI, _IOI, _ICO, _IOC (the half *)
(* lines and the half-open intervals are Lebesgue measurable; for the users  *)
(* of BEAL_MEAS_FINITE_SUBSET and BEAL_MEAS_INTEGRABLE_SUBSET).              *)
(* Inputs: Beal/beal_lib_meas.ml (measures as densities).                    *)
(* Proofs. BEAL_PROF_LOG_HAAR_MAP_EXP and BEAL_PROF_LOG_HAAR_INV are the     *)
(* substitutions r = exp x and r = 1 / x in an absolutely convergent         *)
(* integral (HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1_ALT of              *)
(* Multivariate/realanalysis.ml, in the real form                            *)
(* BEAL_PROF_LOG_HAAR_CHANGE_VAR below). The measures of the intervals are   *)
(* done by the fundamental theorem of calculus (for the closed interval:     *)
(* BEAL_PROF_LOG_HAAR_CLOSED_INTERVAL; the half-open one differs from it by  *)
(* a null set: BEAL_PROF_INTERVAL_SPIKE), and the integrals of 1 / r by the  *)
(* inversion: the integral of 1 / r over r > a against the logarithmic       *)
(* measure is the Lebesgue measure of the interval (0,1/a), so no improper   *)
(* integral is needed.                                                       *)
(* Lemmas of the proofs: BEAL_PROF_LOG_HAAR_CHANGE_VAR, _SUPPORT,            *)
(* _CHANGE_VAR_UNIV (the substitution y = g x on a measurable set where g    *)
(* is injective and differentiable; no hypothesis on the integrand),         *)
(* BEAL_PROF_MEASURABLE_DIFFERENTIABLE_IMAGE (images of Lebesgue measurable  *)
(* sets under differentiable functions), BEAL_PROF_LEBESGUE_MEASURE (the     *)
(* density 1 and real_measure), BEAL_PROF_LOG_HAAR_CLOSED_INTERVAL,          *)
(* BEAL_PROF_INTERVAL_SPIKE, BEAL_PROF_LOG_HAAR_INTEGRAL_POS (on a set of    *)
(* positive reals the integral against the logarithmic measure is the        *)
(* Lebesgue integral of f r / r), BEAL_PROF_LOG_HAAR_IOI_INV.                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 32 of the 44 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_meas.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The measure, as a density.                                                *)
(* ------------------------------------------------------------------------- *)

let beal_prof_log_haar = new_definition
 `beal_prof_log_haar = (\r. if &0 < r then inv r else &0)`;;

(* the half lines and the half-open intervals are Lebesgue measurable *)
let BEAL_PROF_MEASURABLE_ICI = prove
 (`!a. real_lebesgue_measurable {r | a <= r}`,
  GEN_TAC THEN MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_CLOSED THEN
  REWRITE_TAC[GSYM real_ge; REAL_CLOSED_HALFSPACE_GE]);;

let BEAL_PROF_MEASURABLE_IOI = prove
 (`!a. real_lebesgue_measurable {r | a < r}`,
  GEN_TAC THEN MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_OPEN THEN
  REWRITE_TAC[GSYM real_gt; REAL_OPEN_HALFSPACE_GT]);;

let BEAL_PROF_MEASURABLE_ICO = prove
 (`!a b. real_lebesgue_measurable {r | a <= r /\ r < b}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{r | a <= r /\ r < b} = {r | a <= r} INTER {r | r < b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LEBESGUE_MEASURABLE_INTER; BEAL_PROF_MEASURABLE_ICI;
    REAL_LEBESGUE_MEASURABLE_OPEN; REAL_OPEN_HALFSPACE_LT]);;

let BEAL_PROF_MEASURABLE_IOC = prove
 (`!a b. real_lebesgue_measurable {r | a < r /\ r <= b}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{r | a < r /\ r <= b} = {r | a < r} INTER {r | r <= b}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LEBESGUE_MEASURABLE_INTER; BEAL_PROF_MEASURABLE_IOI;
    REAL_LEBESGUE_MEASURABLE_CLOSED; REAL_CLOSED_HALFSPACE_LE]);;

(* the density is a measure *)
let BEAL_PROF_LOG_HAAR_MEAS = prove
 (`beal_meas beal_prof_log_haar`,
  REWRITE_TAC[beal_meas; beal_prof_log_haar] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `inv real_measurable_on (:real)` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_MEASURABLE_ON_INV; SING_GSPEC; REAL_NEGLIGIBLE_SING;
       CONTINUOUS_IMP_REAL_MEASURABLE_ON; REAL_CONTINUOUS_ON_ID];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_MEASURABLE_ON_CASES THEN
    ASM_REWRITE_TAC[BEAL_PROF_MEASURABLE_IOI; REAL_MEASURABLE_ON_CONST];
    ASM_SMT_TAC[REAL_LE_INV_EQ]]);;

(* almost everywhere for the logarithmic measure *)
let BEAL_PROF_LOG_HAAR_AE = prove
 (`!P. beal_meas_ae beal_prof_log_haar P <=>
       real_negligible {r | &0 < r /\ ~P r}`,
  GEN_TAC THEN REWRITE_TAC[beal_meas_ae; beal_prof_log_haar] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[REAL_INV_EQ_0]);;

(* the substitution y = g x in an absolutely convergent integral over a      *)
(* measurable set s on which g is injective and differentiable (the real     *)
(* form of HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1; no hypothesis on h)  *)
let BEAL_PROF_LOG_HAAR_CHANGE_VAR = prove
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
  ASM_SMT_TAC[IMAGE_o; o_DEF; ABSOLUTELY_REAL_INTEGRABLE_ON; REAL_INTEGRAL;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

(* a function that vanishes off s: integrals over s and over the line *)
let BEAL_PROF_LOG_HAAR_SUPPORT = prove
 (`!h s. (!x. ~(x IN s) ==> h x = &0)
         ==> (h absolutely_real_integrable_on s <=>
              h absolutely_real_integrable_on (:real)) /\
             real_integral s h = real_integral (:real) h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
   [GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
  ASM_SMT_TAC[REAL_INTEGRAL_RESTRICT_UNIV; FUN_EQ_THM]);;

(* the substitution with the integrals written over the line *)
let BEAL_PROF_LOG_HAAR_CHANGE_VAR_UNIV = prove
 (`!g g' s h.
        real_lebesgue_measurable s /\
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y) /\
        (!x. x IN s ==> (g has_real_derivative g' x) (atreal x within s)) /\
        (!y. ~(y IN IMAGE g s) ==> h y = &0)
        ==> ((\x. if x IN s then abs(g' x) * h (g x) else &0)
             absolutely_real_integrable_on (:real) <=>
             h absolutely_real_integrable_on (:real)) /\
            (h absolutely_real_integrable_on (:real)
             ==> real_integral (:real)
                   (\x. if x IN s then abs(g' x) * h (g x) else &0) =
                 real_integral (:real) h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV;
              REAL_INTEGRAL_RESTRICT_UNIV] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_PROF_LOG_HAAR_SUPPORT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC BEAL_PROF_LOG_HAAR_CHANGE_VAR THEN ASM_REWRITE_TAC[]);;

(* The logarithmic measure is the image of Lebesgue measure under exp, in    *)
(* the form for integrals over sets: the substitution r = exp x. For every   *)
(* s and f.                                                                  *)
let BEAL_PROF_LOG_HAAR_MAP_EXP = prove
 (`!s f. (beal_meas_integrable_on beal_prof_log_haar s f <=>
          beal_meas_integrable_on (\x. &1) {x | exp x IN s}
            (\x. f (exp x))) /\
         beal_meas_integral_on beal_prof_log_haar s f =
         beal_meas_integral_on (\x. &1) {x | exp x IN s} (\x. f (exp x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_meas_integral_on; beal_meas_integrable_on; REAL_MUL_RID] THEN
  MP_TAC(ISPECL
   [`exp`; `exp`; `(:real)`;
    `\r. if r IN s then (f:real->real) r * beal_prof_log_haar r else &0`]
    BEAL_PROF_LOG_HAAR_CHANGE_VAR_UNIV) THEN
  REWRITE_TAC[REAL_LEBESGUE_MEASURABLE_UNIV; IN_UNIV; REAL_EXP_INJ;
              WITHINREAL_UNIV; HAS_REAL_DERIVATIVE_EXP; REAL_ABS_EXP] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; beal_prof_log_haar; EXP_LOG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. exp x * (if exp x IN s then f (exp x) * beal_prof_log_haar (exp x)
                  else &0)) =
    (\x. if x IN {x | exp x IN s} then f (exp x) else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; beal_prof_log_haar;
                REAL_EXP_POS_LT] THEN
    X_GEN_TAC `x:real` THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
    MP_TAC(SPEC `x:real` REAL_EXP_POS_LT) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV;
    REAL_INTEGRAL_RESTRICT_UNIV]);;

(* the image of a Lebesgue measurable set under a differentiable function *)
let BEAL_PROF_MEASURABLE_DIFFERENTIABLE_IMAGE = prove
 (`!f s. f real_differentiable_on s /\ real_lebesgue_measurable s
         ==> real_lebesgue_measurable (IMAGE f s)`,
  REWRITE_TAC[REAL_LEBESGUE_MEASURABLE; REAL_DIFFERENTIABLE_ON] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE lift (IMAGE (f:real->real) s) =
    IMAGE (lift o f o drop) (IMAGE lift s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF; LIFT_DROP]; ALL_TAC] THEN
  ASM_SIMP_TAC[LEBESGUE_MEASURABLE_DIFFERENTIABLE_IMAGE; LE_REFL]);;

let BEAL_PROF_EXP_MEASURABLE_EMBEDDING = prove
 (`(!x y. exp x = exp y ==> x = y) /\
   exp real_measurable_on (:real) /\
   (!s. real_lebesgue_measurable s
        ==> real_lebesgue_measurable {x | exp x IN s}) /\
   (!s. real_lebesgue_measurable s
        ==> real_lebesgue_measurable (IMAGE exp s))`,
  REWRITE_TAC[REAL_EXP_INJ] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_IMP_REAL_MEASURABLE_ON; REAL_CONTINUOUS_ON_EXP];
    X_GEN_TAC `s:real->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `{x | exp x IN s} = IMAGE log (s INTER {r | &0 < r})`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE; LOG_EXP;
        REAL_EXP_POS_LT; EXP_LOG];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_PROF_MEASURABLE_DIFFERENTIABLE_IMAGE THEN
    ASM_SIMP_TAC[REAL_LEBESGUE_MEASURABLE_INTER; BEAL_PROF_MEASURABLE_IOI;
      real_differentiable_on; IN_INTER; IN_ELIM_THM] THEN
    ASM_SMT_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; HAS_REAL_DERIVATIVE_LOG];
    ASM_SMT_TAC[BEAL_PROF_MEASURABLE_DIFFERENTIABLE_IMAGE; real_differentiable_on;
      HAS_REAL_DERIVATIVE_ATREAL_WITHIN; HAS_REAL_DERIVATIVE_EXP]]);;

let BEAL_PROF_LOG_HAAR_AE_POS = prove
 (`beal_meas_ae beal_prof_log_haar (\r. &0 < r)`,
  REWRITE_TAC[BEAL_PROF_LOG_HAAR_AE; TAUT `~(p /\ ~p)`; EMPTY_GSPEC;
    REAL_NEGLIGIBLE_EMPTY]);;

(* points are null sets, and almost every r differs from x *)
let BEAL_PROF_LOG_HAAR_NULL_SINGLETON = prove
 (`!x. beal_meas_real beal_prof_log_haar {x} = &0 /\
       beal_meas_ae beal_prof_log_haar (\r. ~(r = x))`,
  GEN_TAC THEN SIMP_TAC[BEAL_MEAS_REAL_NEGLIGIBLE; REAL_NEGLIGIBLE_SING;
    BEAL_PROF_LOG_HAAR_AE] THEN
  ASM_SMT_TAC[REAL_NEGLIGIBLE_SUBSET; REAL_NEGLIGIBLE_SING]);;

(* ------------------------------------------------------------------------- *)
(* The measures of intervals.                                                *)
(* ------------------------------------------------------------------------- *)

(* Lebesgue measure as the measure with density 1 *)
let BEAL_PROF_LEBESGUE_MEASURE = prove
 (`!s. real_measurable s
       ==> beal_meas_finite (\x. &1) s /\
           beal_meas_real (\x. &1) s = real_measure s`,
  ASM_SMT_TAC[beal_meas_finite; beal_meas_real; beal_meas_integral_on;
    beal_meas_integrable_on; NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE;
    REAL_MEASURABLE; REAL_MEASURE_REAL_INTEGRAL]);;

(* the measure of a closed interval *)
let BEAL_PROF_LOG_HAAR_CLOSED_INTERVAL = prove
 (`!a b. &0 < a /\ &0 < b
         ==> beal_meas_finite beal_prof_log_haar (real_interval[a,b]) /\
             beal_meas_real beal_prof_log_haar (real_interval[a,b]) =
             max (log b - log a) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `a <= b` THENL
   [REWRITE_TAC[beal_meas_finite; beal_meas_real; beal_meas_integral_on;
                beal_meas_integrable_on; REAL_MUL_LID] THEN
    SUBGOAL_THEN
     `(beal_prof_log_haar has_real_integral (log b - log a))
      (real_interval[a,b])`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS; IN_REAL_INTERVAL;
       beal_prof_log_haar; HAS_REAL_DERIVATIVE_ATREAL_WITHIN;
       HAS_REAL_DERIVATIVE_LOG];
      ALL_TAC] THEN
    ASM_SMT_TAC[ETA_AX; REAL_INTEGRAL_UNIQUE; LOG_MONO_LE_IMP;
      NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE; beal_prof_log_haar; REAL_LE_INV_EQ;
      real_integrable_on];
    SUBGOAL_THEN `real_interval[a,b] = {}` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INTERVAL_EQ_EMPTY] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_MEAS_REAL_NEGLIGIBLE; REAL_NEGLIGIBLE_EMPTY; LOG_MONO_LT_IMP]]);;

(* a set between the open and the closed interval differs from the closed *)
(* interval by a null set *)
let BEAL_PROF_INTERVAL_SPIKE = prove
 (`!s a b. real_interval(a,b) SUBSET s /\ s SUBSET real_interval[a,b]
           ==> real_negligible
                ((s DIFF real_interval[a,b]) UNION
                 (real_interval[a,b] DIFF s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `{a:real,b}` THEN
  ASM_SMT_TAC[REAL_NEGLIGIBLE_FINITE; FINITE_INSERT; FINITE_EMPTY;
    IN_REAL_INTERVAL]);;

let BEAL_PROF_LOG_HAAR_ICO = prove
 (`!a b. &0 < a /\ &0 < b
         ==> beal_meas_finite beal_prof_log_haar {r | a <= r /\ r < b} /\
             beal_meas_real beal_prof_log_haar {r | a <= r /\ r < b} =
             max (log b - log a) (&0)`,
  ASM_SMT_TAC[BEAL_PROF_LOG_HAAR_CLOSED_INTERVAL; beal_meas_finite; beal_meas_real;
    BEAL_MEAS_INTEGRAL_SPIKE_SET; BEAL_PROF_INTERVAL_SPIKE; IN_REAL_INTERVAL]);;

let BEAL_PROF_LOG_HAAR_REAL_ICO = prove
 (`!a b. &0 < a /\ a <= b
         ==> beal_meas_real beal_prof_log_haar {r | a <= r /\ r < b} =
             log b - log a`,
  ASM_SMT_TAC[BEAL_PROF_LOG_HAAR_ICO; LOG_MONO_LE_IMP]);;

(* ------------------------------------------------------------------------- *)
(* Invariance under r |-> a * r and r |-> 1 / r.                             *)
(* ------------------------------------------------------------------------- *)

(* the density of the image of the logarithmic measure under r |-> a * r     *)
(* is its own density                                                        *)
let BEAL_PROF_LOG_HAAR_MAP_MUL = prove
 (`!a. &0 < a
       ==> beal_meas_map_mul a beal_prof_log_haar = beal_prof_log_haar`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_meas_map_mul; beal_prof_log_haar; FUN_EQ_THM] THEN
  X_GEN_TAC `r:real` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LZERO] THEN
  COND_CASES_TAC THEN REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_INV_MUL;
    REAL_INV_INV] THEN
  MATCH_MP_TAC(REAL_FIELD `&0 < a ==> (x * a) * inv a = x`) THEN
  ASM_REWRITE_TAC[]);;

(* the invariance under r |-> a * r for integrals over sets *)
let BEAL_PROF_LOG_HAAR_INTEGRAL_MUL_ON = prove
 (`!a s f.
        &0 < a
        ==> (beal_meas_integrable_on beal_prof_log_haar {r | a * r IN s}
               (\r. f (a * r)) <=>
             beal_meas_integrable_on beal_prof_log_haar s f) /\
            beal_meas_integral_on beal_prof_log_haar {r | a * r IN s}
               (\r. f (a * r)) =
            beal_meas_integral_on beal_prof_log_haar s f`,
  ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_MAP_MUL; BEAL_PROF_LOG_HAAR_MAP_MUL]);;

(* the invariance under r |-> 1 / r, through integrals over sets; for        *)
(* every s and f                                                             *)
let BEAL_PROF_LOG_HAAR_INV = prove
 (`!s f. (beal_meas_integrable_on beal_prof_log_haar {r | inv r IN s}
            (\r. f (inv r)) <=>
          beal_meas_integrable_on beal_prof_log_haar s f) /\
         beal_meas_integral_on beal_prof_log_haar {r | inv r IN s}
            (\r. f (inv r)) =
         beal_meas_integral_on beal_prof_log_haar s f`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_meas_integral_on; beal_meas_integrable_on] THEN
  MP_TAC(ISPECL
   [`inv:real->real`; `\x:real. --inv(x pow 2)`; `{r | &0 < r}`;
    `\r. if r IN s then (f:real->real) r * beal_prof_log_haar r else &0`]
    BEAL_PROF_LOG_HAAR_CHANGE_VAR_UNIV) THEN
  REWRITE_TAC[BEAL_PROF_MEASURABLE_IOI; IN_ELIM_THM; REAL_EQ_INV2] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; HAS_REAL_DERIVATIVE_INV_BASIC;
      IN_IMAGE; beal_prof_log_haar; REAL_INV_INV; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. if &0 < x
         then abs(--inv(x pow 2)) *
              (if inv x IN s then f (inv x) * beal_prof_log_haar (inv x)
               else &0)
         else &0) =
    (\x. if x IN {r | inv r IN s} then f (inv x) * beal_prof_log_haar x
         else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; beal_prof_log_haar;
                REAL_LT_INV_EQ; REAL_INV_INV] THEN
    X_GEN_TAC `x:real` THEN ASM_CASES_TAC `&0 < x` THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; COND_ID] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_MUL_RZERO; REAL_ABS_NEG; REAL_ABS_INV;
      REAL_ABS_POW; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV;
    REAL_INTEGRAL_RESTRICT_UNIV]);;

let BEAL_PROF_MUL_ME = prove
 (`!a. &0 < a
       ==> (!x y. a * x = a * y ==> x = y) /\
           (\r. a * r) real_measurable_on (:real) /\
           (!s. real_lebesgue_measurable s
                ==> real_lebesgue_measurable {r | a * r IN s}) /\
           (!s. real_lebesgue_measurable s
                ==> real_lebesgue_measurable (IMAGE (\r. a * r) s))`,
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[REAL_EQ_MUL_LCANCEL; REAL_LT_IMP_NZ];
    MATCH_MP_TAC CONTINUOUS_IMP_REAL_MEASURABLE_ON THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID];
    SUBGOAL_THEN `{r | a * r IN s} = IMAGE (\r. inv a * r) s`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `x:real` THEN EQ_TAC THENL
       [ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID];
        ASM_SMT_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID]];
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_PROF_MEASURABLE_DIFFERENTIABLE_IMAGE; REAL_DIFFERENTIABLE_ON_MUL;
      REAL_DIFFERENTIABLE_ON_CONST; REAL_DIFFERENTIABLE_ON_ID];
    ASM_SMT_TAC[BEAL_PROF_MEASURABLE_DIFFERENTIABLE_IMAGE; REAL_DIFFERENTIABLE_ON_MUL;
      REAL_DIFFERENTIABLE_ON_CONST; REAL_DIFFERENTIABLE_ON_ID]]);;

(* the integral of r |-> f (a * r) (for every f) *)
let BEAL_PROF_LOG_HAAR_INTEGRAL_MUL = prove
 (`!a f. &0 < a
         ==> beal_meas_integral_on beal_prof_log_haar (:real)
               (\r. f (a * r)) =
             beal_meas_integral_on beal_prof_log_haar (:real) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `(:real)`; `f:real->real`]
    BEAL_PROF_LOG_HAAR_INTEGRAL_MUL_ON) THEN
  ASM_SIMP_TAC[IN_UNIV; UNIV_GSPEC]);;

(* the integrability of r |-> f (a * r) (for every f) *)
let BEAL_PROF_LOG_HAAR_INTEGRABLE_MUL = prove
 (`!a f. &0 < a
         ==> (beal_meas_integrable_on beal_prof_log_haar (:real)
                (\r. f (a * r)) <=>
              beal_meas_integrable_on beal_prof_log_haar (:real) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:real`; `(:real)`; `f:real->real`]
    BEAL_PROF_LOG_HAAR_INTEGRAL_MUL_ON) THEN
  ASM_SIMP_TAC[IN_UNIV; UNIV_GSPEC]);;

(* ------------------------------------------------------------------------- *)
(* The integrals of 1 / r.                                                   *)
(* ------------------------------------------------------------------------- *)

(* on a set of positive reals the integral against the logarithmic measure *)
(* is the Lebesgue integral of f r / r *)
let BEAL_PROF_LOG_HAAR_INTEGRAL_POS = prove
 (`!s f. (!r. r IN s ==> &0 < r)
         ==> (beal_meas_integrable_on beal_prof_log_haar s f <=>
              beal_meas_integrable_on (\x. &1) s (\r. f r / r)) /\
             beal_meas_integral_on beal_prof_log_haar s f =
             beal_meas_integral_on (\x. &1) s (\r. f r / r)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_meas_integral_on; beal_meas_integrable_on;
              REAL_MUL_RID] THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
  ONCE_REWRITE_TAC[GSYM REAL_INTEGRAL_RESTRICT_UNIV] THEN
  ASM_SMT_TAC[FUN_EQ_THM; beal_prof_log_haar; real_div]);;

(* the integral of 1 / r over an open half line, by the inversion: it is *)
(* the Lebesgue measure of the interval (0,1/a) *)
let BEAL_PROF_LOG_HAAR_IOI_INV = prove
 (`!a. &0 < a
       ==> beal_meas_integrable_on beal_prof_log_haar {r | a < r} inv /\
           beal_meas_integral_on beal_prof_log_haar {r | a < r} inv = inv a`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`real_interval(&0,inv a)`; `\r:real. r`]
    BEAL_PROF_LOG_HAAR_INV) THEN
  REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN `{r | inv r IN real_interval(&0,inv a)} = {r | a < r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_REAL_INTERVAL; REAL_LT_INV_EQ] THEN
    ASM_SMT_TAC[REAL_LT_INV2];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`real_interval(&0,inv a)`; `\r:real. r`]
    BEAL_PROF_LOG_HAAR_INTEGRAL_POS) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ANTS_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_CONGR; IN_REAL_INTERVAL; REAL_DIV_REFL;
    beal_meas_finite; beal_meas_real; BEAL_PROF_LEBESGUE_MEASURE;
    REAL_MEASURABLE_REAL_INTERVAL; REAL_MEASURE_REAL_INTERVAL; REAL_LT_INV_EQ]);;

let BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_IOI_INV = prove
 (`!a. &0 < a
       ==> beal_meas_integrable_on beal_prof_log_haar {r | a < r} inv`,
  SIMP_TAC[BEAL_PROF_LOG_HAAR_IOI_INV]);;

let BEAL_PROF_LOG_HAAR_INTEGRAL_IOI_INV = prove
 (`!a. &0 < a
       ==> beal_meas_integral_on beal_prof_log_haar {r | a < r} inv = inv a`,
  SIMP_TAC[BEAL_PROF_LOG_HAAR_IOI_INV]);;

let BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV = prove
 (`!a. &0 < a
       ==> beal_meas_integrable_on beal_prof_log_haar {r | a <= r} inv`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_prof_log_haar`; `{r | a <= r}`; `{r | a < r}`;
                 `inv:real->real`] BEAL_MEAS_INTEGRAL_SPIKE_SET) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{a:real}` THEN
    ASM_SMT_TAC[REAL_NEGLIGIBLE_SING];
    ASM_SIMP_TAC[BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_IOI_INV]]);;

let BEAL_PROF_LOG_HAAR_INTEGRAL_ICC_INV = prove
 (`!a b. &0 < a /\ a <= b
         ==> beal_meas_integral_on beal_prof_log_haar (real_interval[a,b])
               inv =
             inv a - inv b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv b /\ inv b <= inv a` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_LE_INV2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`real_interval[inv b,inv a]`; `\r:real. r`]
    BEAL_PROF_LOG_HAAR_INV) THEN
  REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN
   `{r | inv r IN real_interval[inv b,inv a]} = real_interval[a,b]`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    ASM_SMT_TAC[REAL_LE_INV2; REAL_INV_INV];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_PROF_LOG_HAAR_INTEGRAL_POS; IN_REAL_INTERVAL;
    BEAL_MEAS_INTEGRAL_CONGR; REAL_DIV_REFL; beal_meas_real;
    BEAL_PROF_LEBESGUE_MEASURE; REAL_MEASURABLE_REAL_INTERVAL;
    REAL_MEASURE_REAL_INTERVAL]);;

type_invention_error := false;;
