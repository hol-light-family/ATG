(* ========================================================================= *)
(* The Bose distribution zoom F b of a function F with the regularity Radial *)
(* (Beal/beal_bose_regular.ml): its additivity in F                          *)
(* (BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_SUM, _ZOOM_ADD), its behaviour under       *)
(* b |-> b * t (_ZOOM_MUL), the finiteness of its tails (_ZOOM_TAIL), the    *)
(* integral of the hinge functions (the layer cake formula: _HINGE_EQ,       *)
(* _INTEGRAL_HINGE), the measure nu in the negative log frequency coordinate *)
(* (_ZOOM_EQ, _NU_IOC, _NU_REAL, _NU_LE), and zoom F b <= beal_prof_log_haar *)
(* (_ZOOM_LE).                                                               *)
(*                                                                           *)
(* The comments write F for the function variable ff, and                    *)
(*   F is Radial      beal_lm_bose_impl_radial ff                            *)
(*   deriv F          real_derivative ff                                     *)
(*   cdf F            beal_bose_cdf ff; its measure is the density           *)
(*                    beal_stieltjes_measure (beal_bose_cdf ff)              *)
(*   zoom F b         beal_bose_zoom ff b, a density                         *)
(*   nu F b           beal_lm_bose_impl_radial_nu ff b, a density (defined   *)
(*                    here)                                                  *)
(*                                                                           *)
(* Encoding (Beal/beal_lib_meas.ml, Beal/beal_bose.ml,                       *)
(* Beal/beal_bose_support_stieltjes.ml).                                     *)
(* - Under beal_lm_bose_impl_radial ff the function ff is differentiable     *)
(*   everywhere, and real_derivative ff is beal_stieltjes_deriv ff there     *)
(*   (BEAL_BOSE_MEASURE_DERIV_EQ).                                           *)
(* - That the measure of a set s for mu is the nonnegative part of a real    *)
(*   number c is beal_meas_finite mu s /\ beal_meas_real mu s = max c (&0)   *)
(*   (the convention of Beal/beal_profile_log_haar.ml); the intervals are    *)
(*   written out: {r | x < r /\ r <= y}, {r | r <= x}, {x | r <= x}; that    *)
(*   the measure of s is finite is beal_meas_finite mu s; for almost all x   *)
(*   for mu is beal_meas_ae.                                                 *)
(* - Equalities of measures are beal_meas_eq, sums of measures are pointwise *)
(*   sums of densities, the image of a measure under r |-> t * r is          *)
(*   beal_meas_map_mul t, the order of measures is beal_meas_le, Lebesgue    *)
(*   measure is \r. &1.                                                      *)
(* - nu F b is the image of the measure of cdf F under x |-> log (x / b),    *)
(*   written out as a density (the logarithm is that of the absolute value,  *)
(*   so both half lines contribute): with rho the density of the measure of  *)
(*   cdf F,                                                                  *)
(*   \y. (rho (abs b * exp y) + rho (--(abs b * exp y))) * abs b * exp y.    *)
(*   The image of a density rho under x |-> exp (-x) is                      *)
(*   \r. if &0 < r then rho (--log r) / r else &0 (support file).            *)
(* - In BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_SUM the sum runs over a finite set     *)
(*   s:J->bool of any type; beal_lm_bose_impl_radial (gg i) is asked for     *)
(*   i IN s only.                                                            *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_MUL holds for every ff as an equality of  *)
(*   functions (the density of zoom is an explicit function of the density   *)
(*   of the measure of cdf F); beal_meas_eq follows from it by               *)
(*   BEAL_MEAS_EQ_REFL. BEAL_LM_BOSE_IMPL_RADIAL_NEG_EXP_EQ is an equality   *)
(*   of functions too.                                                       *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_CDF_DENSITY: for a Radial function the measure *)
(*   of cdf F has a density; it is the main analytic step of the file.       *)
(*   BEAL_LM_BOSE_IMPL_RADIAL_NU_MEAS: nu F b is a measure, for every ff and *)
(*   b.                                                                      *)
(* Inputs: Beal/beal_bose.ml (with it the support file of the Stieltjes      *)
(* measures and Beal/beal_profile_log_haar.ml), Beal/beal_bose_regular.ml;   *)
(* the layer cake formula is BEAL_STIELTJES_LAYER_CAKE of the support file.  *)
(* Proofs.                                                                   *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_CDF_EQ: the infimum of the values to the right *)
(*   of x of a continuous nondecreasing function is its value at x           *)
(*   (REAL_INF_UNIQUE).                                                      *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_CDF_DENSITY:                                   *)
(*   BEAL_BOSE_MEASURE_DERIV_DENSITY_EXISTS.                                 *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_SUM: the densities of the measures of     *)
(*   cdf F and of the summands are compared by BEAL_STIELTJES_DENSITY_SUM,   *)
(*   _UNIQUE and the comparison is carried through x |-> b / x on null sets  *)
(*   (BEAL_BOSE_MEASURE_ZOOM_CONGR); _ZOOM_ADD, the theorem for two          *)
(*   summands, is its instance at the set of the two truth values.           *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_TAIL: the preimage of the half line from  *)
(*   r on under x |-> b / x is the interval (0, b / r], so                   *)
(*   BEAL_LM_BOSE_IMPL_RADIAL_IOC_EQ applies (no argument almost             *)
(*   everywhere).                                                            *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_HINGE_INT: domination by a multiple of the     *)
(*   indicator of the interval (0, a].                                       *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_EQ: the two densities differ only where   *)
(*   the density of the measure of cdf F is nonzero at a nonpositive point,  *)
(*   a null set by BEAL_LM_BOSE_IMPL_RADIAL_POS.                             *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_NU_IOC: BEAL_STIELTJES_MAP_LOG, then the       *)
(*   preimage is equal to the interval (b exp x, b exp y] almost everywhere  *)
(*   for the measure of cdf F.                                               *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_NU_LE: nu F b and the density below Lebesgue   *)
(*   measure that BEAL_STIELTJES_DENSITY_LIPSCHITZ gives for                 *)
(*   x |-> deriv F (b exp x) are densities of the same Stieltjes function,   *)
(*   hence equal as measures.                                                *)
(* - BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_LE: BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_EQ,     *)
(*   _NU_LE and the image of a null set under x |-> exp (-x).                *)
(* The proofs use, of the support file Beal/beal_bose_support_stieltjes.ml,  *)
(* BEAL_STIELTJES_MEASURE, _MEASURE_MEAS, _DENSITY_LIPSCHITZ,                *)
(* _DENSITY_UNIQUE, _DENSITY_SUM, _DENSITY_ADD, _MEASURE_IIC, _LAYER_CAKE,   *)
(* _MAP_INV, _MAP_LOG (not _MAP_NEG_EXP; and _EXT_OF_IOC only through        *)
(* _DENSITY_UNIQUE), and of Beal/beal_profile_log_haar.ml                    *)
(* BEAL_PROF_LOG_HAAR_MAP_EXP, BEAL_PROF_EXP_MEASURABLE_EMBEDDING, the       *)
(* typing statements (BEAL_PROF_LOG_HAAR_MEAS, BEAL_PROF_MEASURABLE_ICI,     *)
(* _IOC).                                                                    *)
(* Fifteen support lemmas BEAL_BOSE_MEASURE_... (the section before the      *)
(* statements, and BEAL_BOSE_MEASURE_CDF_FUN); of general use:               *)
(* BEAL_BOSE_MEASURE_NEGLIGIBLE_DIFFERENTIABLE_IMAGE, _NEGLIGIBLE_INV,       *)
(* _AE_SETS, _MEASURABLE_LOG, _MEASURABLE_EXP_SCALE, _LOG_DENSITY,           *)
(* _LOG_DENSITY_SETS.                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 37 of the 38 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose.ml";;
needs "Beal/beal_bose_regular.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Support lemmas (names BEAL_BOSE_MEASURE_...).                             *)
(* ------------------------------------------------------------------------- *)

(* under Radial, beal_stieltjes_deriv is real_derivative, as functions       *)
let BEAL_BOSE_MEASURE_DERIV_EQ = prove
 (`!ff. beal_lm_bose_impl_radial ff
        ==> beal_stieltjes_deriv ff = real_derivative ff`,
  ASM_SMT_TAC[FUN_EQ_THM; beal_stieltjes_deriv; BEAL_LM_BOSE_IMPL_RADIAL_DIFF]);;

(* deriv F (exp u) tends to 0 as u tends to minus infinity                   *)
let BEAL_BOSE_MEASURE_DERIV_EXP_LIMIT = prove
 (`!ff. beal_lm_bose_impl_radial ff
        ==> ((\u. real_derivative ff (exp u)) ---> &0) at_neginfinity`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REALLIM_AT_NEGINFINITY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_RADIAL_CONT_DERIV) THEN
  REWRITE_TAC[real_continuous_on; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPECL [`&0`; `e:real`]) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_DERIV_ZERO; REAL_LE_REFL;
    REAL_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `log(d / &2)` THEN X_GEN_TAC `u:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPECL [`u:real`; `log(d / &2)`] REAL_EXP_MONO_LE) THEN
  ASM_SMT_TAC[EXP_LOG; REAL_EXP_POS_LT]);;

(* the derivative of a finite sum of Radial functions                        *)
let BEAL_BOSE_MEASURE_DERIV_SUM = prove
 (`!ff (gg:J->real->real) s.
        beal_lm_bose_impl_radial ff /\ FINITE s /\
        (!i. i IN s ==> beal_lm_bose_impl_radial (gg i)) /\
        (!x. ff x = sum s (\i. gg i x))
        ==> !x. real_derivative ff x = sum s (\i. real_derivative (gg i) x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
  MAP_EVERY EXISTS_TAC [`ff:real->real`; `x:real`] THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_HAS_DERIV] THEN
  SUBGOAL_THEN `ff = \x. sum s (\i. (gg:J->real->real) i x)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_SUM; BEAL_LM_BOSE_IMPL_RADIAL_HAS_DERIV]);;

(* composition of a measurable function with log on the positive reals       *)
(* (log is a diffeomorphism there: preimages are images under exp)           *)
let BEAL_BOSE_MEASURE_MEASURABLE_LOG = prove
 (`!sg. sg real_measurable_on (:real)
        ==> (\t. if &0 < t then sg (log t) else &0) real_measurable_on (:real)`,
  GEN_TAC THEN REWRITE_TAC[REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_LT] THEN
  DISCH_TAC THEN X_GEN_TAC `a:real` THEN
  SUBGOAL_THEN
   `{t | (if &0 < t then sg (log t) else &0) < a} =
    IMAGE exp {u | sg u < a} UNION {t | ~(&0 < t) /\ &0 < a}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; EXP_LOG; LOG_EXP;
      REAL_EXP_POS_LT];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_UNION THEN CONJ_TAC THENL
   [MATCH_MP_TAC(el 3 (CONJUNCTS BEAL_PROF_EXP_MEASURABLE_EMBEDDING)) THEN
    ASM_REWRITE_TAC[];
    ASM_CASES_TAC `&0 < a` THEN
    ASM_SIMP_TAC[EMPTY_GSPEC; REAL_LEBESGUE_MEASURABLE_EMPTY; REAL_NOT_LT;
      REAL_LEBESGUE_MEASURABLE_CLOSED; REAL_CLOSED_HALFSPACE_LE]]);;

(* the image of a measure with density sg under exp, as a density: it is a   *)
(* measure, and its values on sets are those of sg on the preimages          *)
let BEAL_BOSE_MEASURE_LOG_DENSITY = prove
 (`!sg. beal_meas sg
        ==> beal_meas (\t. (if &0 < t then sg (log t) else &0) *
                           beal_prof_log_haar t)`,
  GEN_TAC THEN MP_TAC BEAL_PROF_LOG_HAAR_MEAS THEN
  REWRITE_TAC[beal_meas] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[REAL_MEASURABLE_ON_MUL; BEAL_BOSE_MEASURE_MEASURABLE_LOG];
    ASM_SMT_TAC[REAL_LE_MUL]]);;

let BEAL_BOSE_MEASURE_LOG_DENSITY_SETS = prove
 (`!sg s.
     (beal_meas_finite (\t. (if &0 < t then sg (log t) else &0) *
                            beal_prof_log_haar t) s <=>
      beal_meas_finite sg {x | exp x IN s}) /\
     beal_meas_real (\t. (if &0 < t then sg (log t) else &0) *
                         beal_prof_log_haar t) s =
     beal_meas_real sg {x | exp x IN s}`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real->bool`;
                 `\t. if &0 < t then (sg:real->real) (log t) else &0`]
    BEAL_PROF_LOG_HAAR_MAP_EXP) THEN
  REWRITE_TAC[beal_meas_finite; beal_meas_real; beal_meas_integral_on;
              beal_meas_integrable_on; REAL_EXP_POS_LT; LOG_EXP;
              REAL_MUL_LID; REAL_MUL_RID] THEN
  SIMP_TAC[]);;

(* the main analytic step: deriv F has a Stieltjes density. x |-> deriv F    *)
(* (exp x) has increments between 0 and those of the identity, so it has a   *)
(* density sg (BEAL_STIELTJES_DENSITY_LIPSCHITZ); the density of deriv F is  *)
(* the image of sg under exp. Intervals to the left of 0 are null, and an    *)
(* interval that contains 0 is the image of a half line                      *)
(* (BEAL_STIELTJES_MEASURE_IIC with the limit 0 at minus infinity).          *)
let BEAL_BOSE_MEASURE_DERIV_DENSITY_EXISTS = prove
 (`!ff. beal_lm_bose_impl_radial ff
        ==> ?rho. beal_stieltjes_density (real_derivative ff) rho`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\u. real_derivative ff (exp u)`
    BEAL_STIELTJES_DENSITY_LIPSCHITZ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_SUB_LE; BEAL_LM_BOSE_IMPL_RADIAL_MONO_DERIV; REAL_EXP_MONO_LE;
     BEAL_LM_BOSE_IMPL_RADIAL_BOUND];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:real->real` (ASSUME_TAC o CONJUNCT1)) THEN
  EXISTS_TAC
   `\t. (if &0 < t then (sg:real->real) (log t) else &0) *
        beal_prof_log_haar t` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[beal_stieltjes_density]) THEN
  ASM_SIMP_TAC[beal_stieltjes_density; BEAL_BOSE_MEASURE_LOG_DENSITY] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_BOSE_MEASURE_LOG_DENSITY_SETS; IN_ELIM_THM] THEN
  ASM_CASES_TAC `&0 < x` THENL
   [SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `{u | x < exp u /\ exp u <= y} = {u | log x < u /\ u <= log y}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_EXP_MONO_LT; REAL_EXP_MONO_LE;
       EXP_LOG];
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MONO_LE_IMP; EXP_LOG];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 < y` THENL
   [SUBGOAL_THEN `{u | x < exp u /\ exp u <= y} = {u | u <= log y}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_EXP_MONO_LE; EXP_LOG;
       REAL_EXP_POS_LT];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\u. real_derivative ff (exp u)`; `sg:real->real`;
                   `&0`; `log y`] BEAL_STIELTJES_MEASURE_IIC) THEN
    ASM_SMT_TAC[BEAL_BOSE_MEASURE_DERIV_EXP_LIMIT; EXP_LOG;
      BEAL_LM_BOSE_IMPL_RADIAL_DERIV_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `{u | x < exp u /\ exp u <= y} = {}` SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_MEAS_REAL_NEGLIGIBLE; REAL_NEGLIGIBLE_EMPTY;
    BEAL_LM_BOSE_IMPL_RADIAL_DERIV_ZERO]);;

(* the image of a null set under a differentiable function is a null set     *)
(* (the real form of NEGLIGIBLE_DIFFERENTIABLE_IMAGE_NEGLIGIBLE)             *)
let BEAL_BOSE_MEASURE_NEGLIGIBLE_DIFFERENTIABLE_IMAGE = prove
 (`!f s. f real_differentiable_on s /\ real_negligible s
         ==> real_negligible (IMAGE f s)`,
  REWRITE_TAC[real_negligible; REAL_DIFFERENTIABLE_ON] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE lift (IMAGE (f:real->real) s) =
    IMAGE (lift o f o drop) (IMAGE lift s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o; o_DEF; LIFT_DROP]; ALL_TAC] THEN
  ASM_SIMP_TAC[NEGLIGIBLE_DIFFERENTIABLE_IMAGE_NEGLIGIBLE; LE_REFL]);;

(* the preimage of a null set under r |-> c / r is a null set                *)
let BEAL_BOSE_MEASURE_NEGLIGIBLE_INV = prove
 (`!c n. ~(c = &0) /\ real_negligible n
         ==> real_negligible {r | c / r IN n}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `IMAGE (\x. c / x) (n DIFF {&0}) UNION {&0}` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_NEGLIGIBLE_UNION_EQ; REAL_NEGLIGIBLE_SING] THEN
    MATCH_MP_TAC BEAL_BOSE_MEASURE_NEGLIGIBLE_DIFFERENTIABLE_IMAGE THEN
    ASM_SIMP_TAC[REAL_NEGLIGIBLE_DIFF; real_differentiable_on; IN_DIFF; IN_SING] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    EXISTS_TAC `--(c / x pow 2)` THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REAL_DIFF_TAC THEN ASM_SMT_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE; IN_DIFF; IN_SING] THEN
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    ASM_CASES_TAC `r = &0` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `c / r` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(c = &0)` THEN UNDISCH_TAC `~(r = &0)` THEN
    CONV_TAC REAL_FIELD]);;

(* congruence of zoom: a density equal almost everywhere to the density of   *)
(* the measure of cdf F gives the same zoom                                  *)
let BEAL_BOSE_MEASURE_ZOOM_CONGR = prove
 (`!ff b nu.
        &0 < b /\
        beal_meas_eq (beal_stieltjes_measure (beal_bose_cdf ff)) nu
        ==> beal_meas_eq (beal_bose_zoom ff b) (\r. nu (b / r) * b / r pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_bose_zoom; beal_meas_eq] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  ASM_SMT_TAC[BEAL_BOSE_MEASURE_NEGLIGIBLE_INV]);;

(* two sets that agree almost everywhere for a measure have the same measure *)
let BEAL_BOSE_MEASURE_AE_SETS = prove
 (`!rho s t.
        beal_meas_ae rho (\r. r IN s <=> r IN t)
        ==> (beal_meas_finite rho s <=> beal_meas_finite rho t) /\
            beal_meas_real rho s = beal_meas_real rho t`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rho:real->real`; `(:real)`;
                 `\r:real. if r IN s then &1 else &0`;
                 `\r:real. if r IN t then &1 else &0`]
    BEAL_MEAS_INTEGRAL_CONGR_AE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAS_AE_MONO];
    REWRITE_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV; beal_meas_finite;
                beal_meas_real]]);;

(* the hinge functions are measurable                                        *)
let BEAL_BOSE_MEASURE_HINGE_MEASURABLE = prove
 (`!a. (\x. max (a - x) (&0)) real_measurable_on (:real)`,
  ASM_SIMP_TAC[CONTINUOUS_IMP_REAL_MEASURABLE_ON; REAL_CONTINUOUS_ON_MAX;
    REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_SUB; REAL_CONTINUOUS_ON_ID]);;

(* composition of a measurable function with y |-> c * exp y                 *)
let BEAL_BOSE_MEASURE_MEASURABLE_EXP_SCALE = prove
 (`!rho c. rho real_measurable_on (:real)
           ==> (\y. rho (c * exp y)) real_measurable_on (:real)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x. (rho:real->real) (c * x)) real_measurable_on (:real)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`inv c`; `rho:real->real`]
      BEAL_MEAS_MEASURABLE_ON_SCALING) THEN
    ASM_SMT_TAC[real_div; REAL_INV_INV; FUN_EQ_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_LT;
    BEAL_PROF_EXP_MEASURABLE_EMBEDDING]);;

(* x |-> exp (-x) is differentiable on every set                             *)
let BEAL_BOSE_MEASURE_NEG_EXP_DIFFERENTIABLE = prove
 (`!s. (\x. exp(--x)) real_differentiable_on s`,
  GEN_TAC THEN REWRITE_TAC[real_differentiable_on] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  EXISTS_TAC `--(exp(--x))` THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  REAL_DIFF_TAC THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The measure of cdf F for a Radial function.                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_RADIAL_CDF_EQ = prove
 (`!ff x. beal_lm_bose_impl_radial ff ==> beal_bose_cdf ff x = real_derivative ff x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_MEASURE_DERIV_EQ) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_RADIAL_MONO_DERIV) THEN
  ASM_REWRITE_TAC[beal_bose_cdf] THEN
  MATCH_MP_TAC REAL_INF_UNIQUE THEN
  REWRITE_TAC[FORALL_IN_GSPEC; EXISTS_IN_GSPEC] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `c:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_RADIAL_CONT_DERIV) THEN
  REWRITE_TAC[real_continuous_on; IN_UNIV] THEN
  DISCH_THEN(MP_TAC o SPECL [`x:real`; `c - real_derivative ff x`]) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `x + d / &2` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x + d / &2`) THEN
  ASM_REAL_ARITH_TAC);;

(* cdf F is deriv F, as functions                                            *)
let BEAL_BOSE_MEASURE_CDF_FUN = prove
 (`!ff. beal_lm_bose_impl_radial ff
        ==> beal_bose_cdf ff = real_derivative ff`,
  SIMP_TAC[FUN_EQ_THM; BEAL_LM_BOSE_IMPL_RADIAL_CDF_EQ]);;

(* the measure of cdf F has a density                                        *)
let BEAL_LM_BOSE_IMPL_RADIAL_CDF_DENSITY = prove
 (`!ff. beal_lm_bose_impl_radial ff
        ==> beal_stieltjes_density (beal_bose_cdf ff)
              (beal_stieltjes_measure (beal_bose_cdf ff))`,
  ASM_SMT_TAC[BEAL_STIELTJES_MEASURE; BEAL_BOSE_MEASURE_CDF_FUN;
    BEAL_BOSE_MEASURE_DERIV_DENSITY_EXISTS]);;

let BEAL_LM_BOSE_IMPL_RADIAL_IOC_EQ = prove
 (`!ff x y.
        beal_lm_bose_impl_radial ff
        ==> beal_meas_finite (beal_stieltjes_measure (beal_bose_cdf ff))
              {r | x < r /\ r <= y} /\
            beal_meas_real (beal_stieltjes_measure (beal_bose_cdf ff))
              {r | x < r /\ r <= y} =
            max (real_derivative ff y - real_derivative ff x) (&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `x <= y \/ y < x`) THENL
   [ASM_SMT_TAC[beal_stieltjes_density; BEAL_LM_BOSE_IMPL_RADIAL_CDF_DENSITY;
     BEAL_LM_BOSE_IMPL_RADIAL_CDF_EQ; BEAL_LM_BOSE_IMPL_RADIAL_MONO_DERIV];
    SUBGOAL_THEN `{r | x < r /\ r <= y} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SIMP_TAC[BEAL_MEAS_REAL_NEGLIGIBLE; REAL_NEGLIGIBLE_EMPTY] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`y:real`; `x:real`] o
      MATCH_MP BEAL_LM_BOSE_IMPL_RADIAL_MONO_DERIV) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC]);;

let BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_SUM = prove
 (`!ff (gg:J->real->real) s b.
        beal_lm_bose_impl_radial ff /\ FINITE s /\
        (!i. i IN s ==> beal_lm_bose_impl_radial (gg i)) /\
        (!x. ff x = sum s (\i. gg i x))
        ==> beal_meas_eq (beal_bose_zoom ff b)
                         (\r. sum s (\i. beal_bose_zoom (gg i) b r))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `&0 < b` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BEAL_BOSE_ZOOM_NONPOS; SUM_0; BEAL_MEAS_EQ_REFL]] THEN
  MP_TAC(ISPECL
   [`ff:real->real`; `b:real`;
    `\x. sum s (\i:J. beal_stieltjes_measure (beal_bose_cdf (gg i)) x)`]
    BEAL_BOSE_MEASURE_ZOOM_CONGR) THEN
  ASM_REWRITE_TAC[beal_bose_zoom; SUM_RMUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC BEAL_STIELTJES_DENSITY_UNIQUE THEN
  EXISTS_TAC `beal_bose_cdf ff` THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_CDF_DENSITY] THEN
  SUBGOAL_THEN
   `beal_bose_cdf ff = \x. sum s (\i:J. beal_bose_cdf (gg i) x)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RADIAL_CDF_EQ; BEAL_BOSE_MEASURE_DERIV_SUM;
     SUM_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_STIELTJES_DENSITY_SUM THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_CDF_DENSITY; ETA_AX]);;

let BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_ADD = prove
 (`!ff gg hh b.
        beal_lm_bose_impl_radial ff /\ beal_lm_bose_impl_radial gg /\
        beal_lm_bose_impl_radial hh /\ (!x. ff x = gg x + hh x)
        ==> beal_meas_eq (beal_bose_zoom ff b)
                         (\r. beal_bose_zoom gg b r + beal_bose_zoom hh b r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ff:real->real`; `\c:bool. if c then (gg:real->real) else hh`;
    `{T,F}`; `b:real`] BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_SUM) THEN
  ASM_SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; IN_INSERT;
    NOT_IN_EMPTY; REAL_ADD_RID]);;

(* zoom F (b * t), for every F; an equality of functions *)
let BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_MUL = prove
 (`!ff b t. &0 < t
            ==> beal_bose_zoom ff (b * t) =
                beal_meas_map_mul t (beal_bose_zoom ff b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_bose_zoom; beal_meas_map_mul; FUN_EQ_THM] THEN
  X_GEN_TAC `r:real` THEN
  SUBGOAL_THEN `&0 < b * t <=> &0 < b` SUBST1_TAC THENL
   [MP_TAC(SPECL [`&0`; `b:real`; `t:real`] REAL_LT_RMUL_EQ) THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_INV_MUL;
    REAL_INV_INV; REAL_POW_MUL; REAL_INV_POW] THEN
  SUBGOAL_THEN `(b * t) * inv r = b * inv r * t` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC
   `g = beal_stieltjes_measure (beal_bose_cdf ff) (b * inv r * t)` THEN
  UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD);;

let BEAL_LM_BOSE_IMPL_RADIAL_IIC_EQ = prove
 (`!ff x.
        beal_lm_bose_impl_radial ff
        ==> beal_meas_finite (beal_stieltjes_measure (beal_bose_cdf ff))
              {r | r <= x} /\
            beal_meas_real (beal_stieltjes_measure (beal_bose_cdf ff))
              {r | r <= x} =
            max (real_derivative ff x) (&0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`beal_bose_cdf ff`;
                 `beal_stieltjes_measure (beal_bose_cdf ff)`; `&0`; `x:real`]
    BEAL_STIELTJES_MEASURE_IIC) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_CDF_DENSITY;
               BEAL_LM_BOSE_IMPL_RADIAL_CDF_EQ; REAL_SUB_RZERO] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REALLIM_AT_NEGINFINITY; BEAL_LM_BOSE_IMPL_RADIAL_CDF_EQ;
      BEAL_LM_BOSE_IMPL_RADIAL_DERIV_ZERO];
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RADIAL_DERIV_NONNEG]]);;

let BEAL_LM_BOSE_IMPL_RADIAL_POS = prove
 (`!ff. beal_lm_bose_impl_radial ff
        ==> beal_meas_ae (beal_stieltjes_measure (beal_bose_cdf ff))
              (\x. &0 < x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ff:real->real`; `&0`] BEAL_LM_BOSE_IMPL_RADIAL_IIC_EQ) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_DERIV_ZERO; REAL_LE_REFL;
    REAL_ARITH `max (&0) (&0) = &0`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_stieltjes_measure (beal_bose_cdf ff)`;
                 `{r:real | r <= &0}`] BEAL_MEAS_REAL_EQ_0) THEN
  ASM_REWRITE_TAC[BEAL_STIELTJES_MEASURE_MEAS; IN_ELIM_THM; REAL_NOT_LE]);;

let BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_TAIL = prove
 (`!ff b r. beal_lm_bose_impl_radial ff /\ &0 < r
            ==> beal_meas_finite (beal_bose_zoom ff b) {x | r <= x}`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `&0 < b` THENL
   [ALL_TAC;
    ASM_SMT_TAC[BEAL_BOSE_ZOOM_NONPOS; beal_meas_finite; beal_meas_integrable_on;
      ABSOLUTELY_REAL_INTEGRABLE_0]] THEN
  MP_TAC(ISPECL [`beal_stieltjes_measure (beal_bose_cdf ff)`; `b:real`;
                 `{x:real | r <= x}`; `\r:real. &1`]
    BEAL_STIELTJES_MAP_INV) THEN
  ASM_REWRITE_TAC[BEAL_STIELTJES_MEASURE_MEAS; BEAL_PROF_MEASURABLE_ICI] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[beal_meas_finite; beal_bose_zoom] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `{x | b / x IN {x | r <= x}} = {x | &0 < x /\ x <= b / r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_SMT_TAC[REAL_LE_RDIV_EQ;
     REAL_NOT_LE; real_div; REAL_LE_MUL; REAL_LT_IMP_LE; REAL_INV_NEG;
     REAL_LE_INV_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM beal_meas_finite; BEAL_LM_BOSE_IMPL_RADIAL_IOC_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The hinge functions.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_BOSE_IMPL_RADIAL_HINGE_INT = prove
 (`!ff a. beal_lm_bose_impl_radial ff
          ==> beal_meas_integrable_on
                (beal_stieltjes_measure (beal_bose_cdf ff)) (:real)
                (\x. max (a - x) (&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_BOUND THEN
  EXISTS_TAC `\r. if r IN {r | &0 < r /\ r <= a} then a else &0` THEN
  REWRITE_TAC[BEAL_STIELTJES_MEASURE_MEAS; REAL_LEBESGUE_MEASURABLE_UNIV;
              IN_UNIV; BEAL_BOSE_MEASURE_HINGE_MEASURABLE] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV; BEAL_MEAS_INTEGRABLE_CONST;
      BEAL_LM_BOSE_IMPL_RADIAL_IOC_EQ];
    ASM_SMT_TAC[BEAL_MEAS_AE_MONO; BEAL_LM_BOSE_IMPL_RADIAL_POS]]);;

(* The layer cake formula *)
let BEAL_LM_BOSE_IMPL_RADIAL_HINGE_EQ = prove
 (`!ff a. beal_lm_bose_impl_radial ff
          ==> beal_meas_integral_on
                (beal_stieltjes_measure (beal_bose_cdf ff)) (:real)
                (\x. max (a - x) (&0)) = ff a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_stieltjes_measure (beal_bose_cdf ff)`;
                 `\x. max (a - x) (&0)`; `max a (&0)`]
    BEAL_STIELTJES_LAYER_CAKE) THEN
  ASM_SIMP_TAC[BEAL_STIELTJES_MEASURE_MEAS; BEAL_BOSE_MEASURE_HINGE_MEASURABLE;
               BEAL_LM_BOSE_IMPL_RADIAL_HINGE_INT] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAS_AE_MONO;
      BEAL_LM_BOSE_IMPL_RADIAL_POS];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS `real_integral {t | &0 < t /\ t <= max a (&0)} (\t.
    real_derivative ff (a - t))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `t:real` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `{x | t <= max (a - x) (&0)} = {x | x <= a - t}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RADIAL_IIC_EQ;
      BEAL_LM_BOSE_IMPL_RADIAL_DERIV_NONNEG];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE_SET THEN
  EXISTS_TAC `real_interval[&0,max a (&0)]` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_UNION; IN_DIFF;
                IN_REAL_INTERVAL; IN_ELIM_THM; IN_SING] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. --(ff (a - t))`; `\t. real_derivative ff (a - t)`;
                 `&0`; `max a (&0)`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN
     `((\t. --(ff (a - t))) has_real_derivative
       --(real_derivative ff (a - t) * -- &1)) (atreal t)`
    MP_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] REAL_DIFF_CHAIN_ATREAL) THEN
      ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_HAS_DERIV] THEN
      REAL_DIFF_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `--(x * -- &1) = x`]];
    ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_RADIAL_NONPOS]]);;

let BEAL_LM_BOSE_IMPL_RADIAL_HINGE_ID = prove
 (`!a b s x. &0 < s / b
             ==> max (a - s / (b / x)) (&0) =
                 (s / b) * max (a / (s / b) - x) (&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s / (b / x) = (s / b) * x` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `c = s / b` THEN
  SUBGOAL_THEN `a - c * x = c * (a / c - x)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < c` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SMT_TAC[real_max; REAL_LE_LMUL_EQ; REAL_MUL_RZERO]);;

let BEAL_LM_BOSE_IMPL_RADIAL_INTEGRABLE_HINGE = prove
 (`!ff a b s.
        beal_lm_bose_impl_radial ff /\ &0 < s
        ==> beal_meas_integrable_on (beal_bose_zoom ff b) (:real)
              (\r. max (a - s / r) (&0))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `&0 < b` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BEAL_BOSE_ZOOM_NONPOS; beal_meas_integrable_on; REAL_MUL_RZERO;
      ABSOLUTELY_REAL_INTEGRABLE_0]] THEN
  MP_TAC(ISPECL [`beal_stieltjes_measure (beal_bose_cdf ff)`; `b:real`;
                 `(:real)`; `\r. max (a - s / r) (&0)`]
    BEAL_STIELTJES_MAP_INV) THEN
  ASM_SIMP_TAC[BEAL_STIELTJES_MEASURE_MEAS; REAL_LEBESGUE_MEASURABLE_UNIV; IN_UNIV;
    UNIV_GSPEC; beal_bose_zoom; BEAL_LM_BOSE_IMPL_RADIAL_HINGE_ID; REAL_LT_DIV;
    BEAL_MEAS_INTEGRABLE_CMUL; BEAL_LM_BOSE_IMPL_RADIAL_HINGE_INT]);;

let BEAL_LM_BOSE_IMPL_RADIAL_INTEGRAL_HINGE = prove
 (`!ff a b s.
        beal_lm_bose_impl_radial ff /\ &0 < b /\ &0 < s
        ==> beal_meas_integral_on (beal_bose_zoom ff b) (:real)
              (\r. max (a - s / r) (&0)) =
            (s / b) * ff (a / (s / b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_stieltjes_measure (beal_bose_cdf ff)`; `b:real`;
                 `(:real)`; `\r. max (a - s / r) (&0)`]
    BEAL_STIELTJES_MAP_INV) THEN
  ASM_SIMP_TAC[BEAL_STIELTJES_MEASURE_MEAS; REAL_LEBESGUE_MEASURABLE_UNIV; IN_UNIV;
    UNIV_GSPEC; beal_bose_zoom; BEAL_LM_BOSE_IMPL_RADIAL_HINGE_ID; REAL_LT_DIV;
    BEAL_MEAS_INTEGRAL_CMUL; BEAL_LM_BOSE_IMPL_RADIAL_HINGE_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The measure in the negative log frequency coordinate.                     *)
(* ------------------------------------------------------------------------- *)

(* nu F b: the image of the measure of cdf F under x |-> log (x / b) (for    *)
(* positive b), as a density                                                 *)
let beal_lm_bose_impl_radial_nu = new_definition
 `beal_lm_bose_impl_radial_nu (ff:real->real) (b:real) =
    \y. ((beal_stieltjes_measure (beal_bose_cdf ff)) (abs b * exp y) +
         (beal_stieltjes_measure (beal_bose_cdf ff)) (--(abs b * exp y))) *
        abs b * exp y`;;

(* nu F b is a measure, for every F and b *)
let BEAL_LM_BOSE_IMPL_RADIAL_NU_MEAS = prove
 (`!ff b. beal_meas (beal_lm_bose_impl_radial_nu ff b)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `beal_bose_cdf ff` BEAL_STIELTJES_MEASURE_MEAS) THEN
  REWRITE_TAC[beal_meas; beal_lm_bose_impl_radial_nu] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_ON_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_MEASURABLE_ON_ADD THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[BEAL_BOSE_MEASURE_MEASURABLE_EXP_SCALE];
        ASM_SIMP_TAC[GSYM REAL_MUL_LNEG; BEAL_BOSE_MEASURE_MEASURABLE_EXP_SCALE]];
      MATCH_MP_TAC REAL_MEASURABLE_ON_LMUL THEN
      REWRITE_TAC[BEAL_PROF_EXP_MEASURABLE_EMBEDDING]];
    ASM_SMT_TAC[REAL_LE_MUL; REAL_EXP_POS_LE]]);;

let BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_EQ = prove
 (`!ff b.
        beal_lm_bose_impl_radial ff /\ &0 < b
        ==> beal_meas_eq (beal_bose_zoom ff b)
              (\r. if &0 < r
                   then beal_lm_bose_impl_radial_nu ff b (--log r) / r
                   else &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_RADIAL_POS) THEN
  REWRITE_TAC[beal_meas_ae] THEN
  ABBREV_TAC `mu = beal_stieltjes_measure (beal_bose_cdf ff)` THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[beal_meas_eq; beal_bose_zoom;
                  beal_lm_bose_impl_radial_nu] THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC
   `{r | (--b) / r IN {x | ~((mu:real->real) x = &0) /\ ~(&0 < x)}} UNION
    {r | b / r IN {x | ~((mu:real->real) x = &0) /\ ~(&0 < x)}}` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_NEGLIGIBLE_UNION_EQ; BEAL_BOSE_MEASURE_NEGLIGIBLE_INV];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `r:real` THEN
  SUBGOAL_THEN `abs b = b` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0 < r` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SMT_TAC[REAL_EXP_NEG; EXP_LOG; real_div; REAL_POW_2; REAL_INV_MUL;
     REAL_LE_MUL; REAL_LE_INV_EQ];
    DISCH_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[REAL_NOT_LT; real_div] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= b * --y ==> b * y <= &0`) THEN
      ASM_SMT_TAC[REAL_LE_MUL; REAL_INV_NEG; REAL_LE_INV_EQ]]]);;

let BEAL_LM_BOSE_IMPL_RADIAL_NU_IOC = prove
 (`!ff b x y.
        beal_lm_bose_impl_radial ff /\ &0 < b
        ==> beal_meas_finite (beal_lm_bose_impl_radial_nu ff b)
              {r | x < r /\ r <= y} /\
            beal_meas_real (beal_lm_bose_impl_radial_nu ff b)
              {r | x < r /\ r <= y} =
            max (real_derivative ff (b * exp y) -
                 real_derivative ff (b * exp x)) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_stieltjes_measure (beal_bose_cdf ff)`; `b:real`;
                 `{r:real | x < r /\ r <= y}`; `\r:real. &1`]
    BEAL_STIELTJES_MAP_LOG) THEN
  ASM_REWRITE_TAC[BEAL_STIELTJES_MEASURE_MEAS; BEAL_PROF_MEASURABLE_IOC] THEN
  SUBGOAL_THEN `abs b = b` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_lm_bose_impl_radial_nu; beal_meas_finite;
                  beal_meas_real] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  REWRITE_TAC[GSYM beal_meas_finite; GSYM beal_meas_real] THEN
  MP_TAC(ISPECL [`beal_stieltjes_measure (beal_bose_cdf ff)`;
                 `{z | lib_rlog (z / b) IN {r | x < r /\ r <= y}}`;
                 `{z | b * exp x < z /\ z <= b * exp y}`]
    BEAL_BOSE_MEASURE_AE_SETS) THEN
  ASM_SMT_TAC[BEAL_MEAS_AE_MONO; BEAL_LM_BOSE_IMPL_RADIAL_POS; LIB_RLOG_POS;
    REAL_EXP_MONO_LT; REAL_EXP_MONO_LE; EXP_LOG; REAL_LT_RDIV_EQ; REAL_LE_LDIV_EQ;
    BEAL_LM_BOSE_IMPL_RADIAL_IOC_EQ]);;

let BEAL_LM_BOSE_IMPL_RADIAL_NU_REAL = prove
 (`!ff b x y.
        beal_lm_bose_impl_radial ff /\ &0 < b /\ x <= y
        ==> beal_meas_real (beal_lm_bose_impl_radial_nu ff b)
              {r | x < r /\ r <= y} =
            real_derivative ff (b * exp y) - real_derivative ff (b * exp x)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_NU_IOC] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> max (b - a) (&0) = b - a`) THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_RADIAL_MONO_DERIV) THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_EXP_MONO_LE]);;

let BEAL_LM_BOSE_IMPL_RADIAL_NU_LE = prove
 (`!ff b. beal_lm_bose_impl_radial ff /\ &0 < b
          ==> beal_meas_le (beal_lm_bose_impl_radial_nu ff b) (\r. &1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\u. real_derivative ff (b * exp u)`
    BEAL_STIELTJES_DENSITY_LIPSCHITZ) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_SUB_LE; BEAL_LM_BOSE_IMPL_RADIAL_MONO_DERIV; REAL_EXP_MONO_LE;
     REAL_EXP_ADD; EXP_LOG; BEAL_LM_BOSE_IMPL_RADIAL_BOUND];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`beal_lm_bose_impl_radial_nu ff b`; `sg:real->real`;
                 `\r:real. &1`; `\r:real. &1`] BEAL_MEAS_EQ_LE) THEN
  ASM_REWRITE_TAC[BEAL_MEAS_EQ_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC BEAL_STIELTJES_DENSITY_UNIQUE THEN
  ASM_SMT_TAC[beal_stieltjes_density; BEAL_LM_BOSE_IMPL_RADIAL_NU_MEAS;
    BEAL_LM_BOSE_IMPL_RADIAL_NU_IOC; BEAL_LM_BOSE_IMPL_RADIAL_NU_REAL]);;

(* beal_prof_log_haar is the image of Lebesgue measure under x |-> exp (-x)  *)
(* (the two densities are the same function)                                 *)
let BEAL_LM_BOSE_IMPL_RADIAL_NEG_EXP_EQ = prove
 (`beal_prof_log_haar = (\r. if &0 < r then (\x:real. &1) (--log r) / r else &0)`,
  REWRITE_TAC[beal_prof_log_haar; real_div; REAL_MUL_LID]);;

let BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_LE = prove
 (`!ff b. beal_lm_bose_impl_radial ff
          ==> beal_meas_le (beal_bose_zoom ff b) beal_prof_log_haar`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `&0 < b` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[BEAL_BOSE_ZOOM_NONPOS; beal_meas_le] THEN
    MP_TAC BEAL_PROF_LOG_HAAR_MEAS THEN ASM_SIMP_TAC[beal_meas; EMPTY_GSPEC;
      REAL_NEGLIGIBLE_EMPTY]] THEN
  MP_TAC(ISPECL
   [`beal_bose_zoom ff b`;
    `\r. if &0 < r then beal_lm_bose_impl_radial_nu ff b (--log r) / r
         else &0`;
    `beal_prof_log_haar`; `beal_prof_log_haar`] BEAL_MEAS_EQ_LE) THEN
  ASM_SIMP_TAC[BEAL_LM_BOSE_IMPL_RADIAL_ZOOM_EQ; BEAL_MEAS_EQ_REFL] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_BOSE_IMPL_RADIAL_NU_LE) THEN
  ASM_REWRITE_TAC[beal_meas_le] THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\y. exp(--y))
          {r | ~(beal_lm_bose_impl_radial_nu ff b r <= &1)}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_BOSE_MEASURE_NEGLIGIBLE_DIFFERENTIABLE_IMAGE THEN
    ASM_REWRITE_TAC[BEAL_BOSE_MEASURE_NEG_EXP_DIFFERENTIABLE];
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM; beal_prof_log_haar] THEN
    X_GEN_TAC `r:real` THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    DISCH_TAC THEN EXISTS_TAC `--log r` THEN
    ASM_SIMP_TAC[REAL_NEG_NEG; EXP_LOG] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[CONTRAPOS_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[real_div] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE]]);;

type_invention_error := false;;
