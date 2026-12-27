(* ========================================================================= *)
(* Slope integration and sectorial widths. Continuity of temperatures, the   *)
(* Gaussian mean width as a sum of two slope integrals, the slope measure of *)
(* intervals, and the calculus of the mass, width, w and dot of a sector     *)
(* (beal_cone_sector_mass, _width, _w, _dot).                                *)
(*                                                                           *)
(*   the support function on the       beal_cone_half S g                    *)
(*   upper half plane                                                        *)
(*   the slope measure                 the measure with density              *)
(*                                     beal_cone_slope_density               *)
(*   f is integrable for it (on X)     beal_cone_slope_integrable (:real) f, *)
(*                                     beal_cone_slope_integrable X f        *)
(*   the integral of f (over X)        beal_cone_slope_integral (:real) f,   *)
(*   against it                        beal_cone_slope_integral X f          *)
(*   the slope measure of B            beal_meas_real                        *)
(*                                       beal_cone_slope_density B           *)
(*   for almost all s for it           beal_meas_ae beal_cone_slope_density  *)
(*   the Gaussian of the plane: integrable, the integral                     *)
(*     oai_linear_algebra_spectral_books_std_gaussian_integrable,            *)
(*     oai_linear_algebra_spectral_books_std_gaussian_integral               *)
(*   the support function of S at g,   tr_tensor_flat_cap_support S g,       *)
(*   the Gaussian mean width of S      tr_tensor_flat_width S                *)
(*                                                                           *)
(* Encoding (that of Beal/beal_cone_sector.ml).                              *)
(* - The slope measure is its density (Beal/beal_cone_sector.ml). The        *)
(*   constants beal_cone_slope_integrable and beal_cone_slope_integral of    *)
(*   that file are beal_meas_integrable_on and beal_meas_integral_on of      *)
(*   Beal/beal_lib_meas.ml at this density (BEAL_CONE_SLOPE_INTEGRABLE_MEAS, *)
(*   BEAL_CONE_SLOPE_INTEGRAL_MEAS, BEAL_CONE_SECTOR_MASS_MEAS), so the      *)
(*   general theorems of that file apply.                                    *)
(* - That the slope measure is the image of a weighted Gaussian of the plane *)
(*   under g |-> g$1 / g$2 is the statement BEAL_CONE_SLOPE_VOL_GAUSSIAN of  *)
(*   Beal/beal_cone_support_gaussian.ml; BEAL_CONE_WT_TOP,                   *)
(*   BEAL_CONE_HALF_INTEGRABLE, BEAL_CONE_INTEGRAL_HALF, BEAL_CONE_HALF_ADD  *)
(*   are stated with the Gaussian integrals of                               *)
(*   Tensor/tr_tensor_flat_geometry.ml. The weight is                        *)
(*   max (sqrt(&2 * pi) * g$2) (&0); for almost all g for the Gaussian of    *)
(*   the plane is: outside a Lebesgue negligible set of real^2 (the Gaussian *)
(*   density is positive), as TR_TENSOR_FLAT_CAP_PROJECTION_AE.              *)
(* - A finite set of points of the plane is a set S:real^2->bool with        *)
(*   FINITE S (the value of beal_cone_top_temp on an unbounded set is not    *)
(*   specified); the reflected set is IMAGE (\x. --x) S; a second set is tt; *)
(*   sectors are si, sj.                                                     *)
(* - That f is continuous is f real_continuous_on (:real); a measurable set  *)
(*   B is real_lebesgue_measurable B.                                        *)
(* - The slope measure is a probability measure and points have measure 0:   *)
(*   BEAL_CONE_SLOPE_VOL_PROBABILITY, _NULL_SINGLETON; consequences of the   *)
(*   first are BEAL_CONE_SLOPE_VOL_FINITE (every measurable set has finite   *)
(*   measure) and BEAL_CONE_SLOPE_INTEGRABLE_CONTINUOUS (continuous          *)
(*   functions are integrable on a closed interval).                         *)
(* - BEAL_CONE_SLOPE_VOL_NULL_SINGLETON has a second conjunct, the form in   *)
(*   which Beal/beal_cone_rear.ml uses it.                                   *)
(* - BEAL_CONE_TOP_TEMP_LE is proved without FINITE S;                       *)
(*   BEAL_CONE_TOP_TEMP_MONO has FINITE tt only (FINITE S follows);          *)
(*   BEAL_CONE_HALF_ADD would hold without FINITE.                           *)
(* - BEAL_CONE_SECTOR_WIDTH_CONGR, _WIDTH_NONNEG, _WIDTH_NEG,                *)
(*   _WIDTH_CONST_MUL, _WIDTH_CONST hold for every f (the integral of a      *)
(*   function that is not integrable is 0).                                  *)
(* Auxiliary statements: the three bridges to Beal/beal_lib_meas.ml;         *)
(* BEAL_CONE_SLOPE_VOL_MEAS (the density is a measure),                      *)
(* BEAL_CONE_SLOPE_VOL_AE (almost everywhere for the slope measure is almost *)
(* everywhere for Lebesgue measure); BEAL_CONE_TOP_TEMP_SUPPORT              *)
(* (beal_cone_top_temp S s is the support function of S at (s,1));           *)
(* BEAL_CONE_SECTOR_INTEGRABLE_CONTINUOUS (a continuous function is          *)
(* integrable on a sector); BEAL_CONE_SLOPE_VOL_INTERVAL,                    *)
(* BEAL_CONE_SLOPE_VOL_LIMIT (for BEAL_CONE_CDF_AUX).                        *)
(* Proofs. The statements are proved from BEAL_CONE_SLOPE_VOL_GAUSSIAN and   *)
(* from the general theorems of Beal/beal_lib_meas.ml:                       *)
(* BEAL_CONE_WIDTH_EQ_INTEGRAL_ADD from BEAL_CONE_INTEGRAL_HALF and          *)
(* BEAL_CONE_HALF_ADD; BEAL_CONE_INTEGRAL_ABS_TEMP from the width of a pair; *)
(* BEAL_CONE_SLOPE_VOL_PROBABILITY from BEAL_CONE_INTEGRAL_ABS_TEMP at       *)
(* beal_cone_up (&1); BEAL_CONE_SLOPE_VOL_IIC, _IIO from BEAL_CONE_CDF_AUX,  *)
(* and _ICC from these; BEAL_CONE_SECTOR_MASS_MVT from                       *)
(* BEAL_CONE_SLOPE_DENSITY_ANTIDERIV; BEAL_CONE_SECTOR_MASS_POS,             *)
(* _MASS_LE_SUB from BEAL_CONE_SECTOR_MASS_MVT. BEAL_CONE_CDF_AUX is proved  *)
(* from the density: the measure of an interval is a difference of the       *)
(* antiderivative F (BEAL_CONE_SLOPE_VOL_INTERVAL), F n tends to 1/2 because *)
(* the total mass is 1 (BEAL_CONE_SLOPE_VOL_LIMIT), and the half line is     *)
(* exhausted by intervals (BEAL_MEAS_REAL_UNIONS).                           *)
(* Inputs: Beal/beal_cone_sector.ml (all the constants);                     *)
(* Beal/beal_lib_meas.ml (measures as densities);                            *)
(* Beal/beal_cone_support_gaussian.ml; Tensor/tr_tensor_flat_geometry.ml     *)
(* (TR_TENSOR_FLAT_CAP_WIDTH_EQ, _INTEGRABLE, _WIDTH_PAIR, _PROJECTION_AE,   *)
(* _INS, _LE_SUPPORT) through Beal/beal_prelude.ml.                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 57 of the 80 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_sector.ml";;
needs "Beal/beal_lib_meas.ml";;
needs "Beal/beal_cone_support_gaussian.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The support function on the upper half plane.                             *)
(* ------------------------------------------------------------------------- *)

let beal_cone_half = new_definition
 `beal_cone_half (S:real^2->bool) (g:real^2) =
    if &0 < g$2 then tr_tensor_flat_cap_support S g else &0`;;

(* ------------------------------------------------------------------------- *)
(* The slope measure in the vocabulary of Beal/beal_lib_meas.ml: it is the   *)
(* measure with density beal_cone_slope_density.                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SLOPE_INTEGRABLE_MEAS = prove
 (`!X f. beal_cone_slope_integrable X f <=>
         beal_meas_integrable_on beal_cone_slope_density X f`,
  REWRITE_TAC[beal_cone_slope_integrable; beal_meas_integrable_on]);;

let BEAL_CONE_SLOPE_INTEGRAL_MEAS = prove
 (`!X f. beal_cone_slope_integral X f =
         beal_meas_integral_on beal_cone_slope_density X f`,
  REWRITE_TAC[beal_cone_slope_integral; beal_meas_integral_on;
              BEAL_CONE_SLOPE_INTEGRABLE_MEAS]);;

let BEAL_CONE_SECTOR_MASS_MEAS = prove
 (`!si. beal_cone_sector_mass si =
        beal_meas_real beal_cone_slope_density (beal_cone_sector_set si)`,
  REWRITE_TAC[beal_cone_sector_mass; beal_meas_real;
              BEAL_CONE_SLOPE_INTEGRAL_MEAS]);;

(* the density is a measure *)
let BEAL_CONE_SLOPE_VOL_MEAS = prove
 (`beal_meas beal_cone_slope_density`,
  ASM_SMT_TAC[beal_meas; BEAL_CONE_SLOPE_DENSITY_POS;
    CONTINUOUS_IMP_REAL_MEASURABLE_ON; BEAL_CONE_SLOPE_DENSITY_CONTINUOUS]);;

(* the density is positive: almost everywhere for the slope measure is       *)
(* almost everywhere for Lebesgue measure                                    *)
let BEAL_CONE_SLOPE_VOL_AE = prove
 (`!P. beal_meas_ae beal_cone_slope_density P <=>
       real_negligible {s | ~P s}`,
  ASM_SIMP_TAC[beal_meas_ae; BEAL_CONE_SLOPE_DENSITY_POS; REAL_LT_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Temperatures.                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_CONTINUOUS_TEMP = prove
 (`!a. (\s. beal_cone_temp s a) real_continuous_on (:real)`,
  ASM_SIMP_TAC[beal_cone_temp; REAL_CONTINUOUS_ON_ADD; REAL_CONTINUOUS_ON_CONST;
    REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID]);;

(* beal_cone_top_temp is the support function of                             *)
(* Tensor/tr_tensor_flat_geometry.ml in the direction (s,1)                  *)
let BEAL_CONE_TOP_TEMP_SUPPORT = prove
 (`!S s. beal_cone_top_temp S s =
         tr_tensor_flat_cap_support S (vector[s; &1])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_cone_top_temp; tr_tensor_flat_cap_support] THEN
  SUBGOAL_THEN `beal_cone_temp s = \x:real^2. x dot (vector[s; &1]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_cone_temp; DOT_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    REFL_TAC]);;

let BEAL_CONE_TOP_TEMP_SINGLETON = prove
 (`!a s. beal_cone_top_temp {a} s = beal_cone_temp s a`,
  REWRITE_TAC[beal_cone_top_temp; NOT_INSERT_EMPTY; IMAGE_CLAUSES;
              SUP_SING]);;

let BEAL_CONE_TOP_TEMP_INSERT = prove
 (`!S a s. FINITE S /\ ~(S = {})
           ==> beal_cone_top_temp (a INSERT S) s =
               max (beal_cone_temp s a) (beal_cone_top_temp S s)`,
  ASM_SMT_TAC[BEAL_CONE_TOP_TEMP_SUPPORT; TR_TENSOR_FLAT_CAP_INS; beal_cone_temp;
    DOT_2; VECTOR_2]);;

let BEAL_CONE_TOP_TEMP_PAIR = prove
 (`!a b s. beal_cone_top_temp {a,b} s =
           max (beal_cone_temp s a) (beal_cone_temp s b)`,
  ASM_SMT_TAC[BEAL_CONE_TOP_TEMP_INSERT; FINITE_SING;
    BEAL_CONE_TOP_TEMP_SINGLETON]);;

let BEAL_CONE_LE_TOP_TEMP = prove
 (`!S a s. FINITE S /\ a IN S
           ==> beal_cone_temp s a <= beal_cone_top_temp S s`,
  ASM_SMT_TAC[BEAL_CONE_TOP_TEMP_SUPPORT; TR_TENSOR_FLAT_CAP_LE_SUPPORT;
    beal_cone_temp; DOT_2; VECTOR_2]);;

(* No finiteness is needed *)
let BEAL_CONE_TOP_TEMP_LE = prove
 (`!S s c. ~(S = {}) /\ (!a. a IN S ==> beal_cone_temp s a <= c)
           ==> beal_cone_top_temp S s <= c`,
  ASM_SIMP_TAC[beal_cone_top_temp; REAL_SUP_LE; IMAGE_EQ_EMPTY;
    FORALL_IN_IMAGE]);;

(* FINITE S follows from the hypotheses *)
let BEAL_CONE_TOP_TEMP_MONO = prove
 (`!S tt s. FINITE tt /\ ~(S = {}) /\ S SUBSET tt
            ==> beal_cone_top_temp S s <= beal_cone_top_temp tt s`,
  ASM_SMT_TAC[BEAL_CONE_TOP_TEMP_LE; BEAL_CONE_LE_TOP_TEMP]);;

(* ------------------------------------------------------------------------- *)
(* The Gaussian of the plane against the slope measure.                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_WT_TOP = prove
 (`!S g. FINITE S
         ==> max (sqrt(&2 * pi) * g$2) (&0) *
             beal_cone_top_temp S (g$1 / g$2) =
             sqrt(&2 * pi) * beal_cone_half S g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cone_half] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * pi)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 < (g:real^2)$2` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN `max (sqrt(&2 * pi) * (g:real^2)$2) (&0) = &0`
     (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_MUL_RZERO]) THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &0 ==> max x (&0) = &0`) THEN
    REWRITE_TAC[REAL_ARITH `a * b <= &0 <=> &0 <= a * --b`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN
   `max (sqrt(&2 * pi) * (g:real^2)$2) (&0) = sqrt(&2 * pi) * g$2`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN AP_TERM_TAC THEN
  REWRITE_TAC[beal_cone_top_temp; tr_tensor_flat_cap_support] THEN
  ASM_CASES_TAC `S:real^2->bool = {}` THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
  MP_TAC(ISPEC `IMAGE (beal_cone_temp ((g:real^2)$1 / g$2)) S`
    SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  SPEC_TAC(`sup (IMAGE (beal_cone_temp ((g:real^2)$1 / g$2)) S)`,
           `m:real`) THEN
  GEN_TAC THEN REWRITE_TAC[FORALL_IN_IMAGE; IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `x0:real^2` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  UNDISCH_THEN `m = beal_cone_temp ((g:real^2)$1 / g$2) x0`
    SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!x:real^2. x dot g = g$2 * beal_cone_temp (g$1 / g$2) x`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[DOT_2; beal_cone_temp] THEN
    UNDISCH_TAC `&0 < (g:real^2)$2` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_SUP_UNIQUE THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
  ASM_SMT_TAC[REAL_LE_LMUL_EQ]);;

let BEAL_CONE_HALF_INTEGRABLE = prove
 (`!S. FINITE S
       ==> oai_linear_algebra_spectral_books_std_gaussian_integrable
             (beal_cone_half S)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_FLAT_CAP_INTEGRABLE) THEN
  REWRITE_TAC[oai_linear_algebra_spectral_books_std_gaussian_integrable] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(\u:real^2. lift(exp(--(norm u pow 2 / &2)) * beal_cone_half S u)) =
    (\u. if u IN {u:real^2 | u$2 > &0}
         then lift(exp(--(norm u pow 2 / &2)) *
                   tr_tensor_flat_cap_support S u)
         else vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_cone_half; IN_ELIM_THM; real_gt] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO; LIFT_NUM];
    ALL_TAC] THEN
  REWRITE_TAC[ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV] THEN
  ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
    LEBESGUE_MEASURABLE_OPEN; OPEN_HALFSPACE_COMPONENT_GT]);;

let BEAL_CONE_INTEGRABLE_TOP_TEMP = prove
 (`!S. FINITE S
       ==> beal_cone_slope_integrable (:real) (beal_cone_top_temp S)`,
  ASM_SIMP_TAC[BEAL_CONE_SLOPE_VOL_GAUSSIAN; BEAL_CONE_WT_TOP;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRABLE_CMUL;
    BEAL_CONE_HALF_INTEGRABLE; ETA_AX]);;

let BEAL_CONE_INTEGRAL_HALF = prove
 (`!S. FINITE S
       ==> beal_cone_slope_integral (:real) (beal_cone_top_temp S) =
           sqrt(&2 * pi) *
           oai_linear_algebra_spectral_books_std_gaussian_integral
             (beal_cone_half S)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `beal_cone_top_temp S` BEAL_CONE_SLOPE_VOL_GAUSSIAN) THEN
  ASM_SIMP_TAC[BEAL_CONE_INTEGRABLE_TOP_TEMP; BEAL_CONE_WT_TOP] THEN
  ASM_SMT_TAC[OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_CMUL;
    BEAL_CONE_HALF_INTEGRABLE]);;

(* Almost everywhere for the Gaussian of the plane is almost everywhere for  *)
(* Lebesgue measure on real^2                                                *)
let BEAL_CONE_HALF_ADD = prove
 (`!S. FINITE S
       ==> negligible
            {g:real^2 | ~(beal_cone_half S g +
                          beal_cone_half (IMAGE (\x. --x) S) (--g) =
                          tr_tensor_flat_cap_support S g)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `{g:real^2 | basis 2 dot g = &0}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_FLAT_CAP_PROJECTION_AE THEN
    SIMP_TAC[BASIS_NONZERO; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `g:real^2` THEN
  SIMP_TAC[DOT_BASIS; DIMINDEX_2; ARITH] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_cone_half; VECTOR_NEG_COMPONENT] THEN
  SUBGOAL_THEN
   `tr_tensor_flat_cap_support (IMAGE (\x. --x) S) (--g:real^2) =
    tr_tensor_flat_cap_support S g`
  SUBST1_TAC THENL
   [REWRITE_TAC[tr_tensor_flat_cap_support; IMAGE_EQ_EMPTY; GSYM IMAGE_o;
                o_DEF; DOT_LNEG; DOT_RNEG; REAL_NEG_NEG];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BEAL_CONE_WIDTH_EQ_INTEGRAL_ADD = prove
 (`!S. FINITE S
       ==> tr_tensor_flat_width S =
           beal_cone_slope_integral (:real) (beal_cone_top_temp S) +
           beal_cone_slope_integral (:real)
             (beal_cone_top_temp (IMAGE (\x. --x) S))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_FLAT_CAP_WIDTH_EQ; BEAL_CONE_INTEGRAL_HALF;
               GSYM REAL_ADD_LDISTRIB; FINITE_IMAGE] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPEC `beal_cone_half (IMAGE (\x:real^2. --x) S)`
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_REFLECT) THEN
  ASM_SMT_TAC[BEAL_CONE_HALF_INTEGRABLE;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_ADD;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_STD_GAUSSIAN_INTEGRAL_EQ_AE;
    BEAL_CONE_HALF_ADD; FINITE_IMAGE]);;

let BEAL_CONE_INTEGRAL_ABS_TEMP = prove
 (`!a. beal_cone_slope_integral (:real) (\s. abs(beal_cone_temp s a)) =
       norm a`,
  GEN_TAC THEN
  MP_TAC(SPEC `{a:real^2, vec 0}` BEAL_CONE_WIDTH_EQ_INTEGRAL_ADD) THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; TR_TENSOR_FLAT_CAP_WIDTH_PAIR;
              DIST_0; IMAGE_CLAUSES; VECTOR_NEG_0] THEN
  DISCH_THEN SUBST1_TAC THEN SIMP_TAC[BEAL_CONE_SLOPE_INTEGRAL_MEAS;
    GSYM BEAL_MEAS_INTEGRAL_ADD; GSYM BEAL_CONE_SLOPE_INTEGRABLE_MEAS;
    BEAL_CONE_INTEGRABLE_TOP_TEMP; FINITE_INSERT; FINITE_EMPTY] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; BEAL_CONE_TOP_TEMP_PAIR; BEAL_CONE_TEMP_NEG;
              BEAL_CONE_TEMP_ZERO] THEN
  REAL_ARITH_TAC);;

(* The slope measure is a probability measure *)
let BEAL_CONE_SLOPE_VOL_PROBABILITY = prove
 (`beal_meas_finite beal_cone_slope_density (:real) /\
   beal_meas_real beal_cone_slope_density (:real) = &1`,
  MP_TAC(SPEC `beal_cone_up(&1)` BEAL_CONE_INTEGRAL_ABS_TEMP) THEN
  REWRITE_TAC[BEAL_CONE_TEMP_UP; REAL_ABS_NUM] THEN
  ASM_SMT_TAC[beal_cone_up; vector_norm; DOT_2; VECTOR_2; SQRT_1;
    beal_meas_finite; beal_meas_real;
    BEAL_CONE_SLOPE_INTEGRAL_MEAS; beal_meas_integral_on]);;

(* Consequences: every measurable set has finite measure; continuous         *)
(* functions are integrable on a closed interval                             *)
let BEAL_CONE_SLOPE_VOL_FINITE = prove
 (`!X. real_lebesgue_measurable X
       ==> beal_meas_finite beal_cone_slope_density X`,
  ASM_SMT_TAC[BEAL_MEAS_FINITE_SUBSET; BEAL_CONE_SLOPE_VOL_PROBABILITY]);;

let BEAL_CONE_SLOPE_INTEGRABLE_CONTINUOUS = prove
 (`!f a b. f real_continuous_on real_interval[a,b]
           ==> beal_cone_slope_integrable (real_interval[a,b]) f`,
  ASM_SMT_TAC[beal_cone_slope_integrable; ABSOLUTELY_REAL_INTEGRABLE_CONTINUOUS;
    REAL_CONTINUOUS_ON_MUL; REAL_CONTINUOUS_ON_SUBSET;
    BEAL_CONE_SLOPE_DENSITY_CONTINUOUS]);;

(* the same on a sector, in the form the width lemmas use *)
let BEAL_CONE_SECTOR_INTEGRABLE_CONTINUOUS = prove
 (`!si f. f real_continuous_on (:real)
          ==> beal_cone_slope_integrable (beal_cone_sector_set si) f`,
  ASM_SMT_TAC[beal_cone_sector_set; BEAL_CONE_SLOPE_INTEGRABLE_CONTINUOUS;
    REAL_CONTINUOUS_ON_SUBSET]);;

(* The measure of an interval from the antiderivative of the density, and    *)
(* the limit of the distribution function (for BEAL_CONE_CDF_AUX, where the  *)
(* half line is exhausted by intervals).                                     *)
let BEAL_CONE_SLOPE_VOL_INTERVAL = prove
 (`!a b. a <= b
         ==> beal_meas_real beal_cone_slope_density (real_interval[a,b]) =
             b / (&2 * sqrt(&1 + b pow 2)) - a / (&2 * sqrt(&1 + a pow 2))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_meas_real; beal_meas_integral_on;
              beal_meas_integrable_on; REAL_MUL_LID; ETA_AX] THEN
  SUBGOAL_THEN
   `beal_cone_slope_density absolutely_real_integrable_on real_interval[a,b]`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_CONTINUOUS; REAL_CONTINUOUS_ON_SUBSET;
      BEAL_CONE_SLOPE_DENSITY_CONTINUOUS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  ASM_SIMP_TAC[REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS;
    HAS_REAL_DERIVATIVE_ATREAL_WITHIN; BEAL_CONE_SLOPE_DENSITY_ANTIDERIV]);;

let BEAL_CONE_SLOPE_VOL_LIMIT = prove
 (`((\n. &n / (&2 * sqrt(&1 + &n pow 2))) ---> &1 / &2) sequentially`,
  MP_TAC(ISPECL [`beal_cone_slope_density`;
                 `\n:num. real_interval[-- &n, &n]`]
    BEAL_MEAS_REAL_UNIONS) THEN
  REWRITE_TAC[BEAL_CONE_SLOPE_VOL_MEAS; REAL_LEBESGUE_MEASURABLE_INTERVAL] THEN
  SUBGOAL_THEN `UNIONS {real_interval[-- &n, &n] | n IN (:num)} = (:real)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV;
                IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN MP_TAC(SPEC `abs x` REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_CONE_SLOPE_VOL_PROBABILITY] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INTERVAL; REAL_OF_NUM_SUC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(&2)` o MATCH_MP REALLIM_LMUL) THEN
  ASM_SMT_TAC[FUN_EQ_THM;
    BEAL_CONE_SLOPE_VOL_INTERVAL]);;

let BEAL_CONE_CDF_AUX = prove
 (`!u B. real_lebesgue_measurable B /\
         {s | s < u} SUBSET B /\ B SUBSET {s | s <= u}
         ==> beal_meas_real beal_cone_slope_density B =
             (&1 + u / sqrt(&1 + u pow 2)) / &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_meas_real beal_cone_slope_density B =
    beal_meas_real beal_cone_slope_density {s | s <= u}`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_meas_real] THEN
    MP_TAC(ISPECL [`beal_cone_slope_density`; `B:real->bool`;
                   `{s:real | s <= u}`; `\r:real. &1`]
      BEAL_MEAS_INTEGRAL_SPIKE_SET) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{u:real}` THEN
    ASM_SMT_TAC[REAL_NEGLIGIBLE_SING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_cone_slope_density`;
                 `\n:num. real_interval[-- &n, u]`]
    BEAL_MEAS_REAL_UNIONS) THEN
  REWRITE_TAC[BEAL_CONE_SLOPE_VOL_MEAS; REAL_LEBESGUE_MEASURABLE_INTERVAL] THEN
  SUBGOAL_THEN
   `UNIONS {real_interval[-- &n, u] | n IN (:num)} = {s | s <= u}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV;
                IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN MP_TAC(SPEC `--x:real` REAL_ARCH_SIMPLE) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[IN_REAL_INTERVAL; REAL_OF_NUM_SUC];
      ASM_SMT_TAC[BEAL_CONE_SLOPE_VOL_FINITE; REAL_LEBESGUE_MEASURABLE_CLOSED;
        REAL_CLOSED_HALFSPACE_LE]];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\n:num. beal_meas_real beal_cone_slope_density
              (real_interval[-- &n, u])` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\n:num. u / (&2 * sqrt(&1 + u pow 2)) +
                      &n / (&2 * sqrt(&1 + &n pow 2))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(SPEC `--u:real` REAL_ARCH_SIMPLE) THEN
    ASM_SMT_TAC[BEAL_CONE_SLOPE_VOL_INTERVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&1 + u / sqrt(&1 + u pow 2)) / &2 =
    u / (&2 * sqrt(&1 + u pow 2)) + &1 / &2`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REALLIM_ADD; REALLIM_CONST; BEAL_CONE_SLOPE_VOL_LIMIT]);;

let BEAL_CONE_SLOPE_VOL_IIC = prove
 (`!u. beal_meas_real beal_cone_slope_density {s | s <= u} =
       (&1 + u / sqrt(&1 + u pow 2)) / &2`,
  ASM_SMT_TAC[BEAL_CONE_CDF_AUX; REAL_LEBESGUE_MEASURABLE_CLOSED;
    REAL_CLOSED_HALFSPACE_LE]);;

let BEAL_CONE_SLOPE_VOL_IIO = prove
 (`!u. beal_meas_real beal_cone_slope_density {s | s < u} =
       (&1 + u / sqrt(&1 + u pow 2)) / &2`,
  ASM_SMT_TAC[BEAL_CONE_CDF_AUX; REAL_LEBESGUE_MEASURABLE_OPEN;
    REAL_OPEN_HALFSPACE_LT]);;

let BEAL_CONE_SLOPE_VOL_ICC = prove
 (`!l h. l <= h
         ==> beal_meas_real beal_cone_slope_density (real_interval[l,h]) =
             (h / sqrt(&1 + h pow 2) - l / sqrt(&1 + l pow 2)) / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_cone_slope_density`; `{s:real | s < l}`;
                 `real_interval[l,h]`] BEAL_MEAS_REAL_UNION) THEN
  SUBGOAL_THEN `{s | s < l} UNION real_interval[l,h] = {s | s <= h}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `{s | s < l} INTER real_interval[l,h] = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_REAL_INTERVAL;
                NOT_IN_EMPTY] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_EMPTY; BEAL_CONE_SLOPE_VOL_IIC;
              BEAL_CONE_SLOPE_VOL_IIO] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SLOPE_VOL_FINITE; REAL_LEBESGUE_MEASURABLE_INTERVAL;
     REAL_LEBESGUE_MEASURABLE_OPEN; REAL_OPEN_HALFSPACE_LT];
    REAL_ARITH_TAC]);;

(* Points have slope measure 0, and the form in which this is used           *)
(* (Beal/beal_cone_rear.ml: almost every s differs from x)                   *)
let BEAL_CONE_SLOPE_VOL_NULL_SINGLETON = prove
 (`!x. beal_meas_real beal_cone_slope_density {x} = &0 /\
       beal_meas_ae beal_cone_slope_density (\s. ~(s = x))`,
  GEN_TAC THEN SIMP_TAC[BEAL_MEAS_REAL_NEGLIGIBLE; REAL_NEGLIGIBLE_SING;
    BEAL_CONE_SLOPE_VOL_AE; SING_GSPEC]);;

(* ------------------------------------------------------------------------- *)
(* The mass of a sector.                                                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SECTOR_MASS_EQ = prove
 (`!si. beal_cone_sector_mass si =
        (beal_cone_sector_hi si / sqrt(&1 + beal_cone_sector_hi si pow 2) -
         beal_cone_sector_lo si / sqrt(&1 + beal_cone_sector_lo si pow 2)) /
        &2`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_MASS_MEAS; beal_cone_sector_set;
    BEAL_CONE_SLOPE_VOL_ICC; BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_MASS_MVT = prove
 (`!si. ?s. s IN beal_cone_sector_set si /\
            beal_cone_sector_mass si =
            (beal_cone_sector_hi si - beal_cone_sector_lo si) /
            (&2 * sqrt(&1 + s pow 2) pow 3)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\x. x / (&2 * sqrt(&1 + x pow 2))`;
                 `beal_cone_slope_density`;
                 `beal_cone_sector_lo si`; `beal_cone_sector_hi si`]
    REAL_MVT_VERY_SIMPLE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SECTOR_LT;
     HAS_REAL_DERIVATIVE_ATREAL_WITHIN; BEAL_CONE_SLOPE_DENSITY_ANTIDERIV];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:real` THEN
  REWRITE_TAC[beal_cone_sector_set; BEAL_CONE_SECTOR_MASS_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `sqrt(&1 + s pow 2) pow 3 = (&1 + s pow 2) * sqrt(&1 + s pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ARITH `x pow 3 = x pow 2 * x`] THEN
    ASM_SMT_TAC[SQRT_POW_2; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_cone_slope_density; real_div; REAL_INV_MUL]);;

let BEAL_CONE_SECTOR_MASS_POS = prove
 (`!si. &0 < beal_cone_sector_mass si`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_MASS_MVT; REAL_LT_DIV; BEAL_CONE_SECTOR_LT;
    REAL_POW_LT; SQRT_POS_LT; REAL_LE_POW_2]);;

let BEAL_CONE_SECTOR_MASS_LE_SUB = prove
 (`!si. beal_cone_sector_mass si <=
        beal_cone_sector_hi si - beal_cone_sector_lo si`,
  GEN_TAC THEN
  X_CHOOSE_THEN `s:real` (CONJUNCTS_THEN2 (K ALL_TAC) SUBST1_TAC)
    (SPEC_ALL BEAL_CONE_SECTOR_MASS_MVT) THEN
  SUBGOAL_THEN `&1 <= sqrt(&1 + s pow 2)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RSQRT; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &2 * sqrt(&1 + s pow 2) pow 3` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE2];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_CONE_SECTOR_LT) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &2 * sqrt(&1 + s pow 2) pow 3` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x * (y - &1) ==> x <= x * y`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC);;

let BEAL_CONE_SECTOR_MASS_LE_ONE = prove
 (`!si. beal_cone_sector_mass si <= &1`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_MASS_MEAS; BEAL_MEAS_REAL_MONO;
    BEAL_CONE_SLOPE_VOL_MEAS; BEAL_CONE_SLOPE_VOL_PROBABILITY]);;

(* ------------------------------------------------------------------------- *)
(* Working directly with sector widths.                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_CONE_SECTOR_MEASURABLE_SET = prove
 (`!si. real_lebesgue_measurable (beal_cone_sector_set si)`,
  REWRITE_TAC[beal_cone_sector_set; REAL_LEBESGUE_MEASURABLE_INTERVAL]);;

let BEAL_CONE_SECTOR_MASS_MONO = prove
 (`!si sj. beal_cone_sector_le si sj
           ==> beal_cone_sector_mass si <= beal_cone_sector_mass sj`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_MASS_MEAS; beal_cone_sector_le;
    BEAL_MEAS_REAL_MONO; BEAL_CONE_SLOPE_VOL_MEAS; BEAL_CONE_SLOPE_VOL_FINITE;
    BEAL_CONE_SECTOR_MEASURABLE_SET]);;

let BEAL_CONE_SECTOR_MASS_ADD = prove
 (`!si sj. beal_cone_sector_hi si = beal_cone_sector_lo sj
           ==> beal_cone_sector_mass (beal_cone_sector_sup si sj) =
               beal_cone_sector_mass si + beal_cone_sector_mass sj`,
  ASM_SMT_TAC[BEAL_CONE_SECTOR_MASS_EQ; BEAL_CONE_SECTOR_LO_SUP;
    BEAL_CONE_SECTOR_HI_SUP; BEAL_CONE_SECTOR_LT]);;

let BEAL_CONE_SECTOR_WIDTH_CONGR = prove
 (`!si f g. (!s. s IN beal_cone_sector_set si ==> f s = g s)
            ==> beal_cone_sector_width si f = beal_cone_sector_width si g`,
  REWRITE_TAC[beal_cone_sector_width; BEAL_CONE_SLOPE_INTEGRAL_MEAS] THEN
  MESON_TAC[BEAL_MEAS_INTEGRAL_CONGR]);;

let BEAL_CONE_SECTOR_WIDTH_NONNEG = prove
 (`!si f. (!s. s IN beal_cone_sector_set si ==> &0 <= f s)
          ==> &0 <= beal_cone_sector_width si f`,
  ASM_SMT_TAC[beal_cone_sector_width; BEAL_CONE_SLOPE_INTEGRAL_MEAS;
    BEAL_MEAS_INTEGRAL_POS_AE; BEAL_CONE_SLOPE_VOL_MEAS;
      BEAL_MEAS_AE_OF_FORALL]);;

let BEAL_CONE_SECTOR_WIDTH_MONO = prove
 (`!si f g. (!s. s IN beal_cone_sector_set si ==> f s <= g s) /\
            f real_continuous_on (:real) /\ g real_continuous_on (:real)
            ==> beal_cone_sector_width si f <= beal_cone_sector_width si g`,
  ASM_SMT_TAC[beal_cone_sector_width; BEAL_CONE_SLOPE_INTEGRAL_MEAS;
    BEAL_MEAS_INTEGRAL_MONO_AE; BEAL_CONE_SLOPE_VOL_MEAS;
    BEAL_CONE_SLOPE_INTEGRABLE_MEAS; BEAL_CONE_SECTOR_INTEGRABLE_CONTINUOUS;
    BEAL_MEAS_AE_OF_FORALL]);;

let BEAL_CONE_SECTOR_WIDTH_CONST = prove
 (`!si c. beal_cone_sector_width si (\s. c) = beal_cone_sector_mass si * c`,
  ASM_SMT_TAC[beal_cone_sector_width; BEAL_CONE_SECTOR_MASS_MEAS;
    BEAL_CONE_SLOPE_INTEGRAL_MEAS; BEAL_MEAS_INTEGRAL_CONST]);;

let BEAL_CONE_SECTOR_WIDTH_ADD = prove
 (`!si f g. f real_continuous_on (:real) /\ g real_continuous_on (:real)
            ==> beal_cone_sector_width si (\s. f s + g s) =
                beal_cone_sector_width si f + beal_cone_sector_width si g`,
  ASM_SMT_TAC[beal_cone_sector_width; BEAL_CONE_SLOPE_INTEGRAL_MEAS;
    BEAL_MEAS_INTEGRAL_ADD; BEAL_CONE_SLOPE_INTEGRABLE_MEAS;
    BEAL_CONE_SECTOR_INTEGRABLE_CONTINUOUS]);;

let BEAL_CONE_SECTOR_WIDTH_SUB = prove
 (`!si f g. f real_continuous_on (:real) /\ g real_continuous_on (:real)
            ==> beal_cone_sector_width si (\s. f s - g s) =
                beal_cone_sector_width si f - beal_cone_sector_width si g`,
  ASM_SMT_TAC[beal_cone_sector_width; BEAL_CONE_SLOPE_INTEGRAL_MEAS;
    BEAL_MEAS_INTEGRAL_SUB; BEAL_CONE_SLOPE_INTEGRABLE_MEAS;
    BEAL_CONE_SECTOR_INTEGRABLE_CONTINUOUS]);;

(* For every f *)
let BEAL_CONE_SECTOR_WIDTH_NEG = prove
 (`!si f. beal_cone_sector_width si (\s. --(f s)) =
          --(beal_cone_sector_width si f)`,
  REWRITE_TAC[beal_cone_sector_width; BEAL_CONE_SLOPE_INTEGRAL_MEAS;
              BEAL_MEAS_INTEGRAL_NEG]);;

(* For every f *)
let BEAL_CONE_SECTOR_WIDTH_CONST_MUL = prove
 (`!si c f. beal_cone_sector_width si (\s. c * f s) =
            c * beal_cone_sector_width si f`,
  REWRITE_TAC[beal_cone_sector_width; BEAL_CONE_SLOPE_INTEGRAL_MEAS;
              BEAL_MEAS_INTEGRAL_CMUL]);;

let BEAL_CONE_SECTOR_WIDTH_SPLIT = prove
 (`!si sj f. beal_cone_sector_hi si = beal_cone_sector_lo sj /\
             f real_continuous_on (:real)
             ==> beal_cone_sector_width (beal_cone_sector_sup si sj) f =
                 beal_cone_sector_width si f + beal_cone_sector_width sj f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cone_sector_width; BEAL_CONE_SLOPE_INTEGRAL_MEAS] THEN
  MP_TAC(ISPECL [`beal_cone_slope_density`; `beal_cone_sector_set si`;
                 `beal_cone_sector_set sj`; `f:real->real`]
    BEAL_MEAS_INTEGRAL_UNION) THEN
  ASM_SIMP_TAC[GSYM BEAL_CONE_SLOPE_INTEGRABLE_MEAS;
               BEAL_CONE_SECTOR_INTEGRABLE_CONTINUOUS] THEN
  MP_TAC(SPEC_ALL BEAL_CONE_SECTOR_LT) THEN
  MP_TAC(SPEC `sj:beal_sector` BEAL_CONE_SECTOR_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_cone_sector_set si UNION beal_cone_sector_set sj =
    beal_cone_sector_set (beal_cone_sector_sup si sj) /\
    beal_cone_sector_set si INTER beal_cone_sector_set sj =
    {beal_cone_sector_lo sj}`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_UNION; IN_INTER; IN_SING;
      BEAL_CONE_SECTOR_MEM_IFF; BEAL_CONE_SECTOR_LO_SUP;
      BEAL_CONE_SECTOR_HI_SUP] THEN CONJ_TAC THEN GEN_TAC THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[REAL_NEGLIGIBLE_SING]]);;

let BEAL_CONE_SECTOR_DOT_ADD = prove
 (`!si a b. beal_cone_sector_dot si (a + b) =
            beal_cone_sector_dot si a + beal_cone_sector_dot si b`,
  ASM_SIMP_TAC[beal_cone_sector_dot; BEAL_CONE_TEMP_ADD;
    BEAL_CONE_SECTOR_WIDTH_ADD; BEAL_CONE_CONTINUOUS_TEMP]);;

let BEAL_CONE_SECTOR_DOT_ZERO = prove
 (`!si. beal_cone_sector_dot si (vec 0) = &0`,
  REWRITE_TAC[beal_cone_sector_dot; BEAL_CONE_TEMP_ZERO;
              BEAL_CONE_SECTOR_WIDTH_CONST; REAL_MUL_RZERO]);;

let BEAL_CONE_SECTOR_DOT_NEG = prove
 (`!si a. beal_cone_sector_dot si (--a) = --(beal_cone_sector_dot si a)`,
  REWRITE_TAC[beal_cone_sector_dot; BEAL_CONE_TEMP_NEG;
              BEAL_CONE_SECTOR_WIDTH_NEG]);;

let BEAL_CONE_SECTOR_DOT_SMUL = prove
 (`!si c a. beal_cone_sector_dot si (c % a) = c * beal_cone_sector_dot si a`,
  REWRITE_TAC[beal_cone_sector_dot; BEAL_CONE_TEMP_SMUL;
              BEAL_CONE_SECTOR_WIDTH_CONST_MUL]);;

let BEAL_CONE_SECTOR_DOT_UP = prove
 (`!si c. beal_cone_sector_dot si (beal_cone_up c) =
          beal_cone_sector_mass si * c`,
  REWRITE_TAC[beal_cone_sector_dot; BEAL_CONE_TEMP_UP;
              BEAL_CONE_SECTOR_WIDTH_CONST]);;

let BEAL_CONE_SECTOR_W_SINGLETON = prove
 (`!si a. beal_cone_sector_w si {a} = beal_cone_sector_dot si a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_sector_w; beal_cone_sector_dot] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; BEAL_CONE_TOP_TEMP_SINGLETON]);;

let BEAL_CONE_SECTOR_W_PAIR = prove
 (`!si a b. beal_cone_sector_w si {a,b} =
            beal_cone_sector_width si
              (\s. max (beal_cone_temp s a) (beal_cone_temp s b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_cone_sector_w] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; BEAL_CONE_TOP_TEMP_PAIR]);;

let BEAL_CONE_SECTOR_W_PAIR_SUB = prove
 (`!si a b. beal_cone_sector_w si {a,b} - beal_cone_sector_dot si b =
            beal_cone_sector_w si {a - b,vec 0}`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[BEAL_CONE_SECTOR_W_PAIR; beal_cone_sector_dot;
    GSYM BEAL_CONE_SECTOR_WIDTH_SUB; REAL_CONTINUOUS_ON_MAX;
    BEAL_CONE_CONTINUOUS_TEMP] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; BEAL_CONE_TEMP_SUB; BEAL_CONE_TEMP_ZERO] THEN
  REAL_ARITH_TAC);;

type_invention_error := false;;
