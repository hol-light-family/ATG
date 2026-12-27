(* ========================================================================= *)
(* Bounds on the aperture mass Delta (rh_aperture_mass). The aperture is a   *)
(* Borel set (RH_MEASURABLE_SET_APERTURE), Delta is positive (the open       *)
(* aperture meets the unit circle; RH_APERTURE_MASS_POS) and at most 1 (the  *)
(* angular integral of the positive part of the first coordinate is 1;       *)
(* RH_APERTURE_MASS_LE_ONE, RH_HORIZONTAL_MASS), a lower bound for           *)
(* integrals of functions dominating c P$1 on the aperture                   *)
(* (RH_MUL_APERTURE_MASS_LE), and the bound 1 for aperture profiles          *)
(* (RH_APERTURE_PROFILE_INTEGRAL_LE_ONE).                                    *)
(*                                                                           *)
(* Encoding (RH/rh_comparison_aperture.ml, RH/rh_angular_defs.ml).           *)
(*  - Borel sets of the plane are borel of Multivariate/topology.ml;         *)
(*    RH_MEASURABLE_SET_APERTURE also gives lebesgue_measurable (for HOL     *)
(*    integration).                                                          *)
(*  - Integrability and the integral against the angular measure are         *)
(*    rh_angular_integrable f and rh_angular_integral f; the first           *)
(*    coordinate of P is P$1.                                                *)
(*  - RH_APERTURE_INDICATOR_INTEGRABLE_ANGULAR: angular integrability of a   *)
(*    continuous function times the indicator of the aperture.               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_comparison_aperture.ml";;
needs "RH/rh_angular_basic.ml";;
needs "RH/rh_angular_width.ml";;
needs "RH/rh_price_geometry_axis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Measurability.                                                            *)
(* ------------------------------------------------------------------------- *)

let RH_COMPARISON_APERTURE_MASS_HALFSPACES = prove
 (`!f a. f real_continuous_on (:real)
         ==> real_lebesgue_measurable {x | f x < a} /\
             real_lebesgue_measurable {x | f x <= a}`,
  ASM_SMT_TAC[CONTINUOUS_IMP_REAL_MEASURABLE_ON;
    REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_LT;
    REAL_MEASURABLE_ON_PREIMAGE_HALFSPACE_LE]);;

let RH_COMPARISON_APERTURE_MASS_PREIMAGE = prove
 (`real_lebesgue_measurable {t | vector[cos t; sin t]:real^2 IN rh_aperture}`,
  SUBGOAL_THEN `{t | vector[cos t; sin t]:real^2 IN rh_aperture} =
                {t | --(cos t) < &0} INTER {t | &2 * cos t - sin t <= &0} INTER
                {t | sin t - &3 * cos t <= &0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; rh_aperture; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LEBESGUE_MEASURABLE_INTER THEN CONJ_TAC) THENL
   [MP_TAC(ISPECL [`\t. --(cos t)`; `&0`]
      RH_COMPARISON_APERTURE_MASS_HALFSPACES);
    MP_TAC(ISPECL [`\t. &2 * cos t - sin t`; `&0`]
      RH_COMPARISON_APERTURE_MASS_HALFSPACES);
    MP_TAC(ISPECL [`\t. sin t - &3 * cos t`; `&0`]
      RH_COMPARISON_APERTURE_MASS_HALFSPACES)] THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_ON_NEG; REAL_CONTINUOUS_ON_SUB;
    REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_SIN; REAL_CONTINUOUS_ON_COS]);;

let RH_MEASURABLE_SET_APERTURE = prove
 (`borel rh_aperture /\ lebesgue_measurable rh_aperture`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
  REWRITE_TAC[BOREL_IMP_LEBESGUE_MEASURABLE] THEN
  SUBGOAL_THEN
   `rh_aperture =
    {x | (vector[-- &1; &0]:real^2) dot x < &0} INTER
    {x | (vector[&2; -- &1]:real^2) dot x <= &0} INTER
    {x | (vector[-- &3; &1]:real^2) dot x <= &0}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; rh_aperture; DOT_2;
                VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[BOREL_INTER; OPEN_IMP_BOREL; CLOSED_IMP_BOREL; OPEN_HALFSPACE_LT;
              CLOSED_HALFSPACE_LE]);;

let RH_APERTURE_INDICATOR_INTEGRABLE_ANGULAR = prove
 (`!f:real^2->real.
        continuous_map (euclidean,euclideanreal) f
        ==> rh_angular_integrable (\P. if P IN rh_aperture then f P else &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_CONTINUOUS_INTEGRABLE_ANGULAR) THEN
  REWRITE_TAC[rh_angular_integrable] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t. if vector[cos t; sin t]:real^2 IN rh_aperture
         then f(vector[cos t; sin t]) else &0) =
    (\t. (if vector[cos t; sin t]:real^2 IN rh_aperture then &1 else &0) *
         (f:real^2->real) (vector[cos t; sin t]))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_ON_MEASURABLE_SUBSET THEN
    EXISTS_TAC `(:real)` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; REAL_MEASURABLE_REAL_INTERVAL;
      REAL_MEASURABLE_ON_CASES; REAL_MEASURABLE_ON_CONST;
      RH_COMPARISON_APERTURE_MASS_PREIMAGE];
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Bounds on the aperture mass.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_COMPARISON_APERTURE_MASS_INTEGRABLE = prove
 (`rh_angular_integrable (\P:real^2. if P IN rh_aperture then P$1 else &0)`,
  ASM_SMT_TAC[RH_APERTURE_INDICATOR_INTEGRABLE_ANGULAR;
              CONTINUOUS_MAP_EUCLIDEAN_COMPONENT; CONTINUOUS_MAP_ID]);;

let RH_APERTURE_MASS_POS = prove
 (`&0 < rh_aperture_mass`,
  ABBREV_TAC `s = {P:real^2 | &1 / &10 < P$1 /\ &2 * P$1 < P$2 /\
                              P$2 < &3 * P$1}` THEN
  SUBGOAL_THEN `open(s:real^2->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `s = {x | (vector[-- &1; &0]:real^2) dot x < --(&1 / &10)} INTER
          {x | (vector[&2; -- &1]:real^2) dot x < &0} INTER
          {x | (vector[-- &3; &1]:real^2) dot x < &0}`
    SUBST1_TAC THENL
     [EXPAND_TAC "s" THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; DOT_2; VECTOR_2] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[OPEN_INTER; OPEN_HALFSPACE_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `vector[&5 / &13; &12 / &13]:real^2`]
    RH_ANGULAR_POS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NORM_EQ_1; DOT_2; VECTOR_2] THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LTE_TRANS `&1 / &10 * rh_angular_integral (\y:real^2. if y IN
    s then &1 else &0)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_ANGULAR_INTEGRAL_CMUL; rh_angular_integrable;
    RH_ANGULAR_INDICATOR_INTEGRABLE; rh_aperture_mass] THEN
  MATCH_MP_TAC RH_ANGULAR_INTEGRAL_MONO_AE THEN
  ASM_SIMP_TAC[RH_ANGULAR_INTEGRAL_CMUL;
               RH_COMPARISON_APERTURE_MASS_INTEGRABLE; rh_angular_integrable;
                 RH_ANGULAR_INDICATOR_INTEGRABLE] THEN
  X_GEN_TAC `P:real^2` THEN DISCH_THEN(K ALL_TAC) THEN
  EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM; rh_aperture] THEN
  REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

let RH_MUL_APERTURE_MASS_LE = prove
 (`!c (f:real^2->real).
        rh_angular_integrable f /\
        (!P. &0 <= f P) /\
        (!P. P IN rh_aperture ==> c * P$1 <= f P)
        ==> c * rh_aperture_mass <= rh_angular_integral f`,
  ASM_SMT_TAC[rh_aperture_mass; RH_ANGULAR_INTEGRAL_CMUL;
              RH_COMPARISON_APERTURE_MASS_INTEGRABLE;
              RH_ANGULAR_INTEGRAL_MONO_AE]);;

let RH_HORIZONTAL_MASS = prove
 (`rh_angular_integral (\x:real^2. max (x$1) (&0)) = &1`,
  MP_TAC(ISPEC `rh_axis` RH_INTEGRAL_POS_PART_INNER_ANGULAR) THEN
  REWRITE_TAC[RH_AXIS_INNER; RH_NORM_AXIS]);;

let RH_COMPARISON_APERTURE_MASS_HORIZONTAL_INTEGRABLE = prove
 (`rh_angular_integrable (\x:real^2. max (x$1) (&0))`,
  ASM_SMT_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR; CONTINUOUS_MAP_REAL_MAX;
              CONTINUOUS_MAP_REAL_CONST; CONTINUOUS_MAP_EUCLIDEAN_COMPONENT;
              CONTINUOUS_MAP_ID]);;

let RH_APERTURE_PROFILE_INTEGRAL_LE_ONE = prove
 (`!prof:real^2->real.
        rh_aperture_profile prof /\ rh_angular_integrable prof
        ==> rh_angular_integral prof <= &1`,
  ASM_SMT_TAC[RH_HORIZONTAL_MASS; RH_ANGULAR_INTEGRAL_MONO_AE;
              RH_COMPARISON_APERTURE_MASS_HORIZONTAL_INTEGRABLE;
              rh_aperture_profile]);;

let RH_APERTURE_MASS_LE_ONE = prove
 (`rh_aperture_mass <= &1`,
  ASM_SMT_TAC[RH_MUL_APERTURE_MASS_LE; RH_HORIZONTAL_MASS;
    RH_COMPARISON_APERTURE_MASS_HORIZONTAL_INTEGRABLE]);;
