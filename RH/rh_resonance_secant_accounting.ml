(* ========================================================================= *)
(* Integration for the two-cost comparison. A change of variables (vertical  *)
(* reflection and scaling) makes the conditioning cost cancel against part   *)
(* of the saving on the completion side; integrating a homogeneous majorant  *)
(* for their sum plus the gain gives the D0 cancellation of the manuscript.  *)
(* The two-cost comparison then bounds the price at c(1 + sigma) from        *)
(* below, and convexity extends the bound to the right (the price secant).   *)
(*                                                                           *)
(*   RH_RESONANCE_SECANT_MEASURABLE_Y_WALL   rh_resonance_secant_y_wall p    *)
(*                                           is measurable                   *)
(*   RH_RESONANCE_SECANT_MEASURABLE_DEPTH    rh_resonance_secant_depth q p   *)
(*                                           is measurable                   *)
(*   rh_resonance_secant_charge q p          the radial integral of          *)
(*                                           rh_resonance_secant_bill q p    *)
(*   rh_resonance_secant_finish q p          the radial integral of          *)
(*                                           rh_resonance_secant_deficit q p *)
(*                                           over the shell                  *)
(*   RH_RESONANCE_SECANT_PRICE_SECANT        the price secant                *)
(*                                                                           *)
(* Encoding: the functions of RH/rh_resonance_secant_budget.ml (they take q  *)
(* explicitly), the radial measure of RH/rh_angular_defs.ml and              *)
(* RH/rh_angular_radial.ml: the integral against the radial measure is       *)
(* rh_radial_integral, an integral over the shell is the integral of the     *)
(* integrand times the indicator of rh_resonance_secant_shell q p; that g    *)
(* is measurable is (lift o g) measurable_on (:real^2). The cone integral    *)
(* and the aperture mass are rh_resonance_cone_integral                      *)
(* (RH/rh_resonance_secant_cone.ml) and rh_aperture_mass                     *)
(* (RH/rh_comparison_aperture.ml). Convexity on the positive half line is    *)
(* E real_convex_on {t | &0 < t}. The parameters are p with                  *)
(* rh_resonance_params q p (a hypothesis where the proof uses the parameter  *)
(* bounds); the logarithm of q is log(&q) (q >= 2 by the parameter bounds).  *)
(* The lemmas RH_RESONANCE_SECANT_ACCOUNTING_... serve the proofs            *)
(* (RH/rh_resonance_secant_proof.ml also cites                               *)
(* RH_RESONANCE_SECANT_ACCOUNTING_MEAS).                                     *)
(* RH/rh_comparison_aperture_mass.ml and RH/rh_reflection_mirror_strip.ml    *)
(* are loaded for the proofs (RH_APERTURE_MASS_POS, RH_APERTURE_MASS_LE_ONE, *)
(* the reflection rh_reflection_mirror_refl_y).                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_angular_defs.ml";;
needs "RH/rh_resonance_secant_budget.ml";;
needs "RH/rh_resonance_secant_cone.ml";;
needs "RH/rh_comparison_aperture.ml";;
needs "RH/rh_price_geometry_axis.ml";;
needs "RH/rh_angular_radial.ml";;
needs "RH/rh_angular_transform.ml";;
needs "RH/rh_resonance_geometry_tactic.ml";;
needs "RH/rh_comparison_aperture_mass.ml";;
needs "RH/rh_reflection_mirror_strip.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_RESONANCE_SECANT_ACCOUNTING_COMPONENT = prove
 (`!i. continuous_map (euclidean,euclideanreal) (\P:real^2. P$i)`,
  ASM_SMT_TAC[CONTINUOUS_MAP_EUCLIDEAN_COMPONENT; CONTINUOUS_MAP_ID]);;

let RH_RESONANCE_SECANT_ACCOUNTING_LIFT = prove
 (`!f:real^2->real.
        continuous_map (euclidean,euclideanreal) f
        ==> (lift o f) continuous_on (:real^2)`,
  REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN]);;

let RH_RESONANCE_SECANT_ACCOUNTING_MEAS = prove
 (`!f:real^2->real.
        continuous_map (euclidean,euclideanreal) f
        ==> (lift o f) measurable_on (:real^2)`,
  MESON_TAC[RH_RESONANCE_SECANT_ACCOUNTING_LIFT; CONTINUOUS_IMP_MEASURABLE_ON]);;

let RH_RESONANCE_SECANT_ACCOUNTING_TAPER = prove
 (`!q p a. rh_resonance_params q p
           ==> continuous_map (euclideanreal,euclideanreal)
                 (rh_resonance_secant_taper q p a)`,
  ASM_SMT_TAC[RH_RESONANCE_SECANT_CONTINUOUS_TAPER; REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP;
              SUBTOPOLOGY_UNIV]);;
let RH_RESONANCE_SECANT_ACCOUNTING_COMPOSE = prove
 (`!(g:real->real) (h:real^2->real).
        continuous_map (euclidean,euclideanreal) h /\
        continuous_map (euclideanreal,euclideanreal) g
        ==> continuous_map (euclidean,euclideanreal) (\x. g (h x))`,
  ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; o_DEF]);;

let RH_RESONANCE_SECANT_ACCOUNTING_CONT = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> continuous_map (euclidean,euclideanreal)
              (rh_resonance_secant_y_wall p) /\
            continuous_map (euclidean,euclideanreal)
              (rh_resonance_secant_wall p) /\
            continuous_map (euclidean,euclideanreal)
              (rh_resonance_secant_rho p) /\
            continuous_map (euclidean,euclideanreal)
              (rh_resonance_secant_major p) /\
            continuous_map (euclidean,euclideanreal)
              (rh_resonance_secant_reclaim q p) /\
            continuous_map (euclidean,euclideanreal)
              (rh_resonance_secant_bill q p)`,
  let ctac =
    REPEAT(FIRST
     [MATCH_ACCEPT_TAC RH_RESONANCE_SECANT_ACCOUNTING_COMPONENT;
      MATCH_ACCEPT_TAC CONTINUOUS_MAP_REAL_CONST;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MIN THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_RMUL;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_MUL THEN CONJ_TAC;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG;
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_ABS]) in
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `&0` o
    MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_TAPER) THEN
  REPEAT CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_resonance_secant_y_wall; rh_resonance_secant_wall;
              rh_resonance_secant_rho; rh_resonance_secant_major;
              rh_resonance_secant_reclaim; rh_resonance_secant_baseline;
              rh_resonance_secant_bill; rh_resonance_secant_seed;
              real_div] THEN
  ctac THEN
  MATCH_MP_TAC RH_RESONANCE_SECANT_ACCOUNTING_COMPOSE THEN
  ASM_REWRITE_TAC[] THEN ctac);;
let RH_RESONANCE_SECANT_ACCOUNTING_RHO_CLOSED = prove
 (`!q (p:num#real) a b.
        rh_resonance_params q p
        ==> closed {P:real^2 | rh_resonance_secant_rho p P IN real_interval[a,b]}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{P:real^2 | rh_resonance_secant_rho p P IN real_interval[a,b]} =
    {P | (lift o rh_resonance_secant_rho p) P IN interval[lift a,lift b]}`
  SUBST1_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL; IN_INTERVAL_1;
                o_THM; LIFT_DROP];
    ALL_TAC] THEN
  ASM_SMT_TAC[CONTINUOUS_CLOSED_PREIMAGE_UNIV; CLOSED_INTERVAL;
    CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; RH_RESONANCE_SECANT_ACCOUNTING_LIFT;
    RH_RESONANCE_SECANT_ACCOUNTING_CONT]);;

let RH_RESONANCE_SECANT_ACCOUNTING_TARGET = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> lebesgue_measurable (rh_resonance_secant_target q p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_resonance_secant_target] THEN
  MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN
  REWRITE_TAC[RH_MEASURABLE_SET_APERTURE; rh_resonance_secant_band] THEN
  MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
  ASM_SIMP_TAC[RH_RESONANCE_SECANT_ACCOUNTING_RHO_CLOSED]);;

let RH_RESONANCE_SECANT_MEASURABLE_Y_WALL = prove
 (`!p:num#real. (lift o rh_resonance_secant_y_wall p) measurable_on (:real^2)`,
  GEN_TAC THEN
  MATCH_MP_TAC RH_RESONANCE_SECANT_ACCOUNTING_MEAS THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[rh_resonance_secant_y_wall] THEN
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC RH_RESONANCE_SECANT_ACCOUNTING_COMPONENT;
  MATCH_ACCEPT_TAC CONTINUOUS_MAP_REAL_CONST;
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN CONJ_TAC;
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN CONJ_TAC;
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN CONJ_TAC;
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL]));;

let RH_RESONANCE_SECANT_MEASURABLE_DEPTH = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> (lift o rh_resonance_secant_depth q p) measurable_on (:real^2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_CONT) THEN
  SUBGOAL_THEN
   `lift o rh_resonance_secant_depth q p =
  (\P. (lift (rh_resonance_secant_wall p P) +
        lift (rh_resonance_secant_reclaim q p P)) +
       (if P IN rh_resonance_secant_target q p
        then lift(((rh_resonance_params_c p * rh_resonance_params_sigma p) *
                   rh_resonance_secant_beta q p) * P$1)
        else vec 0))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[o_THM; rh_resonance_secant_depth; rh_resonance_secant_gain;
                LIFT_ADD; LIFT_NUM];
  ALL_TAC] THEN
  MATCH_MP_TAC MEASURABLE_ON_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_ADD THEN CONJ_TAC THEN
  REWRITE_TAC[GSYM(ISPECL [`lift`; `f:real^2->real`] o_THM)] THEN
  ASM_SMT_TAC[ETA_AX; RH_RESONANCE_SECANT_ACCOUNTING_MEAS];
  MATCH_MP_TAC MEASURABLE_ON_RESTRICT THEN
  ASM_SMT_TAC[RH_RESONANCE_SECANT_ACCOUNTING_TARGET; RH_RESONANCE_SECANT_ACCOUNTING_MEAS;
              o_DEF; CONTINUOUS_MAP_REAL_LMUL;
              RH_RESONANCE_SECANT_ACCOUNTING_COMPONENT]]);;

let rh_resonance_secant_charge = new_definition
 `rh_resonance_secant_charge (q:num) (p:num#real) =
    rh_radial_integral (rh_resonance_secant_bill q p)`;;

let rh_resonance_secant_finish = new_definition
 `rh_resonance_secant_finish (q:num) (p:num#real) =
    rh_radial_integral
      (\P:real^2. if P IN rh_resonance_secant_shell q p
                  then rh_resonance_secant_deficit q p P else &0)`;;

let RH_RESONANCE_SECANT_ACCOUNTING_RADIAL_LIN = prove
 (`!f g:real^2->real.
        rh_radial_integrable f /\ rh_radial_integrable g
        ==> rh_radial_integrable (\x. f x + g x) /\
            rh_radial_integral (\x. f x + g x) =
            rh_radial_integral f + rh_radial_integral g /\
            rh_radial_integrable (\x. f x - g x) /\
            rh_radial_integral (\x. f x - g x) =
            rh_radial_integral f - rh_radial_integral g`,
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[rh_radial_integrable; rh_radial_integral; REAL_ADD_LDISTRIB;
    REAL_SUB_LDISTRIB; LIFT_ADD; LIFT_SUB; ABSOLUTELY_INTEGRABLE_ADD;
    ABSOLUTELY_INTEGRABLE_SUB; INTEGRAL_ADD; INTEGRAL_SUB;
    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; DROP_ADD; DROP_SUB]);;

let RH_RESONANCE_SECANT_ACCOUNTING_RADIAL_MONO = prove
 (`!f g:real^2->real.
        rh_radial_integrable f /\ rh_radial_integrable g /\
        (!x. f x <= g x)
        ==> rh_radial_integral f <= rh_radial_integral g`,
  ASM_SMT_TAC[rh_radial_integrable; rh_radial_integral; INTEGRAL_DROP_LE;
              ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP; REAL_LE_LMUL;
              REAL_LE_INV_EQ; REAL_POW_LE; NORM_POS_LE]);;

let RH_RESONANCE_SECANT_ACCOUNTING_RADIAL_POS = prove
 (`!f:real^2->real. (!x. &0 <= f x) ==> &0 <= rh_radial_integral f`,
  ASM_SMT_TAC[rh_radial_integral; INTEGRAL_DROP_POS;
              ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP; rh_radial_integrable;
              REAL_LE_MUL; REAL_LE_INV_EQ; REAL_POW_LE; NORM_POS_LE]);;

let RH_RESONANCE_SECANT_ACCOUNTING_MAJOR_SMUL = prove
 (`!(p:num#real) r (P:real^2).
        &0 < r
        ==> rh_resonance_secant_major p (r % P) =
            r * rh_resonance_secant_major p P`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_resonance_secant_major; rh_resonance_secant_wall;
              VECTOR_MUL_COMPONENT] THEN
  ASM_SMT_TAC[REAL_LT_IMP_LE; REAL_MAX_LMUL_POS; REAL_SUB_LDISTRIB]);;

let RH_RESONANCE_SECANT_ACCOUNTING_MAJOR_SHELL = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> rh_radial_integrable
              (\P. if P IN rh_resonance_secant_shell q p
                   then rh_resonance_secant_major p P else &0) /\
            rh_radial_integral
              (\P. if P IN rh_resonance_secant_shell q p
                   then rh_resonance_secant_major p P else &0) =
            log(&q) * rh_angular_integral (rh_resonance_secant_major p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[rh_resonance_secant_shell; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
  MP_TAC(ISPECL [`&1`; `&q`; `rh_resonance_secant_rho p`;
                 `rh_resonance_secant_major p`] RH_SHELL_INTEGRAL) THEN
  REWRITE_TAC[LOG_1; REAL_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[REAL_LT_01] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_CONT) THEN
  ASM_SIMP_TAC[RH_RESONANCE_SECANT_ACCOUNTING_LIFT;
               RH_RESONANCE_SECANT_ACCOUNTING_MAJOR_SMUL] THEN
  ASM_SMT_TAC[RH_RESONANCE_SECANT_QONE; RH_RESONANCE_SECANT_RHO_SMUL;
    RH_RESONANCE_SECANT_RHO_POS; rh_resonance_secant_major;
    rh_resonance_secant_wall; VEC_COMPONENT]);;

let RH_RESONANCE_SECANT_ACCOUNTING_STRIP_EST = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p /\ norm P = &1
        ==> rh_resonance_secant_major p P <=
            (if &0 < P$1 /\ P$1 < P$2 then P$2 - P$1 else &0) +
            (&2 * (if abs(vector[&1; &0] dot P) <= &2 / rh_resonance_params_w p
                   then &1 else &0) +
             (&2 * rh_resonance_params_c p) *
             (if abs(vector[&1; --(&1)] dot P) <= &2 * rh_resonance_params_c p
              then &1 else &0))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DOT_2; VECTOR_2; REAL_MUL_LZERO; REAL_ADD_RID; REAL_MUL_LID;
              REAL_ARITH `x + --(&1) * y = x - y`] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_W_GE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_C_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_C_LE) THEN
  SUBGOAL_THEN `abs((P:real^2)$1) <= &1 /\ abs(P$2) <= &1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[COMPONENT_LE_NORM; DIMINDEX_2; ARITH_RULE `1 <= 1 /\ 1 <= 2 /\ 2 <= 2`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs((P:real^2)$1) <= &2 / rh_resonance_params_w p <=>
    abs(rh_resonance_params_w p * P$1) <= &2`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_ABS_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&0 <= (P:real^2)$1 ==> &0 <= rh_resonance_params_w p * P$1) /\
    (P$1 <= &0 ==> rh_resonance_params_w p * P$1 <= &0) /\
    (&0 <= P$1 ==> &0 <= rh_resonance_params_c p * P$1) /\
    (P$1 <= &0 ==> rh_resonance_params_c p * P$1 <= &0) /\
    rh_resonance_params_c p * P$1 <= rh_resonance_params_c p`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY DISCH_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `x <= &0 <=> &0 <= --x`; GSYM REAL_MUL_RNEG] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ARITH `x <= &0 <=> &0 <= --x`; GSYM REAL_MUL_RNEG] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_secant_major; rh_resonance_secant_wall;
              REAL_MUL_LNEG] THEN
  REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_ACCOUNTING_IND = prove
 (`!(S:real^2->bool) (f:real^2->real).
        real_lebesgue_measurable {t | vector[cos t; sin t]:real^2 IN S} /\
        continuous_map (euclidean,euclideanreal) f
        ==> rh_angular_integrable (\P. if P IN S then f P else &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_CONTINUOUS_INTEGRABLE_ANGULAR) THEN
  REWRITE_TAC[rh_angular_integrable] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t. if vector[cos t; sin t]:real^2 IN S
         then f(vector[cos t; sin t]) else &0) =
    (\t. (if vector[cos t; sin t]:real^2 IN S then &1 else &0) *
         (f:real^2->real) (vector[cos t; sin t]))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_ON_MEASURABLE_SUBSET THEN
    EXISTS_TAC `(:real)` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; REAL_MEASURABLE_REAL_INTERVAL; REAL_MEASURABLE_ON_CASES;
      REAL_MEASURABLE_ON_CONST];
    REWRITE_TAC[real_bounded; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[]]);;

let RH_RESONANCE_SECANT_ACCOUNTING_STRIP_INT = prove
 (`!(v:real^2) a.
        rh_angular_integrable (\x. if abs(v dot x) <= a then &1 else &0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`{x:real^2 | abs(v dot x) <= a}`; `\x:real^2. &1`]
         RH_RESONANCE_SECANT_ACCOUNTING_IND) THEN
  REWRITE_TAC[IN_ELIM_THM; CONTINUOUS_MAP_REAL_CONST] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[DOT_2; VECTOR_2] THEN
  MP_TAC(ISPECL [`\t. abs((v:real^2)$1 * cos t + v$2 * sin t)`; `a:real`]
         RH_COMPARISON_APERTURE_MASS_HALFSPACES) THEN
  ASM_SIMP_TAC[REAL_CONTINUOUS_ON_ABS; REAL_CONTINUOUS_ON_ADD; REAL_CONTINUOUS_ON_LMUL;
    REAL_CONTINUOUS_ON_SIN; REAL_CONTINUOUS_ON_COS]);;

let RH_RESONANCE_SECANT_ACCOUNTING_CONE_INT = prove
 (`rh_angular_integrable
     (\P:real^2. if &0 < P$1 /\ P$1 < P$2 then P$2 - P$1 else &0)`,
  MP_TAC(ISPECL [`{P:real^2 | &0 < P$1 /\ P$1 < P$2}`; `\P:real^2. P$2 - P$1`]
         RH_RESONANCE_SECANT_ACCOUNTING_IND) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[VECTOR_2] THEN
    SUBGOAL_THEN `{t | &0 < cos t /\ cos t < sin t} =
                  {t | --(cos t) < &0} INTER {t | cos t - sin t < &0}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LEBESGUE_MEASURABLE_INTER; RH_COMPARISON_APERTURE_MASS_HALFSPACES;
      REAL_CONTINUOUS_ON_NEG; REAL_CONTINUOUS_ON_SUB; REAL_CONTINUOUS_ON_SIN;
      REAL_CONTINUOUS_ON_COS];
    ASM_SMT_TAC[CONTINUOUS_MAP_REAL_SUB; RH_RESONANCE_SECANT_ACCOUNTING_COMPONENT]]);;

let RH_RESONANCE_SECANT_ACCOUNTING_MAJOR_EST = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> rh_angular_integral (rh_resonance_secant_major p) <=
            rh_resonance_cone_integral +
            (&16 / rh_resonance_params_w p +
             &16 * rh_resonance_params_c p pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_W_GE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_C_POS) THEN
  ABBREV_TAC `Mf = \P:real^2. if &0 < P$1 /\ P$1 < P$2 then P$2 - P$1 else &0` THEN
  ABBREV_TAC `Vf = \P:real^2. if abs(vector[&1; &0] dot P) <=
                                  &2 / rh_resonance_params_w p
                               then &1 else &0` THEN
  ABBREV_TAC `Df = \P:real^2. if abs(vector[&1; --(&1)] dot P) <=
                                  &2 * rh_resonance_params_c p
                               then &1 else &0` THEN
  SUBGOAL_THEN
   `rh_angular_integrable Mf /\ rh_angular_integrable Vf /\
    rh_angular_integrable Df`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_SECANT_ACCOUNTING_CONE_INT;
                RH_RESONANCE_SECANT_ACCOUNTING_STRIP_INT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Vf:real^2->real`; `&2`] RH_ANGULAR_INTEGRAL_CMUL) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`\P:real^2. &2 * Vf P`;
                 `\P:real^2. (&2 * rh_resonance_params_c p) * Df P`]
         RH_ANGULAR_INTEGRAL_ADD) THEN
  ASM_SIMP_TAC[RH_ANGULAR_INTEGRAL_CMUL] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `rh_angular_integral (\P:real^2. Mf P + (&2 * Vf P + (&2 *
    rh_resonance_params_c p) * Df P))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_ANGULAR_INTEGRAL_MONO_AE THEN
    ASM_SIMP_TAC[RH_ANGULAR_INTEGRAL_ADD] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR; RH_RESONANCE_SECANT_ACCOUNTING_CONT];
      MAP_EVERY EXPAND_TAC ["Mf"; "Vf"; "Df"] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[RH_RESONANCE_SECANT_ACCOUNTING_STRIP_EST]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_ANGULAR_INTEGRAL_ADD; rh_resonance_cone_integral] THEN
  SUBGOAL_THEN
   `rh_angular_integral Vf <= &4 * (&2 / rh_resonance_params_w p) /\
    rh_angular_integral Df <= &4 * (&2 * rh_resonance_params_c p)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Vf"; "Df"] THEN CONJ_TAC THEN
    MATCH_MP_TAC RH_ANGULAR_REAL_STRIP_LE THEN
    (CONJ_TAC THENL
      [ASM_SMT_TAC[COMPONENT_LE_NORM; VECTOR_2];
       TRY(MATCH_MP_TAC REAL_LE_DIV) THEN ASM_REAL_ARITH_TAC]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&2 * rh_resonance_params_c p`; `rh_angular_integral Df`;
                 `&4 * (&2 * rh_resonance_params_c p)`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[]);;

let RH_RESONANCE_SECANT_ACCOUNTING_APERTURE_SMUL = prove
 (`!r (P:real^2). &0 < r ==> (r % P IN rh_aperture <=> P IN rh_aperture)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_aperture; IN_ELIM_THM; VECTOR_MUL_COMPONENT;
    REAL_ARITH `&2 * (r * x) = r * (&2 * x)`; REAL_ARITH `&3 * (r * x) = r * (&3 * x)`;
    REAL_LT_MUL_EQ; REAL_LE_LMUL_EQ]);;

let RH_RESONANCE_SECANT_ACCOUNTING_GAIN_SHELL = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> rh_radial_integrable
              (\P. if P IN rh_resonance_secant_shell q p
                   then rh_resonance_secant_gain q p P else &0) /\
            rh_radial_integral
              (\P. if P IN rh_resonance_secant_shell q p
                   then rh_resonance_secant_gain q p P else &0) =
            (rh_resonance_params_c p * rh_resonance_params_sigma p) *
            (rh_aperture_mass *
             (rh_resonance_secant_beta q p *
              (log(&q - &2 * rh_resonance_params_eta p) -
               log(&1 + &2 * rh_resonance_params_eta p))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ETA_LEMMA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ENDPOINTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_CONT) THEN
  ABBREV_TAC
   `g = (rh_resonance_params_c p * rh_resonance_params_sigma p) *
        rh_resonance_secant_beta q p` THEN
  SUBGOAL_THEN
   `(\P. if P IN rh_resonance_secant_shell q p
         then rh_resonance_secant_gain q p P else &0) =
    (\P. if &1 + &2 * rh_resonance_params_eta p <= rh_resonance_secant_rho p P /\
            rh_resonance_secant_rho p P <= &q - &2 * rh_resonance_params_eta p
         then (\P:real^2. if P IN rh_aperture then g * P$1 else &0) P
         else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `P:real^2` THEN
    REWRITE_TAC[rh_resonance_secant_gain; rh_resonance_secant_target;
                rh_resonance_secant_band; rh_resonance_secant_shell;
                IN_ELIM_THM; IN_INTER; IN_REAL_INTERVAL] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1 + &2 * rh_resonance_params_eta p`;
                 `&q - &2 * rh_resonance_params_eta p`;
                 `rh_resonance_secant_rho p`;
                 `\P:real^2. if P IN rh_aperture then g * P$1 else &0`]
         RH_SHELL_INTEGRAL_OF_INTEGRABLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_RESONANCE_SECANT_ACCOUNTING_MEAS] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[o_DEF; COND_RAND; LIFT_NUM] THEN
      MATCH_MP_TAC MEASURABLE_ON_RESTRICT THEN
      REWRITE_TAC[RH_MEASURABLE_SET_APERTURE] THEN
      MP_TAC(ISPEC `\P:real^2. g * P$1` RH_RESONANCE_SECANT_ACCOUNTING_MEAS) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
      MATCH_ACCEPT_TAC RH_RESONANCE_SECANT_ACCOUNTING_COMPONENT;
      MATCH_MP_TAC RH_APERTURE_INDICATOR_INTEGRABLE_ANGULAR THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
      MATCH_ACCEPT_TAC RH_RESONANCE_SECANT_ACCOUNTING_COMPONENT;
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_RESONANCE_SECANT_RHO_SMUL; REAL_LT_IMP_LE];
      ASM_SMT_TAC[RH_RESONANCE_SECANT_ACCOUNTING_APERTURE_SMUL; VECTOR_MUL_COMPONENT];
      ASM_SMT_TAC[RH_RESONANCE_SECANT_RHO_POS; VEC_COMPONENT]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\P:real^2. if P IN rh_aperture then P$1 else &0`; `g:real`]
         RH_ANGULAR_INTEGRAL_CMUL) THEN
  REWRITE_TAC[RH_COMPARISON_APERTURE_MASS_INTEGRABLE; COND_RAND; REAL_MUL_RZERO;
    GSYM rh_aperture_mass] THEN
  ASM_SMT_TAC[]);;

let RH_RESONANCE_SECANT_ACCOUNTING_RECLAIM_EQ = prove
 (`!q (p:num#real) (P:real^2).
        rh_resonance_params q p
        ==> rh_resonance_secant_reclaim q p P =
            &(rh_resonance_params_k p) *
            rh_resonance_secant_bill q p
              (inv(&(rh_resonance_params_k p)) % rh_reflection_mirror_refl_y P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_KPOS) THEN
  REWRITE_TAC[rh_resonance_secant_reclaim; rh_resonance_secant_baseline;
              rh_resonance_secant_bill; rh_resonance_secant_seed;
              rh_resonance_secant_y_wall; VECTOR_MUL_COMPONENT;
              RH_REFLECTION_MIRROR_REFL_Y_ZERO; RH_REFLECTION_MIRROR_REFL_Y_ONE] THEN
  ABBREV_TAC `k = &(rh_resonance_params_k p)` THEN
  SUBGOAL_THEN
   `inv k * (P:real^2)$1 + inv k * --(P$2) = inv k * (P$1 - P$2) /\
    --(rh_resonance_params_t p) * inv k * P$1 - inv k * --(P$2) =
    inv k * (P$2 - rh_resonance_params_t p * P$1)`
  (fun th -> REWRITE_TAC[th]) THENL [CONJ_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv k * (P:real^2)$1 = P$1 / k` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MAX_LMUL_POS] THEN
  MP_TAC(ISPECL [`inv k`;
                 `max ((P:real^2)$1 - P$2) (P$2 - rh_resonance_params_t p * P$1)`;
                 `&0`] REAL_MAX_LMUL_POS) THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `m = max (max ((P:real^2)$1 - P$2)
                           (P$2 - rh_resonance_params_t p * P$1)) (&0)` THEN
  ABBREV_TAC `t = rh_resonance_secant_taper q p (&0) ((P:real^2)$1 / k)` THEN
  ASM_SIMP_TAC[GSYM REAL_MAX_LMUL_POS; REAL_LT_IMP_LE; REAL_MUL_RZERO] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < k` THEN CONV_TAC REAL_FIELD);;

let RH_RESONANCE_SECANT_ACCOUNTING_CANCEL = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> (rh_radial_integrable (rh_resonance_secant_reclaim q p) <=>
             rh_radial_integrable (rh_resonance_secant_bill q p)) /\
            rh_radial_integral (rh_resonance_secant_reclaim q p) =
            rh_radial_integral (rh_resonance_secant_bill q p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_KPOS) THEN
  SUBGOAL_THEN
   `rh_resonance_secant_reclaim q p =
    (\x. &(rh_resonance_params_k p) *
         rh_resonance_secant_bill q p
           (inv(&(rh_resonance_params_k p)) % rh_reflection_mirror_refl_y x))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_SECANT_ACCOUNTING_RECLAIM_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[RH_INTEGRAL_COMP_RADIAL; RH_REFLECTION_MIRROR_REFL_Y;
              RH_INTEGRAL_RESCALE_RADIAL]);;

let RH_RESONANCE_SECANT_ACCOUNTING_ACCOUNT = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> rh_resonance_secant_finish q p <=
            log(&q) * (rh_resonance_cone_integral +
                       (&16 / rh_resonance_params_w p +
                        &16 * rh_resonance_params_c p pow 2)) -
            (rh_resonance_secant_charge q p +
             (rh_resonance_params_c p * rh_resonance_params_sigma p) *
             (rh_aperture_mass *
              (rh_resonance_secant_beta q p *
               (log(&q - &2 * rh_resonance_params_eta p) -
                log(&1 + &2 * rh_resonance_params_eta p)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_CONT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_MAJOR_SHELL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_GAIN_SHELL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_CANCEL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_MAJOR_EST) THEN
  ABBREV_TAC `Sh = rh_resonance_secant_shell q p` THEN
  SUBGOAL_THEN
   `!P. ~(P IN Sh) ==> rh_resonance_secant_reclaim q p P = &0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_SECANT_RECLAIM_SUPPORT];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_radial_integrable (rh_resonance_secant_reclaim q p)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RADIAL_DOMINATED THEN
    EXISTS_TAC
     `\P. if P IN Sh then rh_resonance_secant_major p P else &0` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM(ISPECL [`lift`; `f:real^2->real`] o_THM)] THEN
      ASM_SMT_TAC[ETA_AX; RH_RESONANCE_SECANT_ACCOUNTING_MEAS];
      ASM_SMT_TAC[RH_RESONANCE_SECANT_RECLAIM_NONNEG; RH_RESONANCE_SECANT_GAIN_NONNEG;
                  RH_RESONANCE_SECANT_RECLAIM_GAIN_LE]];
    ALL_TAC] THEN
  ABBREV_TAC
   `G = \P. (if P IN Sh then rh_resonance_secant_major p P else &0) -
            (rh_resonance_secant_reclaim q p P +
             (if P IN Sh then rh_resonance_secant_gain q p P else &0))` THEN
  SUBGOAL_THEN
   `rh_radial_integrable G /\
    rh_radial_integral G =
    log(&q) * rh_angular_integral (rh_resonance_secant_major p) -
    (rh_resonance_secant_charge q p +
     (rh_resonance_params_c p * rh_resonance_params_sigma p) *
     (rh_aperture_mass *
      (rh_resonance_secant_beta q p *
       (log(&q - &2 * rh_resonance_params_eta p) -
        log(&1 + &2 * rh_resonance_params_eta p)))))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rh_resonance_secant_reclaim q p`;
                   `\P. if P IN Sh then rh_resonance_secant_gain q p P else &0`]
           RH_RESONANCE_SECANT_ACCOUNTING_RADIAL_LIN) THEN
    ASM_SMT_TAC[RH_RESONANCE_SECANT_ACCOUNTING_RADIAL_LIN; rh_resonance_secant_charge];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!P. &0 <= (\P. if P IN Sh then rh_resonance_secant_deficit q p P else &0) P /\
        (\P. if P IN Sh then rh_resonance_secant_deficit q p P else &0) P <= G P`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_RESONANCE_SECANT_DEFICIT_LE; rh_resonance_secant_deficit];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_radial_integral G` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_resonance_secant_finish; RH_RESONANCE_SECANT_ACCOUNTING_RADIAL_MONO;
     rh_radial_integral; RH_RESONANCE_SECANT_ACCOUNTING_RADIAL_POS];
    ASM_SMT_TAC[REAL_LE_LMUL; LOG_POS; RH_RESONANCE_SECANT_QONE]]);;

let RH_RESONANCE_SECANT_ACCOUNTING_SLOPE_EST = prove
 (`!q (p:num#real).
        rh_resonance_params q p /\
        &1000 * &q pow 2 <= rh_resonance_params_b p
        ==> log(&q) -
            rh_resonance_secant_beta q p *
            (log(&q - &2 * rh_resonance_params_eta p) -
             log(&1 + &2 * rh_resonance_params_eta p)) <=
            inv(rh_resonance_params_b p) / &4`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ETA_LEMMA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_QTWO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_BETA_NONNEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_BETA_LE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_B_LEMMA) THEN
  ABBREV_TAC `e = rh_resonance_params_eta p` THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  SUBGOAL_THEN `log(&q) - log(&q - &2 * e) <= &2 * e` ASSUME_TAC THENL
   [SUBGOAL_THEN `log(&q) - log(&q - &2 * e) =
                  log(&1 + (&2 * e) / (&q - &2 * e))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM LOG_DIV;
                   REAL_ARITH `&2 <= q /\ e <= &1 / &10000 ==> &0 < q - &2 * e`;
                   REAL_ARITH `&2 <= q ==> &0 < q`] THEN
      AP_TERM_TAC THEN
      SUBGOAL_THEN `&0 < &q - &2 * e` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&2 * e) / (&q - &2 * e)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LOG_LE THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ;
                   REAL_ARITH `&2 <= q /\ e <= &1 / &10000 ==> &0 < q - &2 * e`] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x * (q - &1) ==> x <= x * q`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(&1 + &2 * e) <= &2 * e` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_resonance_secant_beta] THEN
  SUBGOAL_THEN `&0 <= &1 - &3 * &q * e` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_resonance_secant_beta]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&4 * e + &3 * (&q * e) * &q` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`&1 - &3 * &q * e`; `log(&q) - log(&q - &2 * e)`; `&2 * e`]
           REAL_LE_LMUL) THEN
    MP_TAC(ISPECL [`&1 - &3 * &q * e`; `log(&1 + &2 * e)`; `&2 * e`]
           REAL_LE_LMUL) THEN
    MP_TAC(ISPECL [`&q * e`; `log(&q)`; `&q`] REAL_LE_LMUL) THEN
    SUBGOAL_THEN `log(&q) <= &q /\ &0 <= &q * e /\ &0 <= &q * e * e`
      STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[LOG_LT_X; REAL_LE_MUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "e" THEN REWRITE_TAC[rh_resonance_params_eta] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_POW_INV; REAL_POW_2] THEN
  ABBREV_TAC `u = inv B` THEN
  SUBGOAL_THEN `&0 < u /\ B * u = &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV; REAL_MUL_RINV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&1000 * &q pow 2`; `B:real`; `u:real`] REAL_LE_RMUL) THEN
  MP_TAC(ISPECL [`&10000`; `B:real`; `u:real`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`(&1000 * &q pow 2) * u`; `&1`; `u:real`] REAL_LE_RMUL) THEN
  MP_TAC(ISPECL [`&10000 * u`; `&1`; `u:real`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REPEAT DISCH_TAC THEN ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_ACCOUNTING_STRIP_COST = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> log(&q) * (&16 / rh_resonance_params_w p +
                       &16 * rh_resonance_params_c p pow 2) +
            inv(rh_resonance_params_b p pow 110) <=
            (rh_resonance_params_c p * rh_resonance_params_sigma p) *
            (inv(rh_resonance_params_b p) / &4)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_B_LEMMA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_QTWO) THEN
  REWRITE_TAC[rh_resonance_params_w; rh_resonance_params_c;
              rh_resonance_params_sigma] THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  REWRITE_TAC[real_div; GSYM REAL_POW_INV; REAL_POW_POW] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  ABBREV_TAC `u = inv B` THEN
  MP_TAC(ISPECL [`&100 * &q`; `B:real`; `u:real`] REAL_LE_RMUL) THEN
  MP_TAC(ISPECL [`&10000`; `B:real`; `u:real`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`4999`; `107`; `u:real`] REAL_POW_MONO_INV) THEN
  MP_TAC(ISPECL [`119`; `107`; `u:real`] REAL_POW_MONO_INV) THEN
  MP_TAC(ISPECL [`110`; `107`; `u:real`] REAL_POW_MONO_INV) THEN
  ASM_SIMP_TAC[ARITH] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`log(&q)`; `&q`; `&16 * u pow 5000 + &16 * u pow 120`]
         REAL_LE_RMUL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LE; LOG_LT_X; REAL_LT_INV];
    DISCH_TAC] THEN
  MP_TAC(ISPECL [`(&100 * &q) * u`; `&1`; `u pow 4999`] REAL_LE_RMUL) THEN
  MP_TAC(ISPECL [`(&100 * &q) * u`; `&1`; `u pow 119`] REAL_LE_RMUL) THEN
  MP_TAC(ISPECL [`&10000 * u`; `&1`; `u pow 106`] REAL_LE_RMUL) THEN
  ASM_SMT_TAC[REAL_POW_LE; REAL_LT_INV; REAL_MUL_RINV]);;

let RH_RESONANCE_SECANT_ACCOUNTING_EXTRAPOLATE = prove
 (`!(E:real->real) a b t k m.
        E real_convex_on {t | &0 < t} /\ &0 < a /\ a < b /\ b < t /\
        E a <= k /\ k + (b - a) * m <= E b
        ==> k + (t - a) * m <= E t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[real_convex_on; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:real`; `t:real`; `(t - b) / (t - a)`;
                                `(b - a) / (t - a)`]) THEN
  SUBGOAL_THEN `&0 < t - a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < t - a` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(t - b) / (t - a) * a + (b - a) / (t - a) * t = b`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < t - a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(t - a) * (E:real->real) b <= (t - b) * E a + (b - a) * E t`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t - a`; `(E:real->real) b`;
                   `(t - b) / (t - a) * (E:real->real) a +
                    (b - a) / (t - a) * E t`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN
    UNDISCH_TAC `&0 < t - a` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t - b`; `(E:real->real) a`; `k:real`] REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`t - a`; `k + (b - a) * m`; `(E:real->real) b`]
         REAL_LE_LMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_ARITH `b < t ==> &0 <= t - b`] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL [`k + (t - a) * m`; `(E:real->real) t`; `b - a`]
         REAL_LE_LMUL_EQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_REAL_ARITH_TAC);;

let RH_RESONANCE_SECANT_ACCOUNTING_SMALL = prove
 (`!q (p:num#real).
        rh_resonance_params q p
        ==> rh_resonance_params_c p * (rh_aperture_mass * log(&q)) <=
            inv(rh_resonance_params_b p) / &2 /\
            rh_resonance_params_c p * (&1 + rh_resonance_params_sigma p) <
            inv(rh_resonance_params_b p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_B_LEMMA) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_QTWO) THEN
  SUBGOAL_THEN `&0 <= log(&q) /\ log(&q) <= &q` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[LOG_POS; LOG_LT_X];
    ALL_TAC] THEN
  MP_TAC RH_APERTURE_MASS_POS THEN MP_TAC RH_APERTURE_MASS_LE_ONE THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `rh_aperture_mass * log(&q) <= rh_resonance_params_b p`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rh_aperture_mass`; `&1`; `log(&q)`] REAL_LE_RMUL) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[rh_resonance_params_c; rh_resonance_params_sigma] THEN
  ABBREV_TAC `B = rh_resonance_params_b p` THEN
  REWRITE_TAC[GSYM REAL_POW_INV] THEN
  ABBREV_TAC `u = inv B` THEN
  SUBGOAL_THEN `&0 < u /\ B * u = &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV; REAL_MUL_RINV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&10000`; `B:real`; `u:real`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `u <= &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`59`; `2`; `u:real`] REAL_POW_MONO_INV) THEN
  MP_TAC(ISPECL [`45`; `0`; `u:real`] REAL_POW_MONO_INV) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH; real_pow] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `u pow 60 <= u pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u pow 60`; `rh_aperture_mass * log(&q)`; `B:real`]
         REAL_LE_LMUL) THEN
  MP_TAC(ISPECL [`&10000 * u`; `&1`; `u:real`] REAL_LE_RMUL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `u pow 60 * B = u pow 59` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `60 = SUC 59`; real_pow] THEN
    UNDISCH_TAC `B * u = &1` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u pow 60`; `&1 + u pow 45`; `&2`] REAL_LE_LMUL) THEN
  ASM_SMT_TAC[REAL_POW_LE]);;

let RH_RESONANCE_SECANT_PRICE_SECANT = prove
 (`!q (p:num#real) tau (E:real->real) n read.
        rh_resonance_params q p /\
        &1000 * &q pow 2 <= rh_resonance_params_b p /\
        inv(rh_resonance_params_b p) <= tau /\ tau <= &1 /\
        E real_convex_on {t | &0 < t} /\
        E (rh_resonance_params_c p) <= &n * rh_resonance_secant_charge q p /\
        &n * (log(&q) * rh_resonance_cone_integral -
              inv(rh_resonance_params_b p pow 110)) <=
        E (rh_resonance_params_c p * (&1 + rh_resonance_params_sigma p)) +
        &n * rh_resonance_secant_finish q p /\
        E tau <= read + &n * rh_resonance_secant_charge q p
        ==> &n * ((tau * rh_aperture_mass) * log(&q) -
                  inv(rh_resonance_params_b p)) <= read`,
  MAP_EVERY X_GEN_TAC [`q:num`; `p:num#real`; `t0:real`; `E:real->real`;
                     `n:num`; `read:real`] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_SMALL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_ACCOUNT) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_SECANT_ACCOUNTING_STRIP_COST) THEN
  MP_TAC(SPEC_ALL RH_RESONANCE_SECANT_ACCOUNTING_SLOPE_EST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_C_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_SIGMA_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_RESONANCE_PARAMS_B_POS) THEN
  MP_TAC RH_APERTURE_MASS_POS THEN MP_TAC RH_APERTURE_MASS_LE_ONE THEN
  REPEAT DISCH_TAC THEN
  ABBREV_TAC `Ch = rh_resonance_secant_charge q p` THEN
  ABBREV_TAC `Fi = rh_resonance_secant_finish q p` THEN
  ABBREV_TAC `Co = rh_resonance_cone_integral` THEN
  ABBREV_TAC `aM = rh_aperture_mass` THEN
  ABBREV_TAC `L = log(&q)` THEN
  ABBREV_TAC `sl = rh_resonance_secant_beta q p *
                 (log(&q - &2 * rh_resonance_params_eta p) -
                  log(&1 + &2 * rh_resonance_params_eta p))` THEN
  ABBREV_TAC `X = &16 / rh_resonance_params_w p +
                &16 * rh_resonance_params_c p pow 2` THEN
  ABBREV_TAC `c = rh_resonance_params_c p` THEN
  ABBREV_TAC `s = rh_resonance_params_sigma p` THEN
  ABBREV_TAC `iB = inv(rh_resonance_params_b p)` THEN
  ABBREV_TAC `iC = inv(rh_resonance_params_b p pow 110)` THEN
  SUBGOAL_THEN `aM * (L - sl) <= iB / &4` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `aM * (iB / &4)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MP_TAC(ISPECL [`aM:real`; `&1`; `iB / &4`] REAL_LE_RMUL) THEN
    ASM_SMT_TAC[REAL_LT_INV]];
  ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c * s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `Ch + (c * s) * (aM * L - iB / &2) + Fi <= L * Co - iC`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c * s`; `aM * (L - sl)`; `iB / &4`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC;
  ALL_TAC] THEN
  MP_TAC(ISPECL [`E:real->real`; `c:real`; `c * (&1 + s)`; `t0:real`;
               `&n * Ch`; `&n * (aM * L - iB / &2)`]
       RH_RESONANCE_SECANT_ACCOUNTING_EXTRAPOLATE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_POS];
  DISCH_TAC] THEN
  SUBGOAL_THEN `(t0 * aM) * L - iB <= (t0 - c) * (aM * L - iB / &2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`t0:real`; `&1`; `iB / &2`] REAL_LE_RMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:real`; `iB:real`] REAL_LE_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC;
  ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_POS]);;
