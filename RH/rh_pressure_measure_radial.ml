(* ========================================================================= *)
(* The sharp radial majorant, nu_t <= Lambda (a lemma of the ERH paper): at  *)
(* every scale t the Bose measure is dominated by the radial measure Lambda  *)
(* (density inv(2 norm(x)^3)).                                               *)
(*                                                                           *)
(* Encoding. Measures are integration data with the Bochner convention: the  *)
(* Bose measure rh_bose_integrable t, rh_bose_integral t                     *)
(* (RH/rh_pressure_measure_defs.ml; the zero measure for t <= 0) and the     *)
(* radial measure rh_radial_integrable, rh_radial_integral                   *)
(* (RH/rh_angular_defs.ml). The inequality of measures is stated through     *)
(* what its users take from it (integrability, the comparison of integrals,  *)
(* and the measure of sets, which is the case of indicators): every          *)
(* radial-integrable f is Bose integrable, and for nonnegative f the Bose    *)
(* integral is at most the radial integral (RH_BOSE_LE_RADIAL).              *)
(* RH_BOSE_RADIAL_VERTICAL is an internal lemma.                             *)
(* The measurability of the density (RH_BOSE_RADIAL_DENSITY_MEASURABLE) is   *)
(* that of RH/rh_pressure_measure_projection.ml.                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 11 theorems of this file are kept.   *)

type_invention_error := false;;
needs "RH/rh_pressure_measure_hyperbolic.ml";;
needs "RH/rh_angular_polar.ml";;
needs "RH/rh_pressure_measure_projection.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The vertical integral of inv(pi (a^2 + z^2)^2) is inv(2 a^3).             *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_RADIAL_VERTICAL_BOUND = prove
 (`!a z. ~(z = &0) ==> abs(z / (a pow 2 + z pow 2)) <= inv(abs z)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `a:real` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `z:real` REAL_LT_POW_2) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 < abs z /\ &0 < a pow 2 + z pow 2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`;
    REAL_ARITH `inv x = &1 / x`; RAT_LEMMA4; GSYM REAL_POW_2;
    REAL_POW2_ABS] THEN ASM_REAL_ARITH_TAC);;

let RH_BOSE_RADIAL_VERTICAL_LIMITS = prove
 (`!a. ((\z. z / (a pow 2 + z pow 2)) ---> &0) at_posinfinity /\
       ((\z. z / (a pow 2 + z pow 2)) ---> &0) at_neginfinity`,
  GEN_TAC THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REALLIM_AT_NEGINFINITY;
              REAL_SUB_RZERO] THEN
  CONJ_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THENL
   [EXISTS_TAC `inv e + &1`; EXISTS_TAC `--(inv e + &1)`] THEN
  (X_GEN_TAC `z:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
   SUBGOAL_THEN `&0 < inv e` ASSUME_TAC THENL
    [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
   SUBGOAL_THEN `inv e < abs z /\ ~(z = &0)` STRIP_ASSUME_TAC THENL
    [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
   TRANS_TAC REAL_LET_TRANS `inv(abs z)` THEN
   ASM_SIMP_TAC[RH_BOSE_RADIAL_VERTICAL_BOUND] THEN
   GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
   MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC[]));;

let RH_BOSE_RADIAL_ATN_LIMITS = prove
 (`!a. &0 < a
       ==> ((\z. atn(z / a)) ---> pi / &2) at_posinfinity /\
           ((\z. atn(z / a)) ---> --(pi / &2)) at_neginfinity`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC REALLIM_ATN_AT_POSINFINITY THEN MP_TAC REALLIM_ATN_AT_NEGINFINITY THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REALLIM_AT_NEGINFINITY] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `b * a` THEN
    ASM_SMT_TAC[real_ge; REAL_LE_RDIV_EQ];
    FIRST_X_ASSUM(K ALL_TAC o SPEC `e:real`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `b * a` THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ]]);;

let RH_BOSE_RADIAL_VERTICAL = prove
 (`!a. &0 < a
       ==> ((\z. inv(pi * (a pow 2 + z pow 2) pow 2)) has_real_integral
            inv(&2 * a pow 3)) (:real)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z. inv(&2 * pi * a pow 2) *
         (z / (a pow 2 + z pow 2) + inv a * atn(z / a))`;
    `\z. inv(pi * (a pow 2 + z pow 2) pow 2)`;
    `inv(&2 * pi * a pow 2) * (&0 + inv a * (pi / &2))`;
    `inv(&2 * pi * a pow 2) * (&0 + inv a * --(pi / &2))`]
   HAS_REAL_INTEGRAL_DERIVATIVE_UNIV) THEN
  MP_TAC(SPEC `a:real` RH_BOSE_RADIAL_VERTICAL_LIMITS) THEN
  MP_TAC(SPEC `a:real` RH_BOSE_RADIAL_ATN_LIMITS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:real` THEN
      SUBGOAL_THEN `&0 < a pow 2 + z pow 2 /\ &0 < &1 + (z / a) pow 2`
      STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_POW_LT; REAL_LE_POW_2];
        ALL_TAC] THEN
      REAL_DIFF_TAC THEN
      UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `&0 < a pow 2 + z pow 2` THEN
      UNDISCH_TAC `&0 < &1 + (z / a) pow 2` THEN MP_TAC PI_POS THEN
      CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[REALLIM_LMUL; REALLIM_ADD];
      ASM_SIMP_TAC[REALLIM_LMUL; REALLIM_ADD]];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < a` THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The planar density: integrability, bounds and measurability.              *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_RADIAL_KERNEL_CONTINUOUS = prove
 (`!t a z. &0 < t /\ &0 < a
           ==> (\z. rh_bose_measure_kernel t (sqrt(a pow 2 + z pow 2)))
               real_continuous atreal z`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
  REWRITE_TAC[rh_bose_measure_kernel] THEN REAL_DIFFERENTIABLE_TAC THEN
  ASM_SMT_TAC[REAL_POW_LT; REAL_LE_POW_2; REAL_LT_DIV; SQRT_POS_LT; REAL_LT_MUL;
    PI_POS; RH_BOSE_SINH_POS]);;

let RH_BOSE_RADIAL_VERTICAL_KERNEL = prove
 (`!t a. &0 < t /\ &0 < a
         ==> (\z. max (rh_bose_measure_kernel t (sqrt(a pow 2 + z pow 2)))
                      (&0))
             absolutely_real_integrable_on (:real) /\
             &0 <= real_integral (:real)
                     (\z. max (rh_bose_measure_kernel t
                                 (sqrt(a pow 2 + z pow 2))) (&0)) /\
             real_integral (:real)
               (\z. max (rh_bose_measure_kernel t (sqrt(a pow 2 + z pow 2)))
                        (&0)) <= inv(&2 * a pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. &0 <= rh_bose_measure_kernel t (sqrt(a pow 2 + z pow 2)) /\
        rh_bose_measure_kernel t (sqrt(a pow 2 + z pow 2)) <=
        inv(pi * (a pow 2 + z pow 2) pow 2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_BOSE_MEASURE_KERNEL_NONNEG; RH_BOSE_MEASURE_KERNEL_LE;
     SQRT_POS_LT; REAL_POW_POW; SQRT_POW_2; real_div;
     REAL_MUL_LID; REAL_POW_LT; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. max (rh_bose_measure_kernel t (sqrt(a pow 2 + z pow 2))) (&0)) =
    (\z. rh_bose_measure_kernel t (sqrt(a pow 2 + z pow 2)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. inv(pi * (a pow 2 + z pow 2) pow 2)) real_integrable_on (:real)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[real_integrable_on; RH_BOSE_RADIAL_VERTICAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. rh_bose_measure_kernel t (sqrt(a pow 2 + z pow 2)))
    absolutely_real_integrable_on (:real)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC
      REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\z. inv(pi * (a pow 2 + z pow 2) pow 2)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET;
        REAL_CLOSED_UNIV; REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT;
        REAL_OPEN_UNIV; RH_BOSE_RADIAL_KERNEL_CONTINUOUS];
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`]];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_INTEGRAL_POS; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
    REAL_INTEGRAL_LE; REAL_INTEGRAL_UNIQUE;
    RH_BOSE_RADIAL_VERTICAL]);;

let RH_BOSE_RADIAL_DENSITY_FACTS = prove
 (`!t p:real^2.
        &0 < t
        ==> &0 <= rh_bose_measure_density t p /\
            (~(p = vec 0)
             ==> rh_bose_measure_density t p =
                 real_integral (:real)
                   (\z. max (rh_bose_measure_kernel t
                               (sqrt(norm p pow 2 + z pow 2))) (&0)) /\
                 rh_bose_measure_density t p <= inv(&2 * norm p pow 3))`,
  ASM_SMT_TAC[rh_bose_measure_density; REAL_INTEGRAL_POS;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; RH_BOSE_RADIAL_VERTICAL_KERNEL;
      NORM_POS_LT]);;

let RH_BOSE_RADIAL_DENSITY_MEASURABLE = prove
 (`!t. &0 < t
       ==> (\p. lift(rh_bose_measure_density t p)) measurable_on (:real^2)`,
  MATCH_ACCEPT_TAC RH_BOSE_PROJ_DENSITY_MEASURABLE);;

(* ------------------------------------------------------------------------- *)
(* The radial majorant.                                                      *)
(* ------------------------------------------------------------------------- *)

let RH_BOSE_LE_RADIAL = prove
 (`!t (f:real^2->real).
        rh_radial_integrable f
        ==> rh_bose_integrable t f /\
            ((!x. &0 <= f x) ==> rh_bose_integral t f <= rh_radial_integral f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[rh_radial_integrable]) THEN
  ASM_CASES_TAC `&0 < t` THENL
   [ALL_TAC;
    MP_TAC(SPEC `t:real` RH_BOSE_OF_NONPOS) THEN
    ASM_SMT_TAC[rh_radial_integral; INTEGRAL_DROP_POS;
      ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP; REAL_LE_MUL;
      REAL_LE_INV_EQ; NORM_POS_LE; REAL_POW_LE]] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_BOSE_MEASURE_BOSE_DEF th]) THEN
  SUBGOAL_THEN `(\x. lift((f:real^2->real) x)) measurable_on (:real^2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\x:real^2. lift(&2 * norm x pow 3)`;
      `\x. lift(inv(&2 * norm x pow 3) * (f:real^2->real) x)`;
      `(:real^2)`] MEASURABLE_ON_DROP_MUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
        REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
        MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
        REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_LIFT_NORM];
        FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [ABSOLUTELY_INTEGRABLE_MEASURABLE])];
      ALL_TAC] THEN
    BETA_TAC THEN REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] MEASURABLE_ON_SPIKE) THEN
    MAP_EVERY EXISTS_TAC
     [`\x:real^2. (&2 * norm x pow 3) %
                  lift(inv(&2 * norm x pow 3) * (f:real^2->real) x)`;
      `{vec 0:real^2}`] THEN
    ASM_REWRITE_TAC[NEGLIGIBLE_SING; IN_DIFF; IN_UNIV; IN_SING] THEN
    X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `&0 < norm(x:real^2)` MP_TAC THENL
     [ASM_REWRITE_TAC[NORM_POS_LT]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p. lift(rh_bose_measure_density t p * (f:real^2->real) p))
    absolutely_integrable_on (:real^2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] ABSOLUTELY_INTEGRABLE_SPIKE) THEN
    MAP_EVERY EXISTS_TAC
     [`\p:real^2. lift(if p = vec 0 then &0
                       else rh_bose_measure_density t p * f p)`;
      `{vec 0:real^2}`] THEN
    REWRITE_TAC[NEGLIGIBLE_SING; IN_DIFF; IN_UNIV; IN_SING] THEN
    CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC
     `\p:real^2. lift(norm(lift(inv(&2 * norm p pow 3) * f p)))` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] MEASURABLE_ON_SPIKE) THEN
      ASM_SMT_TAC[NEGLIGIBLE_SING; MEASURABLE_ON_DROP_MUL;
        RH_BOSE_RADIAL_DENSITY_MEASURABLE; LIFT_DROP;
        LIFT_CMUL];
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[LIFT_DROP; NORM_LIFT; REAL_ABS_MUL;
        REAL_LE_RMUL; RH_BOSE_RADIAL_DENSITY_FACTS]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_radial_integral] THEN DISCH_TAC THEN
  MATCH_MP_TAC INTEGRAL_DROP_LE_AE THEN EXISTS_TAC `{vec 0:real^2}` THEN
  ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; NEGLIGIBLE_SING; LIFT_DROP;
    REAL_LE_RMUL; RH_BOSE_RADIAL_DENSITY_FACTS]);;
