(* ========================================================================= *)
(* The radial measure Lambda, ray integrals, tails and shells. Lambda is     *)
(* finite away from the origin (RH_RADIAL_LT_TOP); on a shell                *)
(* a <= rho <= b of a homogeneous gauge, the Lambda integral of a            *)
(* homogeneous function of degree one is (log b - log a) times its angular   *)
(* integral (RH_SHELL_INTEGRAL_OF_INTEGRABLE, RH_SHELL_INTEGRAL).            *)
(*                                                                           *)
(* Encoding (RH/rh_angular_defs.ml). Measures are                            *)
(* integration data whose integral is 0 when the function is not             *)
(* integrable: rh_radial_integrable, rh_radial_integral (Lambda),            *)
(* rh_angular_integrable, rh_angular_integral (the angular measure),         *)
(* rh_ray_measure_integrable, rh_ray_measure_integral (the ray measure).     *)
(*  - That Lambda of a set s is finite is integrability of its indicator;    *)
(*    that the complement of s is a neighbourhood of 0 is                    *)
(*    vec 0 IN interior((:real^2) DIFF s). RH_RADIAL_LT_TOP assumes s        *)
(*    Lebesgue measurable.                                                   *)
(*  - Integrability and the integral on a shell are those of f times the     *)
(*    indicator of the shell,                                                *)
(*    \x. if a <= rho x /\ rho x <= b then f x else &0.                      *)
(*  - That f is measurable is (lift o f) measurable_on (:real^2); that f is  *)
(*    continuous is (lift o f) continuous_on (:real^2).                      *)
(*  - The radial integral as an iterated integral is RH_RADIAL_FUBINI of     *)
(*    RH/rh_angular_defs.ml.                                                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_angular_polar.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Ray integrals on r > 0 and domination for the radial measure.             *)
(* ------------------------------------------------------------------------- *)

let RH_RADIAL_RAY_EQ_POS = prove
 (`!f g:real->real.
        (!r. &0 < r ==> f r = g r)
        ==> (rh_ray_measure_integrable f <=> rh_ray_measure_integrable g) /\
            rh_ray_measure_integral f = rh_ray_measure_integral g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[rh_ray_measure_integrable; rh_ray_measure_integral] THEN
  SUBGOAL_THEN
   `!h:real->real.
      ((\r. inv(r pow 2) * h r) absolutely_real_integrable_on {r | &0 < r} <=>
       (\x. if x IN {r | &0 < r} then inv(x pow 2) * h x else &0)
       absolutely_real_integrable_on (:real)) /\
      real_integral {r | &0 < r} (\r. inv(r pow 2) * h r) =
      real_integral (:real)
        (\x. if x IN {r | &0 < r} then inv(x pow 2) * h x else &0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV;
                REAL_INTEGRAL_RESTRICT_UNIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;

let RH_RADIAL_RAY_SHELL_1D = prove
 (`!a b k m.
        &0 < a /\ a <= b /\ &0 < k
        ==> rh_ray_measure_integrable
              (\r. if a <= r * k /\ r * k <= b then r * m else &0) /\
            rh_ray_measure_integral
              (\r. if a <= r * k /\ r * k <= b then r * m else &0) =
            (log b - log a) * m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_ray_measure_integrable; rh_ray_measure_integral] THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV;
                   GSYM REAL_INTEGRAL_RESTRICT_UNIV] THEN
  BETA_TAC THEN SUBGOAL_THEN
   `(\x. if x IN {r | &0 < r}
         then inv(x pow 2) *
              (if a <= x * k /\ x * k <= b then x * m else &0)
         else &0) =
    (\x. if x IN real_interval[a / k,b / k] then m * inv x else &0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `x:real` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN
    ASM_CASES_TAC `&0 < x` THEN ASM_REWRITE_TAC[] THENL
     [COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
      UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
      COND_CASES_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `x * k <= &0` MP_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= --x * k ==> x * k <= &0`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV;
              REAL_INTEGRAL_RESTRICT_UNIV] THEN
  SUBGOAL_THEN `&0 < a / k /\ a / k <= b / k` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV2_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. m * inv x) absolutely_real_integrable_on real_interval[a / k,b / k]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    MP_TAC(ISPECL [`\x:real. x`; `real_interval[a / k,b / k]`]
      REAL_CONTINUOUS_ON_INV) THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_ID; IN_REAL_INTERVAL; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  SUBGOAL_THEN `(log b - log a) * m = m * log(b / k) - m * log(a / k)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LOG_DIV];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN
  STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LOG THEN ASM_REAL_ARITH_TAC);;

let RH_RADIAL_SHELL_RAY = prove
 (`!a b (rho:real^2->real) (f:real^2->real).
        &0 < a /\ a <= b /\
        (!r x. &0 < r ==> rho(r % x) = r * rho x) /\
        (!r x. &0 < r ==> f(r % x) = r * f x) /\
        (!x. rho x <= &0 ==> f x = &0)
        ==> !u. rh_ray_measure_integrable
                  (\r. if a <= rho(r % u) /\ rho(r % u) <= b
                       then f(r % u) else &0) /\
                rh_ray_measure_integral
                  (\r. if a <= rho(r % u) /\ rho(r % u) <= b
                       then f(r % u) else &0) =
                (log b - log a) * f u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `u:real^2` THEN
  MP_TAC(ISPECL
   [`\r. if a <= rho(r % u) /\ rho(r % u) <= b
         then (f:real^2->real)(r % u) else &0`;
    `\r. if a <= r * (rho:real^2->real) u /\ r * rho u <= b
         then r * (f:real^2->real) u else &0`] RH_RADIAL_RAY_EQ_POS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  ASM_CASES_TAC `&0 < (rho:real^2->real) u` THENL
   [MATCH_MP_TAC RH_RADIAL_RAY_SHELL_1D THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^2->real) u = &0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_RZERO; COND_ID; rh_ray_measure_integrable;
    rh_ray_measure_integral; ABSOLUTELY_REAL_INTEGRABLE_0; REAL_INTEGRAL_0]);;

let RH_RADIAL_DOMINATED = prove
 (`!f g:real^2->real.
        (\x. lift(f x)) measurable_on (:real^2) /\ rh_radial_integrable g /\
        (!x. abs(f x) <= g x)
        ==> rh_radial_integrable f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[CONJUNCT1(SPEC_ALL RH_RADIAL_PARAM)] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC
   `\p:real^(1,1)finite_sum.
        if &0 < drop(fstcart p) /\ &0 <= drop(sndcart p) /\
           drop(sndcart p) <= &2 * pi
        then lift(inv(&2 * drop(fstcart p) pow 2) *
                  (g:real^2->real)(drop(fstcart p) %
                    vector[cos(drop(sndcart p)); sin(drop(sndcart p))]))
        else vec 0` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_RADIAL_PARAM_MEASURABLE THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; RH_RADIAL_PARAM];
    ASM_SMT_TAC[DROP_VEC; NORM_LIFT; LIFT_DROP;
      REAL_ABS_MUL; REAL_LE_INV_EQ; REAL_LE_POW_2;
      REAL_LE_LMUL]]);;

let RH_RADIAL_RAY_TAIL_INTEGRABLE = prove
 (`!e. &0 < e
       ==> rh_ray_measure_integrable (\r. if e <= abs r then &1 else &0)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[rh_ray_measure_integrable] THEN
  ONCE_REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
  BETA_TAC THEN
  SUBGOAL_THEN
   `(\x. if x IN {r | &0 < r}
         then inv(x pow 2) * (if e <= abs x then &1 else &0) else &0) =
    (\x. if x IN {x | e <= x} then inv(x pow 2) else &0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC
    REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\x. (&1 + inv(e pow 2)) * inv(&1 + x pow 2)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_MEASURABLE_ON_UNIV] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN
    REWRITE_TAC[REWRITE_RULE[real_ge] REAL_CLOSED_HALFSPACE_GE] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN ASM_SMT_TAC[REAL_CONTINUOUS_ON_POW;
      REAL_CONTINUOUS_ON_ID; REAL_POW_NZ];
    MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_SMT_TAC[real_integrable_on;
      HAS_REAL_INTEGRAL_DERIVATIVE_UNIV; HAS_REAL_DERIVATIVE_ATN;
      REALLIM_ATN_AT_POSINFINITY; REALLIM_ATN_AT_NEGINFINITY];
    X_GEN_TAC `x:real` THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `&0 < &1 + x pow 2 /\ &0 < e pow 2` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LT; REAL_LE_POW_2];
      ALL_TAC] THEN
    COND_CASES_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ]] THEN
    SUBGOAL_THEN `&0 < x /\ e pow 2 <= x pow 2` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LE2];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < x pow 2` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(&1 + inv(e pow 2)) * inv(&1 + x pow 2) - inv(x pow 2) =
      (x pow 2 - e pow 2) * inv(e pow 2 * x pow 2 * (&1 + x pow 2))`
    MP_TAC THENL
     [UNDISCH_TAC `&0 < &1 + x pow 2` THEN UNDISCH_TAC `&0 < e pow 2` THEN
      UNDISCH_TAC `&0 < x pow 2` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_INV_EQ; REAL_LE_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness away from the origin.                                          *)
(* ------------------------------------------------------------------------- *)

let RH_RADIAL_TAIL_INTEGRABLE = prove
 (`!e. &0 < e
       ==> rh_radial_integrable (\x:real^2. if e <= norm x then &1 else &0)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\x:real^2. if e <= norm x then &1 else &0`
    RH_RADIAL_TONELLI) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[COND_RAND; LIFT_NUM] THEN
      MATCH_MP_TAC MEASURABLE_ON_CASES THEN
      REWRITE_TAC[MEASURABLE_ON_CONST] THEN
      SUBGOAL_THEN `{x:real^2 | e <= norm x} = (:real^2) DIFF ball(vec 0,e)`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_BALL_0;
                    REAL_NOT_LT];
        ASM_SMT_TAC[LEBESGUE_MEASURABLE_DIFF; LEBESGUE_MEASURABLE_UNIV;
                    LEBESGUE_MEASURABLE_BALL]];
      GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_POS]];
    DISCH_THEN SUBST1_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[NORM_MUL; RH_ANGULAR_NORM_CIRCLE; REAL_MUL_RID;
      RH_RADIAL_RAY_TAIL_INTEGRABLE; EMPTY_GSPEC; REAL_NEGLIGIBLE_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\u:real^2. rh_ray_measure_integral
                  (\r. if e <= norm(r % u) then &1 else &0)`;
    `\u:real^2. rh_ray_measure_integral
                  (\r. if e <= abs r then &1 else &0)`]
   RH_AE_NORM_ANGULAR) THEN
  ASM_SIMP_TAC[NORM_MUL; REAL_MUL_RID; RH_ANGULAR_INTEGRAL_CONST]);;

let RH_RADIAL_LT_TOP = prove
 (`!s:real^2->bool.
        lebesgue_measurable s /\ vec 0 IN interior((:real^2) DIFF s)
        ==> rh_radial_integrable (\x. if x IN s then &1 else &0)`,
  GEN_TAC THEN
  REWRITE_TAC[IN_INTERIOR; SUBSET; IN_BALL_0; IN_DIFF; IN_UNIV] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC RH_RADIAL_DOMINATED THEN
  EXISTS_TAC `\x:real^2. if e <= norm x then &1 else &0` THEN
  ASM_SIMP_TAC[RH_RADIAL_TAIL_INTEGRABLE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[COND_RAND; MEASURABLE_ON_CASES; MEASURABLE_ON_CONST;
      SET_RULE `{x:real^2 | x IN s} = s`];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Integration on a shell, for degree-one functions.                         *)
(* ------------------------------------------------------------------------- *)

let RH_SHELL_INTEGRAL_OF_INTEGRABLE = prove
 (`!a b (rho:real^2->real) (f:real^2->real).
        &0 < a /\ a <= b /\
        (lift o rho) measurable_on (:real^2) /\
        (lift o f) measurable_on (:real^2) /\
        rh_angular_integrable f /\
        (!r x. &0 < r ==> rho(r % x) = r * rho x) /\
        (!r x. &0 < r ==> f(r % x) = r * f x) /\
        (!x. rho x <= &0 ==> f x = &0)
        ==> rh_radial_integrable
              (\x. if a <= rho x /\ rho x <= b then f x else &0) /\
            rh_radial_integral
              (\x. if a <= rho x /\ rho x <= b then f x else &0) =
            (log b - log a) * rh_angular_integral f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_RADIAL_SHELL_RAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:real`; `b:real`; `rho:real^2->real`;
                 `\x. abs((f:real^2->real) x)`] RH_RADIAL_SHELL_RAY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 < r ==> abs r = r`; REAL_ABS_0];
    DISCH_TAC] THEN
  MP_TAC(ISPEC `lift o (rho:real^2->real)`
    MEASURABLE_ON_PREIMAGE_CLOSED_INTERVAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`lift a`; `lift b`]) THEN
  REWRITE_TAC[IN_INTERVAL_1; o_THM; LIFT_DROP] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN
  SUBGOAL_THEN
   `(\x. lift(if a <= rho x /\ rho x <= b then (f:real^2->real) x else &0))
    measurable_on (:real^2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[COND_RAND; LIFT_NUM; MEASURABLE_ON_CASES; MEASURABLE_ON_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(if a <= rho x /\ rho x <= b then abs((f:real^2->real) x)
              else &0))
    measurable_on (:real^2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[COND_RAND; LIFT_NUM] THEN MATCH_MP_TAC MEASURABLE_ON_CASES THEN
    ASM_REWRITE_TAC[MEASURABLE_ON_0] THEN
    MP_TAC(ISPECL [`\x. lift((f:real^2->real) x)`; `(:real^2)`]
      MEASURABLE_ON_NORM) THEN
    ASM_REWRITE_TAC[NORM_LIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_radial_integrable
      (\x. if a <= rho x /\ rho x <= b then abs((f:real^2->real) x) else &0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC
     `\x. if a <= rho x /\ rho x <= b then abs((f:real^2->real) x) else &0`
     RH_RADIAL_TONELLI) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[EMPTY_GSPEC; REAL_NEGLIGIBLE_EMPTY] THEN
    MP_TAC(ISPECL [`\u. abs((f:real^2->real) u)`; `log b - log a`]
      RH_ANGULAR_INTEGRAL_CMUL) THEN
    ASM_SMT_TAC[rh_angular_integrable; ABSOLUTELY_REAL_INTEGRABLE_ABS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_radial_integrable
      (\x. if a <= rho x /\ rho x <= b then (f:real^2->real) x else &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RH_RADIAL_DOMINATED THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_RADIAL_FUBINI; RH_ANGULAR_INTEGRAL_CMUL]);;

let RH_SHELL_INTEGRAL = prove
 (`!a b (rho:real^2->real) (f:real^2->real).
        &0 < a /\ a <= b /\
        (lift o rho) continuous_on (:real^2) /\
        (lift o f) continuous_on (:real^2) /\
        (!r x. &0 < r ==> rho(r % x) = r * rho x) /\
        (!r x. &0 < r ==> f(r % x) = r * f x) /\
        (!x. rho x <= &0 ==> f x = &0)
        ==> rh_radial_integrable
              (\x. if a <= rho x /\ rho x <= b then f x else &0) /\
            rh_radial_integral
              (\x. if a <= rho x /\ rho x <= b then f x else &0) =
            (log b - log a) * rh_angular_integral f`,
  ASM_SMT_TAC[RH_SHELL_INTEGRAL_OF_INTEGRABLE; CONTINUOUS_IMP_MEASURABLE_ON;
              RH_CONTINUOUS_INTEGRABLE_ANGULAR; CONTINUOUS_MAP_EQ_LIFT;
              CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN]);;
