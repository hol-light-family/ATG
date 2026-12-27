(* ========================================================================= *)
(* Basic properties of the angular measure (the measure on the unit circle   *)
(* giving an arc the area of its sector of the unit disk): it lives on the   *)
(* circle, continuous functions are integrable, total mass pi, positive on   *)
(* open sets meeting the circle, invariant under linear isometries, and a    *)
(* linear bound for strips.                                                  *)
(*                                                                           *)
(* Encoding. The angular measure is the integration data                     *)
(* rh_angular_integrable and rh_angular_integral of RH/rh_angular_defs.ml    *)
(* (real-valued integrands; the measure of a set is the integral of its      *)
(* indicator, the measure being finite).                                     *)
(*  - That almost every point has norm 1 is stated in integral form:         *)
(*    functions agreeing on the unit circle have the same integrability and  *)
(*    integral (RH_AE_NORM_ANGULAR); with RH_ANGULAR_INTEGRAL_MONO_AE for    *)
(*    inequalities on the circle.                                            *)
(*  - Continuous functions are integrable by                                 *)
(*    RH_CONTINUOUS_INTEGRABLE_ANGULAR (continuity as continuous_map         *)
(*    (euclidean,euclideanreal)); RH_CONTINUOUS_ON_SPHERE_INTEGRABLE_ANGULAR *)
(*    only needs continuity on the circle.                                   *)
(*  - The total mass is the integral of the constant 1, the case c = 1 of    *)
(*    RH_ANGULAR_INTEGRAL_CONST.                                             *)
(*  - The invariance under linear isometries is stated for                   *)
(*    orthogonal_transformation g in integral form                           *)
(*    (RH_MEASURE_PRESERVING_ANGULAR).                                       *)
(*  - Also here: linearity of the angular integral                           *)
(*    (RH_ANGULAR_INTEGRAL_ADD, _SUB, _CMUL) and the integral of             *)
(*    constants (RH_ANGULAR_INTEGRAL_CONST).                                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 30 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_angular_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The measure lives on the unit circle.                                     *)
(* ------------------------------------------------------------------------- *)

let RH_ANGULAR_NORM_CIRCLE = prove
 (`!t. norm(vector[cos t; sin t]:real^2) = &1`,
  ASM_SMT_TAC[vector_norm; DOT_2; VECTOR_2; SIN_CIRCLE; SQRT_1]);;

let RH_AE_NORM_ANGULAR = prove
 (`!f g:real^2->real.
        (!x. norm x = &1 ==> f x = g x)
        ==> (rh_angular_integrable f <=> rh_angular_integrable g) /\
            rh_angular_integral f = rh_angular_integral g`,
  ASM_SMT_TAC[FUN_EQ_THM; RH_ANGULAR_NORM_CIRCLE; rh_angular_integrable; rh_angular_integral]);;

let RH_ANGULAR_INTEGRAL_MONO_AE = prove
 (`!f g:real^2->real.
        rh_angular_integrable f /\ rh_angular_integrable g /\
        (!x. norm x = &1 ==> f x <= g x)
        ==> rh_angular_integral f <= rh_angular_integral g`,
  ASM_SMT_TAC[rh_angular_integral; REAL_INTEGRAL_LE; rh_angular_integrable;
    ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; RH_ANGULAR_NORM_CIRCLE]);;

(* ------------------------------------------------------------------------- *)
(* Integrability of continuous functions; linearity.                         *)
(* ------------------------------------------------------------------------- *)

let RH_ANGULAR_CIRCLE_CONTINUOUS = prove
 (`continuous_map (euclideanreal,subtopology euclidean (sphere(vec 0,&1)))
                  (\t. vector[cos t; sin t]:real^2)`,
  REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_SPHERE_0;
    RH_ANGULAR_NORM_CIRCLE; CONTINUOUS_MAP_COMPONENTWISE_REAL; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2; ETA_AX] THEN
  ASM_SMT_TAC[SUBTOPOLOGY_UNIV; REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP; REAL_CONTINUOUS_ON_SIN;
    REAL_CONTINUOUS_ON_COS]);;

let RH_CONTINUOUS_ON_SPHERE_INTEGRABLE_ANGULAR = prove
 (`!f:real^2->real.
        continuous_map
          (subtopology euclidean (sphere(vec 0,&1)),euclideanreal) f
        ==> rh_angular_integrable f`,
  ASM_SMT_TAC[rh_angular_integrable; ABSOLUTELY_REAL_INTEGRABLE_CONTINUOUS;
    REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP; CONTINUOUS_MAP_FROM_SUBTOPOLOGY; o_DEF;
    CONTINUOUS_MAP_COMPOSE; RH_ANGULAR_CIRCLE_CONTINUOUS]);;

let RH_CONTINUOUS_INTEGRABLE_ANGULAR = prove
 (`!f:real^2->real.
        continuous_map (euclidean,euclideanreal) f ==> rh_angular_integrable f`,
  ASM_SMT_TAC[RH_CONTINUOUS_ON_SPHERE_INTEGRABLE_ANGULAR; CONTINUOUS_MAP_FROM_SUBTOPOLOGY]);;

let RH_ANGULAR_INTEGRAL_CONST = prove
 (`!c. rh_angular_integrable (\x:real^2. c) /\
       rh_angular_integral (\x:real^2. c) = pi * c`,
  GEN_TAC THEN
  ASM_SIMP_TAC[rh_angular_integral; rh_angular_integrable; ABSOLUTELY_REAL_INTEGRABLE_CONST;
    REAL_INTEGRAL_CONST; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN
  REAL_ARITH_TAC);;

let RH_ANGULAR_INTEGRAL_ADD = prove
 (`!f g:real^2->real.
        rh_angular_integrable f /\ rh_angular_integrable g
        ==> rh_angular_integrable (\x. f x + g x) /\
            rh_angular_integral (\x. f x + g x) =
            rh_angular_integral f + rh_angular_integral g`,
  ASM_SMT_TAC[rh_angular_integrable; ABSOLUTELY_REAL_INTEGRABLE_ADD; rh_angular_integral;
    REAL_INTEGRAL_ADD; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

let RH_ANGULAR_INTEGRAL_SUB = prove
 (`!f g:real^2->real.
        rh_angular_integrable f /\ rh_angular_integrable g
        ==> rh_angular_integrable (\x. f x - g x) /\
            rh_angular_integral (\x. f x - g x) =
            rh_angular_integral f - rh_angular_integral g`,
  ASM_SMT_TAC[rh_angular_integrable; ABSOLUTELY_REAL_INTEGRABLE_SUB; rh_angular_integral;
    REAL_INTEGRAL_SUB; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

let RH_ANGULAR_INTEGRAL_CMUL = prove
 (`!(f:real^2->real) c.
        rh_angular_integrable f
        ==> rh_angular_integrable (\x. c * f x) /\
            rh_angular_integral (\x. c * f x) = c * rh_angular_integral f`,
  ASM_SMT_TAC[rh_angular_integrable; ABSOLUTELY_REAL_INTEGRABLE_LMUL; rh_angular_integral;
    REAL_INTEGRAL_LMUL; ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

(* ------------------------------------------------------------------------- *)
(* Positivity, symmetry, strips.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_ANGULAR_CIRCLE_LIPSCHITZ = prove
 (`!s t. norm(vector[cos s; sin s] - vector[cos t; sin t]:real^2) <= abs(s - t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NORM_LE_SQUARE; REAL_ABS_POS; DOT_2; VECTOR_SUB_COMPONENT;
    VECTOR_2] THEN
  SUBGOAL_THEN `(cos s - cos t) * (cos s - cos t) + (sin s - sin t) * (sin s - sin t) =
                &4 * sin((s - t) / &2) pow 2`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[COS_DOUBLE_SIN; COS_SUB; SIN_CIRCLE];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_ABS_SIN_BOUND_LE; REAL_LE_SQUARE_ABS; REAL_POW2_ABS]);;

let RH_ANGULAR_INDICATOR_INTEGRABLE = prove
 (`!s:real^2->bool.
        open s
        ==> (\t. if vector[cos t; sin t] IN s then &1 else &0)
            absolutely_real_integrable_on real_interval[&0,&2 * pi]`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = {t | t IN real_interval(&0,&2 * pi) /\
                       vector[cos t; sin t] IN (s:real^2->bool)}` THEN
  SUBGOAL_THEN `real_measurable Q` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_OPEN THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_BOUNDED_SUBSET; REAL_BOUNDED_REAL_INTERVAL];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_OPEN_IN] THEN
    SUBGOAL_THEN `Q = real_interval(&0,&2 * pi) INTER
                      {t | t IN topspace euclideanreal /\
                           vector[cos t; sin t] IN (s:real^2->bool)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[TOPSPACE_EUCLIDEANREAL];
      ALL_TAC] THEN
    ASM_SMT_TAC[OPEN_IN_INTER; REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL;
      OPEN_IN_CONTINUOUS_MAP_PREIMAGE; OPEN_IN; RH_ANGULAR_CIRCLE_CONTINUOUS;
      CONTINUOUS_MAP_IN_SUBTOPOLOGY];
    ALL_TAC] THEN
  MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE THEN CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] REAL_INTEGRABLE_SPIKE) THEN
  EXISTS_TAC `\t:real. if t IN (Q:real->bool) then &1 else &0` THEN
  EXISTS_TAC `{&0,&2 * pi}` THEN
  SIMP_TAC[REAL_NEGLIGIBLE_FINITE; FINITE_INSERT; FINITE_EMPTY] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; IN_REAL_INTERVAL] THEN
    STRIP_TAC THEN EXPAND_TAC "Q" THEN
    REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; ABSOLUTELY_REAL_INTEGRABLE_ON_SUBINTERVAL;
    NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE; REAL_MEASURABLE_REAL_INTEGRABLE]);;

let RH_ANGULAR_POS = prove
 (`!(s:real^2->bool) x.
        open s /\ x IN s /\ norm x = &1
        ==> &0 < rh_angular_integral (\y. if y IN s then &1 else &0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?t0. &0 <= t0 /\ t0 < &2 * pi /\ (x:real^2) = vector[cos t0; sin t0]`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`(x:real^2)$1`; `(x:real^2)$2`] SINCOS_TOTAL_2PI) THEN
    ASM_SMT_TAC[NORM_EQ_1; DOT_2; CART_EQ; DIMINDEX_2; VECTOR_2];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_ANGULAR_INDICATOR_INTEGRABLE) THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[rh_angular_integral; rh_angular_integrable] THEN
  UNDISCH_TAC `open(s:real^2->bool)` THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `vector[cos t0; sin t0]:real^2`) THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d = min (e / &2) ((&2 * pi - t0) / &2)` THEN
  SUBGOAL_THEN `&0 < d /\ d < e /\ t0 + d <= &2 * pi` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < d /\ d <= x ==> &0 < x / &2`) THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `real_integral (real_interval[t0,t0 + d])
      (\t. if vector[cos t; sin t] IN (s:real^2->bool) then &1 else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    TRANS_TAC EQ_TRANS `real_integral (real_interval[t0,t0 + d]) (\t. &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN ASM_SMT_TAC[IN_REAL_INTERVAL; dist;
       RH_ANGULAR_CIRCLE_LIPSCHITZ];
      ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_ARITH `&0 < d ==> t0 <= t0 + d`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SUBSET_LE THEN
  ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; SUBSET_REAL_INTERVAL;
    REAL_INTEGRABLE_SUBINTERVAL]);;

let RH_ANGULAR_HAS_INTEGRAL_REFLECT = prove
 (`!h i a b c.
        (h has_real_integral i) (real_interval[a,b])
        ==> ((\x. h(c - x)) has_real_integral i) (real_interval[c - b,c - a])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real->real`; `i:real`; `a:real`; `b:real`; `-- &1`;
                 `c:real`] HAS_REAL_INTEGRAL_AFFINITY) THEN
  ASM_REWRITE_TAC[REAL_NEG_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ; REAL_ABS_NEG; REAL_ABS_1; REAL_INV_1;
    REAL_MUL_LID; REAL_INV_NEG; REAL_ARITH `-- &1 * x + c = c - x`] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `y:real` THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN EXISTS_TAC `c - y:real` THEN ASM_REAL_ARITH_TAC]);;

let RH_ANGULAR_PERIODIC_NUM = prove
 (`!h:real->real.
        (!t. h(t + &2 * pi) = h t)
        ==> !n t. h(t + &n * &2 * pi) = h t /\ h(t - &n * &2 * pi) = h t`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n t. (h:real->real)(t + &n * &2 * pi) = h t` ASSUME_TAC THENL
   [INDUCT_TAC THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let RH_ANGULAR_SHIFT_HAS_INTEGRAL = prove
 (`!h:real->real i th.
        (!t. h(t + &2 * pi) = h t) /\ &0 <= th /\ th <= &2 * pi /\
        (h has_real_integral i) (real_interval[&0,&2 * pi])
        ==> ((\t. h(t + th)) has_real_integral i) (real_interval[&0,&2 * pi])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(h:real->real) real_integrable_on real_interval[&0,th] /\
    h real_integrable_on real_interval[th,&2 * pi]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
    ASM_SMT_TAC[SUBSET_REAL_INTERVAL; real_integrable_on];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `i = real_integral (real_interval[th,&2 * pi]) (h:real->real) +
        real_integral (real_interval[&0,th]) h`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_INTEGRAL_UNIQUE; REAL_INTEGRAL_COMBINE; real_integrable_on];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_COMBINE THEN
  EXISTS_TAC `&2 * pi - th` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`h:real->real`;
                   `real_integral (real_interval[th,&2 * pi]) (h:real->real)`;
                   `th:real`; `&2 * pi`; `th:real`]
      HAS_REAL_INTEGRAL_OFFSET) THEN
    ASM_SIMP_TAC[REAL_INTEGRABLE_INTEGRAL; REAL_SUB_REFL];
    MP_TAC(ISPECL [`h:real->real`;
                   `real_integral (real_interval[&0,th]) (h:real->real)`;
                   `&0`; `th:real`; `th - &2 * pi`]
      HAS_REAL_INTEGRAL_OFFSET) THEN
    ASM_SMT_TAC[REAL_INTEGRABLE_INTEGRAL; HAS_REAL_INTEGRAL_EQ]]);;

let RH_ANGULAR_SHIFT_ABS = prove
 (`!h:real->real th.
        (!t. h(t + &2 * pi) = h t) /\
        h absolutely_real_integrable_on real_interval[&0,&2 * pi]
        ==> (\t. h(t + th)) absolutely_real_integrable_on
            real_interval[&0,&2 * pi] /\
            real_integral (real_interval[&0,&2 * pi]) (\t. h(t + th)) =
            real_integral (real_interval[&0,&2 * pi]) h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `k = floor(th / (&2 * pi))` THEN
  ABBREV_TAC `t0 = th - k * &2 * pi` THEN
  SUBGOAL_THEN `!t. (h:real->real)(t + th) = h(t + t0)` ASSUME_TAC THENL
   [MP_TAC(SPEC `th / (&2 * pi)` FLOOR) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[INTEGER_CASES] THEN
    ASM_SMT_TAC[RH_ANGULAR_PERIODIC_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[absolutely_real_integrable_on]) THEN
  REWRITE_TAC[absolutely_real_integrable_on] THEN
  MP_TAC(ISPECL [`h:real->real`;
                 `real_integral (real_interval[&0,&2 * pi]) (h:real->real)`;
                 `t0:real`] RH_ANGULAR_SHIFT_HAS_INTEGRAL) THEN
  MP_TAC(ISPECL [`\x. abs((h:real->real) x)`;
                 `real_integral (real_interval[&0,&2 * pi])
                    (\x. abs((h:real->real) x))`;
                 `t0:real`] RH_ANGULAR_SHIFT_HAS_INTEGRAL) THEN
  ASM_SMT_TAC[real_integrable_on; REAL_INTEGRAL_UNIQUE; FLOOR; REAL_LE_RDIV_EQ; REAL_LT_LDIV_EQ;
    PI_POS]);;

let RH_ANGULAR_SHIFT_IFF = prove
 (`!h:real->real th.
        (!t. h(t + &2 * pi) = h t)
        ==> ((\t. h(t + th)) absolutely_real_integrable_on
             real_interval[&0,&2 * pi] <=>
             h absolutely_real_integrable_on real_interval[&0,&2 * pi]) /\
            (h absolutely_real_integrable_on real_interval[&0,&2 * pi]
             ==> real_integral (real_interval[&0,&2 * pi]) (\t. h(t + th)) =
                 real_integral (real_interval[&0,&2 * pi]) h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_ANGULAR_SHIFT_ABS] THEN EQ_TAC THEN
  ASM_SIMP_TAC[RH_ANGULAR_SHIFT_ABS] THEN
  MP_TAC(ISPECL [`\t. (h:real->real)(t + th)`; `--th:real`]
    RH_ANGULAR_SHIFT_ABS) THEN
  ASM_SMT_TAC[FUN_EQ_THM]);;

let RH_ANGULAR_REFLECT_IFF = prove
 (`!h:real->real th.
        (!t. h(t + &2 * pi) = h t)
        ==> ((\t. h(th - t)) absolutely_real_integrable_on
             real_interval[&0,&2 * pi] <=>
             h absolutely_real_integrable_on real_interval[&0,&2 * pi]) /\
            (h absolutely_real_integrable_on real_interval[&0,&2 * pi]
             ==> real_integral (real_interval[&0,&2 * pi]) (\t. h(th - t)) =
                 real_integral (real_interval[&0,&2 * pi]) h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `h2 = \s. (h:real->real)(&2 * pi - s)` THEN
  SUBGOAL_THEN
   `!i. ((h:real->real) has_real_integral i) (real_interval[&0,&2 * pi])
        ==> ((h2:real->real) has_real_integral i)
            (real_interval[&0,&2 * pi])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real->real`; `i:real`; `&0`; `&2 * pi`; `&2 * pi`]
      RH_ANGULAR_HAS_INTEGRAL_REFLECT) THEN
    ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. ((h2:real->real) has_real_integral i) (real_interval[&0,&2 * pi])
        ==> ((h:real->real) has_real_integral i)
            (real_interval[&0,&2 * pi])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h2:real->real`; `i:real`; `&0`; `&2 * pi`; `&2 * pi`]
      RH_ANGULAR_HAS_INTEGRAL_REFLECT) THEN
    ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_SUB_RZERO] THEN
    EXPAND_TAC "h2" THEN REWRITE_TAC[REAL_ARITH `p - (p - x) = x`; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. (h:real->real)(th - t) = h2(t + (&2 * pi - th))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h2:real->real`; `&2 * pi - th`] RH_ANGULAR_SHIFT_IFF) THEN
  SUBGOAL_THEN
   `((h2:real->real) absolutely_real_integrable_on real_interval[&0,&2 * pi] <=>
     (h:real->real) absolutely_real_integrable_on real_interval[&0,&2 * pi]) /\
    (h absolutely_real_integrable_on real_interval[&0,&2 * pi]
     ==> real_integral (real_interval[&0,&2 * pi]) h2 =
         real_integral (real_interval[&0,&2 * pi]) h)`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC; ASM_SMT_TAC[]] THEN
  SUBGOAL_THEN
   `!i. ((\x. abs((h:real->real) x)) has_real_integral i)
         (real_interval[&0,&2 * pi]) <=>
        ((\x. abs((h2:real->real) x)) has_real_integral i)
         (real_interval[&0,&2 * pi])`
  ASSUME_TAC THENL
   [GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [`\x. abs((h:real->real) x)`; `i:real`; `&0`;
                     `&2 * pi`; `&2 * pi`] RH_ANGULAR_HAS_INTEGRAL_REFLECT) THEN
      ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_SUB_RZERO] THEN
      EXPAND_TAC "h2" THEN REWRITE_TAC[];
      MP_TAC(ISPECL [`\x. abs((h2:real->real) x)`; `i:real`; `&0`;
                     `&2 * pi`; `&2 * pi`] RH_ANGULAR_HAS_INTEGRAL_REFLECT) THEN
      ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_SUB_RZERO] THEN
      EXPAND_TAC "h2" THEN REWRITE_TAC[REAL_ARITH `p - (p - x) = x`]];
    ALL_TAC] THEN
  ASM_SMT_TAC[absolutely_real_integrable_on; real_integrable_on; REAL_INTEGRAL_UNIQUE]);;

let RH_ANGULAR_MATRIX_2 = prove
 (`!(A:real^2^2) x.
        A ** x = vector[A$1$1 * x$1 + A$1$2 * x$2; A$2$1 * x$1 + A$2$2 * x$2]`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_vector_mul; LAMBDA_BETA;
           VECTOR_2; SUM_2]);;

let RH_ANGULAR_ORTHOGONAL_CIRCLE = prove
 (`!g:real^2->real^2.
        orthogonal_transformation g
        ==> ?th. (!t. g(vector[cos t; sin t]) = vector[cos(t + th); sin(t + th)]) \/
                 (!t. g(vector[cos t; sin t]) = vector[cos(th - t); sin(th - t)])`,
  GEN_TAC THEN REWRITE_TAC[ORTHOGONAL_TRANSFORMATION_MATRIX] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ORTHOGONAL_MATRIX_2_ALT]) THEN
  ABBREV_TAC `A = matrix(g:real^2->real^2)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP SINCOS_TOTAL_2PI) THEN
  DISCH_THEN(X_CHOOSE_THEN `th:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `th:real` THEN
  SUBGOAL_THEN
   `((A:real^2^2)$2$2 = cos th /\ A$1$2 = --sin th) \/
    (A$2$2 = --cos th /\ A$1$2 = sin th)`
  MP_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP MATRIX_WORKS th)]) THEN
  ASM_REWRITE_TAC[RH_ANGULAR_MATRIX_2; VECTOR_2; CART_EQ; DIMINDEX_2; FORALL_2; COS_ADD; SIN_ADD;
    COS_SUB; SIN_SUB] THEN
  STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN CONV_TAC REAL_RING);;

let RH_MEASURE_PRESERVING_ANGULAR = prove
 (`!g:real^2->real^2.
        orthogonal_transformation g
        ==> !f:real^2->real.
              (rh_angular_integrable (\x. f (g x)) <=>
               rh_angular_integrable f) /\
              rh_angular_integral (\x. f (g x)) = rh_angular_integral f`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RH_ANGULAR_ORTHOGONAL_CIRCLE) THEN
  DISCH_THEN(X_CHOOSE_THEN `th:real` ASSUME_TAC) THEN GEN_TAC THEN
  REWRITE_TAC[rh_angular_integrable; rh_angular_integral] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`\t. (f:real^2->real)(vector[cos t; sin t])`; `th:real`]
      RH_ANGULAR_SHIFT_IFF);
    MP_TAC(ISPECL [`\t. (f:real^2->real)(vector[cos t; sin t])`; `th:real`]
      RH_ANGULAR_REFLECT_IFF)] THEN
  ASM_SIMP_TAC[SIN_PERIODIC; COS_PERIODIC]);;

let RH_ANGULAR_SIN_TAYLOR = prove
 (`!x. abs(sin x - (x - x pow 3 / &6)) <= abs x pow 5 / &24`,
  GEN_TAC THEN
  MP_TAC(SPECL [`1`; `Cx x`] TAYLOR_CSIN) THEN
  REWRITE_TAC[num_CONV `1`; VSUM_CLAUSES_NUMSEG; IM_CX] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ABS_NUM; REAL_EXP_0; COMPLEX_POW_1; complex_pow;
              COMPLEX_DIV_1] THEN
  REWRITE_TAC[GSYM CX_SIN; GSYM CX_MUL; GSYM CX_NEG; GSYM CX_POW; GSYM CX_DIV;
              GSYM CX_SUB; GSYM CX_ADD; REAL_MUL_LID; COMPLEX_NORM_CX] THEN
  REAL_ARITH_TAC);;

let RH_ANGULAR_SIN_HALF = prove
 (`!w. abs w <= pi / &2 ==> abs w / &2 <= abs(sin w)`,
  MATCH_MP_TAC(SMT[SIN_NEG; REAL_ABS_NEG; REAL_ARITH `&0 <= x \/ &0 <= --x`]
   `(!w. &0 <= w ==> abs w <= pi / &2 ==> abs w / &2 <= abs(sin w))
    ==> !w. abs w <= pi / &2 ==> abs w / &2 <= abs(sin w)`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs w = w` SUBST_ALL_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC PI_APPROX_32 THEN DISCH_TAC THEN
  ASM_CASES_TAC `w <= &1` THENL
   [MP_TAC(SPEC `w:real` RH_ANGULAR_SIN_TAYLOR) THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= w ==> abs w = w`] THEN
    SUBGOAL_THEN `w pow 3 <= w /\ w pow 5 <= w` MP_TAC THENL
     [REWRITE_TAC[REAL_ARITH `w pow 3 = w * w pow 2 /\ w pow 5 = w * w pow 4`] THEN
      CONJ_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_1_LE];
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sin(&1)` THEN ASM_SMT_TAC[RH_ANGULAR_SIN_TAYLOR; SIN_MONO_LE]);;

let RH_ANGULAR_COS_SMALL_COVER = prove
 (`!u b. &0 <= u /\ u <= &2 * pi /\ abs(cos u) <= b
         ==> u IN real_interval[pi / &2 - &2 * b,pi / &2 + &2 * b] \/
             u IN real_interval[&3 * pi / &2 - &2 * b,&3 * pi / &2 + &2 * b]`,
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ASM_SMT_TAC[COS_SIN; RH_ANGULAR_SIN_HALF; SIN_PERIODIC_PI]);;

let RH_ANGULAR_INTERVAL_INDICATOR = prove
 (`!c d. &0 <= c /\ c <= d /\ d <= &2 * pi
         ==> (\u. if u IN real_interval[c,d] then &1 else &0)
             real_integrable_on real_interval[&0,&2 * pi] /\
             real_integral (real_interval[&0,&2 * pi])
               (\u. if u IN real_interval[c,d] then &1 else &0) = d - c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_INTEGRABLE_RESTRICT_INTER; REAL_INTEGRAL_RESTRICT_INTER] THEN
  SUBGOAL_THEN `real_interval[c,d] INTER real_interval[&0,&2 * pi] =
                real_interval[c,d]` SUBST1_TAC THENL
   [REWRITE_TAC[SET_RULE `(s:real->bool) INTER t = s <=> s SUBSET t`; SUBSET_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_INTEGRABLE_CONST; REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC]);;

let RH_ANGULAR_REAL_STRIP_LE = prove
 (`!(v:real^2) a.
        &1 <= norm v /\ &0 <= a
        ==> rh_angular_integral (\x. if abs(v dot x) <= a then &1 else &0) <=
            &4 * a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_angular_integral] THEN
  COND_CASES_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_angular_integrable]) THEN
  ASM_CASES_TAC `pi <= &4 * a` THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &2 * pi /\ pi <= y ==> x / &2 <= y`) THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `real_integral (real_interval[&0,&2 * pi]) (\t. &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_LE THEN
      ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE;
                   REAL_INTEGRABLE_CONST] THEN
      ASM_SMT_TAC[];
      SIMP_TAC[REAL_INTEGRAL_CONST; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < norm(v:real^2)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?ph. (v:real^2)$1 = norm v * cos ph /\ v$2 = norm v * sin ph`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`(v:real^2)$1 / norm(v:real^2)`; `(v:real^2)$2 / norm(v:real^2)`]
      SINCOS_TOTAL_2PI) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPEC `v:real^2` NORM_POW_2) THEN REWRITE_TAC[DOT_2] THEN
      UNDISCH_TAC `&0 < norm(v:real^2)` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      UNDISCH_TAC `&0 < norm(v:real^2)` THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= a / norm(v:real^2) /\ a / norm v <= a` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a * (n - &1) ==> a <= a * n`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. if abs((v:real^2) dot vector[cos t; sin t]) <= a then &1 else &0) =
    (\t. (\u. if abs(cos u) <= a / norm v then &1 else &0) (t + --ph))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real` THEN
    ASM_REWRITE_TAC[DOT_2; VECTOR_2] THEN
    SUBGOAL_THEN `(norm(v:real^2) * cos ph) * cos t + (norm v * sin ph) * sin t =
                  norm v * cos(t + --ph)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM real_sub; COS_SUB] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_ABS_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `b = a / norm(v:real^2)` THEN
  ABBREV_TAC `H = \u. if abs(cos u) <= b then &1 else &0` THEN
  SUBGOAL_THEN `!t. (H:real->real)(t + &2 * pi) = H t` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[COS_PERIODIC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`H:real->real`; `--ph:real`] RH_ANGULAR_SHIFT_IFF) THEN
  UNDISCH_TAC
   `(\t. if abs((v:real^2) dot vector[cos t; sin t]) <= a then &1 else &0)
    absolutely_real_integrable_on real_interval[&0,&2 * pi]` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`pi / &2 - &2 * b`; `pi / &2 + &2 * b`]
    RH_ANGULAR_INTERVAL_INDICATOR) THEN
  MP_TAC(SPECL [`&3 * pi / &2 - &2 * b`; `&3 * pi / &2 + &2 * b`]
    RH_ANGULAR_INTERVAL_INDICATOR) THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC]) THEN
  MATCH_MP_TAC(REAL_ARITH `x <= &8 * b /\ b <= a ==> x / &2 <= &4 * a`) THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `real_integral (real_interval[&0,&2 * pi])
     (\u. (if u IN real_interval[pi / &2 - &2 * b,pi / &2 + &2 * b]
           then &1 else &0) +
          (if u IN real_interval[&3 * pi / &2 - &2 * b,&3 * pi / &2 + &2 * b]
           then &1 else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_LE THEN
    ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE; REAL_INTEGRABLE_ADD] THEN
    ASM_SMT_TAC[RH_ANGULAR_COS_SMALL_COVER; IN_REAL_INTERVAL];
    ASM_SIMP_TAC[REAL_INTEGRAL_ADD] THEN REAL_ARITH_TAC]);;
