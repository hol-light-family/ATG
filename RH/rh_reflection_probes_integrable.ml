(* ========================================================================= *)
(* Probe cost bounds involve convergent integrals. Probe profiles are        *)
(* bounded and vanish near zero, so the positive part of a probe minus a     *)
(* nonnegative measurable function is integrable against the radial measure  *)
(* Lambda (RH_PROBES_IS_PROBE_INTEGRABLE_DEFICIT).                           *)
(*                                                                           *)
(* Encoding: probes are rh_probes_is_probe                                   *)
(* (RH/rh_reflection_probes_batch.ml); the radial measure is the             *)
(* integration data rh_radial_integrable, rh_radial_integral                 *)
(* (RH/rh_angular_defs.ml). That f is integrable against the radial          *)
(* measure is rh_radial_integrable f; that g is measurable is                *)
(* (lift o g) measurable_on (:real^2) (as in RH/rh_angular_radial.ml).       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 5 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_reflection_probes_batch.ml";;
needs "RH/rh_angular_defs.ml";;
needs "RH/rh_angular_radial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal lemmas: bounded measurable functions vanishing near zero.        *)
(* ------------------------------------------------------------------------- *)

let RH_PROBES_INTEGRABLE_PL_CONTINUOUS = prove
 (`!f:pl. (lift o rh_pl_fun f) continuous_on (:real^2)`,
  ASM_SMT_TAC[RH_PL_CONTINUOUS; CONTINUOUS_MAP_EQ_LIFT; CONTINUOUS_MAP_EUCLIDEAN;
    SUBTOPOLOGY_UNIV]);;

let RH_PROBES_INTEGRABLE_LEMMA = prove
 (`!(m:real^2->real) e c.
        (lift o m) measurable_on (:real^2) /\ &0 < e /\
        (!x. abs(m x) <= c) /\ (!x. norm x < e ==> m x = &0)
        ==> rh_radial_integrable m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `(:real^2) DIFF ball(vec 0:real^2,e)` RH_RADIAL_LT_TOP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LEBESGUE_MEASURABLE_COMPL;
      SET_RULE `(:real^2) DIFF ((:real^2) DIFF s) = s`; LEBESGUE_MEASURABLE_BALL;
      OPEN_BALL; INTERIOR_OPEN; CENTRE_IN_BALL];
    ALL_TAC] THEN
  REWRITE_TAC[rh_radial_integrable] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\a:real^1 b:real^1. drop a % b`; `lift o (m:real^2->real)`;
                 `\x:real^2. lift(inv(&2 * norm x pow 3) *
                     (if x IN (:real^2) DIFF ball(vec 0,e) then &1 else &0))`;
                 `(:real^2)`] ABSOLUTELY_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT) THEN
  ASM_REWRITE_TAC[BILINEAR_DROP_MUL] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV; o_THM; NORM_LIFT] THEN
    EXISTS_TAC `abs c + &1` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_EQ; o_THM; LIFT_DROP; IN_BALL_0; LIFT_CMUL]);;

let RH_PROBES_INTEGRABLE_MEASURABLE_POSPART = prove
 (`!(f:real^2->real) g.
        (lift o f) measurable_on (:real^2) /\ (lift o g) measurable_on (:real^2)
        ==> (lift o (\P. max (f P - g P) (&0))) measurable_on (:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^2. lift(f x) - lift(g x)`; `\x:real^2. vec 0:real^1`;
                 `(:real^2)`] MEASURABLE_ON_MAX) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[MEASURABLE_ON_CONST] THEN
    MATCH_MP_TAC MEASURABLE_ON_SUB THEN
    RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[MEASURABLE_ON_EQ; o_THM; CART_EQ; LAMBDA_BETA; DIMINDEX_1;
      drop; LIFT_DROP; DROP_SUB; DROP_VEC]]);;

let RH_PROBES_IS_PROBE_INTEGRABLE_DEFICIT = prove
 (`!(f:pl) (g:real^2->real).
        rh_probes_is_probe f /\
        (lift o g) measurable_on (:real^2) /\
        (!P. &0 <= g P)
        ==> rh_radial_integrable (\P. max (rh_pl_fun f P - g P) (&0))`,
  REWRITE_TAC[rh_probes_is_probe] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC RH_PROBES_INTEGRABLE_LEMMA THEN
  ASM_SMT_TAC[RH_PROBES_INTEGRABLE_MEASURABLE_POSPART; CONTINUOUS_IMP_MEASURABLE_ON;
    RH_PROBES_INTEGRABLE_PL_CONTINUOUS]);;
