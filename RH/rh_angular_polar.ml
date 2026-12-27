(* ========================================================================= *)
(* Polar integration on the plane (RH_LINTEGRAL_POLAR), stated for real      *)
(* integrands f:real^2->real: absolute integrability and integrals over      *)
(* the plane against the polar parametrization (r,t) |-> r (cos t, sin t)    *)
(* on 0 < r, 0 <= t <= 2 pi, with the factor r. The proof is from            *)
(* RH_ANGULAR_POLAR of RH/rh_angular_defs.ml.                                *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 6 theorems of this file is kept.     *)

type_invention_error := false;;
needs "RH/rh_angular_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_LINTEGRAL_POLAR = prove
 (`!f:real^2->real.
        ((\x. lift(f x)) absolutely_integrable_on (:real^2) <=>
         (\z:real^2. lift(z$1 * f(z$1 % vector[cos(z$2); sin(z$2)])))
         absolutely_integrable_on
         {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi}) /\
        ((\x. lift(f x)) absolutely_integrable_on (:real^2)
         ==> drop(integral (:real^2) (\x. lift(f x))) =
             drop(integral {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi}
                    (\z. lift(z$1 * f(z$1 % vector[cos(z$2); sin(z$2)])))))`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!h:real^2->real^1.
      (h absolutely_integrable_on
       {z:real^2 | &0 <= z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi} <=>
       h absolutely_integrable_on
       {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi}) /\
      integral {z:real^2 | &0 <= z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi} h =
      integral {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi} h`
  (fun th -> MP_TAC(ISPEC `\x:real^2. lift((f:real^2->real) x)`
                      RH_ANGULAR_POLAR) THEN
             REWRITE_TAC[RH_ANGULAR_POLAR_POINT; GSYM LIFT_CMUL; RE_DEF;
                         IM_DEF; th])
  THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `negligible({z:real^2 | &0 <= z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi} DIFF
                 {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi} UNION
                 {z:real^2 | &0 < z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi} DIFF
                 {z:real^2 | &0 <= z$1 /\ &0 <= z$2 /\ z$2 <= &2 * pi})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{z:real^2 | z$1 = &0}` THEN
      REWRITE_TAC[NEGLIGIBLE_STANDARD_HYPERPLANE; SUBSET; IN_DIFF; IN_UNION;
        IN_ELIM_THM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_SPIKE_SET_EQ; INTEGRAL_SPIKE_SET];
    ASM_SMT_TAC[]]);;
