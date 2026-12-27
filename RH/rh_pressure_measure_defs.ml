(* ========================================================================= *)
(* The Bose measure, used to integrate profiles in the Bose pressure         *)
(* formula (section The Bose measure of the ERH paper, nu_t; the measure at  *)
(* t = 1 is nu).                                                             *)
(*                                                                           *)
(* rh_bose_measure_kernel t r is the 3D radial density whose projection      *)
(* onto a coordinate axis is the target marginal                             *)
(* g(x) = 1 / (4 t^2 sinh^2(x/(2t))), namely -g'(r)/(2 pi r) for r, t > 0;   *)
(* rh_bose_measure_density t p integrates out the last coordinate, and the   *)
(* Bose measure at t is Lebesgue measure on the plane with density           *)
(* rh_bose_measure_density t for t > 0, and the zero measure for t <= 0.     *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*   - rh_bose_measure_kernel t r has cosh and sinh written through exp      *)
(*     (the tree has no real hyperbolic functions):                          *)
(*     cosh y = (exp y + exp(-y))/2, sinh y = (exp y - exp(-y))/2, and       *)
(*     division by 0 is 0.                                                   *)
(*   - rh_bose_measure_density t p is real valued: the real integral over    *)
(*     the real line of max (rh_bose_measure_kernel ...) 0 when that         *)
(*     function is absolutely integrable, else 0. For 0 < t it is            *)
(*     absolutely integrable for all p other than the origin                 *)
(*     (RH_BOSE_RADIAL_VERTICAL_KERNEL of RH/rh_pressure_measure_radial.ml   *)
(*     at norm p); the origin is a null set of the plane, so the value       *)
(*     there does not matter for the measure.                                *)
(*   - Measures are integration data, as in RH/rh_angular_defs.ml: that f    *)
(*     is integrable for the Bose measure at t is rh_bose_integrable t f and *)
(*     the integral of f against it is rh_bose_integral t f (0 when f is not *)
(*     integrable, and for t <= 0 every f is integrable with integral 0).    *)
(*     The cases 0 < t and t <= 0 are RH_BOSE_MEASURE_BOSE_DEF and           *)
(*     RH_BOSE_OF_NONPOS.                                                    *)
(* Arithmetic priority: real (prioritize_real).                              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_bose_measure_kernel = new_definition
 `rh_bose_measure_kernel (t:real) (r:real) =
    ((exp(r / (&2 * t)) + exp(--(r / (&2 * t)))) / &2) /
    (&8 * pi * t pow 3 * r *
     ((exp(r / (&2 * t)) - exp(--(r / (&2 * t)))) / &2) pow 3)`;;

let rh_bose_measure_density = new_definition
 `rh_bose_measure_density (t:real) (p:real^2) =
    if (\z. max (rh_bose_measure_kernel t (sqrt(norm p pow 2 + z pow 2))) (&0))
       absolutely_real_integrable_on (:real)
    then real_integral (:real)
           (\z. max (rh_bose_measure_kernel t (sqrt(norm p pow 2 + z pow 2)))
                    (&0))
    else &0`;;

let rh_bose_integrable = new_definition
 `rh_bose_integrable (t:real) (f:real^2->real) <=>
    &0 < t
    ==> (\p. lift(rh_bose_measure_density t p * f p))
        absolutely_integrable_on (:real^2)`;;

let rh_bose_integral = new_definition
 `rh_bose_integral (t:real) (f:real^2->real) =
    if &0 < t /\ rh_bose_integrable t f
    then drop(integral (:real^2) (\p. lift(rh_bose_measure_density t p * f p)))
    else &0`;;

let RH_BOSE_MEASURE_BOSE_DEF = prove
 (`!t. &0 < t
       ==> (!f:real^2->real.
              rh_bose_integrable t f <=>
              (\p. lift(rh_bose_measure_density t p * f p))
              absolutely_integrable_on (:real^2)) /\
           (!f:real^2->real.
              rh_bose_integral t f =
              if (\p. lift(rh_bose_measure_density t p * f p))
                 absolutely_integrable_on (:real^2)
              then drop(integral (:real^2)
                          (\p. lift(rh_bose_measure_density t p * f p)))
              else &0)`,
  SIMP_TAC[rh_bose_integrable; rh_bose_integral]);;

let RH_BOSE_OF_NONPOS = prove
 (`!t. t <= &0
       ==> (!f:real^2->real. rh_bose_integrable t f) /\
           (!f:real^2->real. rh_bose_integral t f = &0)`,
  SIMP_TAC[rh_bose_integrable; rh_bose_integral; GSYM REAL_NOT_LE]);;
