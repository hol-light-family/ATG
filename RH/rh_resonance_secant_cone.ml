(* ========================================================================= *)
(* The angular integral in the mirror bound: rh_resonance_cone_integral, the *)
(* integral of P$2 - P$1 over the cone 0 < P$1 < P$2 against the angular     *)
(* measure.                                                                  *)
(*                                                                           *)
(* Encoding. The integral over the cone is the angular integral              *)
(* (rh_angular_integral, RH/rh_angular_defs.ml) of the integrand times the   *)
(* indicator of the cone.                                                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_angular_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_cone_integral = new_definition
 `rh_resonance_cone_integral =
    rh_angular_integral
      (\P:real^2. if &0 < P$1 /\ P$1 < P$2 then P$2 - P$1 else &0)`;;
