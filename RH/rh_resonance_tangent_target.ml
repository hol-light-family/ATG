(* ========================================================================= *)
(* The region of boosted depth (horizontal coordinate per degree in the      *)
(* trimmed band, slope between 1 and T) and the boosted depth on it:         *)
(* rh_resonance_params_boost_region q p and                                  *)
(* rh_resonance_params_boost_dep q p P.                                      *)
(*                                                                           *)
(* Encoding. Pulse parameters (p:num#real with rh_resonance_params q p),     *)
(* their scales and psi are those of RH/rh_resonance_params.ml and           *)
(* RH/rh_resonance_tangent_psi.ml; the slope is rh_resonance_slope of        *)
(* RH/rh_resonance_geometry_bins.ml; the horizontal coordinate per degree    *)
(* is P$1 / &(rh_resonance_params_k p), T is rh_resonance_params_t p, the    *)
(* band is a real_interval, and the boosted depth is a conditional (0 off    *)
(* the region).                                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_resonance_tangent_psi.ml";;
needs "RH/rh_resonance_geometry_bins.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_resonance_params_boost_region = new_definition
 `rh_resonance_params_boost_region (q:num) (p:num#real) =
    {P:real^2 | P$1 / &(rh_resonance_params_k p) IN
                real_interval[&1 + &2 * rh_resonance_params_eta p,
                              &q - &2 * rh_resonance_params_eta p] /\
                rh_resonance_slope P IN
                real_interval[&1,rh_resonance_params_t p]}`;;

let rh_resonance_params_boost_dep = new_definition
 `rh_resonance_params_boost_dep (q:num) (p:num#real) (P:real^2) =
    if P IN rh_resonance_params_boost_region q p
    then ((rh_resonance_params_c p * (&1 + rh_resonance_params_sigma p)) *
          &(rh_resonance_params_k p)) *
         rh_resonance_params_psi q p (P$1 / &(rh_resonance_params_k p))
    else &0`;;
