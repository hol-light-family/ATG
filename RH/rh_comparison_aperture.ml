(* ========================================================================= *)
(* The aperture rh_aperture (Omega) and the widened aperture                 *)
(* rh_aperture_plus (Omega plus) of the read profile, the aperture mass      *)
(* rh_aperture_mass (Delta) and the constraints rh_aperture_profile on a     *)
(* read profile (section Precision and the read profile of the ERH paper).   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - The coordinates of a point P of the plane are P$1, P$2.                *)
(*  - The aperture mass is the angular integral (RH/rh_angular_defs.ml) of   *)
(*    P$1 times the indicator of the aperture.                               *)
(*  - The constraints are the conjunction rh_aperture_profile prof of three  *)
(*    conditions: prof P <= max (P$1) 0 everywhere, prof P = P$1 on the      *)
(*    aperture, prof P = 0 outside the widened aperture (the profile is      *)
(*    called prof: F is a HOL constant).                                     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_angular_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_aperture = new_definition
 `rh_aperture =
    {P:real^2 | &0 < P$1 /\ &2 * P$1 <= P$2 /\ P$2 <= &3 * P$1}`;;

let rh_aperture_plus = new_definition
 `rh_aperture_plus =
    {P:real^2 | &0 < P$1 /\ (&19 / &10) * P$1 <= P$2 /\
                P$2 <= (&31 / &10) * P$1}`;;

let rh_aperture_mass = new_definition
 `rh_aperture_mass =
    rh_angular_integral (\P:real^2. if P IN rh_aperture then P$1 else &0)`;;

let rh_aperture_profile = new_definition
 `rh_aperture_profile (prof:real^2->real) <=>
    (!P. prof P <= max (P$1) (&0)) /\
    (!P. P IN rh_aperture ==> prof P = P$1) /\
    (!P. ~(P IN rh_aperture_plus) ==> prof P = &0)`;;
