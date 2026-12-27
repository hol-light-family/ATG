(* ========================================================================= *)
(* Budget and height parameters of the high sensors: the initial normalized  *)
(* budget m^2 b^60 and the height allowance of each new signal.              *)
(*                                                                           *)
(* Encoding. Scales are those of RH/rh_primes_scale.ml: a scale is           *)
(* s:rh_scale (the definitions use only its components b and m,              *)
(* rh_primes_scale_b s and rh_primes_scale_m s, so they need no validity).   *)
(* The budget and the height allowance are rh_activation_high_budget s and   *)
(* rh_activation_high_height q s d C.                                        *)
(*                                                                           *)
(* Priority: prioritize_real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_high_budget = new_definition
 `rh_activation_high_budget (s:rh_scale) =
        &(rh_primes_scale_m s) pow 2 * &(rh_primes_scale_b s) pow 60`;;

let rh_activation_high_height = new_definition
 `rh_activation_high_height (q:num) (s:rh_scale) (d:num) (C:real) =
        &(rh_primes_scale_m s) * (log(&q) / &d) +
        C * sqrt(log(&(rh_primes_scale_m s)))`;;
