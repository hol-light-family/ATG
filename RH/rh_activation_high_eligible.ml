(* ========================================================================= *)
(* Tag eligibility from the low sensors (K = Q).                             *)
(*                                                                           *)
(* rh_activation_high_eligible s V S z: for every extension T of the sensor  *)
(* family S there is a radius rho > 0 such that at every prime v above m     *)
(* (with the Frobenius condition) and every x > 0 with x v in the core       *)
(* band, the sensor system of T has a virtual tag m certificate at v for     *)
(* the signal z on a profile above 3/4 of the horizontal coordinate near x   *)
(* (log distance at most rho).                                               *)
(*                                                                           *)
(* Encoding (K = Q, as in RH/rh_primes_frob.ml and                           *)
(* RH/rh_activation_high_places.ml).                                         *)
(*  - There is no Galois argument (Gal(Q/Q) is trivial). A finite place v    *)
(*    is a prime v:num, which is its own residue prime; the Frobenius        *)
(*    condition is rh_primes_is_frob v.                                      *)
(*  - The integers stand for the local integers of Q at v, and the map       *)
(*    into them is the identity: so the sensor system is                     *)
(*    rh_activation_sensors_bose integer_ring T' V and the signal is z       *)
(*    itself. For K = Q the tag certificates only use that reduction from    *)
(*    the coefficient ring onto Z/v is surjective with kernel the multiples  *)
(*    of v, which holds for the integers.                                    *)
(*  - The scale is s:rh_scale (RH/rh_primes_scale.ml; the definition uses    *)
(*    only m and the core band). The extension T is a valid                  *)
(*    T':(idx,int)rh_activation_sensors (rh_activation_sensors T'); the      *)
(*    virtual tag certificate is rh_bose_vtag integer_ring; the value of a   *)
(*    PL function f at y is rh_pl_fun f y and the horizontal coordinate of   *)
(*    y is y$1; log is taken at the positive arguments y$1 and x.            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_defs.ml";;
needs "RH/rh_activation_gain_v_tag.ml";;
needs "RH/rh_activation_low_local.ml";;
needs "RH/rh_primes_frob.ml";;
needs "RH/rh_primes_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_activation_high_eligible = new_definition
 `rh_activation_high_eligible (s:rh_scale) (V:(real^2)view)
                              (S:rh_int_sensors)
                              (z:idx->int) <=>
    !T':rh_int_sensors.
       rh_activation_sensors T' /\
       (!w t. rh_activation_sensors_has S w t
              ==> rh_activation_sensors_has T' w t)
       ==> ?rho. &0 < rho /\
                 !v. rh_primes_is_frob v /\ rh_primes_scale_m s < v
                     ==> !x. &0 < x /\
                             x * &v IN
                             rh_primes_band_carrier (rh_primes_scale_core s)
                             ==> rh_bose_vtag integer_ring
                                   (rh_activation_sensors_bose integer_ring T' V)
                                   v (rh_primes_scale_m s) z
                                   (\f. !y:real^2.
                                          &0 < y$1 /\
                                          abs(log(y$1) - log x) <= rho
                                          ==> &3 / &4 * y$1 <= rh_pl_fun f y)`;;
