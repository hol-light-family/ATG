(* ========================================================================= *)
(* Tag eligibility from the low sensors (general number field K).            *)
(*                                                                           *)
(* General version of RH/rh_activation_high_eligible.ml (K = Q: no Galois    *)
(* argument, primes as places, integers as local integers).                  *)
(*                                                                           *)
(* erh_activation_high_eligible k s g V S z: for every extension T of the    *)
(* sensor family S there is a radius rho > 0 such that at every finite       *)
(* place v with Frobenius g above a prime p > m, and every x > 0 with x p    *)
(* in the core band, the sensor system of T over the local integers at v     *)
(* has a virtual tag m certificate at p for the signal z on a profile above  *)
(* 3/4 of the horizontal coordinate near x (log distance at most rho).       *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_arith_place_defs.ml;                   *)
(* RH/erh_primes_frob.ml; RH/rh_activation_low_local.ml).                    *)
(*  - The number field K is k:A ring, its ring of integers is                *)
(*    ring_of_integers k; a finite place v is P IN tr_arith_fin_place k      *)
(*    (included in the Frobenius condition), its residue prime p is          *)
(*    tr_arith_fin_place_res_prime k P, and that v has the Frobenius g is    *)
(*    erh_primes_is_frob k P g. The Galois element g is a map A->A (the      *)
(*    theorems that use the definition assume g IN group_carrier             *)
(*    (galois_group (subfield_generated k {},k) I)).                         *)
(*  - The local integers at v are tr_arith_fin_place_whole k P, a subring    *)
(*    of k on the type A, and the map into them,                             *)
(*    tr_arith_fin_place_to_whole k P, is the identity: so the sensor        *)
(*    system is rh_activation_sensors_bose (tr_arith_fin_place_whole k P)    *)
(*    T' V and the signal is z itself.                                       *)
(*  - The scale is s:rh_scale (RH/rh_primes_scale.ml; the definition uses    *)
(*    only m and the core band). The extension T is                          *)
(*    T':(idx,A)rh_activation_sensors with rh_activation_sensors_over        *)
(*    (ring_of_integers k) (rh_view_carrier V) T'; the virtual tag           *)
(*    certificate is rh_bose_vtag; the value of a PL function f at y is      *)
(*    rh_pl_fun f y and the horizontal coordinate of y is y$1; log is        *)
(*    taken at the positive arguments y$1 and x.                             *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_defs.ml";;
needs "RH/rh_activation_gain_v_tag.ml";;
needs "RH/rh_activation_low_local.ml";;
needs "RH/erh_primes_frob.ml";;
needs "RH/rh_primes_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_activation_high_eligible = new_definition
 `erh_activation_high_eligible (k:A ring) (s:rh_scale) (g:A->A)
                               (V:(real^2)view)
                               (S:(idx,A)rh_activation_sensors)
                               (z:idx->A) <=>
    !T':(idx,A)rh_activation_sensors.
       rh_activation_sensors_over (ring_of_integers k) (rh_view_carrier V) T' /\
       (!w t. rh_activation_sensors_has S w t
              ==> rh_activation_sensors_has T' w t)
       ==> ?rho. &0 < rho /\
                 !P. erh_primes_is_frob k P g /\
                     rh_primes_scale_m s < tr_arith_fin_place_res_prime k P
                     ==> !x. &0 < x /\
                             x * &(tr_arith_fin_place_res_prime k P) IN
                             rh_primes_band_carrier (rh_primes_scale_core s)
                             ==> rh_bose_vtag (tr_arith_fin_place_whole k P)
                                   (rh_activation_sensors_bose
                                      (tr_arith_fin_place_whole k P) T' V)
                                   (tr_arith_fin_place_res_prime k P)
                                   (rh_primes_scale_m s) z
                                   (\f. !y:real^2.
                                          &0 < y$1 /\
                                          abs(log(y$1) - log x) <= rho
                                          ==> &3 / &4 * y$1 <= rh_pl_fun f y)`;;
