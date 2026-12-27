(* ========================================================================= *)
(* Prime excess at a regular scale, for a general number field K (the        *)
(* general version of RH/rh_primes_excess.ml, which is the case K = Q):      *)
(* rh_primes_band_excess for the prime weights erh_primes_prime_weight at    *)
(* the inverse of h (h is the inverse of the selected arithmetic             *)
(* Frobenius), which include the factor (p - 1) / p^2 log p, with the        *)
(* degree d of K over Q.                                                     *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - K is k:A ring; the Galois element is h:A->A, users assume              *)
(*    h IN group_carrier(galois_group (subfield_generated k {},k) I). Its    *)
(*    inverse is group_inv (galois_group (subfield_generated k {},k) I) h    *)
(*    (which is inverse h, GALOIS_GROUP); the degree is                      *)
(*    extension_degree (subfield_generated k {},k) I.                        *)
(*  - The scale parameters P are not an argument:                            *)
(*    erh_primes_scale_excess k q s h depends only on the data of            *)
(*    s:rh_scale and on q (RH/rh_primes_scale.ml).                           *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_scale.ml";;
needs "RH/erh_primes_frob.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_primes_scale_excess = new_definition
 `erh_primes_scale_excess (k:A ring) (q:num) (s:rh_scale) (h:A->A) <=>
        rh_primes_band_excess (rh_primes_scale_b s) (rh_primes_scale_m s) q
          (rh_primes_scale_h s) (rh_primes_scale_core s)
          (extension_degree (subfield_generated k {},k) I)
          (erh_primes_prime_weight k
             (group_inv(galois_group(subfield_generated k {},k) I) h))`;;
