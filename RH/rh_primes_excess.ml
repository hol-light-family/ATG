(* ========================================================================= *)
(* Prime excess at a regular scale (K = Q): rh_primes_band_excess for the    *)
(* prime weights rh_primes_prime_weight, which include the factor            *)
(* (p - 1) / p^2 log p.                                                      *)
(*                                                                           *)
(* Encoding (K = Q):                                                         *)
(*  - There is no Galois element (the Galois group of Q over Q is trivial),  *)
(*    and the degree is 1.                                                   *)
(*  - The scale parameters P are not an argument:                            *)
(*    rh_primes_scale_excess q s depends only on the data of s and on q.     *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_frob.ml";;
needs "RH/rh_primes_scale.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_primes_scale_excess = new_definition
 `rh_primes_scale_excess (q:num) (s:rh_scale) <=>
        rh_primes_band_excess (rh_primes_scale_b s) (rh_primes_scale_m s) q
                              (rh_primes_scale_h s) (rh_primes_scale_core s)
                              1 rh_primes_prime_weight`;;
