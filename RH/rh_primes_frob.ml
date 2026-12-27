(* ========================================================================= *)
(* Frobenius conditions, the places above p with prescribed Frobenius, their *)
(* mass, the prime weights and complete splitting, all for the field K = Q.  *)
(*                                                                           *)
(* Encoding (K = Q):                                                         *)
(*  - The Galois group of Q over Q is trivial, so the definitions have no    *)
(*    Galois element.                                                        *)
(*  - The finite places of Q are the primes: a finite place is a num v with  *)
(*    prime v; its residue prime is v, its ideal is vZ, the ramification     *)
(*    index is 1 and the place weight is 1. So rh_primes_frob_places p is a  *)
(*    subset of the singleton of p (equal to it for p prime,                 *)
(*    RH_PRIMES_FROB_PLACES in RH/rh_primes_frob_api.ml) and                 *)
(*    rh_primes_mass p = 1 for primes p.                                     *)
(*  - rh_primes_is_frob v: v is prime and v divides x - x^v for all          *)
(*    integers x (true for every prime by Fermat, RH_PRIMES_IS_FROB).        *)
(*  - Complete splitting in Q (every place above p has degree 1) holds for   *)
(*    every prime; rh_primes_splits p is defined as  prime p .               *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_primes_dirichlet.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Unramified with arithmetic Frobenius (the identity).                      *)
(* ------------------------------------------------------------------------- *)

let rh_primes_is_frob = new_definition
 `rh_primes_is_frob (v:num) <=>
        prime v /\ !x:int. &v divides x - x pow v`;;

(* ------------------------------------------------------------------------- *)
(* The places above p with prescribed Frobenius.                             *)
(* ------------------------------------------------------------------------- *)

let rh_primes_frob_places = new_definition
 `rh_primes_frob_places (p:num) = {v:num | v = p /\ rh_primes_is_frob v}`;;

(* ------------------------------------------------------------------------- *)
(* Total place weight with prescribed Frobenius (each place has weight 1).   *)
(* ------------------------------------------------------------------------- *)

let rh_primes_mass = new_definition
 `rh_primes_mass (p:num) = sum (rh_primes_frob_places p) (\v. &1)`;;

(* ------------------------------------------------------------------------- *)
(* The prime weight: the mass times the local weight d_p log p.              *)
(* ------------------------------------------------------------------------- *)

let rh_primes_prime_weight = new_definition
 `rh_primes_prime_weight (p:num) = rh_primes_mass p * rh_primes_d_log p`;;

(* ------------------------------------------------------------------------- *)
(* Completely split in Q.                                                    *)
(* ------------------------------------------------------------------------- *)

let rh_primes_splits = new_definition
 `rh_primes_splits (p:num) <=> prime p`;;
