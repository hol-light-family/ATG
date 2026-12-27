(* ========================================================================= *)
(* Frobenius conditions, the places above p with prescribed Frobenius,       *)
(* their mass, the prime weights, complete splitting and the analytic        *)
(* hypothesis erh_primes_frob_analytic, for a general number field K (the    *)
(* general version of RH/rh_primes_frob.ml, which is the case K = Q).        *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_arith_place_defs.ml):                  *)
(*  - K is k:A ring (number_field k where needed). The finite places are     *)
(*    the set tr_arith_fin_place k of nonzero prime ideals P of O_K, with    *)
(*    the residue prime tr_arith_fin_place_res_prime k P, the ramification   *)
(*    index tr_arith_fin_place_e k P, the degree                             *)
(*    tr_arith_fin_place_deg k P and the weight                              *)
(*    tr_arith_place_weight k (INR P); the places above p are                *)
(*    tr_arith_p_place k p.                                                  *)
(*  - The Galois group of K over Q is                                        *)
(*    galois_group (subfield_generated k {},k) I; an element g is a map      *)
(*    A->A in its group_carrier. The inverse of g is group_inv of that       *)
(*    group (equal to inverse g by GALOIS_GROUP), the unit is I. The         *)
(*    definitions take any g:A->A; users assume                              *)
(*    g IN group_carrier(galois_group (subfield_generated k {},k) I).        *)
(*  - A prime is p:num; the definitions take any p, users assume prime p.    *)
(*  - erh_primes_is_frob k P g includes the typing of P                      *)
(*    (P IN tr_arith_fin_place k), as rh_primes_is_frob v includes           *)
(*    prime v. The condition g x - x^p in P is stated with the operations    *)
(*    of k (those of ring_of_integers k, RING_OF_INTEGERS) for x in the      *)
(*    carrier of ring_of_integers k.                                         *)
(*  - erh_primes_frob_places k g p is a set (finite: a subset of             *)
(*    tr_arith_p_place k p); erh_primes_mass k g p is the sum over it of     *)
(*    the place weights; erh_primes_prime_weight k g p is                    *)
(*    erh_primes_mass k g p * rh_primes_d_log p, with rh_primes_d_log of     *)
(*    RH/rh_primes_dirichlet.ml (it does not depend on K).                   *)
(*  - erh_primes_splits k p includes the typing prime p, as                  *)
(*    rh_primes_splits p is prime p.                                         *)
(*  - erh_primes_frob_analytic k: for every g in the Galois group some r     *)
(*    with rh_primes_prime_analytic (erh_primes_prime_weight k g) r d,       *)
(*    d the degree extension_degree (subfield_generated k {},k) I of K       *)
(*    over Q (rh_primes_prime_analytic of RH/rh_primes_dirichlet.ml).        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Library/galois.ml";;
needs "RH/rh_primes_dirichlet.ml";;
needs "Tensor/tr_arith_place_below.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Unramified, and g acts as arithmetic Frobenius.                           *)
(* ------------------------------------------------------------------------- *)

let erh_primes_is_frob = new_definition
 `erh_primes_is_frob (k:A ring) (P:A->bool) (g:A->A) <=>
        P IN tr_arith_fin_place k /\
        tr_arith_fin_place_e k P = 1 /\
        !x. x IN ring_carrier(ring_of_integers k)
            ==> ring_sub k (g x)
                  (ring_pow k x (tr_arith_fin_place_res_prime k P)) IN P`;;

(* ------------------------------------------------------------------------- *)
(* The places above p with prescribed Frobenius.                             *)
(* ------------------------------------------------------------------------- *)

let erh_primes_frob_places = new_definition
 `erh_primes_frob_places (k:A ring) (g:A->A) (p:num) =
        {P | P IN tr_arith_p_place k p /\ erh_primes_is_frob k P g}`;;

let ERH_PRIMES_MEM_FROB_PLACES = prove
 (`!(k:A ring) (g:A->A) p P.
        P IN erh_primes_frob_places k g p <=>
        tr_arith_fin_place_res_prime k P = p /\ erh_primes_is_frob k P g`,
  REWRITE_TAC[erh_primes_frob_places; IN_ELIM_THM; TR_ARITH_MEM_P_PLACES;
              erh_primes_is_frob] THEN
  SMT_TAC[]);;

let ERH_PRIMES_FROB_PLACES_SUBSET = prove
 (`!(k:A ring) (g:A->A) p.
        erh_primes_frob_places k g p SUBSET tr_arith_p_place k p`,
  SIMP_TAC[erh_primes_frob_places; SUBSET; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Total place weight with prescribed Frobenius.                             *)
(* ------------------------------------------------------------------------- *)

let erh_primes_mass = new_definition
 `erh_primes_mass (k:A ring) (g:A->A) (p:num) =
        sum (erh_primes_frob_places k g p)
            (\P. tr_arith_place_weight k (INR P))`;;

(* ------------------------------------------------------------------------- *)
(* The prime weight: the mass times the local weight d_p log p.              *)
(* ------------------------------------------------------------------------- *)

let erh_primes_prime_weight = new_definition
 `erh_primes_prime_weight (k:A ring) (g:A->A) (p:num) =
        erh_primes_mass k g p * rh_primes_d_log p`;;

(* ------------------------------------------------------------------------- *)
(* Completely split in K.                                                    *)
(* ------------------------------------------------------------------------- *)

let erh_primes_splits = new_definition
 `erh_primes_splits (k:A ring) (p:num) <=>
        prime p /\
        !P. P IN tr_arith_fin_place k /\ tr_arith_fin_place_res_prime k P = p
            ==> tr_arith_fin_place_deg k P = 1`;;

(* ------------------------------------------------------------------------- *)
(* Analytic properties of all prime weights over K.                          *)
(* ------------------------------------------------------------------------- *)

let erh_primes_frob_analytic = new_definition
 `erh_primes_frob_analytic (k:A ring) <=>
        !g. g IN group_carrier(galois_group(subfield_generated k {},k) I)
            ==> ?r:complex->complex.
                    rh_primes_prime_analytic (erh_primes_prime_weight k g) r
                      (extension_degree (subfield_generated k {},k) I)`;;
