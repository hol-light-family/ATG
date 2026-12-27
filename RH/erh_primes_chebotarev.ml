(* ========================================================================= *)
(* The qualitative Chebotarev input for activation, for a general number     *)
(* field K (the general version of RH/rh_primes_chebotarev.ml, which is      *)
(* the case K = Q): for every g in Gal(K/Q) and every band B, a lower bound  *)
(* for the band weight of the prime weights of g at small scales s (only     *)
(* the lower bound of the asymptotic is needed, with no uniformity in the    *)
(* band), and auxiliary completely split primes p with                       *)
(* m^2 <= log p <= 2 m^2 for all large real m. Its derivation from           *)
(* erh_primes_frob_analytic k is ERH_PRIMES_CHEBOTAREV of                    *)
(* RH/erh_primes_chebotarev_proof.ml.                                        *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - K is k:A ring; erh_primes_chebotarev k does not contain                *)
(*    number_field k (users carry it). That g is in Gal(K/Q) is the          *)
(*    hypothesis g IN group_carrier(galois_group                             *)
(*    (subfield_generated k {},k) I); the degree of K over Q is              *)
(*    extension_degree (subfield_generated k {},k) I; that B is a band is    *)
(*    the hypothesis rh_primes_band B (RH/rh_primes_band.ml); the prime      *)
(*    weights of g are erh_primes_prime_weight k g.                          *)
(*  - The two parts are a conjunction. For small scales s is: some e > 0     *)
(*    with the bound for 0 < s < e. For all large real m is: some M with     *)
(*    the property for all m >= M. The primes are numbers p with prime p.    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_band.ml";;
needs "RH/erh_primes_frob.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_primes_chebotarev = new_definition
 `erh_primes_chebotarev (k:A ring) <=>
        (!(g:A->A) (B:real#real->bool) c.
            g IN group_carrier(galois_group(subfield_generated k {},k) I) /\
            rh_primes_band B /\
            c < rh_primes_band_log_length B /
                &(extension_degree (subfield_generated k {},k) I)
            ==> ?e. &0 < e /\
                    !s. &0 < s /\ s < e
                        ==> c <= rh_primes_band_weight B s
                                   (erh_primes_prime_weight k g)) /\
        (?M. !m:real. M <= m
                      ==> ?p. prime p /\
                              m pow 2 <= log(&p) /\ log(&p) <= &2 * m pow 2 /\
                              erh_primes_splits k p)`;;
