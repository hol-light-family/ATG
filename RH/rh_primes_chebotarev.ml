(* ========================================================================= *)
(* The qualitative Chebotarev input for activation, for K = Q: a lower bound *)
(* for the prime weight of a band at small scales s (only the lower bound of *)
(* the asymptotic is needed, with no uniformity in the band), and auxiliary  *)
(* split primes p with m^2 <= log p <= 2 m^2 for all large real m.           *)
(*                                                                           *)
(* For Q this is a theorem about the primes alone: the band part follows     *)
(* from Mertens' estimate with constant (MERTENS_LIMIT of 100/pnt.ml) and    *)
(* the auxiliary primes from Bertrand's postulate. It is stated as the       *)
(* theorem RH_PRIMES_CHEBOTAREV in RH/rh_primes_chebotarev_proof.ml.         *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - rh_primes_chebotarev has no Galois argument (K = Q) and the degree of  *)
(*    K over Q is 1, so the band hypothesis is  c < log length of B          *)
(*    (written with the division by 1); that B is a band is the hypothesis   *)
(*    rh_primes_band B (RH/rh_primes_band.ml).                               *)
(*  - The two parts are a conjunction. For small scales s is: some e > 0     *)
(*    with the bound for 0 < s < e. For all large real m is: some M with     *)
(*    the property for all m >= M. The primes are numbers p with prime p.    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_band.ml";;
needs "RH/rh_primes_frob.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_primes_chebotarev = new_definition
 `rh_primes_chebotarev <=>
        (!(B:real#real->bool) c.
            rh_primes_band B /\ c < rh_primes_band_log_length B / &1
            ==> ?e. &0 < e /\
                    !s. &0 < s /\ s < e
                        ==> c <= rh_primes_band_weight B s
                                                       rh_primes_prime_weight) /\
        (?M. !m:real. M <= m
                      ==> ?p. prime p /\
                              m pow 2 <= log(&p) /\ log(&p) <= &2 * m pow 2 /\
                              rh_primes_splits p)`;;
