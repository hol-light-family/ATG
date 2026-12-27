(* ========================================================================= *)
(* The prime excess statement needed by the main argument, for a general     *)
(* number field (the general version of RH/rh_primes_target.ml, which is     *)
(* the case K = Q): if the extended Riemann hypothesis fails, there is a     *)
(* Galois number field K with the Chebotarev input such that, for every      *)
(* prime q, some h in Gal(K/Q) and scale parameters P give the prime excess  *)
(* frequently along the regular scales of q and P (arbitrarily large scales  *)
(* with P and q fixed).                                                      *)
(* No constant names the statement: it is the statement of the theorem       *)
(* ERH_PRIMES_PRIME_TARGET of RH/erh_primes_theorem.ml, and this file        *)
(* binds no name. It stays for the files that load it and for the notes on   *)
(* the encoding of that statement.                                           *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The hypothesis is ~erh_critical_line (RH/erh_rational.ml, the          *)
(*    number fields inside C).                                               *)
(*  - The field K is one of the number fields inside C: a set                *)
(*    K:complex->bool with k = subfield_generated complex_ring K,            *)
(*    number_field k and galois_extension (subfield_generated k {},k) I.     *)
(*    The Chebotarev input is erh_primes_chebotarev k; h in Gal(K/Q) is      *)
(*    h IN group_carrier(galois_group (subfield_generated k {},k) I); the    *)
(*    scale parameters are rh_primes_scale_params P; frequently along the    *)
(*    regular scales is rh_primes_scale_frequently q P                       *)
(*    (RH/rh_primes_scale.ml), with the prime excess                         *)
(*    erh_primes_scale_excess k q s h.                                       *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_rational.ml";;
needs "RH/erh_primes_chebotarev.ml";;
needs "RH/erh_primes_excess.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
