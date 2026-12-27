(* ========================================================================= *)
(* Digit primes exist with arbitrarily large rational prime, for K = Q.      *)
(* Over Q the canonical data of RH/rh_primes_digit_defs.ml satisfy all the   *)
(* conditions of a digit prime for every prime q (RH_DIGIT_PRIME in that     *)
(* file), and there are arbitrarily large primes (Bertrand's postulate).     *)
(* RH_HAS_DIGIT_PRIMES states this directly; no constant names the           *)
(* statement.                                                                *)
(*                                                                           *)
(* The construction for a general number field (principal degree-one         *)
(* unramified primes, balanced generators; RH/erh_primes_digit_exists.ml)    *)
(* is not needed for Q.                                                      *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "100/bertrand.ml";;
needs "RH/rh_primes_digit_defs.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let RH_HAS_DIGIT_PRIMES = prove
 (`!n. ?q. rh_digit_prime q /\ n < q`,
  ASM_SMT_TAC[RH_DIGIT_PRIME; BERTRAND]);;
