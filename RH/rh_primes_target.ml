(* ========================================================================= *)
(* The prime excess statement needed by the main argument, the case K = Q    *)
(* (the general version is RH/erh_primes_target.ml): if the Riemann          *)
(* hypothesis fails then, for every prime q, there are scale parameters P    *)
(* such that the prime excess holds frequently along the regular scales of   *)
(* q and P (for arbitrarily large b, with P and q fixed).                    *)
(* No constant names the statement: it is the statement of the theorem       *)
(* RH_PRIMES_PRIME_TARGET of RH/rh_primes_theorem.ml, and this file binds    *)
(* no name. It stays for the files that load it and for the notes on the     *)
(* encoding of that statement.                                               *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - K = Q: the general version chooses a Galois number field K with the    *)
(*    Chebotarev input and, for every prime q, an element h of Gal(K/Q)      *)
(*    and P. Here h is trivial and does not occur, and the Chebotarev input  *)
(*    is the separate theorem RH_PRIMES_CHEBOTAREV                           *)
(*    (RH/rh_primes_chebotarev_proof.ml), which for Q needs no hypothesis.   *)
(*  - The hypothesis is ~rh_riemann_hypothesis (equivalent to                *)
(*    ~rh_critical_line by RH_CRITICAL_LINE_EQ_RIEMANN_HYPOTHESIS).          *)
(*  - The scale parameters are rh_primes_scale_params P; frequently along    *)
(*    the regular scales is rh_primes_scale_frequently q P                   *)
(*    (RH/rh_primes_scale.ml), with the prime excess                         *)
(*    rh_primes_scale_excess q s.                                            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_rational.ml";;
needs "RH/rh_primes_chebotarev.ml";;
needs "RH/rh_primes_excess.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
