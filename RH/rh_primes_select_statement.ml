(* ========================================================================= *)
(* The weighted excess lemma for a prime weight with the finite Gaussian     *)
(* explicit formula, the case K = Q: for all large J and every q > 1 some    *)
(* c > 0 gives, for all large b, a regular band of dilations H with          *)
(* smoothed excess at scale m = b^J.                                         *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The statement is the proposition rh_primes_selects; the lemma is       *)
(*    RH_PRIMES_SELECTS in RH/rh_primes_select_proof.ml.                     *)
(*  - K = Q: a single weight w with residues r and degree d = 1; the         *)
(*    hypotheses are r 1 = 1, conjugation symmetry, vanishing of r at the    *)
(*    real points of (1/2, 1) (in the general version                        *)
(*    RH/erh_primes_select_statement.ml: of the sum of the residues over     *)
(*    the family) and a pole off the critical line; the conclusion has no    *)
(*    choice of a member.                                                    *)
(*  - The band H carries the validity predicate rh_primes_band H.            *)
(*  - For all large J (for all large b) is an explicit threshold.            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_primes_gaussian_spec.ml";;
needs "RH/rh_primes_round_statement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_primes_selects = new_definition
 `rh_primes_selects <=>
   !w r. rh_primes_gaussian_explicit w r /\
         r(Cx(&1)) = Cx(&1) /\
         (!z. &1 / &2 < Re z ==> r(cnj z) = cnj(r z)) /\
         (!x. &1 / &2 < x /\ x < &1 ==> r(Cx x) = Cx(&0)) /\
         (?z. &1 / &2 < Re z /\ Re z < &1 /\ ~(r z = Cx(&0)))
         ==> ?J0. !J. J0 <= J
             ==> !q. 1 < q
                 ==> ?c. &0 < c /\
                         ?b0. !b. b0 <= b
                              ==> ?H. rh_primes_band H /\
                                      rh_primes_regular_h b (b EXP J) c H /\
                                      rh_primes_smoothed b (b EXP J) q H 1 w`;;
