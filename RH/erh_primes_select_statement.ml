(* ========================================================================= *)
(* The weighted excess lemma for a finite family of prime weights w g with   *)
(* residues r g (g IN G) satisfying the finite Gaussian explicit formula     *)
(* (the general version of RH/rh_primes_select_statement.ml): residue        *)
(* 1 / d at 1, conjugation symmetry, the residues sum to zero over the       *)
(* family at the real points of (1/2, 1), and some member has a pole off     *)
(* the critical line. Then for all large J and every q > 1 one member g and  *)
(* some c > 0 give, for all large b, a regular band of dilations H with      *)
(* smoothed excess of w g at scale m = b^J (one g for all these scales).     *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The statement is the predicate erh_primes_selects G on a carrier set   *)
(*    G:A->bool (any type A), with FINITE G among its hypotheses; the lemma  *)
(*    is                                                                     *)
(*      !G:A->bool. erh_primes_selects G                                     *)
(*    (ERH_PRIMES_SELECTS in RH/erh_primes_select_proof.ml, for every A).    *)
(*  - The sum over the family is vsum G; the residue 1 / d is                *)
(*    Cx(&1) / Cx(&d) (as in rh_primes_prime_analytic).                      *)
(*  - The band H carries the validity predicate rh_primes_band H.            *)
(*  - For all large J (for all large b) is an explicit threshold.            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_primes_gaussian_spec.ml";;
needs "RH/rh_primes_round_statement.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_primes_selects = new_definition
 `erh_primes_selects (G:A->bool) <=>
   !(w:A->num->real) (r:A->complex->complex) (d:num).
         FINITE G /\
         erh_primes_gaussian_explicit G w r /\
         (!g. g IN G ==> r g (Cx(&1)) = Cx(&1) / Cx(&d)) /\
         (!g z. g IN G /\ &1 / &2 < Re z ==> r g (cnj z) = cnj(r g z)) /\
         (!x. &1 / &2 < x /\ x < &1 ==> vsum G (\g. r g (Cx x)) = Cx(&0)) /\
         (?g z. g IN G /\ &1 / &2 < Re z /\ Re z < &1 /\ ~(r g z = Cx(&0)))
         ==> ?J0. !J. J0 <= J
             ==> !q. 1 < q
                 ==> ?g c. g IN G /\ &0 < c /\
                           ?b0. !b. b0 <= b
                                ==> ?H. rh_primes_band H /\
                                        rh_primes_regular_h b (b EXP J) c H /\
                                        rh_primes_smoothed b (b EXP J) q H d
                                                           (w g)`;;
