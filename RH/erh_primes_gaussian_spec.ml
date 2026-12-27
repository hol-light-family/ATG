(* ========================================================================= *)
(* The finite-height Gaussian explicit formula used to detect an off-line    *)
(* pole (erh_primes_gaussian_explicit), for a family of real prime weights   *)
(* w g (including the analogue of log p / p) and residue functions r g on    *)
(* the half-plane Re z > 1/2, indexed by g IN G. One finite pole set S       *)
(* (inside the strip, containing the given pole rho, stable under            *)
(* conjugation) and one transform A serve every member of the family;        *)
(* repeated poles across the family are allowed. This is the general         *)
(* version of RH/rh_primes_gaussian_spec.ml (K = Q, a single weight).        *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The index set is a carrier set G:A->bool of any type A (no finiteness  *)
(*    is assumed); that some r g z is not zero is                            *)
(*    ?g. g IN G /\ ~(r g z = Cx(&0)), and the final bound is for g IN G.    *)
(*  - For all sufficiently small c > 0 is                                    *)
(*      ?c0. &0 < c0 /\ !c. &0 < c /\ c < c0 ==> ...,                        *)
(*    for all sufficiently large T is ?T0. !tt. T0 <= tt ==> ... (tt is T).  *)
(*  - The sum over the primes of w g p times the cut-off weight is the       *)
(*    finite sum over the primes p with abs(log p - tt + u) <= R.            *)
(*  - The periodization bound for W is stated over consecutive translates,   *)
(*      sum over j in 0..n of W(x + j b) <= 1,                               *)
(*    as in RH/rh_primes_gaussian_spec.ml and rh_primes_smoothed; with       *)
(*    W >= 0 (also required) this is equivalent to the bound for the sums    *)
(*    of W(x + k b) over any finite set of integers k.                       *)
(*  - The pole set S is a set with FINITE S.                                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/prime.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let erh_primes_gaussian_explicit = new_definition
 `erh_primes_gaussian_explicit (G:A->bool) (w:A->num->real)
                               (r:A->complex->complex) <=>
   !delta. &0 < delta /\ delta < &1 / &1000
   ==> !rho. &1 / &2 + &10 * delta < Re rho /\ Re rho < &1 /\
             (?g. g IN G /\ ~(r g rho = Cx(&0)))
   ==> ?c0. &0 < c0 /\
       !c. &0 < c /\ c < c0
       ==> ?S. FINITE S /\ rho IN S /\
               (!z. z IN S ==> cnj z IN S) /\
               (!z. z IN S ==> &1 / &2 < Re z /\ Re z < &1) /\
               (!z. z IN S ==> ?g. g IN G /\ ~(r g z = Cx(&0))) /\
               !b. &0 < b
               ==> ?A. (!z. z IN S ==> ~(A z = Cx(&0))) /\
                       (!z. z IN S ==> A(cnj z) = cnj(A z)) /\
                       (!z. z IN S /\ Im z = &0 ==> &0 < Re(A z)) /\
                       ?T0. !tt. T0 <= tt
                       ==> ?W. (!x. &0 <= W x) /\
                               (!x y. W x <= W y + abs(x - y)) /\
                               (!x n. sum(0..n) (\j. W(x + &j * b)) <= &1) /\
                               !g u R. g IN G /\ abs u <= delta * tt /\
                                       delta * tt / &10000 <= R
                               ==> b * Re(r g (Cx(&1))) +
                                   sum S (\z. Re(r g z * A z *
                                       cexp((z - Cx(&1)) * (Cx tt - Cx u) +
                                            Cx c * Cx tt / Cx(&2) *
                                            (z - Cx(&1)) pow 2))) -
                                   exp((--(&1) / &2 + &5 * delta) * tt) <=
                                   sum {p | prime p /\
                                            abs(log(&p) - tt + u) <= R}
                                       (\p. w g p * W(log(&p) - tt + u))`;;
