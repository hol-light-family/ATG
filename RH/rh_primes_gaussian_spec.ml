(* ========================================================================= *)
(* The finite-height Gaussian explicit formula used to detect an off-line    *)
(* pole (rh_primes_gaussian_explicit), for K = Q, as a predicate on a prime  *)
(* weight w (including the analogue of log p / p) and a residue function r.  *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - K = Q: the family of weights and residue functions indexed by the      *)
(*    Galois group (the general version, RH/erh_primes_gaussian_spec.ml)     *)
(*    is a single weight w with one residue function r; the conditions       *)
(*    that some residue is not zero are ~(r z = Cx(&0)).                     *)
(*  - For all sufficiently small c > 0 is                                    *)
(*      ?c0. &0 < c0 /\ !c. &0 < c /\ c < c0 ==> ...,                        *)
(*    for all sufficiently large T is ?T0. !tt. T0 <= tt ==> ... (tt is T).  *)
(*  - The sum over the primes of w(p) times the cut-off weight is the        *)
(*    finite sum over {p | prime p /\ abs(log p - tt + u) <= R}.             *)
(*  - The periodization bound for W is stated over consecutive translates:   *)
(*      sum over j in 0..n of W(x + j b) <= 1                                *)
(*    (the users only need sums over intervals of integers).                 *)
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

let rh_primes_gaussian_explicit = new_definition
 `rh_primes_gaussian_explicit (w:num->real) (r:complex->complex) <=>
   !delta. &0 < delta /\ delta < &1 / &1000
   ==> !rho. &1 / &2 + &10 * delta < Re rho /\ Re rho < &1 /\
             ~(r rho = Cx(&0))
   ==> ?c0. &0 < c0 /\
       !c. &0 < c /\ c < c0
       ==> ?S. FINITE S /\ rho IN S /\
               (!z. z IN S ==> cnj z IN S) /\
               (!z. z IN S ==> &1 / &2 < Re z /\ Re z < &1) /\
               (!z. z IN S ==> ~(r z = Cx(&0))) /\
               !b. &0 < b
               ==> ?A. (!z. z IN S ==> ~(A z = Cx(&0))) /\
                       (!z. z IN S ==> A(cnj z) = cnj(A z)) /\
                       (!z. z IN S /\ Im z = &0 ==> &0 < Re(A z)) /\
                       ?T0. !tt. T0 <= tt
                       ==> ?W. (!x. &0 <= W x) /\
                               (!x y. W x <= W y + abs(x - y)) /\
                               (!x n. sum(0..n) (\j. W(x + &j * b)) <= &1) /\
                               !u R. abs u <= delta * tt /\
                                     delta * tt / &10000 <= R
                               ==> b * Re(r(Cx(&1))) +
                                   sum S (\z. Re(r z * A z *
                                       cexp((z - Cx(&1)) * (Cx tt - Cx u) +
                                            Cx c * Cx tt / Cx(&2) *
                                            (z - Cx(&1)) pow 2))) -
                                   exp((--(&1) / &2 + &5 * delta) * tt) <=
                                   sum {p | prime p /\
                                            abs(log(&p) - tt + u) <= R}
                                       (\p. w p * W(log(&p) - tt + u))`;;
