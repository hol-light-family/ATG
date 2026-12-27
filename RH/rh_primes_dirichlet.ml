(* ========================================================================= *)
(* Prime-weight Dirichlet series: the analytic interface. A weight w p       *)
(* includes all factors, in particular (p - 1) / p^2 log p, so the basic     *)
(* series is D(z) = sum over primes p of w p p^(1 - z). It is continued      *)
(* to the open half-plane Re z > 1/2 with at most simple poles, the          *)
(* residue function r giving the residues; no growth estimates.              *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - Weights on the primes are functions num->complex or num->real, used    *)
(*    at primes only.                                                        *)
(*  - Analyticity at z is  f analytic_on {z} . The term r z / (s - z) is 0   *)
(*    at s = z (division by zero), so f z is the regular part at a pole.     *)
(*  - The sum over the primes is sums over the set of primes (partial sums   *)
(*    in increasing order). With the bounds of rh_primes_prime_analytic the  *)
(*    series converges absolutely for Re z > 1, so that there the sum does   *)
(*    not depend on the order.                                               *)
(*  - rh_primes_prime_analytic w r d is a conjunction of four conditions;    *)
(*    the bounds &0 <= w p and w p <= log(&p) / &p are stated for primes p.  *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Library/prime.ml";;
needs "Multivariate/cauchy.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Meromorphic continuation with at most simple poles.                       *)
(* ------------------------------------------------------------------------- *)

let rh_primes_has_residues = new_definition
 `rh_primes_has_residues (w:num->complex) (r:complex->complex) <=>
        ?f:complex->complex.
            (!z. &1 / &2 < Re z
                 ==> (\s. f s - r z / (s - z)) analytic_on {z}) /\
            (!z. &1 < Re z
                 ==> r z = Cx(&0) /\
                     ((\p. w p * cexp((Cx(&1) - z) * Cx(log(&p)))) sums f z)
                     {p | prime p})`;;

(* ------------------------------------------------------------------------- *)
(* Analytic properties of prime weights.                                     *)
(* ------------------------------------------------------------------------- *)

let rh_primes_prime_analytic = new_definition
 `rh_primes_prime_analytic (w:num->real) (r:complex->complex) (d:num) <=>
        rh_primes_has_residues (\p. Cx(w p)) r /\
        (!z. Re z = &1
             ==> r z = (if z = Cx(&1) then Cx(&1) / Cx(&d) else Cx(&0))) /\
        (!p. prime p ==> &0 <= w p) /\
        (!p. prime p ==> w p <= log(&p) / &p)`;;

(* ------------------------------------------------------------------------- *)
(* The numerical weight d_p log p of the local tensor estimate.              *)
(* ------------------------------------------------------------------------- *)

let rh_primes_d_log = new_definition
 `rh_primes_d_log (p:num) = ((&p:real) - &1) / (&p:real) pow 2 * log(&p)`;;
