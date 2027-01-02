(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Cramer's mean value theorem, and the theorem of E. Schmidt on the       *)
(*   oscillation of psi(x) - x, three statements. Here psi is Chebyshev's    *)
(*   function, the sum of the von Mangoldt function over the n <= x.         *)
(*   - The bound: the integral of (psi(x) - x)^2 over the interval [X, 2 X]  *)
(*     is at most C X^2 for X >= 2, with a constant C, so that psi(x) - x    *)
(*     has the size of sqrt x in mean square.                                *)
(*   - The constant: 1 / log X times the integral of ((psi(x) - x) / x)^2    *)
(*     over [1, X] tends to a number A > 0 as X grows, and A is the sum of   *)
(*     the m^2 / |rho|^2 over the zeros rho of the Riemann zeta function in  *)
(*     the critical strip, m being the order of rho: the limit of the sums   *)
(*     over the zeros up to a height. If all the zeros are simple, A is      *)
(*     2 + gamma - log(4 pi), with Euler's constant gamma                    *)
(*     (ZETA_ZEROS_INVERSE_SQUARES of Extras/zeta_zeros_inverse_squares.ml); *)
(*     that all the zeros are simple is not known, and it is not claimed.    *)
(*   - Schmidt's theorem: there is a c > 0 such that                         *)
(*     psi(x) - x >= c sqrt x for arbitrarily large x and                    *)
(*     psi(x) - x <= -c sqrt x for arbitrarily large x. It is the case of    *)
(*     Schmidt's proof in which the hypothesis holds. Not proved: the        *)
(*     theorem of Littlewood, which has the factor log log log x, and that   *)
(*     pi(x) - li(x) changes its sign infinitely often.                      *)
(*   The second and the third statement read, beside the files of the        *)
(*   first, the explicit formula for psi (Extras/explicit_formula.ml) and    *)
(*   the partial fractions of xi'/xi (Extras/xi_partial_fractions.ml), with  *)
(*   the files that these two read.                                          *)
(*   From the Riemann hypothesis                                             *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_cramer.ml";;                                        *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_cramer.ml HOL_ML_PATH=$PWD/init.ml \             *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/cramer_mean_value.ml";;
needs "Extras/cramer_mean_limit.ml";;
needs "Extras/schmidt_oscillation.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["CRAMER_MEAN_VALUE",CRAMER_MEAN_VALUE;
  "CRAMER_MEAN_VALUE_LIMIT",CRAMER_MEAN_VALUE_LIMIT;
  "SCHMIDT_PSI_OSCILLATION",SCHMIDT_PSI_OSCILLATION];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
