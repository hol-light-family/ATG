(* ========================================================================= *)
(* Load the proofs of this repository in one session:                        *)
(*                                                                           *)
(*   the Riemann hypothesis                                                  *)
(*   the extended Riemann hypothesis for number fields                       *)
(*   forms of the generalized Riemann hypothesis                             *)
(*   the abc conjecture                                                      *)
(*   the integers are Diophantine over the rationals                         *)
(*   Beal's conjecture                                                       *)
(*   Fermat's last theorem, without the finite checks of Beal's conjecture   *)
(*   Catalan's conjecture                                                    *)
(*   no two consecutive numbers are both 4-full                              *)
(*   consequences of the abc conjecture                                      *)
(*   Mazur's conjecture on the topology of rational points is false          *)
(*   von Koch's theorem: the prime number theorem with its sharp error term  *)
(*   the Riemann hypothesis in two classical forms                           *)
(*   Roth's theorem and Mordell's conjecture for hyperelliptic curves        *)
(*   Szpiro's conjecture for elliptic curves over the rationals              *)
(*   the Lindelof hypothesis                                                 *)
(*   the Mertens function and the Dirichlet series of the Moebius function   *)
(*   Cramer's theorem on the gaps between primes                             *)
(*   primes in arithmetic progressions with the error term of GRH            *)
(*   the least quadratic non-residue, and Miller's primality test            *)
(*   the prime ideal theorem with the error term of ERH                      *)
(*   Dirichlet L-functions to the right of the critical line                 *)
(*   the least prime with a given quadratic character                        *)
(*   Mertens's theorems with the error term of the Riemann hypothesis        *)
(*   the Liouville function                                                  *)
(*   Artin's conjecture on primitive roots for the number 2                  *)
(*   prime ideals in short intervals, and the theorem of Frobenius           *)
(*   the least primitive root of a prime                                     *)
(*   the Riemann-von Mangoldt formula for the zeros of the zeta function     *)
(*   Artin's conjecture on primitive roots for every base                    *)
(*   the determinant of Redheffer's matrix                                   *)
(*   Mertens's third theorem with Euler's constant                           *)
(*   the Farey fractions and the theorem of Franel and Landau                *)
(*   the zeros of Dirichlet L-functions counted                              *)
(*   the extreme orders of Euler's function and of the sum of the divisors   *)
(*   the series of Riesz and of Hardy and Littlewood                         *)
(*   the squarefree numbers                                                  *)
(*   the zeros of zeta in short intervals, and the n-th zero                 *)
(*   Littlewood's bounds on the line 1, and the sums of a character          *)
(*   powerful values of polynomials, and the prime factors of 2^n - 1        *)
(*   the zeros of Dirichlet L-functions in short intervals                   *)
(*   Littlewood's bounds near the critical line, and the Mertens function    *)
(*   the zeros counted with Littlewood's remainder, and their gaps           *)
(*   the order of zeta in the critical strip, and its moments                *)
(*   primes in short intervals, and the n-th prime                           *)
(*   the numbers of Maslanka and the criterion of Baez-Duarte                *)
(*   Cramer's mean value theorem                                             *)
(*   Hasse's densities of the primes by the order of a number                *)
(*   the divisor problems of Piltz and of Dirichlet                          *)
(*   Landau's formula for the zeros of the zeta function                     *)
(*   the explicit formula of von Mangoldt with a sharp cut                   *)
(*   the theorem of Mason and Stothers, and Fermat for polynomials           *)
(*   Littlewood's bounds and counts for Dirichlet L-functions                *)
(*   Selberg's theorem on primes in almost all short intervals               *)
(*   the zeros of xi: partial fractions, Hadamard's product, Li's criterion  *)
(*   squarefree values of polynomials                                        *)
(*   the gaps between primes after Selberg's theorem                         *)
(*   the limit in Cramer's mean value theorem, and Schmidt's theorem         *)
(*   Nicolas's inequality for the products of the first primes               *)
(*   squarefree numbers in short intervals                                   *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "make.ml";;                                                       *)
(*                                                                           *)
(* HOL Light looks for a file first in the current directory and then in the *)
(* HOL Light directory: ABC/..., Beal/..., Congruent/..., Elliptic/...,      *)
(* Extras/..., FLT/..., H10/..., Modular/..., RH/..., Tensor/..., doc/...    *)
(* and some files of ANT/, Algebra/, Baker/, Library/, Multivariate/ and     *)
(* Sieve/ are found here, the other library files in HOL Light itself. Every *)
(* file loads what it needs, so each top file brings its whole proof.        *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "RH/riemann_hypothesis.ml";;
needs "RH/extended_riemann_hypothesis.ml";;
needs "RH/grh_main.ml";;
needs "RH/grh_lfun.ml";;
needs "RH/grh_strong_erh.ml";;
needs "RH/grh_sharp_zero.ml";;
needs "RH/grh_hecke_rat.ml";;
needs "RH/grh_abelian.ml";;

needs "ABC/abc_conjecture.ml";;

needs "H10/hilbert_tenth_over_q.ml";;

needs "Beal/beal_conjecture.ml";;

needs "Extras/beal_fermat_direct.ml";;

needs "Extras/catalan_conjecture.ml";;

needs "Extras/consecutive_fourfull.ml";;

needs "Extras/abc_consequences.ml";;

needs "Extras/mazur_conjecture.ml";;

needs "Extras/von_koch.ml";;

needs "Extras/riemann_hypothesis_forms.ml";;

needs "Extras/abc_consequences_belyi.ml";;

needs "Extras/abc_app_szpiro.ml";;

needs "Extras/lindelof_hypothesis.ml";;

needs "Extras/mobius_series.ml";;

needs "Extras/prime_gaps.ml";;

needs "Extras/least_prime_in_progression.ml";;

needs "Extras/miller_test.ml";;

needs "Extras/least_prime_ideal.ml";;

needs "Extras/mobius_character_sums.ml";;

needs "Extras/quadratic_field_primes.ml";;

needs "Extras/mertens_theorems.ml";;

needs "Extras/liouville_function.ml";;

needs "Extras/artin_primitive_roots.ml";;

needs "Extras/prime_ideals_short.ml";;

needs "Extras/frobenius_erh.ml";;

needs "Extras/least_primitive_root.ml";;

needs "Extras/zero_counting.ml";;

needs "Extras/artin_conjecture.ml";;

needs "Extras/redheffer_matrix.ml";;

needs "Extras/mertens_constant.ml";;

needs "Extras/franel_landau.ml";;

needs "Extras/lfunction_zero_counting.ml";;

needs "Extras/landau_gronwall.ml";;

needs "Extras/riesz_criterion.ml";;

needs "Extras/squarefree_count.ml";;

needs "Extras/zero_ordinates.ml";;

needs "Extras/littlewood_lfunctions.ml";;

needs "Extras/character_sums.ml";;

needs "Extras/abc_app_powerful_values.ml";;

needs "Extras/abc_app_mersenne.ml";;

needs "Extras/lfunction_zero_ordinates.ml";;

needs "Extras/mertens_littlewood.ml";;

needs "Extras/zero_gaps.ml";;

needs "Extras/zeta_strip_order.ml";;

needs "Extras/primes_short_intervals.ml";;

needs "Extras/baez_duarte.ml";;

needs "Extras/cramer_mean_value.ml";;

needs "Extras/hasse_density.ml";;

needs "Extras/piltz_divisor_problem.ml";;

needs "Extras/dirichlet_divisor_problem.ml";;

needs "Extras/landau_formula.ml";;

needs "Extras/explicit_formula.ml";;

needs "Extras/mason_stothers.ml";;

needs "Extras/littlewood_critical_lfunctions.ml";;

needs "Extras/lfunction_zero_gaps.ml";;

needs "Extras/primes_almost_all_intervals.ml";;

needs "Extras/li_criterion.ml";;

needs "Extras/xi_hadamard_product.ml";;

needs "Extras/zeta_zeros_inverse_squares.ml";;

needs "Extras/abc_app_squarefree_values.ml";;

needs "Extras/prime_gaps_squares.ml";;

needs "Extras/schmidt_oscillation.ml";;

needs "Extras/nicolas_criterion.ml";;

needs "Extras/abc_app_squarefree_gaps.ml";;
