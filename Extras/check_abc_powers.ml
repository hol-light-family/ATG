(* ========================================================================= *)
(* Load the consequences of the abc conjecture for the powerful and the      *)
(* squarefree values of polynomials, for the prime factors of 2^n - 1 and    *)
(* for the squarefree numbers in short intervals, on top of its proof, and   *)
(* print the theorems, the number of hypotheses of each, and the axioms      *)
(* that the session holds:                                                   *)
(*                                                                           *)
(*   for a polynomial f with rational coefficients and at least three        *)
(*   simple roots, only finitely many integers x have a powerful value       *)
(*   f(x) <> 0, and y^2 z^3 = f(x) with y z <> 0 holds for only finitely     *)
(*   many x (the conjecture of Schinzel and Tijdeman); the same two          *)
(*   statements for the polynomials with integer coefficients, of degree at  *)
(*   least 3 and without multiple root, of which the first is the base of    *)
(*   the proof; for every e > 0 and all large n the number 2^n - 1 has a     *)
(*   prime factor p >= n^(2 - e);                                            *)
(*                                                                           *)
(*   for a polynomial f with integer coefficients and without multiple       *)
(*   root, the proportion of the n in 1, ..., N for which f(n) is            *)
(*   squarefree tends to the product over the primes p of 1 - w(p) / p^2,    *)
(*   with w(p) the number of the residues r modulo p^2 with p^2 | f(r),      *)
(*   and this limit is positive if and only if no square of a prime          *)
(*   divides all the values f(n) (a theorem of A. Granville, here for the    *)
(*   values f(n) themselves); if no square of a prime divides all the        *)
(*   values, f(n) is squarefree for infinitely many n; the two steps of      *)
(*   the proof: the proportion of the n for which no p^2 with a prime        *)
(*   p <= n^(3/4) divides f(n) tends to the same limit, and the n for which  *)
(*   a square q^2 with q^4 > n^3 divides f(n) have the density 0, for f      *)
(*   with rational coefficients, and this is the step that uses the abc      *)
(*   conjecture; and for the polynomials of degree at most 2 the first       *)
(*   statement without the abc conjecture;                                   *)
(*                                                                           *)
(*   for every e > 0 and all large x there is a squarefree number n with     *)
(*   x < n <= x + x^e                                                        *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_abc_powers.ml";;                                    *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_abc_powers.ml HOL_ML_PATH=$PWD/init.ml \         *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/abc_app_powerful_values.ml";;
needs "Extras/abc_app_mersenne.ml";;
needs "Extras/abc_app_squarefree_values.ml";;
needs "Extras/abc_app_squarefree_gaps.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["ABC_APP_POWERFUL_VALUES",ABC_APP_POWERFUL_VALUES;
  "ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE",ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE;
  "ABC_APP_MERSENNE_PRIME_FACTOR",ABC_APP_MERSENNE_PRIME_FACTOR;
  "ABC_APP_POWERFUL_VALUES_GENERAL",ABC_APP_POWERFUL_VALUES_GENERAL;
  "ABC_APP_SCHINZEL_TIJDEMAN",ABC_APP_SCHINZEL_TIJDEMAN;
  "ABC_APP_SQUAREFREE_VALUES",ABC_APP_SQUAREFREE_VALUES;
  "ABC_APP_SQUAREFREE_VALUES_INFINITE",ABC_APP_SQUAREFREE_VALUES_INFINITE;
  "SQUAREFREE_VALUES_SMALL_PRIMES",SQUAREFREE_VALUES_SMALL_PRIMES;
  "ABC_APP_SQUAREFREE_LARGE_SQUARES",ABC_APP_SQUAREFREE_LARGE_SQUARES;
  "SQUAREFREE_VALUES_QUADRATIC",SQUAREFREE_VALUES_QUADRATIC;
  "ABC_APP_SQUAREFREE_SHORT_INTERVAL",ABC_APP_SQUAREFREE_SHORT_INTERVAL];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
