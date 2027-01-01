(* ========================================================================= *)
(* Load the consequences of the abc conjecture for the powerful values of    *)
(* polynomials and for the prime factors of 2^n - 1, on top of its proof,    *)
(* and print the theorems, the number of hypotheses of each, and the axioms  *)
(* that the session holds:                                                   *)
(*                                                                           *)
(*   for a polynomial f with rational coefficients and at least three        *)
(*   simple roots, only finitely many integers x have a powerful value       *)
(*   f(x) <> 0, and y^2 z^3 = f(x) with y z <> 0 holds for only finitely     *)
(*   many x (the conjecture of Schinzel and Tijdeman); the same two          *)
(*   statements for the polynomials with integer coefficients, of degree at  *)
(*   least 3 and without multiple root, of which the first is the base of    *)
(*   the proof; for every e > 0 and all large n the number 2^n - 1 has a     *)
(*   prime factor p >= n^(2 - e)                                             *)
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

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["ABC_APP_POWERFUL_VALUES",ABC_APP_POWERFUL_VALUES;
  "ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE",ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE;
  "ABC_APP_MERSENNE_PRIME_FACTOR",ABC_APP_MERSENNE_PRIME_FACTOR;
  "ABC_APP_POWERFUL_VALUES_GENERAL",ABC_APP_POWERFUL_VALUES_GENERAL;
  "ABC_APP_SCHINZEL_TIJDEMAN",ABC_APP_SCHINZEL_TIJDEMAN];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
