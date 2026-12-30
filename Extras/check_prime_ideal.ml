(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The prime ideal theorem with the error term of the extended Riemann     *)
(*   hypothesis, with one constant for all number fields; the least prime    *)
(*   ideal of degree one; the primes that split completely in a field that   *)
(*   is Galois over Q: their number up to x and the least of them; the       *)
(*   theorem of Frobenius with the same error term                           *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_prime_ideal.ml";;                                   *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_prime_ideal.ml HOL_ML_PATH=$PWD/init.ml \        *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/least_prime_ideal.ml";;
needs "Extras/frobenius_erh.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["PRIME_IDEAL_THEOREM",PRIME_IDEAL_THEOREM;
  "PRIME_IDEAL_THEOREM_PSI",PRIME_IDEAL_THEOREM_PSI;
  "PRIME_IDEAL_THEOREM_THETA",PRIME_IDEAL_THEOREM_THETA;
  "PRIME_IDEAL_THEOREM_FIELD",PRIME_IDEAL_THEOREM_FIELD;
  "LEAST_PRIME_IDEAL",LEAST_PRIME_IDEAL;
  "SPLIT_PRIMES_COUNT",SPLIT_PRIMES_COUNT;
  "LEAST_SPLIT_PRIME",LEAST_SPLIT_PRIME;
  "FROBENIUS_DENSITY_ERH",FROBENIUS_DENSITY_ERH;
  "FROBENIUS_DENSITY_ERH_FIELD",FROBENIUS_DENSITY_ERH_FIELD];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
