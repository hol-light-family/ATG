(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Prime ideals of degree one in short intervals, with the error term of   *)
(*   the extended Riemann hypothesis: for a number field, for the prime      *)
(*   ideals that split completely in a Galois extension and for the prime    *)
(*   numbers that split completely in a field that is Galois over Q          *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_prime_ideals_short.ml";;                            *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_prime_ideals_short.ml HOL_ML_PATH=$PWD/init.ml \ *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/prime_ideals_short.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["PRIME_IDEALS_SHORT_SMOOTH",PRIME_IDEALS_SHORT_SMOOTH;
  "PRIME_IDEALS_SHORT_INTERVAL",PRIME_IDEALS_SHORT_INTERVAL;
  "PRIMES_SPLIT_SHORT_SMOOTH",PRIMES_SPLIT_SHORT_SMOOTH;
  "PRIMES_SPLIT_SHORT_INTERVAL",PRIMES_SPLIT_SHORT_INTERVAL;
  "SPLIT_PRIMES_SHORT_SMOOTH",SPLIT_PRIMES_SHORT_SMOOTH;
  "SPLIT_PRIMES_SHORT_INTERVAL",SPLIT_PRIMES_SHORT_INTERVAL];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
