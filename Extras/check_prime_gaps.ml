(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Cramer's theorem: the gaps between consecutive primes; and after it     *)
(*   the number of the primes in the short intervals (x, x + h] with         *)
(*   x^(1/2 + e) <= h <= x, which is (h / log x) (1 + O(1 / log x)), and the *)
(*   n-th prime, which differs from the y with Li(y) = n by                  *)
(*   O(sqrt(p) log(p)^2). From the Riemann hypothesis                        *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_prime_gaps.ml";;                                    *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_prime_gaps.ml HOL_ML_PATH=$PWD/init.ml \         *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/prime_gaps.ml";;
needs "Extras/primes_short_intervals.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["CRAMER_PRIME_GAP",CRAMER_PRIME_GAP;
  "CRAMER_CONSECUTIVE_PRIMES",CRAMER_CONSECUTIVE_PRIMES;
  "PRIMES_BETWEEN_CUBES",PRIMES_BETWEEN_CUBES;
  "PRIMES_SHORT_INTERVAL_COUNT",PRIMES_SHORT_INTERVAL_COUNT;
  "NTH_PRIME_VON_KOCH",NTH_PRIME_VON_KOCH];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
