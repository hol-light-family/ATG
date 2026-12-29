(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Primes in arithmetic progressions with the error term of the            *)
(*   generalized Riemann hypothesis, and the least prime in a progression    *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_primes_in_progressions.ml";;                        *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_primes_in_progressions.ml \                      *)
(*     HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh                    *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/least_prime_in_progression.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["GRH_PSI_CHARACTER",GRH_PSI_CHARACTER;
  "GRH_PSI_PROGRESSION",GRH_PSI_PROGRESSION;
  "GRH_THETA_PROGRESSION",GRH_THETA_PROGRESSION;
  "GRH_PI_PROGRESSION",GRH_PI_PROGRESSION;
  "GRH_LEAST_PRIME_PROGRESSION",GRH_LEAST_PRIME_PROGRESSION];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
