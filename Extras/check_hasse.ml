(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Hasse's densities. The number of the primes up to x that divide some    *)
(*   number 2^n + 1 is (17/24) Li(x) with the error sqrt(x) log(x)^2; for    *)
(*   an odd prime q and an integer a that is not a q-th power the number     *)
(*   of the primes p up to x, not dividing a, for which q divides the        *)
(*   order of a modulo p is (q / (q^2 - 1)) Li(x) with the same error; and   *)
(*   these primes have the densities 17/24 and q / (q^2 - 1) among the       *)
(*   primes. The error terms are from the extended Riemann hypothesis        *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_hasse.ml";;                                         *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_hasse.ml HOL_ML_PATH=$PWD/init.ml \              *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/hasse_density.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["HASSE_TWO_POWER_PLUS_ONE",HASSE_TWO_POWER_PLUS_ONE;
  "HASSE_ORDER_DIVISIBLE",HASSE_ORDER_DIVISIBLE;
  "HASSE_DENSITY_TWO",HASSE_DENSITY_TWO;
  "HASSE_DENSITY_ODD",HASSE_DENSITY_ODD];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
