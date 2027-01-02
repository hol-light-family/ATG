(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Nicolas's criterion in the direction from the Riemann hypothesis: for   *)
(*   all large x, exp(gamma) log theta(x) is less than the product of        *)
(*   1 / (1 - 1/p) over the primes p <= x, where gamma is Euler's constant   *)
(*   and theta(x) the sum of log p over these primes; and for the product N  *)
(*   of the primes up to n, N / phi(N) > exp(gamma) log log N for all large  *)
(*   n, where phi is Euler's function. From the Riemann hypothesis           *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_nicolas.ml";;                                       *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_nicolas.ml HOL_ML_PATH=$PWD/init.ml \            *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/nicolas_criterion.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["NICOLAS_INEQUALITY",NICOLAS_INEQUALITY;
  "NICOLAS_PRIMORIAL",NICOLAS_PRIMORIAL];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
