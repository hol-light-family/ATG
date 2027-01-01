(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Cramer's mean value theorem: the integral of (psi(x) - x)^2 over the    *)
(*   interval [X, 2 X] is at most C X^2 for X >= 2, with a constant C, so    *)
(*   that psi(x) - x has the size of sqrt x in mean square. Here psi is      *)
(*   Chebyshev's function, the sum of the von Mangoldt function over the     *)
(*   n <= x. From the Riemann hypothesis                                     *)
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

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["CRAMER_MEAN_VALUE",CRAMER_MEAN_VALUE];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
