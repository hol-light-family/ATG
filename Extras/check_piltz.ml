(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The divisor problem of Piltz: for every k >= 1 the number of the        *)
(*   k-tuples of positive integers with product at most x is                 *)
(*   x P(log x) + O(x^(1/2 + e)) for every e > 0, with a polynomial P of     *)
(*   degree k - 1 and leading coefficient 1 / (k - 1)!, from the Lindelof    *)
(*   hypothesis. And Dirichlet's theorem for k = 2, which uses no            *)
(*   hypothesis: the sum of the number of the divisors of n over the         *)
(*   n <= x is x log x + (2 gamma - 1) x + O(sqrt x), gamma being Euler's    *)
(*   constant                                                                *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_piltz.ml";;                                         *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_piltz.ml HOL_ML_PATH=$PWD/init.ml \              *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

(* The second file needs HOL Light's library and Extras/kfree_numbers.ml,    *)
(* which stands on the library alone. It is named after the first, which     *)
(* reads the proof of the Riemann hypothesis and with it                     *)
(* Multivariate/make_complex.ml of HOL Light.                                *)

needs "Extras/piltz_divisor_problem.ml";;
needs "Extras/dirichlet_divisor_problem.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["PILTZ_DIVISOR_PROBLEM",PILTZ_DIVISOR_PROBLEM;
  "DIRICHLET_DIVISOR_PROBLEM",DIRICHLET_DIVISOR_PROBLEM];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
