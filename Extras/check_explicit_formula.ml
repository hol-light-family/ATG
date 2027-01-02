(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The explicit formula for psi with the sum over the zeros cut at a       *)
(*   height T: psi(x) is x minus the sum of x^rho / rho over the zeros rho   *)
(*   of the Riemann zeta function on the critical line with |Im rho| <= T,   *)
(*   up to C (x / T + 1) log^2(x T), for x >= 2 and T >= 2, with a constant  *)
(*   C. Here psi is Chebyshev's function, the sum of the von Mangoldt        *)
(*   function over the n <= x. From the Riemann hypothesis                   *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_explicit_formula.ml";;                              *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_explicit_formula.ml HOL_ML_PATH=$PWD/init.ml \   *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/explicit_formula.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["EXPLICIT_FORMULA_CUT",EXPLICIT_FORMULA_CUT];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
