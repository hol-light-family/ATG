(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Landau's formula: for a real number x > 1 the sum of x^rho over the     *)
(*   zeros rho = 1/2 + i g of the Riemann zeta function with 0 < g <= T,     *)
(*   counted with their orders, is -(T / 2 pi) Lambda(x) + O(log T), where   *)
(*   Lambda(x) is the von Mangoldt function at x if x is a natural number,   *)
(*   and 0 otherwise; the same for the sum of x^(i g), with Lambda(x)        *)
(*   divided by sqrt x, and for its real part, the sum of cos(g log x).      *)
(*   From the Riemann hypothesis                                             *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_landau.ml";;                                        *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_landau.ml HOL_ML_PATH=$PWD/init.ml \             *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/landau_formula.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["LANDAU_FORMULA",LANDAU_FORMULA;
  "LANDAU_FORMULA_ORDINATES",LANDAU_FORMULA_ORDINATES;
  "LANDAU_FORMULA_COS",LANDAU_FORMULA_COS];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
