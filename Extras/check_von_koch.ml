(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Von Koch's theorem: the prime number theorem with the error term of     *)
(*   the Riemann hypothesis; Mertens's theorems with that error term; and    *)
(*   their constants named: Mertens's third theorem with exp(-gamma) for     *)
(*   Euler's constant gamma, and Mertens's constant                          *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_von_koch.ml";;                                      *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_von_koch.ml HOL_ML_PATH=$PWD/init.ml \           *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/von_koch.ml";;
needs "Extras/mertens_theorems.ml";;
needs "Extras/mertens_constant.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["VON_KOCH_PSI",VON_KOCH_PSI;
  "VON_KOCH_THETA",VON_KOCH_THETA;
  "VON_KOCH_PI",VON_KOCH_PI;
  "RH_PSI_ERROR_POWER",RH_PSI_ERROR_POWER;
  "RH_MERTENS_RECIP",RH_MERTENS_RECIP;
  "RH_MERTENS_PRODUCT",RH_MERTENS_PRODUCT;
  "RH_MERTENS_FIRST",RH_MERTENS_FIRST;
  "RH_MERTENS_THIRD",RH_MERTENS_THIRD;
  "RH_MERTENS_SECOND",RH_MERTENS_SECOND;
  "MERTENS_THIRD",MERTENS_THIRD];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
