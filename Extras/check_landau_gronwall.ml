(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Mertens's third theorem with Euler's constant, and the theorems of      *)
(*   Landau and of Gronwall on the extreme orders of Euler's function and of *)
(*   the sum of the divisors. From HOL Light's library alone: no other proof *)
(*   of this repository is loaded                                            *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_landau_gronwall.ml";;                               *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_landau_gronwall.ml HOL_ML_PATH=$PWD/init.ml \    *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/mertens_third.ml";;
needs "Extras/landau_gronwall.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["MERTENS_THIRD",MERTENS_THIRD;
  "LANDAU_TOTIENT",LANDAU_TOTIENT;
  "GRONWALL_SIGMA",GRONWALL_SIGMA];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
