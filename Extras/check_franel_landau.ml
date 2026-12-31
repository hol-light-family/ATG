(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The Farey fractions and the theorem of Franel and Landau: the sum of    *)
(*   cos(2 pi x) over the Farey fractions x of order n is the Mertens        *)
(*   function M(n); Franel's formula for the sum of the squares of the       *)
(*   differences between the Farey fractions and equally spaced points; by   *)
(*   the Riemann hypothesis that sum is O(n^(e - 1)) and the sum of the      *)
(*   absolute values of the differences is O(n^(1/2 + e)), for every e > 0   *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_franel_landau.ml";;                                 *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_franel_landau.ml HOL_ML_PATH=$PWD/init.ml \      *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/franel_landau.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["FAREY_COS_SUM",FAREY_COS_SUM;
  "FRANEL_FORMULA",FRANEL_FORMULA;
  "FRANEL_SQUARES",FRANEL_SQUARES;
  "FRANEL_LANDAU",FRANEL_LANDAU];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
