(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Two classical forms of the Riemann hypothesis                           *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_rh_forms.ml";;                                      *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_rh_forms.ml HOL_ML_PATH=$PWD/init.ml \           *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/riemann_hypothesis_forms.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["RH_XI_ZEROS",RH_XI_ZEROS;
  "RH_XI_REAL_ROOTS",RH_XI_REAL_ROOTS;
  "RH_XI_EQ_0",RH_XI_EQ_0;
  "RH_ALTERNATING_SERIES",RH_ALTERNATING_SERIES;
  "RH_ALTERNATING_SERIES_ZETA",RH_ALTERNATING_SERIES_ZETA];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
