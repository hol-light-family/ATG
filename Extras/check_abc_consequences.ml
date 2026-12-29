(* ========================================================================= *)
(* Load the consequences of the abc conjecture, on top of its proof, and     *)
(* print the theorems, the number of hypotheses of each, and the axioms that *)
(* the session holds:                                                        *)
(*                                                                           *)
(*   nine classical consequences of the abc conjecture                       *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_abc_consequences.ml";;                              *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_abc_consequences.ml HOL_ML_PATH=$PWD/init.ml \   *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/abc_consequences.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["ABC_APP_NON_WIEFERICH",ABC_APP_NON_WIEFERICH;
  "ABC_APP_DABROWSKI",ABC_APP_DABROWSKI;
  "ABC_APP_BROCARD",ABC_APP_BROCARD;
  "ABC_APP_POWERFUL_TRIPLES",ABC_APP_POWERFUL_TRIPLES;
  "ABC_APP_ERDOS_WOODS",ABC_APP_ERDOS_WOODS;
  "ABC_APP_PILLAI",ABC_APP_PILLAI;
  "ABC_APP_HALL_WEAK",ABC_APP_HALL_WEAK;
  "ABC_APP_FERMAT_CATALAN",ABC_APP_FERMAT_CATALAN;
  "ABC_APP_FERMAT_TYPE_CURVES",ABC_APP_FERMAT_TYPE_CURVES];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
