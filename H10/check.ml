(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   the integers are Diophantine over the rationals                         *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "H10/check.ml";;                                                  *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=H10/check.ml HOL_ML_PATH=$PWD/init.ml \                       *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "H10/hilbert_tenth_over_q.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["H10Q_INTEGERS_DIOPHANTINE",H10Q_INTEGERS_DIOPHANTINE;
  "H10Q_INTEGERS_POLYNOMIAL",H10Q_INTEGERS_POLYNOMIAL;
  "H10Q_SQUARING_RELATION",H10Q_SQUARING_RELATION;
  "H10Q_INTEGERS_RELATION",H10Q_INTEGERS_RELATION;
  "H10Q_INTEGERS_MODEL",H10Q_INTEGERS_MODEL;
  "H10Q_INTEGERS_MODEL_RING",H10Q_INTEGERS_MODEL_RING];;

Printf.printf "\nHeadline theorems of files below the top files:\n%!";;

print_headline_theorems
 ["H10_HEIGHT_BOUND",H10_HEIGHT_BOUND;
  "GREEN_TAO_CLASS_17_MOD_56",GREEN_TAO_CLASS_17_MOD_56;
  "CONGRUENT_TWIST_POINTS",CONGRUENT_TWIST_POINTS;
  "TYZ7_GENUS_CRITERION",TYZ7_GENUS_CRITERION;
  "ABC_RATIONAL_REDUCTION",ABC_RATIONAL_REDUCTION];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
