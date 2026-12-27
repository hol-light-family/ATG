(* ========================================================================= *)
(* Load an optional part of this repository and print its theorems, the      *)
(* number of hypotheses of each, and the axioms that the session holds:      *)
(*                                                                           *)
(*   Hilbert's tenth problem over the rationals: the link to logic           *)
(*                                                                           *)
(* make.ml, check.ml and H10/check.ml do not load it. Start HOL Light in the *)
(* root directory of this repository and say                                 *)
(*                                                                           *)
(*   loadt "H10/check_undecidability.ml";;                                   *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=H10/check_undecidability.ml HOL_ML_PATH=$PWD/init.ml \        *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "H10/hilbert_tenth_over_q.ml";;
needs "H10/undecidability.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["H10Q_REDUCTION",H10Q_REDUCTION;
  "H10Q_NOT_SIGMA1",H10Q_NOT_SIGMA1;
  "H10Q_NOT_DELTA1",H10Q_NOT_DELTA1];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
