(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The squarefree numbers: the number of the squarefree numbers up to x is *)
(*   6 x / pi^2 + O(sqrt x), so that their density is 6 / pi^2, and by the   *)
(*   Riemann hypothesis it is 6 x / pi^2 + O(x^(2/5 + e)) for every e > 0;   *)
(*   the k-free numbers likewise, x / zeta(k) + O(x^(1/k)) and by the        *)
(*   Riemann hypothesis x / zeta(k) + O(x^(2/(2k+1) + e))                    *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_squarefree.ml";;                                    *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_squarefree.ml HOL_ML_PATH=$PWD/init.ml \         *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/squarefree_count.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["SQUAREFREE_COUNT",SQUAREFREE_COUNT;
  "KFREE_COUNT",KFREE_COUNT;
  "SQUAREFREE_COUNT_ELEMENTARY",SQUAREFREE_COUNT_ELEMENTARY;
  "KFREE_COUNT_ELEMENTARY",KFREE_COUNT_ELEMENTARY;
  "SQUAREFREE_DENSITY",SQUAREFREE_DENSITY];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
