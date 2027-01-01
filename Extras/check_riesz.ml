(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The criteria of M. Riesz and of Hardy and Littlewood for the Riemann    *)
(*   hypothesis, in the direction from the hypothesis: the series of Riesz   *)
(*   is O(x^(1/4 + e)) and the series of Hardy and Littlewood is             *)
(*   O(x^(e - 1/4)) as x grows, for every e > 0; and the two series as sums  *)
(*   over n of the Moebius function against a kernel, identities that use    *)
(*   no hypothesis. After them the criterion of Baez-Duarte, in the same     *)
(*   direction: the numbers of Maslanka are O(k^(-3/4 + e)) as k grows, for  *)
(*   every e > 0; and these numbers as a sum over n of the Moebius function  *)
(*   against a kernel, an identity that uses no hypothesis                   *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_riesz.ml";;                                         *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_riesz.ml HOL_ML_PATH=$PWD/init.ml \              *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/riesz_criterion.ml";;
needs "Extras/baez_duarte.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["RIESZ_SERIES_BOUND",RIESZ_SERIES_BOUND;
  "HARDY_LITTLEWOOD_SERIES_BOUND",HARDY_LITTLEWOOD_SERIES_BOUND;
  "RIESZ_SERIES_MOBIUS",RIESZ_SERIES_MOBIUS;
  "HARDY_LITTLEWOOD_SERIES_MOBIUS",HARDY_LITTLEWOOD_SERIES_MOBIUS;
  "BAEZ_DUARTE_BOUND",BAEZ_DUARTE_BOUND;
  "BAEZ_DUARTE_MOBIUS",BAEZ_DUARTE_MOBIUS];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
