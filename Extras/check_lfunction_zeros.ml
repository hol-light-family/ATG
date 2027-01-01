(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The zeros of Dirichlet L-functions counted: the number of the zeros of  *)
(*   the L-function of a primitive character modulo q > 1 in the critical    *)
(*   strip with |Im z| <= T, counted with their orders, is                   *)
(*   (T / pi) log(q T / (2 pi e)) + O(log(q T)), with one constant for all   *)
(*   q, all characters and all T; and the same for the zeros 1/2 + i t on    *)
(*   the critical line. After the formula: the zeros 1/2 + i t with          *)
(*   T < |t| <= T + 1 are O(log(q T)) with their orders; and for every       *)
(*   T >= C there is a zero 1/2 + i t with T < |t| <= T + C, with one        *)
(*   constant C for all q and all characters                                 *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_lfunction_zeros.ml";;                               *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_lfunction_zeros.ml HOL_ML_PATH=$PWD/init.ml \    *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/lfunction_zero_counting.ml";;
needs "Extras/lfunction_zero_ordinates.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["GRH_LFUNCTION_ZERO_COUNT",GRH_LFUNCTION_ZERO_COUNT;
  "GRH_LFUNCTION_ZERO_COUNT_LINE",GRH_LFUNCTION_ZERO_COUNT_LINE;
  "GRH_LFUNCTION_ZEROS_UNIT_INTERVAL",GRH_LFUNCTION_ZEROS_UNIT_INTERVAL;
  "GRH_LFUNCTION_ZERO_GAP_BOUNDED",GRH_LFUNCTION_ZERO_GAP_BOUNDED];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
