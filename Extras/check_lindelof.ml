(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The Lindelof hypothesis, and the bounds for zeta(s), 1 / zeta(s) and    *)
(*   zeta'(s) / zeta(s) to the right of the critical line, from the Riemann  *)
(*   hypothesis                                                              *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_lindelof.ml";;                                      *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_lindelof.ml HOL_ML_PATH=$PWD/init.ml \           *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/lindelof_hypothesis.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["RH_ZETA_HALFPLANE_BOUND",RH_ZETA_HALFPLANE_BOUND;
  "RH_INV_ZETA_HALFPLANE_BOUND",RH_INV_ZETA_HALFPLANE_BOUND;
  "LINDELOF_HYPOTHESIS_HALFPLANE",LINDELOF_HYPOTHESIS_HALFPLANE;
  "LINDELOF_HYPOTHESIS",LINDELOF_HYPOTHESIS;
  "RH_ZETA_LOGDERIV_BOUND",RH_ZETA_LOGDERIV_BOUND];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
