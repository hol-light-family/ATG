(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Dirichlet L-functions to the right of the critical line: the bounds for *)
(*   L(s, chi) and 1 / L(s, chi), the Lindelof hypothesis for L(s, chi) in   *)
(*   the modulus and in the height, the logarithmic derivative, L(1, chi),   *)
(*   and the sums and the series of mu(n) chi(n), from the generalized       *)
(*   Riemann hypothesis for Dirichlet L-functions                            *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_lindelof_lfunctions.ml";;                           *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_lindelof_lfunctions.ml \                         *)
(*     HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh                    *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/mobius_character_sums.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["GRH_LFUNCTION_HALFPLANE_BOUND",GRH_LFUNCTION_HALFPLANE_BOUND;
  "GRH_LINDELOF_HALFPLANE",GRH_LINDELOF_HALFPLANE;
  "GRH_LINDELOF",GRH_LINDELOF;
  "GRH_LFUNCTION_LOGDERIV_BOUND",GRH_LFUNCTION_LOGDERIV_BOUND;
  "GRH_LFUNCTION_AT_1_BOUNDS",GRH_LFUNCTION_AT_1_BOUNDS;
  "GRH_LFUNCTION_AT_1_LOWER",GRH_LFUNCTION_AT_1_LOWER;
  "GRH_MOBIUS_CHARACTER_SUM",GRH_MOBIUS_CHARACTER_SUM;
  "GRH_MOBIUS_CHARACTER_SERIES",GRH_MOBIUS_CHARACTER_SERIES];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
