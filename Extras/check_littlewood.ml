(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Littlewood's bounds on the line 1: zeta(1 + i t) and 1 / zeta(1 + i t)  *)
(*   are O(log log |t|); L(1, chi) and 1 / L(1, chi) are O(log log q) for    *)
(*   every non-principal Dirichlet character chi modulo q, and the same on   *)
(*   the whole line 1 in q (|t| + 2); the logarithmic derivatives of zeta    *)
(*   and of L(s, chi) are O(log log) in the half-plane Re s >= 1; and the    *)
(*   sum of chi(n) over n <= x is O(q^e x^(1/2 + e)) for every e > 0. From   *)
(*   the Riemann hypothesis and the generalized Riemann hypothesis for       *)
(*   Dirichlet L-functions                                                   *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_littlewood.ml";;                                    *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_littlewood.ml HOL_ML_PATH=$PWD/init.ml \         *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/littlewood_lfunctions.ml";;
needs "Extras/character_sums.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["LITTLEWOOD_ZETA_LINE_1",LITTLEWOOD_ZETA_LINE_1;
  "LITTLEWOOD_ZETA_LOGDERIV",LITTLEWOOD_ZETA_LOGDERIV;
  "GRH_LITTLEWOOD_AT_1",GRH_LITTLEWOOD_AT_1;
  "GRH_LITTLEWOOD_LINE_1",GRH_LITTLEWOOD_LINE_1;
  "GRH_LITTLEWOOD_LOGDERIV",GRH_LITTLEWOOD_LOGDERIV;
  "GRH_CHARACTER_SUM_BOUND",GRH_CHARACTER_SUM_BOUND];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
