(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The Mertens function: by the Riemann hypothesis the sum of the Moebius  *)
(*   function up to x is O(x^(1/2 + e)), and its Dirichlet series converges  *)
(*   to 1 / zeta(s) for Re s > 1/2; the sum of mu(n) / n up to x; the same   *)
(*   bound for the sum of the Liouville function; the determinant of         *)
(*   Redheffer's matrix is the Mertens function, and so O(n^(1/2 + e))       *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_mertens.ml";;                                       *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_mertens.ml HOL_ML_PATH=$PWD/init.ml \            *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/mobius_series.ml";;
needs "Extras/liouville_function.ml";;
needs "Extras/redheffer_matrix.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["MERTENS_FUNCTION_BOUND",MERTENS_FUNCTION_BOUND;
  "MOBIUS_SERIES_HALFPLANE",MOBIUS_SERIES_HALFPLANE;
  "MOBIUS_SERIES_AT_1",MOBIUS_SERIES_AT_1;
  "MOBIUS_SERIES_AT_1_REAL",MOBIUS_SERIES_AT_1_REAL;
  "MOBIUS_RECIPROCAL_SUM_BOUND",MOBIUS_RECIPROCAL_SUM_BOUND;
  "LIOUVILLE_MULTIPLICATIVE_BOUND",LIOUVILLE_MULTIPLICATIVE_BOUND;
  "LIOUVILLE_FUNCTION_BOUND",LIOUVILLE_FUNCTION_BOUND;
  "REDHEFFER_DETERMINANT",REDHEFFER_DETERMINANT;
  "REDHEFFER_DETERMINANT_BOUND",REDHEFFER_DETERMINANT_BOUND];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
