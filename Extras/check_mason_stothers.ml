(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The theorem of Mason and Stothers, which is the abc conjecture for      *)
(*   polynomials: if A + B = C for polynomials with complex coefficients     *)
(*   without a common zero, not all three constant, then each of the three   *)
(*   degrees is less than the number of the distinct zeros of A B C; and     *)
(*   Fermat's last theorem for polynomials: for k >= 3 there are no such     *)
(*   polynomials with X^k + Y^k = Z^k. From HOL Light's library alone: no    *)
(*   other proof of this repository is loaded                                *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_mason_stothers.ml";;                                *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_mason_stothers.ml HOL_ML_PATH=$PWD/init.ml \     *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/mason_stothers.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["MASON_STOTHERS",MASON_STOTHERS;
  "POLYNOMIAL_FERMAT",POLYNOMIAL_FERMAT];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
