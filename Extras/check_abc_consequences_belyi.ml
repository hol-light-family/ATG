(* ========================================================================= *)
(* Load the consequences of the abc conjecture by way of Belyi maps, on top  *)
(* of its proof, and print the theorems, the number of hypotheses of each,   *)
(* and the axioms that the session holds:                                    *)
(*                                                                           *)
(*   Roth's theorem, Mordell's conjecture for hyperelliptic curves, the      *)
(*   radical of the values of a polynomial, Belyi's theorem on P^1           *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_abc_consequences_belyi.ml";;                        *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_abc_consequences_belyi.ml \                      *)
(*     HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh                    *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/abc_consequences_belyi.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["ABC_APP_ROTH",ABC_APP_ROTH;
  "ABC_APP_HYPERELLIPTIC_FALTINGS",ABC_APP_HYPERELLIPTIC_FALTINGS;
  "ABC_APP_LANGEVIN",ABC_APP_LANGEVIN;
  "ABC_APP_BELYI_P1",ABC_APP_BELYI_P1];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
