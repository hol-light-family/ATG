(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Miller's primality test: the strong pseudoprime test to the bases up to *)
(*   C log(n)^2 decides whether n is prime, from the generalized Riemann     *)
(*   hypothesis for Dirichlet L-functions                                    *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_miller.ml";;                                        *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_miller.ml HOL_ML_PATH=$PWD/init.ml \             *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/miller_test.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["MILLER_PRIMALITY_TEST",MILLER_PRIMALITY_TEST;
  "MILLER_PRIMALITY_TEST_PSEUDOPRIME",MILLER_PRIMALITY_TEST_PSEUDOPRIME;
  "SOLOVAY_STRASSEN_PRIMALITY_TEST",SOLOVAY_STRASSEN_PRIMALITY_TEST;
  "BACH_UNIT_GENERATORS",BACH_UNIT_GENERATORS];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
