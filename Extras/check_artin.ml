(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Artin's conjecture on primitive roots for the number 2, after Hooley:   *)
(*   the number of the primes up to x that have 2 as a primitive root is     *)
(*   A Li(x) with the error x log(log x) / log(x)^2, where A is Artin's      *)
(*   constant; these primes have the density A among the primes; there are   *)
(*   infinitely many of them; and the count of the primes that split         *)
(*   completely in the fields Q(zeta_k, 2^(1/k)) on which the proof rests    *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_artin.ml";;                                         *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_artin.ml HOL_ML_PATH=$PWD/init.ml \              *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/artin_primitive_roots.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["ARTIN_PRIMITIVE_ROOT_2_HOOLEY",ARTIN_PRIMITIVE_ROOT_2_HOOLEY;
  "ARTIN_PRIMITIVE_ROOT_2",ARTIN_PRIMITIVE_ROOT_2;
  "ARTIN_PRIMITIVE_ROOT_2_INFINITE",ARTIN_PRIMITIVE_ROOT_2_INFINITE;
  "KUMMER_2_SPLIT_COUNT",KUMMER_2_SPLIT_COUNT];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
