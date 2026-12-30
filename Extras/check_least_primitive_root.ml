(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   the least primitive root of a prime under the generalized Riemann       *)
(*   hypothesis, after Wang and Shoup: every prime p has a prime primitive   *)
(*   root that is at most C (omega(p - 1) + 1)^6 log(p)^2, where             *)
(*   omega(p - 1) is the number of the primes that divide p - 1; hence a     *)
(*   prime primitive root, and a primitive root below p, that is at most     *)
(*   C log(p)^8                                                              *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_least_primitive_root.ml";;                          *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_least_primitive_root.ml \                        *)
(*     HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh                    *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/least_primitive_root.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["LEAST_PRIMITIVE_ROOT_OMEGA",LEAST_PRIMITIVE_ROOT_OMEGA;
  "LEAST_PRIME_PRIMITIVE_ROOT",LEAST_PRIME_PRIMITIVE_ROOT;
  "LEAST_PRIMITIVE_ROOT",LEAST_PRIMITIVE_ROOT];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
