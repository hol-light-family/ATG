(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The least prime with a given quadratic character: the least prime at    *)
(*   which a real Dirichlet character modulo q is 1 is at most C log(q)^2,   *)
(*   and so are the least prime at which a character is not 0 and not 1, the *)
(*   least prime quadratic residue and non-residue modulo a prime, and the   *)
(*   least split prime and the least inert prime of a quadratic field, from  *)
(*   the generalized Riemann hypothesis for Dirichlet L-functions            *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_quadratic_field_primes.ml";;                        *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_quadratic_field_primes.ml \                      *)
(*     HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh                    *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/quadratic_field_primes.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["GRH_LEAST_PRIME_CHARACTER_ONE",GRH_LEAST_PRIME_CHARACTER_ONE;
  "GRH_LEAST_PRIME_CHARACTER_NONRESIDUE",
  GRH_LEAST_PRIME_CHARACTER_NONRESIDUE;
  "LEAST_PRIME_QUADRATIC_RESIDUE",LEAST_PRIME_QUADRATIC_RESIDUE;
  "LEAST_PRIME_QUADRATIC_NONRESIDUE",LEAST_PRIME_QUADRATIC_NONRESIDUE;
  "QUADRATIC_FIELD_LEAST_SPLIT_PRIME",QUADRATIC_FIELD_LEAST_SPLIT_PRIME;
  "QUADRATIC_FIELD_LEAST_INERT_PRIME",QUADRATIC_FIELD_LEAST_INERT_PRIME;
  "QUADRATIC_FIELD_LEAST_SPLIT_PRIME_IDEAL",
  QUADRATIC_FIELD_LEAST_SPLIT_PRIME_IDEAL;
  "QUADRATIC_FIELD_LEAST_INERT_PRIME_IDEAL",
  QUADRATIC_FIELD_LEAST_INERT_PRIME_IDEAL];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
