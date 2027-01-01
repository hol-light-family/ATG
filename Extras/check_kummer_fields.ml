(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The Kummer fields Q(zeta_k, a^(1/k)): they are Galois over Q, the       *)
(*   degree for a = 2, the primes that split completely, the bound for the   *)
(*   discriminant, the field inside the complex numbers, the degree for      *)
(*   every a and squarefree k with the theorem of Kummer theory behind it,   *)
(*   and the degrees for k a power of a prime: of an odd prime q, for a not  *)
(*   a q-th power and for the base a^q, and of 2, for the bases 2 and 4.     *)
(*   From HOL Light's library alone: no other proof of this repository is    *)
(*   loaded                                                                  *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_kummer_fields.ml";;                                 *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_kummer_fields.ml HOL_ML_PATH=$PWD/init.ml \      *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/kummer_discriminant.ml";;
needs "Extras/kummer_degree.ml";;
needs "Extras/kummer_prime_power.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["KUMMER_GALOIS",KUMMER_GALOIS;
  "KUMMER_2_DEGREE",KUMMER_2_DEGREE;
  "KUMMER_SPLIT",KUMMER_SPLIT;
  "KUMMER_DISCRIMINANT",KUMMER_DISCRIMINANT;
  "KUMMER_2_COMPLEX",KUMMER_2_COMPLEX;
  "KUMMER_DEGREE",KUMMER_DEGREE;
  "KUMMER_POWER_DEGREE",KUMMER_POWER_DEGREE;
  "KUMMER_ODD_PRIME_POWER_DEGREE",KUMMER_ODD_PRIME_POWER_DEGREE;
  "KUMMER_ODD_PRIME_POWER_DEGREE_POW",KUMMER_ODD_PRIME_POWER_DEGREE_POW;
  "KUMMER_2_POWER_DEGREE",KUMMER_2_POWER_DEGREE;
  "KUMMER_4_POWER_DEGREE",KUMMER_4_POWER_DEGREE];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
