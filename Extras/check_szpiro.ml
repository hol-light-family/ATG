(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Szpiro's conjecture for elliptic curves over Q                          *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_szpiro.ml";;                                        *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_szpiro.ml HOL_ML_PATH=$PWD/init.ml \             *)
(*     /path/to/hol-light/hol.sh                                             *)
(*                                                                           *)
(* The statements stand on the minimal discriminant ec_mindisc and the       *)
(* conductor ec_conductor of Extras/tate_algorithm.ml, so the definitions    *)
(* of these, of the conductor exponent and of the notions under them, down   *)
(* to the stopping normal forms of Tate's algorithm (tate_model_kodaira),    *)
(* are printed as well.                                                      *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/abc_app_szpiro.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["ABC_APP_SZPIRO",ABC_APP_SZPIRO;
  "ABC_APP_SZPIRO_SEMISTABLE",ABC_APP_SZPIRO_SEMISTABLE];;

Printf.printf "\nThe definitions under the two statements:\n%!";;

List.iter (fun (name,th) ->
  Printf.printf "\n%s =\n  %s\n%!" name (string_of_thm th))
 ["ec_mindisc",ec_mindisc;
  "ec_global_minimal",ec_global_minimal;
  "ec_pminimal",ec_pminimal;
  "ec_rational_model",ec_rational_model;
  "ec_conductor",ec_conductor;
  "ec_conductor_exponent",ec_conductor_exponent;
  "ec_good_at",ec_good_at;
  "ec_semistable_at",ec_semistable_at;
  "ec_good_reduction",ec_good_reduction;
  "ec_multiplicative_reduction",ec_multiplicative_reduction;
  "ec_mindisc_pord",ec_mindisc_pord;
  "rat_pord",rat_pord;
  "ec_tate_kodaira",ec_tate_kodaira;
  "ec_kodaira_type",ec_kodaira_type;
  "tate_model_kodaira",tate_model_kodaira;
  "kodaira_components",kodaira_components];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
