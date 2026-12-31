(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The Riemann-von Mangoldt formula: the number of the zeros of zeta in    *)
(*   the critical strip with 0 < Im z <= T, counted with their orders, is    *)
(*   (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T); and the same for the    *)
(*   zeros 1/2 + i t on the critical line. After the formula: the zeros      *)
(*   with ordinate in (T, T + 1] are O(log T) with their orders; every       *)
(*   interval (T, T + C] with T >= C has the ordinate of a zero; for every   *)
(*   n >= 1 there is exactly one n-th positive ordinate, counted with        *)
(*   multiplicity, and it is (2 pi n / log n) (1 + o(1)); and the number of  *)
(*   the zeros with ordinate in (0, T], divided by T log T, tends to         *)
(*   1 / (2 pi)                                                              *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_zero_counting.ml";;                                 *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_zero_counting.ml HOL_ML_PATH=$PWD/init.ml \      *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/zero_counting.ml";;
needs "Extras/zero_ordinates.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["RIEMANN_VON_MANGOLDT",RIEMANN_VON_MANGOLDT;
  "RIEMANN_VON_MANGOLDT_LINE",RIEMANN_VON_MANGOLDT_LINE;
  "ZETA_ZEROS_UNIT_INTERVAL",ZETA_ZEROS_UNIT_INTERVAL;
  "ZETA_ZERO_GAP_BOUNDED",ZETA_ZERO_GAP_BOUNDED;
  "ZETA_ZERO_ORDINATE_EXISTS",ZETA_ZERO_ORDINATE_EXISTS;
  "ZETA_ZERO_ORDINATE_ASYMPTOTIC",ZETA_ZERO_ORDINATE_ASYMPTOTIC;
  "ZETA_ZERO_COUNT_LIMIT",ZETA_ZERO_COUNT_LIMIT];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
