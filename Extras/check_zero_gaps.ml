(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   The Riemann-von Mangoldt formula with Littlewood's remainder: the       *)
(*   number of the zeros of zeta in the critical strip with 0 < Im z <= T,   *)
(*   counted with their orders, is                                           *)
(*   (T / 2 pi) log(T / 2 pi) - T / 2 pi + O(log T / log log T), and the     *)
(*   same for the zeros 1/2 + i t on the critical line. After the formula:   *)
(*   the zeros with ordinate in (T, T + h], counted with their orders, are   *)
(*   (h / 2 pi) log T + O(log T / log log T) for 0 <= h <= 1; every          *)
(*   interval (T, T + C / log log T] with T >= C has the ordinate of a       *)
(*   zero, so that the gaps between the zeros tend to 0; and the order of a  *)
(*   zero 1/2 + i t is O(log t / log log t). From the Riemann hypothesis     *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_zero_gaps.ml";;                                     *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_zero_gaps.ml HOL_ML_PATH=$PWD/init.ml \          *)
(*     /path/to/hol-light/hol.sh                                             *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/zero_counting_littlewood.ml";;
needs "Extras/zero_gaps.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["RIEMANN_VON_MANGOLDT_LITTLEWOOD",RIEMANN_VON_MANGOLDT_LITTLEWOOD;
  "RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE",RIEMANN_VON_MANGOLDT_LITTLEWOOD_LINE;
  "ZETA_ZEROS_SHORT_INTERVAL",ZETA_ZEROS_SHORT_INTERVAL;
  "ZETA_ZERO_GAP_LITTLEWOOD",ZETA_ZERO_GAP_LITTLEWOOD;
  "ZETA_ZERO_ORDER_LITTLEWOOD",ZETA_ZERO_ORDER_LITTLEWOOD];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
