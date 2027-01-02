(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Littlewood's theorems for Dirichlet L-functions, with one constant for  *)
(*   all moduli. For a character chi modulo q other than the principal one,  *)
(*   with t = Im s and y = q (|t| + 2):                                      *)
(*   exp(-C log y / log log y) <= |L(s, chi)| <= exp(C log y / log log y)    *)
(*   and |L'/L(s, chi)| <= C log y for Re s >= 1/2 + 2 / log log y, and      *)
(*   |L(s, chi)| <= exp(C log y / log log y) on the critical line and in the *)
(*   half-plane Re s >= 1/2. For a primitive character chi modulo q > 1: the *)
(*   number of the zeros of L(s, chi) in the critical strip with             *)
(*   |Im z| <= T, counted with their orders, is                              *)
(*   (T / pi) log(q T / (2 pi e)) + O(log(q T) / log log(q T)), and the same *)
(*   for the zeros 1/2 + i t on the critical line; the zeros 1/2 + i t with  *)
(*   T < |t| <= T + h, counted with their orders, are                        *)
(*   (h / pi) log(q T) + O(log(q T) / log log(q T)) for 0 <= h <= 1; and     *)
(*   for every T >= C there is a zero 1/2 + i t with                         *)
(*   T < |t| <= T + C / log log(q T). The order of L(s, chi) at 1/2 + i t    *)
(*   is O(log y / log log y), for every character other than the principal   *)
(*   one and every real t. From the generalized Riemann hypothesis           *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_littlewood_lfunctions.ml";;                         *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_littlewood_lfunctions.ml \                       *)
(*     HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh                    *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/littlewood_critical_lfunctions.ml";;
needs "Extras/lfunction_zero_gaps.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["GRH_LITTLEWOOD_NEAR_LINE",GRH_LITTLEWOOD_NEAR_LINE;
  "GRH_LITTLEWOOD_LOGDERIV_NEAR_LINE",GRH_LITTLEWOOD_LOGDERIV_NEAR_LINE;
  "GRH_LITTLEWOOD_CRITICAL_LINE",GRH_LITTLEWOOD_CRITICAL_LINE;
  "GRH_LITTLEWOOD_HALFPLANE",GRH_LITTLEWOOD_HALFPLANE;
  "GRH_LFUNCTION_ZERO_COUNT_LITTLEWOOD",GRH_LFUNCTION_ZERO_COUNT_LITTLEWOOD;
  "GRH_LFUNCTION_ZERO_LINE_LITTLEWOOD",GRH_LFUNCTION_ZERO_LINE_LITTLEWOOD;
  "GRH_LFUNCTION_ZEROS_SHORT_INTERVAL",GRH_LFUNCTION_ZEROS_SHORT_INTERVAL;
  "GRH_LFUNCTION_ZERO_GAP_LITTLEWOOD",GRH_LFUNCTION_ZERO_GAP_LITTLEWOOD;
  "GRH_LFUNCTION_ZERO_ORDER_LITTLEWOOD",GRH_LFUNCTION_ZERO_ORDER_LITTLEWOOD];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
