(* ========================================================================= *)
(* Load one proof of this repository alone and print its headline theorems,  *)
(* the number of hypotheses of each, and the axioms that the session holds:  *)
(*                                                                           *)
(*   Littlewood's bounds near the critical line: for |t| >= 3 and            *)
(*   Re s >= 1/2 + 2 / log log |t|, log |zeta(s)| is                         *)
(*   O(log |t| / log log |t|) and zeta'/zeta(s) is O(log |t|); on the        *)
(*   critical line and in the closed half-plane Re s >= 1/2,                 *)
(*   |zeta(s)| <= exp(C log |t| / log log |t|); and the Mertens function     *)
(*   and the sum of the Liouville function up to x are at most               *)
(*   sqrt x exp(C log x / log log x) in absolute value. From the Riemann     *)
(*   hypothesis                                                              *)
(*                                                                           *)
(* Start HOL Light in the root directory of this repository and say          *)
(*                                                                           *)
(*   loadt "Extras/check_littlewood_critical.ml";;                           *)
(*                                                                           *)
(* or, while HOL Light starts (see init.ml):                                 *)
(*                                                                           *)
(*   HOL_CHECK=Extras/check_littlewood_critical.ml \                         *)
(*     HOL_ML_PATH=$PWD/init.ml /path/to/hol-light/hol.sh                    *)
(* ========================================================================= *)

(* The garbage collector keeps the heap closer to the live data (the setting *)
(* of the Fermat repository): less memory for a little more time. It does    *)
(* not change what is proved.                                                *)

Gc.set { (Gc.get ()) with Gc.space_overhead = 40 };;

needs "Extras/littlewood_critical_line.ml";;
needs "Extras/mertens_littlewood.ml";;

let print_headline_theorems l =
  List.iter (fun (name,th) ->
    Printf.printf "\n%s =\n  %s\nhypotheses of the theorem: %d\n%!"
      name (string_of_thm th) (List.length (hyp th))) l;;

print_headline_theorems
 ["LITTLEWOOD_ZETA_NEAR_LINE",LITTLEWOOD_ZETA_NEAR_LINE;
  "LITTLEWOOD_ZETA_LOGDERIV_NEAR_LINE",LITTLEWOOD_ZETA_LOGDERIV_NEAR_LINE;
  "LITTLEWOOD_ZETA_CRITICAL_LINE",LITTLEWOOD_ZETA_CRITICAL_LINE;
  "LITTLEWOOD_ZETA_HALFPLANE",LITTLEWOOD_ZETA_HALFPLANE;
  "MERTENS_FUNCTION_LITTLEWOOD",MERTENS_FUNCTION_LITTLEWOOD;
  "LIOUVILLE_FUNCTION_LITTLEWOOD",LIOUVILLE_FUNCTION_LITTLEWOOD];;

Printf.printf "\naxioms of the session: %d\n%!" (List.length (axioms()));;
List.iter (fun th -> Printf.printf "  %s\n%!" (string_of_thm th)) (axioms());;
