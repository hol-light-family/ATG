(* ========================================================================= *)
(* Integer power series in k((q)).                                           *)
(*                                                                           *)
(* int_series_c k p: the image in k((q)) of the power series with the        *)
(* integer coefficients p. The file needs FLT/modcurve_curve.ml.             *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 11 theorems of this file is kept.    *)

needs "FLT/modcurve_curve.ml";;
needs "FLT/modcurve_jq.ml";;

(* ------------------------------------------------------------------------- *)
(* Integer power series and their images in k((q)).                          *)
(* ------------------------------------------------------------------------- *)

let INT_SERIES_C = new_definition
 `int_series_c (k:A ring) (p:(1->num)->int) =
    laurent_embed k (\m:1->num. ring_of_int k (p m))`;;
