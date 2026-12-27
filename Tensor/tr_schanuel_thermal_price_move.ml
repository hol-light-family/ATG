(* ========================================================================= *)
(* The cold price (natural log of the profile value).                        *)
(*                                                                           *)
(*   tr_schanuel_thermal_price_ice rho L x     the cold price                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Profiles are functions rho:(real^2)layout->(idx->complex)->real (the    *)
(*   definition here asks nothing of rho); layouts on the plane are          *)
(*   (real^2)layout, tensors idx->complex.                                   *)
(* - tr_schanuel_thermal_price_ice: the logarithm is lib_rlog                *)
(*   (Tensor/lib_real_log.ml: the log of the absolute value, with log 0 =    *)
(*   0), so there is no hypothesis on the value.                             *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 8 theorems of this file is kept.     *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/tr_schanuel_thermal_price_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cold price.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_thermal_price_ice = new_definition
 `tr_schanuel_thermal_price_ice (rho:(real^2)layout->(idx->complex)->real)
                                (L:(real^2)layout) (x:idx->complex) =
    lib_rlog (rho L x)`;;
