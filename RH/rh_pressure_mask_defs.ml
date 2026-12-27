(* ========================================================================= *)
(* The dummy cost of a mask (rh_mask_dummy: the Bose integral of its dummy   *)
(* profile) and the normalized pressure of a family of masks applied to a    *)
(* system (rh_bose_norm_press).                                              *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_measure_defs.ml, RH/rh_pressure_mask_apply.ml).  *)
(*  - The integral against the Bose measure at t is rh_bose_integral t.      *)
(*  - The normalized pressure is rh_bose_norm_press r k TT pr t As M z w     *)
(*    over a set As of idx (FINITE in the users); the sum of the dummy costs *)
(*    is the sum over As; the subtraction of a real from an extended real is *)
(*    lib_ereal_sub with lib_ereal. The weight w is renamed along ixinl:     *)
(*    rh_bose_weight_rename k (rh_bose_l TT) ixinl w.                        *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 3 theorems of this file are kept.    *)

type_invention_error := false;;
needs "RH/rh_pressure_measure_defs.ml";;
needs "RH/rh_pressure_bose_press.ml";;
needs "RH/rh_pressure_mask_apply.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let rh_mask_dummy = new_definition
 `rh_mask_dummy (M:rh_mask) (t:real) =
    rh_bose_integral t (rh_pl_fun (rh_mask_dummy_profile M))`;;

let rh_bose_norm_press = new_definition
 `rh_bose_norm_press (r:A ring) (k:B ring) (TT:(A)rh_bose)
     (pr:pricing)
     (t:real) (As:idx->bool) (M:idx->rh_mask) (z:idx->idx->(idx->num)->A)
     (w:idx->(idx->num)->B) =
    lib_ereal_sub
      (rh_bose_press k (rh_bose_masks r TT As M z) pr t
         (rh_bose_weight_rename k (rh_bose_l TT) ixinl w))
      (lib_ereal (sum As (\i. rh_mask_dummy (M i) t)))`;;
