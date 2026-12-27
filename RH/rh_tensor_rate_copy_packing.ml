(* ========================================================================= *)
(* Restriction of lots: the lot of a tensor pulled back along a local map is *)
(* a restriction of the lot of the tensor (RH_TENSOR_RATE_COPY_RES_PULL).    *)
(*                                                                           *)
(* Encoding (RH/rh_tensor_rate_copy_estimates.ml).                           *)
(* - That f is a local map is tr_tensor_layout_local M L f; tensors take     *)
(*   values in the carrier on the format (only the values on the format      *)
(*   matter, so equalities of tensors are on the format). The lot of the     *)
(*   tensor x on the layout L is rh_tensor_rate_copy_lot k L x               *)
(*   (RH/rh_tensor_rate_copy_basic.ml), and restriction of objects is        *)
(*   tr_schanuel_tensor_price_obj_res k.                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 1 of the 11 theorems of this file is kept.    *)

type_invention_error := false;;
needs "RH/rh_tensor_rate_copy_estimates.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Working with raw tensors and objects.                                     *)
(* ------------------------------------------------------------------------- *)

let RH_TENSOR_RATE_COPY_RES_PULL = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) f x y.
        (!i. i IN tr_tensor_layout_fmt L ==> x i IN ring_carrier k) /\
        tr_tensor_layout_local M L f /\
        (!j. j IN tr_tensor_layout_fmt M ==> y j = x (f j))
        ==> tr_schanuel_tensor_price_obj_res k (rh_tensor_rate_copy_lot k L x)
              (rh_tensor_rate_copy_lot k M y)`,
  ASM_SMT_TAC[rh_tensor_rate_copy_lot; TR_TENSOR_LAYOUT_LOCAL_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; tr_schanuel_tensor_price_raw; TR_TENSOR_LAYOUT_RES_CONGR;
    TR_TENSOR_LAYOUT_RES_PULL]);;
