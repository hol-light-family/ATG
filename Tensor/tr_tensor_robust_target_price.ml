(* ========================================================================= *)
(* Targets have their nominal price, by the price rules                      *)
(* (TR_TENSOR_IS_TARGET_TP).                                                 *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_robust_spec.ml and              *)
(* Tensor/tr_tensor_price_width.ml): the plane is real^2 with dist; that Y   *)
(* has the price w on the layout L is tr_tensor_tp dist L Y w.               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_tensor_robust_spec.ml";;
needs "Tensor/tr_tensor_price_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_TENSOR_IS_TARGET_TP = prove
 (`!(L:(real^2)layout) Y w.
        tr_tensor_is_target L Y w ==> tr_tensor_tp dist L Y w`,
  MATCH_MP_TAC TR_TENSOR_IS_TARGET_INDUCT THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[TR_TENSOR_TP_WIRE];
    SIMP_TAC[TR_TENSOR_TP_TRIPLE; TR_TENSOR_PSEUDOMETRIC_DIST];
    SIMP_TAC[TR_TENSOR_TP_TMUL];
    SIMP_TAC[TR_TENSOR_TP_TPI];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_TP_CONGR THEN
    EXISTS_TAC `\y. (TT:idx->real^2) ((e:idx->idx) y)` THEN CONJ_TAC THENL
     [TR_ASM_MATCH_MP_TAC TR_TENSOR_TP_PULL THEN
      ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_IN];
      ASM_SIMP_TAC[]]]);;
