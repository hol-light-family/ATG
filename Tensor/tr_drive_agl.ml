(* ========================================================================= *)
(* This file has no definition and no statement: it only loads               *)
(* Tensor/lib_prelude.ml. Tensor/tr_agl_tile.ml loads it through             *)
(* Tensor/tr_agl_basic.ml.                                                   *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;
