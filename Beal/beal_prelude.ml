(* ========================================================================= *)
(* Beal's conjecture: prerequisites of the measurement calculus beyond the   *)
(* context of the files Beal/pbeal_*.ml (Beal/pbeal_prelude.ml).             *)
(*                                                                           *)
(* Purpose: every file Beal/beal_*.ml of the calculus (the cone, the local   *)
(* models, the probe calculus, Bose, the profiles, ...) starts with          *)
(*   needs "Beal/pbeal_prelude.ml";;  needs "Beal/beal_prelude.ml";;         *)
(* so that all of them parse and prove against the same context. This file   *)
(* only loads library files; it defines nothing.                             *)
(*                                                                           *)
(* Contents: the files of Tensor/ that the calculus uses directly: the price *)
(* layer (files rh_price_...), tensor layouts and flat geometry (files       *)
(* tr_tensor_...), places and the product formula (tr_arith_place_...), and  *)
(* library files on nets, positive functionals, the Riesz extension and      *)
(* real logarithms.                                                          *)
(* The adelic comparison Tensor/rh_price_global.ml (a long load) is not      *)
(* loaded here; only Beal/beal_gauss_support_cold.ml needs it.               *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
type_invention_error := false;;
needs "Tensor/tr_tensor_layout_basic.ml";;
type_invention_error := false;;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
type_invention_error := false;;
needs "Tensor/tr_tensor_flat_defs.ml";;
type_invention_error := false;;
needs "Tensor/tr_tensor_flat_geometry.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_basic.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_sum.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_soft.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_joint_convex.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_view_defs.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_view_basic.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_view_expansion.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_view_pure.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_view_push.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_arch.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_limit.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_product_formula.ml";;
type_invention_error := false;;
needs "Tensor/rh_price_sampling.ml";;
type_invention_error := false;;
needs "Tensor/tr_arith_adelic_defs.ml";;
type_invention_error := false;;
needs "Tensor/tr_arith_place_below.ml";;
type_invention_error := false;;
needs "Tensor/tr_arith_place_defs.ml";;
type_invention_error := false;;
needs "Tensor/tr_arith_place_padic.ml";;
type_invention_error := false;;
needs "Tensor/tr_arith_place_product.ml";;
type_invention_error := false;;
needs "Tensor/tr_arith_place_relative_lemmas.ml";;
type_invention_error := false;;
needs "Tensor/tr_arith_place_value.ml";;
type_invention_error := false;;
needs "Tensor/tr_matrix_approx_pi_kronecker.ml";;
type_invention_error := false;;
needs "Tensor/tr_period_relations_score_sectors.ml";;
type_invention_error := false;;
needs "Tensor/tr_shared_mv_polynomial_coefficient.ml";;
type_invention_error := false;;
needs "Tensor/tr_shared_poly_action_defs.ml";;
type_invention_error := false;;
needs "Tensor/tr_shared_poly_action_coords.ml";;
type_invention_error := false;;
needs "Tensor/lib_nets.ml";;
type_invention_error := false;;
needs "Tensor/lib_riesz_extension.ml";;
type_invention_error := false;;
needs "Tensor/lib_positive_functional.ml";;
type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
type_invention_error := true;;
