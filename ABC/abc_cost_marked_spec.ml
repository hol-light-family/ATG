(* ========================================================================= *)
(* Paying for a distinguished position, the statement (a proposition of      *)
(* section 11.3 of the abc paper, localized to one target label). If         *)
(* adjoining the target barely increases the price, its first probe can be   *)
(* inserted as the distinguished position among m copies of the preceding    *)
(* stack, at a fixed overhead. The statement is the theorem                  *)
(* ABC_COST_MARKED_BOUND of ABC/abc_cost_marked_result.ml, and this file     *)
(* has the numerical constants of the statement.                             *)
(*                                                                           *)
(*   abc_cost_marking_cost sc            the fixed overhead                  *)
(*   abc_cost_intercept sc               a term of the threshold             *)
(*   abc_cost_threshold sc               the threshold for which the data    *)
(*                                       are tall                            *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_cost_data.ml, ABC/abc_cost_stack.ml,     *)
(* ABC/abc_cost_marked_tensor.ml, ABC/abc_scale.ml, ABC/abc_probes.ml and    *)
(* ABC/abc_height_price_spec.ml).                                            *)
(* - The scale is sc:real#num (abc_scale sc where needed); its scene is      *)
(*   abc_scale_scene sc. The logarithm of abc_scale_big_n sc,                *)
(*   abc_scale_s sc and abc_scale_mstar sc (all positive for a valid         *)
(*   scale) is log. HOL parses a division before a product, so the toll of   *)
(*   abc_cost_marking_cost is written as in abc_height_price_menu (the       *)
(*   value is that with the product first).                                  *)
(* - No constant names the statement of the marked bound. Its statement,     *)
(*   for the number fields k:A ring of every type A, is the theorem          *)
(*   ABC_COST_MARKED_BOUND of ABC/abc_cost_marked_result.ml (encoding in     *)
(*   the header of that file), cited directly where it is used.              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_stack.ml";;
needs "ABC/abc_cost_marked_tensor.ml";;
needs "ABC/abc_height_price_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The numerical constants of the marked bound.                              *)
(* ------------------------------------------------------------------------- *)

let abc_cost_marking_cost = new_definition
 `abc_cost_marking_cost (sc:real#num) =
    &1 + (tr_tensor_flat_width (abc_cost_scene_sites (abc_scale_scene sc)) +
          &1) * &300 / abc_scale_zeta sc`;;

let abc_cost_intercept = new_definition
 `abc_cost_intercept (sc:real#num) =
    &(abc_scale_n sc) * abc_scale_b sc + log(&(abc_scale_big_n sc)) +
    log(abc_scale_s sc) +
    &(abc_scale_n sc) * (abc_scale_cmask sc * abc_scale_b sc)`;;

let abc_cost_threshold = new_definition
 `abc_cost_threshold (sc:real#num) =
    (&16 + &8 * (log(&(abc_scale_mstar sc)) +
                 &(abc_scale_mstar sc) *
                 (abc_cost_intercept sc + &2 * &(abc_scale_n sc)))) /
    abc_scale_zeta sc`;;
