(* ========================================================================= *)
(* Uniform price bounds for stacks, the interface (a corollary of the        *)
(* abstract stack bound ABC_COST_STACK_BOUND_STACK_BOUND of                  *)
(* ABC/abc_cost_stack_bound_proof.ml for the parameters used).               *)
(* abc_cost_data_in_range: the stack tensor is nonzero and its cold price    *)
(* lies in the benchmark interval [P - 3 n S^120, P]. That every nontrivial  *)
(* stack U j and every distinguished stack C i is in range (probe ranks      *)
(* come from abc_cost_data_decodable) is the theorem ABC_COST_BOUND_SPEC of  *)
(* ABC/abc_cost_stack_bound_apply.ml; this file has abc_cost_data_in_range.  *)
(* The auxiliary lemmas ABC_COST_STACK_BOUND_INTERFACE_* of valid data stand *)
(* at the end of ABC/abc_cost_stack.ml.                                      *)
(*                                                                           *)
(*   abc_cost_data_in_range k sc d H z   the stack tensor z is in range      *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_cost_data.ml and ABC/abc_cost_stack.ml;  *)
(* Tensor/rh_price_defs.ml).                                                 *)
(* - abc_cost_data_in_range is the conjunction of three conditions (z is     *)
(*   not zero, the lower bound, the upper bound) on the data                 *)
(*   d:(A,num)abc_cost_data at the scale sc, the cold price H and a stack    *)
(*   tensor z:idx->A. That z has its values in                               *)
(*   ring_carrier(ring_of_integers k) on the stack format is not part of     *)
(*   it: it is a hypothesis of the theorems that use it. That z is not zero  *)
(*   is ?x. x IN tr_tensor_layout_fmt (abc_cost_data_layout sc d) /\         *)
(*   ~(z x = ring_0 k); the price is                                         *)
(*   rh_flex_price_real H (abc_cost_data_layout sc d) z; P is                *)
(*   abc_cost_data_p sc d.                                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
needs "ABC/abc_cost_stack.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_data_in_range = new_definition
 `abc_cost_data_in_range (k:A ring) (sc:real#num) (d:(A,num)abc_cost_data)
       (H:plane_price) (z:idx->A) <=>
    (?x. x IN tr_tensor_layout_fmt (abc_cost_data_layout sc d) /\
         ~(z x = ring_0 k)) /\
    abc_cost_data_p sc d - &3 * &(abc_scale_n sc) * abc_scale_s sc pow 120 <=
    rh_flex_price_real H (abc_cost_data_layout sc d) z /\
    rh_flex_price_real H (abc_cost_data_layout sc d) z <=
    abc_cost_data_p sc d`;;
