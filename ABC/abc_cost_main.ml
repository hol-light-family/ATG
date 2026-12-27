(* ========================================================================= *)
(* The price obstruction (sections 9-12 of the abc paper). The interfaces    *)
(* of ABC/abc_cost_final_assembly.ml are discharged: the price input with    *)
(* menu and recovery (ABC_COST_PRICES) and the incompatibility of transport  *)
(* and saving (ABC_COST_NO_TRANSPORT).                                       *)
(* The price jump at a winning label is the theorem ABC_COST_PRICE_JUMP of   *)
(* ABC/abc_cost_final_assembly.ml: the stack bounds, the marked bound, the   *)
(* test and the activation are no hypotheses there, its proof cites          *)
(* ABC_COST_BOUND_SPEC, ABC_COST_MARKED_BOUND, ABC_COST_TEST_SPEC and        *)
(* ABC_COST_ACTIVATION. The tail saving is no hypothesis of                  *)
(* ABC_COST_TEST_SPEC: ABC/abc_cost_restore_result.ml cites                  *)
(* ABC_COST_TAIL_SPEC inside its proofs.                                     *)
(*                                                                           *)
(*   ABC_COST_PRICES                      the price input                    *)
(*   ABC_COST_NO_TRANSPORT                the incompatibility                *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_cost_final_assembly.ml and               *)
(* ABC/abc_cost_data.ml).                                                    *)
(* - ABC_COST_PRICES: the number field is a ring k:A ring of any type A      *)
(*   (field k, number_field k); the price with menu and recovery is          *)
(*   ?H. rh_cold_price k H /\ abc_height_price_menu k H /\                   *)
(*   abc_cost_recovery k H.                                                  *)
(* - The incompatibility has no constant of its own: ABC_COST_NO_TRANSPORT   *)
(*   states it, polymorphic in the type A of the fields k:A ring (encoding:  *)
(*   the header of ABC/abc_cost_data.ml). The price jump is no hypothesis    *)
(*   of ABC_COST_NO_TRANSPORT_OF: the theorem ABC_COST_PRICE_JUMP is cited   *)
(*   inside its proof. The theorems hold for every type A (the user,         *)
(*   ABC_FINITE_OBSTRUCTION of ABC/abc_assembly_assemble.ml, takes A to be   *)
(*   complex, the type of its number fields).                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_final_assembly.ml";;
needs "ABC/abc_height_price_close.ml";;
needs "ABC/abc_cost_upper_recovery.ml";;
needs "ABC/abc_cost_stack_bound_apply.ml";;
needs "ABC/abc_cost_marked_result.ml";;
needs "ABC/abc_cost_tail_result.ml";;
needs "ABC/abc_cost_restore_result.ml";;
needs "ABC/abc_cost_focus_result.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_PRICES = prove
 (`!k:A ring.
        field k /\ number_field k
        ==> ?H:plane_price.
              rh_cold_price k H /\ abc_height_price_menu k H /\
              abc_cost_recovery k H`,
  ASM_SMT_TAC[ABC_HEIGHT_PRICE_EXISTS_PRICE; abc_height_price_has_price;
    ABC_COST_RECOVERY_OF_PRODUCT_FORMULA_AT]);;

let ABC_COST_NO_TRANSPORT = prove
 (`!sc. abc_scale sc
         ==> ?h0. !(k:A ring) (d:(A,num)abc_cost_data).
                    field k /\ number_field k /\
                    abc_cost_data k sc {i | i < abc_scale_big_n sc} d /\
                    (!i. i < abc_scale_big_n sc
                         ==> abc_loose_probe_data_wins k sc
                               (abc_cost_data_to_loose_probe_data d) i) /\
                    abc_cost_data_tall {i | i < abc_scale_big_n sc} d h0
                    ==> ~abc_cost_data_decodable k sc d`,
  MATCH_MP_TAC ABC_COST_NO_TRANSPORT_OF THEN
  REWRITE_TAC[ABC_COST_PRICES]);;
