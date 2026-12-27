(* ========================================================================= *)
(* The price of one test's errors, the statement (the analogue of the lemma  *)
(* on the price of the decoding errors in section 12.1 of the abc paper):    *)
(* for every target label there is a two-site test (abc_cost_has_test) on    *)
(* the reduced stacks U i and C i whose two errors cost at most the          *)
(* benchmark plus the packet wire minus the saving n S^180. Proof:           *)
(* ABC/abc_cost_restore_result.ml (from ABC_COST_TAIL_SPEC).                 *)
(*                                                                           *)
(*   (No proposition names the specification. What it states is the theorem  *)
(*   ABC_COST_TEST_SPEC of ABC/abc_cost_restore_result.ml, encoded as        *)
(*   follows; this file binds no name.)                                      *)
(*                                                                           *)
(* Encoding (conventions of ABC/abc_cost_focus_spec.ml, ABC/abc_cost_data.ml *)
(* and ABC/abc_cost_stack.ml).                                               *)
(* - The specification quantifies over all number fields: the statement is   *)
(*   polymorphic in the type A of the field k:A ring. The hypotheses are as  *)
(*   in ABC_COST_TAIL_SPEC (field k, number_field k, a valid scale, the      *)
(*   data, the residue at the prime p, the upper price over                  *)
(*   integer_mod_ring p); the target label is a number                       *)
(*   i < abc_scale_big_n sc.                                                 *)
(* - The test is abc_cost_has_test (integer_mod_ring p) cheap A T            *)
(*   (ixpow B n) (ixpow V n) Row (abc_cost_data_layout sc d) U C err, where  *)
(*   Row (the probe rows) is the row format of the parent probe data; the    *)
(*   reduced stack U is \x. red (abc_cost_data_u k sc d i x) with            *)
(*   red = abc_cost_data_residue_red res, likewise for C.                    *)
(* - The logarithm of the cardinal of the nonempty format ixpow B n is log.  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_tail_spec.ml";;
needs "ABC/abc_cost_focus_spec.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;
