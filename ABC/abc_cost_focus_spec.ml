(* ========================================================================= *)
(* Testing the distinguished position, the statement (the input/output       *)
(* specification of section 12.2 of the abc paper; the proof is in           *)
(* ABC/abc_cost_focus_result.ml). abc_cost_has_test: local kernels for an    *)
(* activation whose errors, compared to the ideal outputs (zero on U; on C a *)
(* copy of C with a packet wire), are cheap. The activation inequality       *)
(* compares a lower bound for the ideal cost to upper bounds for the actual  *)
(* test and for the errors.                                                  *)
(*                                                                           *)
(*   abc_cost_has_test f cheap sa st B V H L U C err                         *)
(*                                there are local kernels whose errors on U  *)
(*                                and on C are cheap at err                  *)
(*   (No constant names the activation inequality. It is the theorem         *)
(*   ABC_COST_ACTIVATION of ABC/abc_cost_focus_result.ml, encoded as         *)
(*   follows.)                                                               *)
(*                                                                           *)
(* Encoding (as ABC/abc_cost_upper_defs.ml, ABC/abc_cost_focus_defs.ml,      *)
(* ABC/abc_cost_focus_act.ml, ABC/abc_cost_bonus.ml).                        *)
(* - abc_cost_has_test: the upper price is the predicate cheap over the ring *)
(*   f:C ring (the theorems that use abc_cost_has_test assume                *)
(*   abc_cost_upper_price f cheap); the index sets are formats: B (packets), *)
(*   V (the wire of abc_cost_act), H (probe rows, the summation set of       *)
(*   abc_cost_act); L is a layout on the codes ixpair x h of an index and a  *)
(*   probe row. The sites are sa, st. The witnesses fa, gt are typed (values *)
(*   in ring_carrier f on the formats). The error on C is the pointwise      *)
(*   ring_sub of abc_cost_act f V H fa gt C and                              *)
(*   tr_tensor_tmul f C (tr_tensor_wire f).                                  *)
(* - ABC_COST_ACTIVATION is polymorphic in two types, A for the number       *)
(*   fields and B for the fields of the upper price; it quantifies over      *)
(*   rings k:A ring with field k and number_field k and rings f:B ring with  *)
(*   field f. The typing is in hypotheses: rh_cold_price k P,                *)
(*   abc_cost_upper_price f cheap,                                           *)
(*   ring_homomorphism (ring_of_integers k,f) red, U and C integral on the   *)
(*   format of L. The bonus is abc_cost_bonus (:A) s {sa,sm,st} (at the      *)
(*   number field type). The test is on \x. red (U x) and \x. red (C x);     *)
(*   the marked and focus tensors of U, C are taken over k (the operations   *)
(*   of ring_of_integers k are those of k).                                  *)
(* - The index sets H, Bp (not empty), V are finite formats; X is the format *)
(*   of the layout D with                                                    *)
(*   L = tr_tensor_layout_prod D (tr_tensor_layout_atom st H). The set s of  *)
(*   sites is FINITE. The size of the format of the matching tensor is       *)
(*   CARD (abc_cost_focus_idx m (tr_tensor_layout_fmt L)). The logarithms of *)
(*   m (2 <= m) and of CARD Bp (Bp not empty) are log; the logarithm of      *)
(*   CARD V (V possibly empty) is lib_rlog.                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_focus_defs.ml";;
needs "ABC/abc_cost_bonus.ml";;
needs "ABC/abc_cost_upper_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_has_test = new_definition
 `abc_cost_has_test (f:C ring) (cheap:(real^2)layout->(idx->C)->real->bool)
       (sa:real^2) (st:real^2) (B:idx->bool) (V:idx->bool) (H:idx->bool)
       (L:(real^2)layout) (U:idx->C) (C:idx->C) (err:real) <=>
    ?(fa:idx->idx->idx->C) (gt:idx->idx->idx->idx->C).
        tr_tensor_layout_at L sa fa /\ tr_tensor_layout_at L st gt /\
        (!x b w. x IN tr_tensor_layout_fmt L /\ b IN B /\ w IN V
                 ==> fa x b w IN ring_carrier f) /\
        (!x b w h. x IN tr_tensor_layout_fmt L /\ b IN B /\ w IN V /\ h IN H
                   ==> gt x b w h IN ring_carrier f) /\
        cheap (tr_tensor_layout_prod L (tr_tensor_layout_wire sa st B))
              (abc_cost_act f V H fa gt U) err /\
        cheap (tr_tensor_layout_prod L (tr_tensor_layout_wire sa st B))
              (\y. ring_sub f (abc_cost_act f V H fa gt C y)
                              (tr_tensor_tmul f C (tr_tensor_wire f) y))
              err`;;
