(* ========================================================================= *)
(* The matching tensor (the ideal output Y* of section 12.2 of the abc       *)
(* paper): the marked tensor with its position label copied to the sites A   *)
(* and T (two more position indices, on a wire from A to T). The packet wire *)
(* stays separate, so the matching tensor does not depend on the residue     *)
(* characteristic.                                                           *)
(*                                                                           *)
(*   abc_cost_focus_idx m X              a format                            *)
(*   abc_cost_focal L sm sa st m         the layout with the format          *)
(*                                       abc_cost_focus_idx m                *)
(*                                       (tr_tensor_layout_fmt L)            *)
(*                                       (ABC_COST_FOCAL_FMT)                *)
(*   abc_cost_focus k m U C              the matching tensor                 *)
(*                                                                           *)
(* Encoding (as ABC/abc_cost_marked_tensor.ml).                              *)
(* - abc_cost_focus_idx m X is the format                                    *)
(*   ixprod (ixprod (ixnums m) (ixpow X m)) (ixprod (ixnums m) (ixnums m)),  *)
(*   with the elements ixpair (ixpair (Ixn k) w) (ixpair (Ixn a) (Ixn t)).   *)
(* - The sites are sm, sa, st (T is a HOL constant). The coefficients are in *)
(*   a ring k:A ring.                                                        *)
(* - abc_cost_focus is defined at every code: the marked tensor at ixfst y   *)
(*   when both copies (ixfst(ixsnd y), ixsnd(ixsnd y)) equal the position    *)
(*   ixfst(ixfst y), else ring_0 k.                                          *)
(* - ABC_COST_FOCUS_MAP is stated for ring homomorphisms on the format, with *)
(*   the typing of U, C (values in ring_carrier k on X), as                  *)
(*   ABC_COST_MARKED_TENSOR_MAP. ABC_COST_FOCUS_IDX_WIRE_SUPP needs FINITE X *)
(*   (layouts have finite formats).                                          *)
(* Arithmetic priority: num.                                                 *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_marked_tensor.ml";;
needs "ABC/abc_cost_focus_act.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

let abc_cost_focus_idx = new_definition
 `abc_cost_focus_idx (m:num) (X:idx->bool) =
    ixprod (ixprod (ixnums m) (ixpow X m)) (ixprod (ixnums m) (ixnums m))`;;

let abc_cost_focal = new_definition
 `abc_cost_focal (L:(S)layout) (sm:S) (sa:S) (st:S) (m:num) =
    tr_tensor_layout_prod (abc_cost_wave L sm m)
                          (tr_tensor_layout_wire sa st (ixnums m))`;;

let abc_cost_focus = new_definition
 `abc_cost_focus (k:A ring) (m:num) (U:idx->A) (C:idx->A) =
    \y. if ixfst(ixsnd y) = ixfst(ixfst y) /\ ixsnd(ixsnd y) = ixfst(ixfst y)
        then abc_cost_marked_tensor k m U C (ixfst y)
        else ring_0 k`;;

let ABC_COST_FOCAL_FMT = prove
 (`!(L:(S)layout) sm sa st m.
        tr_tensor_layout_fmt (abc_cost_focal L sm sa st m) =
        abc_cost_focus_idx m (tr_tensor_layout_fmt L)`,
  ASM_SMT_TAC[abc_cost_focal; abc_cost_focus_idx; TR_TENSOR_LAYOUT_REL_PROD;
    ABC_COST_WAVE_FMT; TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_FINITE_IXNUMS]);;

let ABC_COST_FOCUS_APPLY = prove
 (`!(k:A ring) m U C z a t.
        abc_cost_focus k m U C (ixpair z (ixpair a t)) =
        if a = ixfst z /\ t = ixfst z then abc_cost_marked_tensor k m U C z
        else ring_0 k`,
  REWRITE_TAC[abc_cost_focus; TR_BASIC_IXPAIR]);;

let ABC_COST_FOCUS_MAP = prove
 (`!(k:A ring) (k':B ring) f m U C (X:idx->bool) y.
        ring_homomorphism (k,k') f /\
        (!x. x IN X ==> U x IN ring_carrier k /\ C x IN ring_carrier k) /\
        y IN abc_cost_focus_idx m X
        ==> f (abc_cost_focus k m U C y) =
            abc_cost_focus k' m (\x. f (U x)) (\x. f (C x)) y`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `k':B ring`; `f:A->B`; `m:num`; `U:idx->A`;
                       `C:idx->A`; `X:idx->bool`; `z:idx`] THEN
  REWRITE_TAC[abc_cost_focus_idx] THEN ONCE_REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[abc_cost_focus; TR_BASIC_IXPAIR] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_0] THEN
  MATCH_MP_TAC ABC_COST_MARKED_TENSOR_MAP THEN
  EXISTS_TAC `X:idx->bool` THEN ASM_REWRITE_TAC[]);;

let ABC_COST_FOCUS_IDX_WIRE_SUPP = prove
 (`!(sa:S) st s (X:idx->bool).
        sa IN s /\ st IN s /\ FINITE X
        ==> tr_tensor_layout_supp (tr_tensor_layout_wire sa st X) SUBSET s`,
  ASM_SMT_TAC[tr_tensor_layout_wire; TR_TENSOR_LAYOUT_SUPP_PROD;
    TR_TENSOR_LAYOUT_SUPP_ATOM]);;

let ABC_COST_FOCAL_SUPP = prove
 (`!(L:(S)layout) sm sa st m s.
        tr_tensor_layout_supp L SUBSET s /\ sm IN s /\ sa IN s /\ st IN s
        ==> tr_tensor_layout_supp (abc_cost_focal L sm sa st m) SUBSET s`,
  ASM_SMT_TAC[abc_cost_focal; SUBSET_TRANS; TR_TENSOR_LAYOUT_SUPP_PROD; UNION_SUBSET;
    ABC_COST_WAVE_SUPP; ABC_COST_FOCUS_IDX_WIRE_SUPP; TR_BASIC_FINITE_IXNUMS]);;
