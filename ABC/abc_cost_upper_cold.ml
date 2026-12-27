(* ========================================================================= *)
(* The cost of a wire at any plane price is distance times log size (at      *)
(* most that, for possibly empty alphabets).                                 *)
(*                                                                           *)
(*   ABC_COST_PRICE_VAL_WIRE             the cost of a wire (nonempty        *)
(*                                       alphabet)                           *)
(*   ABC_COST_PRICE_VAL_WIRE_LE          the bound for the cost of a wire    *)
(*   ABC_COST_UPPER_COLD_BOT_SUM_LE_LEMMA  a sum (rh_bot_sum) of values      *)
(*                                       bounded term by term is bounded by  *)
(*                                       the sum of the bounds               *)
(*                                                                           *)
(* Encoding (Tensor/rh_price_defs.ml).                                       *)
(* - A plane price is P with rh_plane_price k v P. The layout and the        *)
(*   tensor of a wire are tr_tensor_layout_wire pa pb X and                  *)
(*   tr_tensor_wire k, X a FINITE format; the logarithm of the size of X is  *)
(*   log for nonempty X (ABC_COST_PRICE_VAL_WIRE) and lib_rlog               *)
(*   (ABC_COST_PRICE_VAL_WIRE_LE, X possibly empty).                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 6 theorems of this file are kept.    *)

type_invention_error := false;;
needs "ABC/abc_cost_upper_basic.ml";;
needs "Tensor/rh_price_sum.ml";;
needs "Tensor/tr_tensor_flat_geometry.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_PRICE_VAL_WIRE = prove
 (`!(k:A ring) v (P:plane_price) pa pb X.
        rh_plane_price k v P /\ FINITE X /\ ~(X = {})
        ==> P (tr_tensor_layout_wire pa pb X) (tr_tensor_wire k) =
            SOME(dist(pa,pb) * log(&(CARD X)))`,
  ASM_SMT_TAC[rh_plane_price; RH_PRICE_VAL_WIRE;
    TR_TENSOR_FLAT_CAP_WIDTH_PAIR]);;

let ABC_COST_PRICE_VAL_WIRE_LE = prove
 (`!(k:A ring) v (P:plane_price) pa pb X.
        rh_plane_price k v P /\ FINITE X
        ==> rh_bot_le (P (tr_tensor_layout_wire pa pb X) (tr_tensor_wire k))
                      (SOME(dist(pa,pb) * lib_rlog(&(CARD X))))`,
  ASM_SMT_TAC[RH_BOT_LE; RH_PRICE_FLEX_PRICE; rh_plane_price;
    RH_FLEX_PRICE_VAL_EQ_BOT; TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_IN_IXPROD;
      ABC_COST_PRICE_VAL_WIRE; LIB_RLOG_NUM;
    CARD_EQ_0]);;

let ABC_COST_UPPER_COLD_BOT_SUM_LE_LEMMA = prove
 (`!(s:B->bool) f b.
        FINITE s /\ (!i. i IN s ==> rh_bot_le (f i) (SOME(b i)))
        ==> rh_bot_le (rh_bot_sum s f) (SOME(sum s b))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RH_BOT_SUM_CLAUSES; SUM_CLAUSES; RH_BOT_LE_REFL; RH_BOT_ADD;
    RH_BOT_LE_ADD2]);;
