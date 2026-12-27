(* ========================================================================= *)
(* Folding and shared labels on views. The sum bound of                      *)
(* Tensor/rh_price_sum.ml for the cost of a view whose support lies in s (a  *)
(* summand losing at most W s times the log of the number of terms,          *)
(* RH_PRICE_COST_EXISTS_TERM), and the price of a shared label written with  *)
(* the view rh_view_copies X s (\x. x) (RH_PRICE_COST_COPIES).               *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_view_api.ml and                  *)
(* Tensor/rh_price_sum.ml).                                                  *)
(* - A price is a value function P with rh_price k W v P; the cost of a      *)
(*   tensor TT on a view V is rh_price_cost k P V TT; the support of V is    *)
(*   rh_view_supp V; the carrier of V is finite, FINITE (rh_view_carrier V). *)
(* - The summands are indexed by a FINITE set J of any type; tensors take    *)
(*   values in ring_carrier k on the carrier; sums are pointwise ring sums.  *)
(* - RH_PRICE_COST_COPIES: X is a FINITE nonempty set of idx; the tensor one *)
(*   is \x. ring_1 k.                                                        *)
(* - The logarithm is log: the sets are assumed nonempty                     *)
(*   (RH_PRICE_COST_EXISTS_TERM, RH_PRICE_COST_COPIES).                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/rh_price_view_api.ml";;
needs "Tensor/rh_price_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_PRICE_VIEW_SUM_EXPAND_LEMMA = prove
 (`!(k:A ring) (V:(S)view) (J:I->bool) TT.
        FINITE (rh_view_carrier V) /\ FINITE J
        ==> rh_view_expand k V (\x. ring_sum k J (\i. TT i x)) =
            (\y. ring_sum k J (\i. rh_view_expand k V (TT i) y))`,
  SIMP_TAC[FUN_EQ_THM; RH_VIEW_EXPAND_SUM]);;

let RH_PRICE_COST_EXISTS_TERM = prove
 (`!(k:A ring) W v (P:flex_price) (V:(S)view)
    (J:I->bool) s TT.
        rh_price k W v P /\ FINITE (rh_view_carrier V) /\
        FINITE J /\ ~(J = {}) /\
        FINITE s /\ ~(s = {}) /\ rh_view_supp V SUBSET s /\
        (!i x. i IN J /\ x IN rh_view_carrier V ==> TT i x IN ring_carrier k)
        ==> ?i. i IN J /\
                rh_bot_le
                  (rh_price_cost k P V (\x. ring_sum k J (\j. TT j x)))
                  (rh_bot_add (rh_price_cost k P V (TT i))
                              (SOME(W s * log(&(CARD J)))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[rh_price_cost;
    RH_PRICE_VIEW_SUM_EXPAND_LEMMA] THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `J:I->bool`; `s:S->bool`;
                 `rh_view_layout (V:(S)view)`;
                 `\i:I. rh_view_expand k (V:(S)view) ((TT:I->idx->A) i)`]
         RH_PRICE_EXISTS_TERM) THEN
  ASM_SIMP_TAC[RH_VIEW_SUPP_LAYOUT; RH_PRICE_VIEW_RESTRICTIONS_EXPAND_IN]);;

let RH_PRICE_COST_COPIES = prove
 (`!(k:A ring) W v (P:flex_price) s X.
        rh_price k W v P /\ FINITE s /\ ~(s = {}) /\ FINITE X /\ ~(X = {})
        ==> rh_price_cost k P (rh_view_copies X s (\x. x)) (\x. ring_1 k) =
            SOME(W s * log(&(CARD X)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  REWRITE_TAC[rh_price_cost] THEN
  TRANS_TAC EQ_TRANS
   `(P:flex_price)
      (rh_view_layout (rh_view_copies X (s:S->bool) (\x. x)))
      (\y. ring_sum k X
             (\x. if y = rh_view_encode (rh_view_copies X s (\x. x)) x
                  then ring_1 k else ring_0 k))` THEN
  CONJ_TAC THENL
   [AP_TERM_TAC THEN
    ASM_SIMP_TAC[FUN_EQ_THM; rh_view_expand; rh_view_push;
                    RING_SUM_RESTRICT_SET; RH_VIEW_REL_COPIES] THEN
    ASM_SMT_TAC[RING_SUM_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `X:idx->bool`;
                 `s:S->bool`; `rh_view_layout (rh_view_copies X (s:S->bool) (\x. x))`;
                 `\x. rh_view_encode (rh_view_copies X (s:S->bool) (\x. x)) x`]
         RH_PRICE_VAL_LABEL_SOFT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_VIEW_SUPP_LAYOUT; RH_VIEW_SUPP_COPIES; RH_VIEW_LAYOUT;
     RH_VIEW_ENCODE_IN_SPACE; RH_VIEW_REL_LAYOUT_ENCODE; RH_VIEW_REL_COPIES];
    ASM_SIMP_TAC[RH_SOFT_CONST; RH_BOT_ADD_LID]]);;
