(* ========================================================================= *)
(* The partial direct sum bonus (ABC sections 10 and 12.2).                  *)
(* abc_cost_bonus (:A) s cs says: for every plane price and every family t   *)
(* of tensors on a layout supported in s that is a block family at the       *)
(* sites of cs (rh_is_block), if every term costs at least b then the sum    *)
(* costs at least b + width(cs) log(card J).                                 *)
(*                                                                           *)
(*   abc_cost_bonus (:A) s cs            the bonus                           *)
(*   ABC_COST_BONUS_APPLY                the bound for J of any type         *)
(*                                                                           *)
(* Encoding (that of Tensor/rh_price_defs.ml).                               *)
(* - The bonus is about all fields. A HOL definition cannot quantify over    *)
(*   types, so abc_cost_bonus takes a PHANTOM argument kty:A->bool, used     *)
(*   only through its type (pass (:A)), and quantifies over all rings        *)
(*   k:A ring, functions v:A->real and value functions P with                *)
(*   rh_plane_price k v P (which includes field k and the absolute value).   *)
(*   ABC/abc_cost_copy.ml proves it for every type A; the files that use it  *)
(*   take it at the coefficient type they need.                              *)
(* - The index set of the summands is a FINITE nonempty set J of numbers in  *)
(*   the definition; ABC_COST_BONUS_APPLY gives the bound for a finite       *)
(*   nonempty J of any type. The family is t:num->idx->A (B->idx->A in the   *)
(*   theorem) with values in ring_carrier k on the format.                   *)
(* - s and cs are sets of real^2 (finite where they are used); the           *)
(*   definition needs no finiteness. That t is a block family is             *)
(*   rh_is_block k cs L J t; the sum of the family is                        *)
(*   \x. ring_sum k J (\i. t i x); the logarithm of the number of summands   *)
(*   is log(&(CARD J)); the width is tr_tensor_flat_width; that a tensor TT  *)
(*   costs at least b is rh_bot_le (SOME b) (P L TT).                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_bonus = new_definition
 `abc_cost_bonus (kty:A->bool) (s:real^2->bool) (cs:real^2->bool) <=>
    !(k:A ring) (v:A->real) (P:plane_price)
     (J:num->bool) (L:(real^2)layout) (t:num->idx->A) (b:real).
        rh_plane_price k v P /\ FINITE J /\ ~(J = {}) /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k) /\
        tr_tensor_layout_supp L SUBSET s /\
        rh_is_block k cs L J t /\
        (!i. i IN J ==> rh_bot_le (SOME b) (P L (t i)))
        ==> rh_bot_le (SOME(b + tr_tensor_flat_width cs * log(&(CARD J))))
                      (P L (\x. ring_sum k J (\i. t i x)))`;;

let ABC_COST_BONUS_APPLY = prove
 (`!(s:real^2->bool) (cs:real^2->bool) (k:A ring) (v:A->real)
    (P:plane_price) (J:B->bool)
    (L:(real^2)layout) (t:B->idx->A) (b:real).
        abc_cost_bonus (:A) s cs /\
        rh_plane_price k v P /\ FINITE J /\ ~(J = {}) /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k) /\
        tr_tensor_layout_supp L SUBSET s /\
        rh_is_block k cs L J t /\
        (!i. i IN J ==> rh_bot_le (SOME b) (P L (t i)))
        ==> rh_bot_le (SOME(b + tr_tensor_flat_width cs * log(&(CARD J))))
                      (P L (\x. ring_sum k J (\i. t i x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_ENUM_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `e:idx->B`) THEN
  ABBREV_TAC `N = CARD(J:B->bool)` THEN
  SUBGOAL_THEN
   `J = IMAGE (\i:num. (e:idx->B) (Ixn i)) {i | i < N} /\
    (!x y. x IN {i | i < N} /\ y IN {i | i < N} /\
           (\i:num. e (Ixn i)) x = (\i:num. e (Ixn i)) y ==> x = y)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ; TR_BASIC_IN_IXNUMS]) THEN
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_SUM_IMAGE th; o_DEF]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:A ring`; `v:A->real`; `P:plane_price`;
    `{i:num | i < N}`; `L:(real^2)layout`;
    `\i:num. (t:B->idx->A) ((e:idx->B) (Ixn i))`; `b:real`] o
   REWRITE_RULE[abc_cost_bonus]) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  ASM_SMT_TAC[IN_IMAGE; rh_is_block]);;
