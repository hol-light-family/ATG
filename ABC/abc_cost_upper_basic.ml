(* ========================================================================= *)
(* One-sided cheapness rules derived from the rules of an upper price        *)
(* (ABC/abc_cost_upper_defs.ml): powers, congruence, negation, local pulls   *)
(* (also with contraction over auxiliary variables), sums and differences    *)
(* of two tensors.                                                           *)
(* (Monotonicity and products are ABC_COST_UPPER_PRICE_MONO_PRIME and        *)
(* ABC_COST_UPPER_PRICE_TMUL_PRIME of ABC/abc_cost_upper_defs.ml.)           *)
(*                                                                           *)
(*   ABC_COST_UPPER_PRICE_CHEAP_TPOW, _CONGR, _NEG, _OF_PULL,                *)
(*   _OF_PULL_CONTRACT, _ADD, _SUB   the rules, in the order of the list     *)
(*                                   above                                   *)
(*   ABC_COST_RESTORE_RESULT_CHEAP_CONGR   congruence plus monotonicity      *)
(*                                                                           *)
(* Encoding (ABC/abc_cost_upper_defs.ml).                                    *)
(* - The upper price is cheap with abc_cost_upper_price k cheap (a           *)
(*   hypothesis of every rule); that the tensor TT on the layout L is cheap  *)
(*   at b is cheap L TT b.                                                   *)
(* - The rules assume the typing of the tensors they combine (values in      *)
(*   ring_carrier k on the format). Equalities of tensors are asked on the   *)
(*   target format (ABC_COST_UPPER_PRICE_CHEAP_OF_PULL,                      *)
(*   _OF_PULL_CONTRACT); ABC_COST_UPPER_PRICE_CHEAP_CONGR asks               *)
(*   L = L', that TT and TT' agree on the format of L, and b = c.            *)
(* - The negative of a tensor is \x. ring_neg k (TT x); sums and             *)
(*   differences are pointwise ring_add and ring_sub; a finite nonempty set  *)
(*   of sites is FINITE s /\ ~(s = {}); the logarithm of 2 is log(&2).       *)
(* - Local and pure maps are tr_tensor_layout_local M L f and                *)
(*   tr_tensor_layout_pure k M g; the auxiliary layout N of                  *)
(*   ABC_COST_UPPER_PRICE_CHEAP_OF_PULL_CONTRACT has the sum over its        *)
(*   format, the codes ixpair y z.                                           *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 14 theorems of this file are kept.   *)

type_invention_error := false;;
needs "ABC/abc_cost_upper_defs.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
needs "Tensor/rh_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_COST_UPPER_PRICE_CHEAP_TPOW = prove
 (`!(k:A ring) cheap L TT b n.
        abc_cost_upper_price k cheap /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        cheap L TT b
        ==> cheap (tr_tensor_layout_pow L n) (tr_tensor_tpow k TT n) (&n * b)`,
  ASM_SMT_TAC[tr_tensor_layout_pow; tr_tensor_tpow; ABC_COST_UPPER_PRICE_TPI;
    FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT]);;

let ABC_COST_UPPER_PRICE_CHEAP_CONGR = prove
 (`!(k:A ring) cheap L L' TT TT' b c.
        abc_cost_upper_price k cheap /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        cheap L TT b /\ L = L' /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x) /\ b = c
        ==> cheap L' TT' c`,
  MESON_TAC[ABC_COST_UPPER_PRICE_RES_PRIME; TR_TENSOR_LAYOUT_RES_CONGR;
            TR_TENSOR_LAYOUT_RES_REFL]);;

let ABC_COST_UPPER_PRICE_CHEAP_NEG = prove
 (`!(k:A ring) cheap L TT b.
        abc_cost_upper_price k cheap /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        cheap L TT b
        ==> cheap L (\x. ring_neg k (TT x)) b`,
  REPEAT STRIP_TAC THEN
  TR_ASM_MATCH_MP_TAC ABC_COST_UPPER_PRICE_RES_PRIME THEN
  MAP_EVERY EXISTS_TAC [`L:(real^2)layout`; `TT:idx->A`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\x. ring_mul k ((TT:idx->A) x) ((\x:idx. ring_neg k (ring_1 k)) x)` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_RES_MUL; TR_TENSOR_LAYOUT_PURE_CONST; RING_NEG;
    RING_1; RING_MUL_RNEG; RING_MUL_RID]);;

let ABC_COST_UPPER_PRICE_CHEAP_OF_PULL = prove
 (`!(k:A ring) cheap L M TT U b f.
        abc_cost_upper_price k cheap /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        cheap L TT b /\ tr_tensor_layout_local M L f /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y = TT (f y))
        ==> cheap M U b`,
  ASM_SMT_TAC[ABC_COST_UPPER_PRICE_RES_PRIME; TR_TENSOR_LAYOUT_RES_CONGR;
    TR_TENSOR_LAYOUT_RES_PULL]);;

let ABC_COST_UPPER_PRICE_CHEAP_OF_PULL_CONTRACT = prove
 (`!(k:A ring) cheap L M N TT U b f g.
        abc_cost_upper_price k cheap /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        cheap L TT b /\
        tr_tensor_layout_local (tr_tensor_layout_prod M N) L f /\
        tr_tensor_layout_pure k (tr_tensor_layout_prod M N) g /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y = ring_sum k (tr_tensor_layout_fmt N)
                         (\z. ring_mul k (TT (f (ixpair y z)))
                                         (g (ixpair y z))))
        ==> cheap M U b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABC_COST_UPPER_PRICE_RES_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC `\y. ring_sum k (tr_tensor_layout_fmt (N:(real^2)layout))
                    (\z. ring_mul k ((TT:idx->A) ((f:idx->idx) (ixpair y z)))
                                    ((g:idx->A) (ixpair y z)))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_RES_PULL_CONTRACT]);;

let ABC_COST_UPPER_BASIC_ADD_LEMMA = prove
 (`!(k:A ring) cheap L TT TT' b s.
        abc_cost_upper_price k cheap /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier k /\ TT' x IN ring_carrier k) /\
        cheap L TT b /\ cheap L TT' b /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s
        ==> cheap L (\x. ring_add k (TT x) (TT' x))
                  (b + tr_tensor_flat_width s * log(&2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `cheap:(real^2)layout->(idx->A)->real->bool`;
                 `{0,1}`; `s:real^2->bool`; `L:(real^2)layout`;
                 `\i:num. if i = 0 then (TT:idx->A) else TT'`; `b:real`]
    ABC_COST_UPPER_PRICE_SUM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
    ARITH] THEN
  ASM_SMT_TAC[LIB_RLOG_POS; ABC_COST_UPPER_PRICE_CHEAP_CONGR; RING_SUM;
    RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; RING_ADD_RZERO]);;

let ABC_COST_UPPER_PRICE_CHEAP_ADD = prove
 (`!(k:A ring) cheap L TT TT' b c s.
        abc_cost_upper_price k cheap /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier k /\ TT' x IN ring_carrier k) /\
        cheap L TT b /\ cheap L TT' c /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s
        ==> cheap L (\x. ring_add k (TT x) (TT' x))
                  (max b c + tr_tensor_flat_width s * log(&2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ABC_COST_UPPER_BASIC_ADD_LEMMA THEN
  ASM_SMT_TAC[ABC_COST_UPPER_PRICE_MONO_PRIME]);;

let ABC_COST_UPPER_PRICE_CHEAP_SUB = prove
 (`!(k:A ring) cheap L TT TT' b c s.
        abc_cost_upper_price k cheap /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> TT x IN ring_carrier k /\ TT' x IN ring_carrier k) /\
        cheap L TT b /\ cheap L TT' c /\
        FINITE s /\ ~(s = {}) /\ tr_tensor_layout_supp L SUBSET s
        ==> cheap L (\x. ring_sub k (TT x) (TT' x))
                  (max b c + tr_tensor_flat_width s * log(&2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_sub] THEN
  MP_TAC(ISPECL [`k:A ring`; `cheap:(real^2)layout->(idx->A)->real->bool`;
                 `L:(real^2)layout`; `TT:idx->A`;
                 `\x. ring_neg k ((TT':idx->A) x)`; `b:real`; `c:real`;
                 `s:real^2->bool`] ABC_COST_UPPER_PRICE_CHEAP_ADD) THEN
  ASM_SMT_TAC[RING_NEG; ABC_COST_UPPER_PRICE_CHEAP_NEG]);;

(* Congruence plus monotonicity, with the cheap fact as the first hypothesis *)
(* (for ABC/abc_cost_restore_result.ml and ABC/abc_cost_focus_result.ml).    *)

let ABC_COST_RESTORE_RESULT_CHEAP_CONGR = prove
 (`!(k:A ring) cheap L TT TT' b c.
        cheap L TT b
        ==> abc_cost_upper_price k cheap /\
            (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
            (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x) /\ b <= c
            ==> cheap L TT' c`,
  MESON_TAC[ABC_COST_UPPER_PRICE_MONO_PRIME; ABC_COST_UPPER_PRICE_CHEAP_CONGR]);;
