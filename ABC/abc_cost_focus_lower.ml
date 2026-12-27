(* ========================================================================= *)
(* The lower bound for the ideal output. The matching tensor splits into     *)
(* blocks by the distinguished position; each block costs at least n u + c   *)
(* (a local pull of U^n (x) C), and the partial direct sum bonus at A, M, T  *)
(* applies to the blocks (ABC_COST_FOCUS_LOWER).                             *)
(*                                                                           *)
(*   abc_cost_focus_block k n U C j      the block at the position j         *)
(*   ABC_COST_FOCUS_LOWER                the lower bound: the price of       *)
(*                                       abc_cost_focus k (n + 1) U C is at  *)
(*                                       least &n * u + c +                  *)
(*                                       tr_tensor_flat_width {sa,sm,st} *   *)
(*                                       log(&n + &1)                        *)
(*                                                                           *)
(* Encoding (as ABC/abc_cost_focus_defs.ml, ABC/abc_cost_bonus.ml).          *)
(* - The plane price over the field k is rh_plane_price k v P; the bonus is  *)
(*   abc_cost_bonus (:A) s {sa,sm,st} at the coefficient type; the sites     *)
(*   are sa, sm, st.                                                         *)
(* - U and C have values in ring_carrier k on the format; that the price of  *)
(*   U is u is P L U = SOME u; the logarithm of n + 1 is log(&n + &1).       *)
(* - abc_cost_focus_block (the block at the position j, as a number j < n    *)
(*   with code Ixn j) and abc_cost_focus_at_tag n j z (the word of z with    *)
(*   the entry ixsnd z inserted at position j, tagged j at M, A, T) are      *)
(*   definitions used by the proof, with the theorems                        *)
(*   ABC_COST_FOCUS_LOWER_BLOCKS, _IS_BLOCK, _AT_TAG_LOCAL, _AT_TAG_GET      *)
(*   (_INSERT_LEMMA is the product over the inserted word).                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_cost_focus_defs.ml";;
needs "ABC/abc_cost_bonus.ml";;
needs "Tensor/rh_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let abc_cost_focus_block = new_definition
 `abc_cost_focus_block (k:A ring) (n:num) (U:idx->A) (C:idx->A) (j:num) =
    \y. if ixfst(ixfst y) = Ixn j then abc_cost_focus k n U C y
        else ring_0 k`;;

let abc_cost_focus_at_tag = new_definition
 `abc_cost_focus_at_tag (n:num) (j:num) (z:idx) =
    ixpair (ixpair (Ixn j)
                   (ixfun {i | i < n + 1}
                      (\i. if i < j then ixapp {i | i < n} (ixfst z) i
                           else if i = j then ixsnd z
                           else ixapp {i | i < n} (ixfst z) (i - 1))))
           (ixpair (Ixn j) (Ixn j))`;;

let ABC_COST_FOCUS_LOWER_INSERT_LEMMA = prove
 (`!(k:A ring) n j (U:idx->A) (w:num->idx) a.
        j < n + 1 /\ a IN ring_carrier k /\
        (!i. i < n ==> U (w i) IN ring_carrier k)
        ==> ring_product k {i | i < n + 1}
              (\i. if i = j then a
                   else U (if i < j then w i else w (i - 1))) =
            ring_mul k a (ring_product k {i | i < n} (\i. U (w i)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\i:num. if i = j then (a:A)
             else (U:idx->A) (if i < j then (w:num->idx) i else w (i - 1))`;
    `{i:num | i < n + 1}`; `j:num`] RING_PRODUCT_DELETE) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `{i:num | i < n + 1} DELETE j = {i | i < n + 1 /\ ~(i = j)}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_DELETE; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABC_COST_FOCUS_PLAY_PRODUCT_SKIP_LEMMA] THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ]);;

let ABC_COST_FOCUS_LOWER_AT_TAG_GET = prove
 (`!(k:A ring) n U C (X:idx->bool) j z.
        j < n + 1 /\
        (!x. x IN X ==> U x IN ring_carrier k /\ C x IN ring_carrier k) /\
        z IN ixprod (ixpow X n) X
        ==> tr_tensor_tmul k (tr_tensor_tpow k U n) C z =
            abc_cost_focus_block k (n + 1) U C j (abc_cost_focus_at_tag n j z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_TPOW_APPLY;
    abc_cost_focus_block; abc_cost_focus_at_tag; ABC_COST_FOCUS_APPLY;
    TR_BASIC_IXPAIR; ABC_COST_MARKED_TENSOR_APPLY] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `j:num`; `U:idx->A`;
                 `\i. ixapp {i:num | i < n} (x:idx) i`; `(C:idx->A) y`]
    ABC_COST_FOCUS_LOWER_INSERT_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[ABC_COST_MARKED_TENSOR_IXAPP_LEMMA];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_MUL_SYM; RING_PRODUCT; RING_PRODUCT_EQ]);;

let ABC_COST_FOCUS_LOWER_AT_TAG_LOCAL = prove
 (`!(L:(S)layout) sm sa st n j.
        j < n + 1
        ==> tr_tensor_layout_local
              (tr_tensor_layout_prod (tr_tensor_layout_pow L n) L)
              (abc_cost_focal L sm sa st (n + 1)) (abc_cost_focus_at_tag n j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_local] THEN
  MAP_EVERY X_GEN_TAC [`s:S`; `z:idx`; `z':idx`] THEN
  SIMP_TAC[CONJUNCT2(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD);
    TR_TENSOR_LAYOUT_REL_POW] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[abc_cost_focal; abc_cost_wave; abc_cost_focus_at_tag;
    TR_TENSOR_LAYOUT_REL_PROD_PAIR; TR_TENSOR_LAYOUT_REL_ATOM;
    TR_TENSOR_LAYOUT_REL_WIRE; TR_BASIC_FINITE_IXNUMS; TR_TENSOR_LAYOUT_REL_POW;
    TR_BASIC_IN_IXNUMS; ixpow; TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT;
    IN_ELIM_THM; TR_BASIC_IXAPP_IXFUN] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_IN]);;

let ABC_COST_FOCUS_LOWER_BLOCKS = prove
 (`!(k:A ring) n U C (X:idx->bool) y.
        y IN abc_cost_focus_idx n X
        ==> abc_cost_focus k n U C y =
            ring_sum k {j | j < n} (\j. abc_cost_focus_block k n U C j y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_cost_focus_idx] THEN
  ONCE_REWRITE_TAC[TR_BASIC_IN_IXPROD] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:idx`; `q:idx`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[TR_BASIC_IN_IXPROD; LEFT_IMP_EXISTS_THM; TR_BASIC_IN_IXNUMS] THEN
  MAP_EVERY X_GEN_TAC [`a:idx`; `w:idx`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[abc_cost_focus_block; TR_BASIC_IXPAIR; TR_BASIC_IDX_INJ] THEN
  TRANS_TAC EQ_TRANS `ring_sum k {j | j < n} (\j. if j = i then abc_cost_focus k n
    U C (ixpair (ixpair (Ixn i) w) q) else ring_0 (k:A ring))` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; abc_cost_focus] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[RING_0; abc_cost_marked_tensor; RING_PRODUCT];
    ASM_SMT_TAC[RING_SUM_EQ]]);;

let ABC_COST_FOCUS_LOWER_IS_BLOCK = prove
 (`!(k:A ring) n U C (L:(S)layout) sm sa st.
        rh_is_block k {sa, sm, st} (abc_cost_focal L sm sa st n) {j | j < n}
          (\j. abc_cost_focus_block k n U C j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_is_block] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[abc_cost_focus_block; abc_cost_focus] THEN
  ASM_SMT_TAC[abc_cost_focal; abc_cost_wave; tr_tensor_layout_wire;
    TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_ATOM; TR_BASIC_FINITE_IXNUMS;
    TR_BASIC_IDX_INJ]);;

let ABC_COST_FOCUS_LOWER = prove
 (`!(k:A ring) (v:A->real) (P:plane_price)
    (sa:real^2) (sm:real^2) (st:real^2) (s:real^2->bool) (n:num)
    (L:(real^2)layout) (U:idx->A) (C:idx->A) (u:real) (c:real).
        rh_plane_price k v P /\
        abc_cost_bonus (:A) s {sa, sm, st} /\
        tr_tensor_layout_supp (abc_cost_focal L sm sa st (n + 1)) SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> U x IN ring_carrier k /\ C x IN ring_carrier k) /\
        P L U = SOME u /\ rh_bot_le (SOME c) (P L C)
        ==> rh_bot_le
              (SOME(&n * u + c +
                    tr_tensor_flat_width {sa, sm, st} * log(&n + &1)))
              (P (abc_cost_focal L sm sa st (n + 1))
                 (abc_cost_focus k (n + 1) U C))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE o
              REWRITE_RULE[rh_plane_price]) THEN
  SUBGOAL_THEN
   `!j y. abc_cost_focus_block (k:A ring) (n + 1) U C j y IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[abc_cost_focus_block; abc_cost_focus; abc_cost_marked_tensor] THEN
    ASM_SMT_TAC[RING_0; RING_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(P:plane_price)
      (abc_cost_focal L sm sa st (n + 1)) (abc_cost_focus k (n + 1) U C) =
    P (abc_cost_focal L sm sa st (n + 1))
      (\y. ring_sum k {j | j < n + 1}
             (\j. abc_cost_focus_block k (n + 1) U C j y))`
  SUBST1_TAC THENL
   [TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    ASM_SIMP_TAC[RING_SUM; ABC_COST_FOCAL_FMT; ABC_COST_FOCUS_LOWER_BLOCKS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^2->bool`; `{sa:real^2, sm, st}`; `k:A ring`;
                 `v:A->real`; `P:plane_price`; `{j:num | j < n + 1}`;
                 `abc_cost_focal (L:(real^2)layout) sm sa st (n + 1)`;
                 `\j. abc_cost_focus_block (k:A ring) (n + 1) U C j`;
                 `&n * u + c`] ABC_COST_BONUS_APPLY) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; GSYM REAL_OF_NUM_ADD;
              GSYM REAL_ADD_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ABC_COST_FOCUS_LOWER_IS_BLOCK] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_ELIM_THM; NOT_FORALL_THM] THEN
    EXISTS_TAC `0` THEN ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  TRANS_TAC RH_BOT_LE_TRANS `(P:plane_price)
    (tr_tensor_layout_prod (tr_tensor_layout_pow L n) L) (tr_tensor_tmul k
    (tr_tensor_tpow k U n) C)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_TMUL; RH_FLEX_PRICE_VAL_TPOW;
                 TR_TENSOR_TPOW_APPLY; RING_PRODUCT] THEN
    MP_TAC(ISPECL [`{i:num | i < n}`; `\i:num. SOME(u:real)`; `\i:num. (u:real)`]
      RH_BOT_SUM_SOME) THEN
    ASM_SMT_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; RH_BOT_ADD;
      RH_BOT_LE_ADD2; RH_BOT_LE_REFL];
    TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL THEN
    EXISTS_TAC `abc_cost_focus_at_tag n j` THEN
    ASM_SMT_TAC[ABC_COST_FOCUS_LOWER_AT_TAG_LOCAL; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_POW; ABC_COST_FOCUS_LOWER_AT_TAG_GET]]);;
