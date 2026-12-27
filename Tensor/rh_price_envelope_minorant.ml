(* ========================================================================= *)
(* Extracting a multiplicative minorant (RH_ENVELOPE_EXISTS_MINORANT). Given *)
(* a flexible price p and a width w > 0 there is a flexible price m below p  *)
(* that satisfies the soft sum inequality at width w (for every layout,      *)
(* with no condition on the placement), and whose value at one given tensor  *)
(* T on L is realized asymptotically: below any b > m L T, for all large n   *)
(* the n-th tensor power of T splits into finitely many summands whose       *)
(* p-prices have soft sum below n b. The proof (subadditive envelope in      *)
(* exponential units, then a multiplicative eigenvector in its orbit cone,   *)
(* RH_ENVELOPE_ORBIT_CONE_EXTRACT of Tensor/rh_price_envelope_extract.ml) is *)
(* in the internal lemmas RH_ENVELOPE_MINORANT_...                           *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml).                        *)
(* - p and the minorant m are value functions                                *)
(*   (S)layout->(idx->A)->real option with rh_flex_price k v; the field is   *)
(*   a ring k:A ring. Tensors take values in ring_carrier k on their         *)
(*   formats: the properties of m are stated for such tensors (m is          *)
(*   unspecified elsewhere), and T is assumed so.                            *)
(* - The index sets of the sums (the soft sum property and the               *)
(*   decomposition of the tensor power of T) are finite sets J of idx, as    *)
(*   in the definition of rh_price (sets of any type can be re-indexed by    *)
(*   idx, see TR_TENSOR_ENUM_LEMMA). Sums of tensors are pointwise ring      *)
(*   sums; that the summands add up to tr_tensor_tpow k TT n is equality on  *)
(*   the format of the power layout tr_tensor_layout_pow L n.                *)
(* - The bound b is a real: the hypothesis b > m L T is                      *)
(*   rh_bot_lt (m L TT) (SOME b), and n b is SOME(&n * b). For all large n   *)
(*   is ?N. !n. N <= n ==> ...                                               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
needs "Tensor/rh_price_basic.ml";;
needs "Tensor/rh_price_soft.ml";;
needs "Tensor/rh_price_envelope_hull.ml";;
needs "Tensor/rh_price_envelope_extract.ml";;
needs "Tensor/tr_schanuel_tensor_price_tensor.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The minorant.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_ENVELOPE_MINORANT_MONOID = prove
 (`!k:A ring.
        rh_envelope_monoid
          ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),
           (\(TT:idx->A) UU x. ring_add k (TT x) (UU x)))`,
  ASM_SMT_TAC[rh_envelope_monoid; RING_0; RING_ADD; RING_ADD_LZERO;
    RING_ADD_SYM; RING_ADD_ASSOC]);;

let RH_ENVELOPE_MINORANT_SUM = prove
 (`!(k:A ring) (s:K->bool) y.
        FINITE s /\ (!i. i IN s ==> !x. y i x IN ring_carrier k)
        ==> rh_envelope_sum
              ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),
               (\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) s y =
            (\x. ring_sum k s (\i. y i x))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  MP_TAC(SPEC_ALL RH_ENVELOPE_MINORANT_MONOID) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP RH_ENVELOPE_SUM_CLAUSES) THEN
  ASM_REWRITE_TAC[RING_SUM_CLAUSES] THEN
  MAP_EVERY X_GEN_TAC [`a:K`; `s:K->bool`] THEN STRIP_TAC THEN
  X_GEN_TAC `y:K->idx->A` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[RING_SUM_CLAUSES]);;

let RH_ENVELOPE_MINORANT_RESTRICT_IN = prove
 (`!(k:A ring) (L:(S)layout) (TT:idx->A).
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k) IN {TT:idx->A | !x. TT x IN ring_carrier k}`,
  ASM_SMT_TAC[RING_0]);;

let RH_ENVELOPE_MINORANT_RATE_NONNEG = prove
 (`!(k:A ring) (p:flex_price) w r L TT.
        (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> &0 <= r L TT`,
  ASM_SMT_TAC[RH_ENVELOPE_HULL_NONNEG; RH_ENVELOPE_MINORANT_MONOID; RH_EXP_BOT_NONNEG;
    RH_ENVELOPE_MINORANT_RESTRICT_IN]);;

let RH_ENVELOPE_MINORANT_RATE_ZERO = prove
 (`!(k:A ring) (p:flex_price) w r L TT.
        (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = ring_0 k)
        ==> r L TT = &0`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\x. if x IN tr_tensor_layout_fmt (L:(S)layout) then (TT:idx->A) x
                     else ring_0 k) = (\x:idx. ring_0 (k:A ring))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SIMP_TAC[RH_ENVELOPE_HULL_ZERO; RH_ENVELOPE_MINORANT_MONOID; RH_EXP_BOT_NONNEG]]);;

let RH_ENVELOPE_MINORANT_RATE_CONGR = prove
 (`!(k:A ring) (p:flex_price) w r L TT UU.
        (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = UU x)
        ==> r L TT = r L UU`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[]);;

let RH_ENVELOPE_MINORANT_RATE_LE = prove
 (`!(k:A ring) v (p:flex_price) w r L TT.
        rh_flex_price k v p /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> r L TT <= rh_exp_bot (rh_scale_bot (inv w) (p L TT))`,
  ASM_SMT_TAC[RH_ENVELOPE_HULL_LE; RH_ENVELOPE_MINORANT_MONOID; RH_EXP_BOT_NONNEG;
    RH_ENVELOPE_MINORANT_RESTRICT_IN; RH_FLEX_PRICE_CONGR]);;

let RH_ENVELOPE_MINORANT_RATE_MAP_MUL = prove
 (`!(k:A ring) (p:flex_price) w r L M E c TT UU.
        (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!TT. TT IN {TT:idx->A | !x. TT x IN ring_carrier k} ==> E TT IN {TT:idx->A | !x. TT x IN ring_carrier k}) /\
        (!TT UU. TT IN {TT:idx->A | !x. TT x IN ring_carrier k} /\ UU IN {TT:idx->A | !x. TT x IN ring_carrier k}
                 ==> E (\x. ring_add k (TT x) (UU x)) =
                     (\x. ring_add k (E TT x) (E UU x))) /\
        E (\x:idx. ring_0 k) = (\x:idx. ring_0 k) /\ &0 <= c /\
        (!TT. TT IN {TT:idx->A | !x. TT x IN ring_carrier k}
              ==> rh_exp_bot (rh_scale_bot (inv w) (p M (E TT))) <=
                  c * rh_exp_bot (rh_scale_bot (inv w) (p L TT))) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        E (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k) =
        (\x. if x IN tr_tensor_layout_fmt M then UU x else ring_0 k)
        ==> r M UU <= c * r L TT`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && is_comb(lhs(concl th)) &&
    not(is_abs(lhs(concl th))) &&
    rator(lhs(concl th)) = `E:(idx->A)->(idx->A)` &&
    is_abs(rand(lhs(concl th))) &&
    can (find_term ((=) `tr_tensor_layout_fmt (L:(S)layout)`)) (lhs(concl th)))) THEN
  ASM_SIMP_TAC[RH_ENVELOPE_HULL_MAP_LE_MUL; RH_ENVELOPE_MINORANT_MONOID; RH_EXP_BOT_NONNEG;
    RH_ENVELOPE_MINORANT_RESTRICT_IN]);;

let RH_ENVELOPE_MINORANT_RATE_PULL = prove
 (`!(k:A ring) v (p:flex_price) w r L M TT f.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        tr_tensor_layout_local M L f /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> r M (\y. TT (f y)) <= r L TT`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_MAP_MUL THEN
  EXISTS_TAC `\(UU:idx->A) y. if y IN tr_tensor_layout_fmt (M:(S)layout)
                             then UU ((f:idx->idx) y) else ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_0];
    ASM_SMT_TAC[RING_ADD_LZERO; RING_0];
    REWRITE_TAC[COND_ID];
    X_GEN_TAC `UU:idx->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_LID; RH_SOFT_PHI_LE] THEN
    TRANS_TAC RH_BOT_LE_TRANS `(p:flex_price) M (\y. (UU:idx->A) ((f:idx->idx) y))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOT_LE_REFL; RH_FLEX_PRICE_CONGR];
      TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_PULL_LE THEN ASM_SIMP_TAC[]];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN]]);;

let RH_ENVELOPE_MINORANT_FMT_PROD = prove
 (`!(L:(S)layout) M q.
        q IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
        ==> ixfst q IN tr_tensor_layout_fmt L /\
            ixsnd q IN tr_tensor_layout_fmt M`,
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPROD_FST_SND]);;

let RH_ENVELOPE_MINORANT_RATE_TMUL = prove
 (`!(k:A ring) v (p:flex_price) w r L M TT UU.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> UU y IN ring_carrier k)
        ==> r (tr_tensor_layout_prod L M) (tr_tensor_tmul k TT UU) <=
            rh_exp_bot (rh_scale_bot (inv w) (p L TT)) * r M UU`,
  REPEAT STRIP_TAC THEN
  TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_MAP_MUL THEN
  EXISTS_TAC `\(V:idx->A) q. if q IN tr_tensor_layout_fmt
                                  (tr_tensor_layout_prod (L:(S)layout) M)
                             then ring_mul k ((TT:idx->A) (ixfst q)) (V (ixsnd q))
                             else ring_0 (k:A ring)` THEN
  ASM_REWRITE_TAC[RH_EXP_BOT_NONNEG] THEN
  ASSUME_TAC(ISPECL [`L:(S)layout`; `M:(S)layout`]
    RH_ENVELOPE_MINORANT_FMT_PROD) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_MUL];
    ASM_SMT_TAC[RING_ADD_LZERO; RING_0; RING_ADD_LDISTRIB];
    ASM_SMT_TAC[RING_MUL_RZERO];
    ASM_SMT_TAC[RH_FLEX_PRICE_VAL_TMUL; RH_EXP_BOT_ADD;
      RH_SCALE_BOT_ADD; RH_FLEX_PRICE_CONGR; TR_TENSOR_TMUL_APPLY; RING_MUL];
    ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY]]);;

let RH_ENVELOPE_MINORANT_RATE_SMUL_LE = prove
 (`!(k:A ring) v (p:flex_price) w r L c TT.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\ c IN ring_carrier k /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> r L (\x. ring_mul k c (TT x)) <=
            rh_exp_bot (rh_scale_bot (inv w) (rh_log_bot (v c))) * r L TT`,
  REPEAT STRIP_TAC THEN
  TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_MAP_MUL THEN
  EXISTS_TAC `\(V:idx->A) x. if x IN tr_tensor_layout_fmt (L:(S)layout)
                             then ring_mul k (c:A) (V x) else ring_0 k` THEN
  ASM_REWRITE_TAC[RH_EXP_BOT_NONNEG] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_MUL];
    ASM_SMT_TAC[RING_ADD_LZERO; RING_0; RING_ADD_LDISTRIB];
    ASM_SMT_TAC[RING_MUL_RZERO];
    X_GEN_TAC `V:idx->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    REWRITE_TAC[GSYM RH_EXP_BOT_ADD; GSYM RH_SCALE_BOT_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    W(MP_TAC o PART_MATCH (rand o rand) RH_FLEX_PRICE_VAL_SMUL o rand o snd) THEN
    ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; RING_MUL];
    ASM_SMT_TAC[]]);;

let RH_ENVELOPE_MINORANT_RATE_SMUL = prove
 (`!(k:A ring) v (p:flex_price) w r L c TT.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\ c IN ring_carrier k /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> r L (\x. ring_mul k c (TT x)) =
            rh_exp_bot (rh_scale_bot (inv w) (rh_log_bot (v c))) * r L TT`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  ASM_CASES_TAC `c = ring_0 (k:A ring)` THENL
   [ASM_SMT_TAC[RH_LOG_BOT_ZERO; RH_SCALE_BOT_BOT; rh_exp_bot; RH_ENVELOPE_MINORANT_RATE_ZERO;
     RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_SMUL_LE THEN
   ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k c IN ring_carrier k /\
                ring_mul k (ring_inv k c) c = ring_1 (k:A ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_MUL_LINV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `p:flex_price`;
                 `w:real`; `r:(S)layout->(idx->A)->real`; `L:(S)layout`;
                 `ring_inv k (c:A)`; `\x. ring_mul k (c:A) ((TT:idx->A) x)`]
         RH_ENVELOPE_MINORANT_RATE_SMUL_LE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(r:(S)layout->(idx->A)->real) L
      (\x. ring_mul k (ring_inv k c) (ring_mul k c ((TT:idx->A) x))) =
    r L TT`
  SUBST1_TAC THENL
   [TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_CONGR THEN
    ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `rh_exp_bot (rh_scale_bot (inv w) (rh_log_bot ((v:A->real) c))) *
    rh_exp_bot (rh_scale_bot (inv w) (rh_log_bot (v (ring_inv k c)))) *
    (r:(S)layout->(idx->A)->real) L (\x. ring_mul k c ((TT:idx->A) x))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; RH_EXP_BOT_NONNEG]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC; GSYM RH_EXP_BOT_ADD; GSYM RH_SCALE_BOT_ADD;
              GSYM RH_LOG_BOT_MUL] THEN
  ASM_SMT_TAC[ABSOLUTE_VALUE_MUL; RH_LOG_BOT_ONE; RH_SCALE_BOT_ZERO; rh_exp_bot;
    REAL_EXP_0]);;

let RH_ENVELOPE_MINORANT_RATE_SUM = prove
 (`!(k:A ring) (p:flex_price) w r L (J:K->bool) TT.
        (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\ FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L ==> TT i x IN ring_carrier k)
        ==> r L (\x. ring_sum k J (\i. TT i x)) <= sum J (\i. r L (TT i))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RH_ENVELOPE_HULL_SUM_LE o rand o snd) THEN
  ASM_SIMP_TAC[RH_ENVELOPE_MINORANT_MONOID; RH_EXP_BOT_NONNEG;
               RH_ENVELOPE_MINORANT_RESTRICT_IN] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN
  AP_TERM_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ENVELOPE_MINORANT_SUM o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[RING_SUM_0]);;

let RH_ENVELOPE_MINORANT_RATE_REL = prove
 (`!(k:A ring) v (p:flex_price) w r L M TT UU.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> UU y IN ring_carrier k) /\
        tr_schanuel_tensor_price_raw_rel k (L,TT) (M,UU)
        ==> r L TT = r M UU`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_rel] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_ISO_ELIM) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:idx->idx` (X_CHOOSE_THEN `e':idx->idx`
      STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `(r:(S)layout->(idx->A)->real) L (\x. (UU:idx->A) ((e:idx->idx) x))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_EQ_IMP_LE];
        TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_PULL THEN
        EXISTS_TAC `w:real` THEN ASM_REWRITE_TAC[]];
      TRANS_TAC REAL_LE_TRANS
       `(r:(S)layout->(idx->A)->real) M (\y. (TT:idx->A) ((e':idx->idx) y))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_EQ_IMP_LE];
        TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_PULL THEN
        EXISTS_TAC `w:real` THEN ASM_REWRITE_TAC[]]];
    ASM_SMT_TAC[RH_ENVELOPE_MINORANT_RATE_ZERO]]);;

let RH_ENVELOPE_MINORANT_CHIP = prove
 (`!(k:A ring) v (p:flex_price) w r L TT.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> r (FST (tr_schanuel_tensor_price_raw_obj k (L,TT)))
              (SND (tr_schanuel_tensor_price_raw_obj k (L,TT))) = r L TT`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_REL_OBJ;
    TR_SCHANUEL_TENSOR_PRICE_RAW_REL_RAW; RH_ENVELOPE_MINORANT_RATE_REL]);;

let RH_ENVELOPE_MINORANT_ULTRA_SUM = prove
 (`!(k:A ring) v (s:K->bool) f.
        nonarchimedean_absolute_value k v /\ FINITE s /\ ~(s = {}) /\
        (!i. i IN s ==> f i IN ring_carrier k)
        ==> ?i. i IN s /\ v (ring_sum k s f) <= v (f i)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; RING_ADD_RZERO;
    nonarchimedean_absolute_value; RING_SUM]);;

let RH_ENVELOPE_MINORANT_ENV_ONE = prove
 (`!(k:A ring) v (p:flex_price) w r.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k))
        ==> r (FST (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)))
              (SND (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A))) = &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_one] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT) THEN
  SPEC_TAC(`tr_schanuel_tensor_price_raw_one (k:A ring):(S)layout#(idx->A)`,
           `y:(S)layout#(idx->A)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`L:(S)layout`; `UU:idx->A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST1_TAC)) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ENVELOPE_MINORANT_CHIP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_1]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ENVELOPE_MINORANT_RATE_LE; RING_1; RH_SCALE_BOT_ZERO; rh_exp_bot; REAL_EXP_0;
      RH_FLEX_PRICE_VAL_ONE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`{TT:idx->A | !x. TT x IN ring_carrier k}`; `\x:idx. ring_0 (k:A ring)`;
                 `\(TT:idx->A) UU x. ring_add k (TT x) (UU x)`;
                 `\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))`;
                 `\x. if x IN {ixunit} then ring_1 (k:A ring) else ring_0 k`]
         RH_ENVELOPE_HULL_GLB) THEN
  REWRITE_TAC[RH_ENVELOPE_MINORANT_MONOID; RH_EXP_BOT_NONNEG] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_0; RING_1]; ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[rh_envelope_offers; IN_ELIM_THM] THEN
  X_GEN_TAC `t:real` THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `y:num->idx->A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `s:num->bool`; `y:num->idx->A`]
         RH_ENVELOPE_MINORANT_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o SYM o REWRITE_RULE[IN_SING] o C AP_THM `ixunit`) THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `s:num->bool`;
                 `\i:num. (y:num->idx->A) i ixunit`]
         RH_ENVELOPE_MINORANT_ULTRA_SUM) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES; RH_FLEX_PRICE_ULTRA]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  TRANS_TAC REAL_LE_TRANS `rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L
    ((y:num->idx->A) i)))` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `rh_exp_bot (rh_scale_bot (inv w) (SOME(&0)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RH_SCALE_BOT_ZERO; rh_exp_bot; REAL_EXP_0; REAL_LE_REFL]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_SOFT_PHI_LE] THEN
    ASM_SMT_TAC[RH_BOT_LE_TRANS; RH_LOG_BOT_ONE; RH_LOG_BOT_MONO; RH_FLEX_PRICE_ENTRY_LE_VAL];
    ASM_SMT_TAC[SUM_DELETE; SUM_POS_LE; RH_EXP_BOT_NONNEG]]);;

let RH_ENVELOPE_MINORANT_ENV_BOUND = prove
 (`!(k:A ring) v (p:flex_price) w r x t.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        x IN tr_schanuel_tensor_price_obj k /\
        t IN tr_schanuel_tensor_price_obj k
        ==> r (FST (tr_schanuel_tensor_price_obj_mul k x t))
              (SND (tr_schanuel_tensor_price_obj_mul k x t)) <=
            rh_exp_bot (rh_scale_bot (inv w) (p (FST x) (SND x))) *
            r (FST t) (SND t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP
    (ASSUME `(x:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`)) THEN
  MP_TAC(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP
    (ASSUME `(t:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`)) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_mul; tr_schanuel_tensor_price_raw_prod] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ENVELOPE_MINORANT_CHIP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD; TR_TENSOR_TMUL_APPLY;
      TR_BASIC_IXPAIR; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RH_ENVELOPE_MINORANT_RATE_TMUL]);;

let RH_ENVELOPE_MINORANT_ITER = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) n.
        x IN tr_schanuel_tensor_price_obj k
        ==> ITER n (tr_schanuel_tensor_price_obj_mul k x)
                   (tr_schanuel_tensor_price_obj_one k) =
            tr_schanuel_tensor_price_obj_pow k x n`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SMT_TAC[ITER; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN]);;

let RH_ENVELOPE_MINORANT_EXTRACT = prove
 (`!(k:A ring) v (p:flex_price) w r L TT.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> ?q. rh_envelope_orbit_cone (tr_schanuel_tensor_price_obj k)
                  (tr_schanuel_tensor_price_obj_mul k)
                  (\x. r (FST x) (SND x)) q /\
                q (tr_schanuel_tensor_price_obj_one k) = &1 /\
                (!y z. y IN tr_schanuel_tensor_price_obj k /\
                       z IN tr_schanuel_tensor_price_obj k
                       ==> q (tr_schanuel_tensor_price_obj_mul k y z) =
                           q y * q z) /\
                !b. q (tr_schanuel_tensor_price_raw_obj k (L,TT)) < b
                    ==> ?N. !n. N <= n
                            ==> r (tr_tensor_layout_pow L n)
                                  (tr_tensor_tpow k TT n) < b pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw (k:A ring) ((L:(S)layout),(TT:idx->A))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`tr_schanuel_tensor_price_obj (k:A ring):(S)layout#(idx->A)->bool`;
    `tr_schanuel_tensor_price_obj_mul (k:A ring):(S)layout#(idx->A)->
       (S)layout#(idx->A)->(S)layout#(idx->A)`;
    `tr_schanuel_tensor_price_obj_one (k:A ring):(S)layout#(idx->A)`;
    `\x:(S)layout#(idx->A). (r:(S)layout->(idx->A)->real) (FST x) (SND x)`;
    `tr_schanuel_tensor_price_raw_obj (k:A ring) ((L:(S)layout),(TT:idx->A))`]
   RH_ENVELOPE_ORBIT_CONE_EXTRACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
      MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN (ASSUME `tr_schanuel_tensor_price_raw (k:A ring)
      ((L:(S)layout),(TT:idx->A))`)] THEN
    REPEAT CONJ_TAC THENL
     [SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC];
      SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM];
      SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID];
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_raw;
        RH_ENVELOPE_MINORANT_RATE_NONNEG];
      MP_TAC(SPEC_ALL RH_ENVELOPE_MINORANT_ENV_ONE) THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:(S)layout#(idx->A)` THEN DISCH_TAC THEN
      EXISTS_TAC `rh_exp_bot (rh_scale_bot (inv w)
                    ((p:flex_price)
                       (FST (y:(S)layout#(idx->A))) (SND y)))` THEN
      ASM_SMT_TAC[RH_ENVELOPE_MINORANT_ENV_BOUND]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:(S)layout#(idx->A)->real` THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `b:real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> (p ==> q) ==> (p ==> r)`) THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a < c ==> b < c`) THEN
  SIMP_TAC[RH_ENVELOPE_MINORANT_ITER; MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN (ASSUME
    `tr_schanuel_tensor_price_raw (k:A ring) ((L:(S)layout),(TT:idx->A))`);
    GSYM(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ (ASSUME `tr_schanuel_tensor_price_raw (k:A
    ring) ((L:(S)layout),(TT:idx->A))`)); tr_schanuel_tensor_price_raw_power;
    tr_schanuel_tensor_price_raw_pi; GSYM tr_tensor_layout_pow; GSYM tr_tensor_tpow] THEN
  TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_CHIP THEN EXISTS_TAC `w:real` THEN
  ASM_SIMP_TAC[tr_tensor_tpow; TR_TENSOR_TPI_APPLY; RING_PRODUCT]);;

let RH_ENVELOPE_MINORANT_ENV_MUL_CHIP = prove
 (`!(k:A ring) v (p:flex_price) w r L TT t.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        t IN tr_schanuel_tensor_price_obj k
        ==> r (FST (tr_schanuel_tensor_price_obj_mul k
                      (tr_schanuel_tensor_price_raw_obj k (L,TT)) t))
              (SND (tr_schanuel_tensor_price_obj_mul k
                      (tr_schanuel_tensor_price_raw_obj k (L,TT)) t)) =
            r (tr_tensor_layout_prod L (FST t)) (tr_tensor_tmul k TT (SND t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP
    (ASSUME `(t:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [SYM th])) THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw (k:A ring) ((L:(S)layout),(TT:idx->A))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  REWRITE_TAC[GSYM(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ (CONJ (ASSUME
    `tr_schanuel_tensor_price_raw (k:A ring) ((L:(S)layout),(TT:idx->A))`) (ASSUME
    `tr_schanuel_tensor_price_raw (k:A ring) (t:(S)layout#(idx->A))`)));
    tr_schanuel_tensor_price_raw_prod] THEN
  TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_CHIP THEN EXISTS_TAC `w:real` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw]) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD; TR_TENSOR_TMUL_APPLY;
    TR_BASIC_IXPAIR; RING_MUL]);;

let RH_ENVELOPE_MINORANT_ENV_NONNEG = prove
 (`!(k:A ring) (p:flex_price) w r x.
        (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\ x IN tr_schanuel_tensor_price_obj k
        ==> &0 <= r (FST x) (SND x)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_raw;
    RH_ENVELOPE_MINORANT_RATE_NONNEG]);;

let RH_ENVELOPE_MINORANT_Q_NONNEG = prove
 (`!(k:A ring) (p:flex_price) w r q x.
        (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\ rh_envelope_orbit_cone (tr_schanuel_tensor_price_obj k) (tr_schanuel_tensor_price_obj_mul k) (\x:(S)layout#(idx->A). (r:(S)layout->(idx->A)->real) (FST x) (SND x)) (q:(S)layout#(idx->A)->real) /\ x IN tr_schanuel_tensor_price_obj k
        ==> &0 <= q x`,
  ASM_SMT_TAC[RH_ENVELOPE_ORBIT_CONE_NONNEG; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN;
    RH_ENVELOPE_MINORANT_ENV_NONNEG]);;

let RH_ENVELOPE_MINORANT_Q_UPPER = prove
 (`!(k:A ring) v (p:flex_price) w r q L TT.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\ rh_envelope_orbit_cone (tr_schanuel_tensor_price_obj k) (tr_schanuel_tensor_price_obj_mul k) (\x:(S)layout#(idx->A). (r:(S)layout->(idx->A)->real) (FST x) (SND x)) (q:(S)layout#(idx->A)->real) /\ q (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)) = &1 /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> q (tr_schanuel_tensor_price_raw_obj k (L,TT)) <=
            rh_exp_bot (rh_scale_bot (inv w) (p L TT))`,
  REPEAT STRIP_TAC THEN TR_ASM_MATCH_MP_TAC RH_ENVELOPE_ORBIT_CONE_BOUND THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_one (k:A ring):(S)layout#(idx->A)` THEN
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; ASSUME `q (tr_schanuel_tensor_price_obj_one
    k:(S)layout#(idx->A)) = &1`; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  X_GEN_TAC `t:(S)layout#(idx->A)` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL RH_ENVELOPE_MINORANT_ENV_MUL_CHIP) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_raw;
    RH_ENVELOPE_MINORANT_RATE_TMUL]);;

let RH_ENVELOPE_MINORANT_Q_TMUL = prove
 (`!(k:A ring) (q:(S)layout#(idx->A)->real) L M TT UU.
        (!y z. y IN tr_schanuel_tensor_price_obj k /\ z IN tr_schanuel_tensor_price_obj k ==> q (tr_schanuel_tensor_price_obj_mul k y z) = (q:(S)layout#(idx->A)->real) y * q z) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> UU y IN ring_carrier k)
        ==> q (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_prod L M,tr_tensor_tmul k TT UU)) =
            q (tr_schanuel_tensor_price_raw_obj k (L,TT)) *
            q (tr_schanuel_tensor_price_raw_obj k (M,UU))`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
    tr_schanuel_tensor_price_raw_prod; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN]);;

let RH_ENVELOPE_MINORANT_Q_EQ_ZERO = prove
 (`!(k:A ring) v (p:flex_price) w r q L TT.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\ rh_envelope_orbit_cone (tr_schanuel_tensor_price_obj k) (tr_schanuel_tensor_price_obj_mul k) (\x:(S)layout#(idx->A). (r:(S)layout->(idx->A)->real) (FST x) (SND x)) (q:(S)layout#(idx->A)->real) /\ q (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)) = &1 /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> (q (tr_schanuel_tensor_price_raw_obj k (L,TT)) = &0 <=>
             !x. x IN tr_tensor_layout_fmt L ==> TT x = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(TT:idx->A)) IN
                tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_ENVELOPE_MINORANT_Q_UPPER; RH_FLEX_PRICE_VAL_EQ_BOT;
      RH_SCALE_BOT_BOT; rh_exp_bot; RH_ENVELOPE_MINORANT_Q_NONNEG]] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(TT:idx->A) (x0:idx) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_exp_bot (rh_scale_bot (inv w) (rh_log_bot ((v:A->real) ((TT:idx->A) (x0:idx))))) *
    q (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)) <=
    &1 * q (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(TT:idx->A)))`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_EXP_BOT_POS; RH_SCALE_BOT_EQ_BOT; RH_LOG_BOT_EQ_BOT; ABSOLUTE_VALUE_EQ_0]] THEN
  TR_ASM_MATCH_MP_TAC RH_ENVELOPE_ORBIT_CONE_COEFF_LE THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
              ASSUME `tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(TT:idx->A)) IN
                      tr_schanuel_tensor_price_obj k`] THEN
  X_GEN_TAC `t:(S)layout#(idx->A)` THEN DISCH_TAC THEN
  SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
           ASSUME `(t:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`] THEN
  MP_TAC(SPEC_ALL RH_ENVELOPE_MINORANT_ENV_MUL_CHIP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP
    (ASSUME `(t:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`)) THEN
  SPEC_TAC(`t:(S)layout#(idx->A)`,`t:(S)layout#(idx->A)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; tr_schanuel_tensor_price_raw] THEN
  MAP_EVERY X_GEN_TAC [`M:(S)layout`; `UU:idx->A`] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_MUL_LID] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RH_ENVELOPE_MINORANT_RATE_SMUL o lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC REAL_LE_TRANS `(r:(S)layout->(idx->A)->real) M (\y. tr_tensor_tmul k (TT:idx->A)
    (UU:idx->A) (ixpair (x0:idx) y))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_EQ_IMP_LE; TR_TENSOR_TMUL_APPLY];
    TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_PULL THEN
    EXISTS_TAC `w:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`M:(S)layout`; `L:(S)layout`; `M:(S)layout`;
                     `\y:idx. (x0:idx)`; `\y:idx. y`]
             TR_TENSOR_LAYOUT_LOCAL_PROD) THEN
      REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_CONST; TR_TENSOR_LAYOUT_LOCAL_ID];
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD; TR_TENSOR_TMUL_APPLY;
        TR_BASIC_IXPAIR; RING_MUL]]]);;

let RH_ENVELOPE_MINORANT_Q_SMUL = prove
 (`!(k:A ring) v (p:flex_price) w r q L c TT.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\ rh_envelope_orbit_cone (tr_schanuel_tensor_price_obj k) (tr_schanuel_tensor_price_obj_mul k) (\x:(S)layout#(idx->A). (r:(S)layout->(idx->A)->real) (FST x) (SND x)) (q:(S)layout#(idx->A)->real) /\
        c IN ring_carrier k /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> q (tr_schanuel_tensor_price_raw_obj k (L,(\x. ring_mul k c (TT x)))) =
            rh_exp_bot (rh_scale_bot (inv w) (rh_log_bot (v c))) *
            q (tr_schanuel_tensor_price_raw_obj k (L,TT))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN tr_schanuel_tensor_price_obj k
        ==> (r:(S)layout->(idx->A)->real)
              (FST (tr_schanuel_tensor_price_obj_mul k
                     (tr_schanuel_tensor_price_raw_obj k
                        ((L:(S)layout),(\x. ring_mul k c ((TT:idx->A) x)))) t))
              (SND (tr_schanuel_tensor_price_obj_mul k
                     (tr_schanuel_tensor_price_raw_obj k
                        (L,(\x. ring_mul k c (TT x)))) t)) =
            rh_exp_bot (rh_scale_bot (inv w) (rh_log_bot ((v:A->real) c))) *
            r (FST (tr_schanuel_tensor_price_obj_mul k
                     (tr_schanuel_tensor_price_raw_obj k (L,TT)) t))
              (SND (tr_schanuel_tensor_price_obj_mul k
                     (tr_schanuel_tensor_price_raw_obj k (L,TT)) t))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:(S)layout#(idx->A)` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_ENVELOPE_MINORANT_ENV_MUL_CHIP o lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPEC_ALL RH_ENVELOPE_MINORANT_ENV_MUL_CHIP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP
      (ASSUME `(t:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`)) THEN
    SPEC_TAC(`t:(S)layout#(idx->A)`,`t:(S)layout#(idx->A)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; tr_schanuel_tensor_price_raw] THEN
    MAP_EVERY X_GEN_TAC [`M:(S)layout`; `UU:idx->A`] THEN STRIP_TAC THEN
    ASSUME_TAC(ISPECL [`L:(S)layout`; `M:(S)layout`]
      RH_ENVELOPE_MINORANT_FMT_PROD) THEN
    TRANS_TAC EQ_TRANS
     `(r:(S)layout->(idx->A)->real) (tr_tensor_layout_prod L M)
        (\q. ring_mul k (c:A) (tr_tensor_tmul k (TT:idx->A) (UU:idx->A) q))` THEN
    CONJ_TAC THENL
     [TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_CONGR THEN
      ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL_ASSOC];
      TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_SMUL THEN
      ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ENVELOPE_ORBIT_CONE_LE_MUL; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
     tr_schanuel_tensor_price_raw; RING_MUL];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[RH_ENVELOPE_ORBIT_CONE_COEFF_LE; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      tr_schanuel_tensor_price_raw; RING_MUL]]);;

let RH_ENVELOPE_MINORANT_Q_SUM = prove
 (`!(k:A ring) v (p:flex_price) w r q L (J:K->bool) TT.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\ rh_envelope_orbit_cone (tr_schanuel_tensor_price_obj k) (tr_schanuel_tensor_price_obj_mul k) (\x:(S)layout#(idx->A). (r:(S)layout->(idx->A)->real) (FST x) (SND x)) (q:(S)layout#(idx->A)->real) /\ FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L ==> TT i x IN ring_carrier k)
        ==> q (tr_schanuel_tensor_price_raw_obj k
                 (L,(\x. ring_sum k J (\i. TT i x)))) <=
            sum J (\i. q (tr_schanuel_tensor_price_raw_obj k (L,TT i)))`,
  REPEAT STRIP_TAC THEN
  TR_ASM_MATCH_MP_TAC RH_ENVELOPE_ORBIT_CONE_LE_SUM THEN
  REWRITE_TAC[ASSUME `FINITE (J:K->bool)`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; RING_SUM];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw];
    ALL_TAC] THEN
  X_GEN_TAC `t:(S)layout#(idx->A)` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ENVELOPE_MINORANT_ENV_MUL_CHIP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN J
        ==> (r:(S)layout->(idx->A)->real)
              (FST (tr_schanuel_tensor_price_obj_mul k
                     (tr_schanuel_tensor_price_raw_obj k
                        ((L:(S)layout),(TT:K->idx->A) i)) t))
              (SND (tr_schanuel_tensor_price_obj_mul k
                     (tr_schanuel_tensor_price_raw_obj k (L,TT i)) t)) =
            r (tr_tensor_layout_prod L (FST t))
              (tr_tensor_tmul k (TT i) (SND (t:(S)layout#(idx->A))))`
  (SUBST1_TAC o MATCH_MP SUM_EQ) THENL
   [ASM_SMT_TAC[RH_ENVELOPE_MINORANT_ENV_MUL_CHIP]; ALL_TAC] THEN
  MP_TAC(MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP
    (ASSUME `(t:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`)) THEN
  SPEC_TAC(`t:(S)layout#(idx->A)`,`t:(S)layout#(idx->A)`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; tr_schanuel_tensor_price_raw] THEN
  MAP_EVERY X_GEN_TAC [`M:(S)layout`; `UU:idx->A`] THEN STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`L:(S)layout`; `M:(S)layout`]
    RH_ENVELOPE_MINORANT_FMT_PROD) THEN
  TRANS_TAC REAL_LE_TRANS
   `(r:(S)layout->(idx->A)->real) (tr_tensor_layout_prod L M)
      (\q. ring_sum k J (\i. tr_tensor_tmul k ((TT:K->idx->A) i) (UU:idx->A) q))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_EQ_IMP_LE; TR_TENSOR_TMUL_APPLY; RING_SUM_RMUL];
    MP_TAC(ISPECL [`k:A ring`; `p:flex_price`; `w:real`; `r:(S)layout->(idx->A)->real`;
                   `tr_tensor_layout_prod (L:(S)layout) M`; `J:K->bool`;
                   `\i. tr_tensor_tmul k ((TT:K->idx->A) i) (UU:idx->A)`]
           RH_ENVELOPE_MINORANT_RATE_SUM) THEN
    ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL]]);;

let RH_ENVELOPE_MINORANT_MUL_RCOMM = prove
 (`!(k:A ring) a b c.
        a IN ring_carrier k /\ b IN ring_carrier k /\ c IN ring_carrier k
        ==> ring_mul k (ring_mul k a b) c = ring_mul k (ring_mul k a c) b`,
  ASM_SMT_TAC[RING_MUL_ASSOC; RING_MUL_SYM]);;

let RH_ENVELOPE_MINORANT_RATE_KERNEL = prove
 (`!(k:A ring) v (p:flex_price) w r L M N TT UU V f.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!z. z IN tr_tensor_layout_fmt N ==> V z IN ring_carrier k) /\
        tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt M
               ==> v (f (ixpair x y)) <= &1) /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> UU y = ring_sum k (tr_tensor_layout_fmt L)
                          (\x. ring_mul k (TT x) (f (ixpair x y))))
        ==> r (tr_tensor_layout_prod M N) (tr_tensor_tmul k UU V) <=
            r (tr_tensor_layout_prod L N) (tr_tensor_tmul k TT V)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
   (ONCE_REWRITE_RULE[IMP_CONJ] RH_PRICE_DEFS_KERNEL_CARRIER)) THEN
  ASSUME_TAC(ISPECL [`M:(S)layout`; `N:(S)layout`]
    RH_ENVELOPE_MINORANT_FMT_PROD) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_RATE_MAP_MUL THEN EXISTS_TAC
   `\(A0:idx->A) q.
      if q IN tr_tensor_layout_fmt (tr_tensor_layout_prod (M:(S)layout) N)
      then ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
             (\x. ring_mul k (A0 (ixpair x (ixsnd q)))
                             ((f:idx->A) (ixpair x (ixfst q))))
      else ring_0 k` THEN
  REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM; RING_0];
    ASM_SMT_TAC[RING_ADD_LZERO; RING_0; RING_SUM_ADD;
      TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_SUM_EQ; RING_ADD_RDISTRIB];
    ASM_SMT_TAC[RING_SUM_EQ_0; RING_MUL_LZERO];
    X_GEN_TAC `A0:idx->A` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_LID; RH_SOFT_PHI_LE] THEN
    MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT THEN MAP_EVERY EXISTS_TAC [`k:A ring`;
      `v:A->real`; `L:(S)layout`; `\t. ixpair (ixsnd t) (ixsnd (ixfst t))`;
      `\t. (f:idx->A) (ixpair (ixsnd t) (ixfst (ixfst t)))`] THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND] THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
      EXISTS_TAC `tr_tensor_layout_prod (M:(S)layout) N` THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND; TR_TENSOR_LAYOUT_LOCAL_FST];
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THEN
      EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) M` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_PROD THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND] THEN
      MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
      EXISTS_TAC `tr_tensor_layout_prod (M:(S)layout) N` THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST];
      ASM_SMT_TAC[];
      X_GEN_TAC `q:idx` THEN DISCH_TAC THEN ASM_REWRITE_TAC[TR_BASIC_IXPAIR]];
    FIRST_ASSUM ACCEPT_TAC ORELSE
    (ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY;
       RING_MUL]);
    ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY; RING_SUM_EQ; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD; RH_ENVELOPE_MINORANT_MUL_RCOMM; RING_SUM_RMUL;
      TR_TENSOR_LAYOUT_FINITE; RING_MUL]]);;

let RH_ENVELOPE_MINORANT_Q_MONO = prove
 (`!(k:A ring) v (p:flex_price) w r q L M TT UU f.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\ rh_envelope_orbit_cone (tr_schanuel_tensor_price_obj k) (tr_schanuel_tensor_price_obj_mul k) (\x:(S)layout#(idx->A). (r:(S)layout->(idx->A)->real) (FST x) (SND x)) (q:(S)layout#(idx->A)->real) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt M
               ==> v (f (ixpair x y)) <= &1) /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> UU y = ring_sum k (tr_tensor_layout_fmt L)
                          (\x. ring_mul k (TT x) (f (ixpair x y))))
        ==> q (tr_schanuel_tensor_price_raw_obj k (M,UU)) <=
            q (tr_schanuel_tensor_price_raw_obj k (L,TT))`,
  REPEAT STRIP_TAC THEN
  TR_ASM_MATCH_MP_TAC RH_ENVELOPE_ORBIT_CONE_LE THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw; RING_SUM];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw];
    ALL_TAC] THEN
  X_GEN_TAC `t:(S)layout#(idx->A)` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ENVELOPE_MINORANT_ENV_MUL_CHIP o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC_ALL RH_ENVELOPE_MINORANT_ENV_MUL_CHIP) THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_REP; tr_schanuel_tensor_price_raw;
    RH_ENVELOPE_MINORANT_RATE_KERNEL]);;

let RH_ENVELOPE_MINORANT_EW_LT = prove
 (`!w x y. &0 < w
           ==> (rh_exp_bot (rh_scale_bot (inv w) x) <
                rh_exp_bot (rh_scale_bot (inv w) y) <=> rh_bot_lt x y)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_NOT_LE; RH_SOFT_PHI_LE; RH_BOT_NOT_LE]);;

let RH_ENVELOPE_MINORANT_EW_SCALE_LOG = prove
 (`!w a. &0 < w /\ &0 <= a
         ==> rh_exp_bot (rh_scale_bot (inv w) (rh_scale_bot w (rh_log_bot a))) = a`,
  ASM_SMT_TAC[RH_SCALE_BOT_SCALE_BOT; REAL_MUL_LINV; RH_SCALE_BOT_ONE;
    RH_EXP_BOT_LOG_BOT]);;

let RH_ENVELOPE_MINORANT_SCALE_LOG_EW = prove
 (`!w x. &0 < w
         ==> rh_scale_bot w (rh_log_bot (rh_exp_bot (rh_scale_bot (inv w) x))) = x`,
  ASM_SMT_TAC[RH_LOG_BOT_EXP_BOT; RH_SCALE_BOT_SCALE_BOT; REAL_MUL_RINV; RH_SCALE_BOT_ONE]);;

let RH_ENVELOPE_MINORANT_OFFER = prove
 (`!(k:A ring) v (p:flex_price) w r L TT B.
        rh_flex_price k v p /\ &0 < w /\ (!(L:(S)layout) (TT:idx->A). r L TT = rh_envelope_hull ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),(\(TT:idx->A) UU x. ring_add k (TT x) (UU x))) (\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))) (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        r L TT < B
        ==> ?(J:idx->bool) U.
              FINITE J /\
              (!i x. i IN J ==> U i x IN ring_carrier k) /\
              (!x. x IN tr_tensor_layout_fmt L
                   ==> ring_sum k J (\i. U i x) = TT x) /\
              sum J (\i. rh_exp_bot (rh_scale_bot (inv w) (p L (U i)))) < B`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(r:(S)layout->(idx->A)->real) L TT < B` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{TT:idx->A | !x. TT x IN ring_carrier k}`; `\x:idx. ring_0 (k:A ring)`;
                 `\(TT:idx->A) UU x. ring_add k (TT x) (UU x)`;
                 `\UU. rh_exp_bot (rh_scale_bot (inv w) ((p:flex_price) L UU))`;
                 `\x. if x IN tr_tensor_layout_fmt (L:(S)layout) then (TT:idx->A) x
                      else ring_0 k`] RH_ENVELOPE_HULL_GLB) THEN
  ASM_SIMP_TAC[RH_ENVELOPE_MINORANT_MONOID; RH_EXP_BOT_NONNEG;
               RH_ENVELOPE_MINORANT_RESTRICT_IN] THEN
  DISCH_THEN(MP_TAC o SPEC `B:real` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[GSYM REAL_NOT_LT; NOT_FORALL_THM; NOT_IMP; rh_envelope_offers; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num->bool` (X_CHOOSE_THEN `y:num->idx->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`; `s:num->bool`; `y:num->idx->A`]
         RH_ENVELOPE_MINORANT_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `N = CARD(s:num->bool)` THEN
  MP_TAC(ISPEC `s:num->bool` RH_FLEX_PRICE_DIRECT_ENUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`ixnums N`; `\i:idx. (y:num->idx->A) (e i)`] THEN
  REWRITE_TAC[TR_BASIC_FINITE_IXNUMS] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `(e:idx->num) i IN s` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ASM_SIMP_TAC[]];
    ASM_SMT_TAC[RING_SUM_IMAGE; o_DEF];
    ASM_SMT_TAC[SUM_IMAGE; o_DEF]]);;

let RH_ENVELOPE_EXISTS_MINORANT = prove
 (`!(k:A ring) v (p:flex_price) w L TT.
        rh_flex_price k v p /\ &0 < w /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> ?m. rh_flex_price k v m /\
                (!M U. (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k)
                       ==> rh_bot_le (m M U) (p M U)) /\
                (!(J:idx->bool) M U.
                    FINITE J /\
                    (!i y. i IN J /\ y IN tr_tensor_layout_fmt M
                           ==> U i y IN ring_carrier k)
                    ==> rh_bot_le (m M (\y. ring_sum k J (\i. U i y)))
                                  (rh_soft J w (\i. m M (U i)))) /\
                (!b. rh_bot_lt (m L TT) (SOME b)
                     ==> ?N. !n. N <= n
                         ==> ?(J:idx->bool) U.
                               FINITE J /\
                               (!i x. i IN J /\
                                      x IN tr_tensor_layout_fmt
                                             (tr_tensor_layout_pow L n)
                                      ==> U i x IN ring_carrier k) /\
                               (!x. x IN tr_tensor_layout_fmt
                                           (tr_tensor_layout_pow L n)
                                    ==> ring_sum k J (\i. U i x) =
                                        tr_tensor_tpow k TT n x) /\
                               rh_bot_lt
                                 (rh_soft J w
                                    (\i. p (tr_tensor_layout_pow L n) (U i)))
                                 (SOME(&n * b)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  MP_TAC(ISPEC
   `\(L:(S)layout) (TT:idx->A).
       rh_envelope_hull
        ({TT:idx->A | !x. TT x IN ring_carrier k},(\x:idx. ring_0 k),
         (\(TT:idx->A) UU x. ring_add k (TT x) (UU x)))
        (\UU. rh_exp_bot (rh_scale_bot (inv w)
                ((p:flex_price) L UU)))
        (\x. if x IN tr_tensor_layout_fmt L then TT x else ring_0 k)`
   (MESON[] `!f:X->Y->Z. ?r. !L TT. r L TT = f L TT`)) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `r:(S)layout->(idx->A)->real`) THEN
  MP_TAC(SPEC_ALL RH_ENVELOPE_MINORANT_EXTRACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:(S)layout#(idx->A)->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "grow"))))) THEN
  SUBGOAL_THEN
   `!(M:(S)layout) (U:idx->A).
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k)
        ==> tr_schanuel_tensor_price_raw_obj k (M,U) IN
            tr_schanuel_tensor_price_obj k /\
            &0 <= q (tr_schanuel_tensor_price_raw_obj k (M,U))`
  (LABEL_TAC "chipin") THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw;
     RH_ENVELOPE_MINORANT_Q_NONNEG];
    ALL_TAC] THEN
  EXISTS_TAC
   `\(M:(S)layout) (U:idx->A).
      rh_scale_bot w (rh_log_bot ((q:(S)layout#(idx->A)->real)
        (tr_schanuel_tensor_price_raw_obj k (M,U))))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_flex_price] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SIMP_TAC[RH_FLEX_PRICE_ULTRA];
      MAP_EVERY X_GEN_TAC [`M:(S)layout`; `U:idx->A`] THEN DISCH_TAC THEN
      REWRITE_TAC[RH_SCALE_BOT_EQ_BOT; RH_LOG_BOT_EQ_BOT] THEN
      TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_Q_EQ_ZERO THEN
      MAP_EVERY EXISTS_TAC [`w:real`; `r:(S)layout->(idx->A)->real`] THEN
      ASM_REWRITE_TAC[];
      ASM_SMT_TAC[RH_SCALE_BOT_ADD; RH_LOG_BOT_MUL; RH_ENVELOPE_MINORANT_Q_TMUL];
      MAP_EVERY X_GEN_TAC [`M:(S)layout`; `c:A`; `U:idx->A`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `p:flex_price`; `w:real`;
                     `r:(S)layout->(idx->A)->real`;
                     `q:(S)layout#(idx->A)->real`; `M:(S)layout`; `c:A`;
                     `U:idx->A`] RH_ENVELOPE_MINORANT_Q_SMUL) THEN
      ASM_SIMP_TAC[RH_LOG_BOT_MUL; RH_SCALE_BOT_ADD; RH_ENVELOPE_MINORANT_SCALE_LOG_EW];
      MAP_EVERY X_GEN_TAC [`M:(S)layout`; `N:(S)layout`; `U:idx->A`;
                           `V:idx->A`; `f:idx->A`] THEN STRIP_TAC THEN
      MATCH_MP_TAC RH_SCALE_BOT_MONO THEN
      REWRITE_TAC[MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < w`)] THEN
      MATCH_MP_TAC RH_LOG_BOT_MONO THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_SUM];
        TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_Q_MONO THEN
        MAP_EVERY EXISTS_TAC [`w:real`; `r:(S)layout->(idx->A)->real`; `f:idx->A`] THEN
        ASM_REWRITE_TAC[]]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP RH_ENVELOPE_MINORANT_SCALE_LOG_EW
       (ASSUME `&0 < w`))] THEN
    MATCH_MP_TAC RH_SCALE_BOT_MONO THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC RH_LOG_BOT_MONO THEN
    ASM_SIMP_TAC[] THEN
    TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_Q_UPPER THEN
    EXISTS_TAC `r:(S)layout->(idx->A)->real` THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM RH_SOFT_PHI_LE; RH_EXP_BOT_SOFT; REAL_LT_IMP_NZ;
      RH_ENVELOPE_MINORANT_EW_SCALE_LOG; RING_SUM] THEN
    SUBGOAL_THEN
     `!i. i IN J
          ==> rh_exp_bot (rh_scale_bot (inv w) (rh_scale_bot w
                (rh_log_bot ((q:(S)layout#(idx->A)->real)
                   (tr_schanuel_tensor_price_raw_obj k
                      ((M:(S)layout),(U:idx->idx->A) i)))))) =
              q (tr_schanuel_tensor_price_raw_obj k (M,U i))`
    (SUBST1_TAC o MATCH_MP SUM_EQ) THENL
     [ASM_SMT_TAC[RH_ENVELOPE_MINORANT_EW_SCALE_LOG]; ALL_TAC] THEN
    TR_ASM_MATCH_MP_TAC RH_ENVELOPE_MINORANT_Q_SUM THEN
    MAP_EVERY EXISTS_TAC [`w:real`; `r:(S)layout->(idx->A)->real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  USE_THEN "grow" (MP_TAC o SPEC `exp(inv w * b)`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ENVELOPE_MINORANT_EW_LT; RH_SCALE_BOT_COE; rh_exp_bot;
     RH_ENVELOPE_MINORANT_EW_SCALE_LOG];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC(TAUT `(p ==> q ==> r) ==> (p ==> q) ==> (p ==> r)`) THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `p:flex_price`; `w:real`; `r:(S)layout->(idx->A)->real`;
                 `tr_tensor_layout_pow (L:(S)layout) n`;
                 `tr_tensor_tpow k (TT:idx->A) n`;
                 `exp(inv w * b) pow n`] RH_ENVELOPE_MINORANT_OFFER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_tpow; TR_TENSOR_TPI_APPLY; RING_PRODUCT]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `J:idx->bool` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `U:idx->idx->A` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GSYM RH_ENVELOPE_MINORANT_EW_LT] THEN
  ASM_SMT_TAC[RH_EXP_BOT_SOFT; RH_SCALE_BOT_COE; rh_exp_bot; REAL_EXP_N]);;
