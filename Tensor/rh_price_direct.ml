(* ========================================================================= *)
(* Sharp sum laws for flexible prices from shared labels. A crude sum bound  *)
(* on the sites of s (a sum costs at most the largest price plus c times the *)
(* log of the number of terms) and an upper bound w log |J| for the shared   *)
(* labels give the soft sum inequality at width w                            *)
(* (RH_FLEX_PRICE_CRUDE_FOLD_OF_SHARED); conversely a lower bound for the    *)
(* shared labels gives the lower bound by the soft maximum for direct sums   *)
(* of blocks (RH_FLEX_PRICE_LE_BLOCK_OF_SHARED). The proofs pass to tensor   *)
(* powers and group words by type (letter counts).                           *)
(*                                                                           *)
(*   rh_flex_price_crude k P s       the crude sum bound on the sites of s   *)
(*   rh_flex_price_fold k P s w      the soft sum inequality at width w      *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml and                      *)
(* Tensor/rh_price_block_restrictions.ml).                                   *)
(* - The price is its value function P (rh_flex_price k v P is a hypothesis  *)
(*   of the theorems, not part of rh_flex_price_crude and                    *)
(*   rh_flex_price_fold, which are predicates of P); the field is a ring     *)
(*   k:A ring; the set of sites is s:S->bool (FINITE, and nonempty, where    *)
(*   used).                                                                  *)
(* - In the definitions the summands are indexed by a FINITE set J of idx,   *)
(*   as for rh_price; RH_FLEX_PRICE_CRUDE and RH_FLEX_PRICE_FOLD restate     *)
(*   them for J of any type. The summands TT i take values in ring_carrier k *)
(*   on the format; sums are pointwise ring sums; the number of terms is     *)
(*   CARD J, and its logarithm (J may be empty) is lib_rlog of               *)
(*   Tensor/lib_real_log.ml (0 at 0); for the nonempty alphabets of the      *)
(*   shared labels it is log.                                                *)
(* - The shared label hypotheses: the alphabet is a FINITE nonempty set Ja   *)
(*   of idx, the shared label is tr_tensor_layout_shared s (\a. a) Ja and    *)
(*   its tensor is tr_tensor_shared k s (as in                               *)
(*   Tensor/rh_price_block_restrictions.ml).                                 *)
(* - RH_FLEX_PRICE_LE_BLOCK_OF_SHARED: the blocks are rh_is_block k s L J TT *)
(*   for a FINITE set J of any type.                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/rh_price_defs.ml";;
needs "Tensor/rh_price_block_restrictions.ml";;
needs "Tensor/rh_price_soft.ml";;
needs "Tensor/rh_price_view_api.ml";;
needs "Tensor/tr_tensor_flat_profile.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Crude and sharp sum laws.                                                 *)
(* ------------------------------------------------------------------------- *)

let rh_flex_price_crude = new_definition
 `rh_flex_price_crude (k:A ring) (P:flex_price)
                      (s:S->bool) <=>
    ?c. &0 <= c /\
        !(J:idx->bool) L TT b.
          FINITE J /\ tr_tensor_layout_supp L SUBSET s /\
          (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
                 ==> TT i x IN ring_carrier k) /\
          (!i. i IN J ==> rh_bot_le (P L (TT i)) b)
          ==> rh_bot_le (P L (\x. ring_sum k J (\i. TT i x)))
                        (rh_bot_add b (SOME(c * lib_rlog(&(CARD J)))))`;;

let rh_flex_price_fold = new_definition
 `rh_flex_price_fold (k:A ring) (P:flex_price)
                     (s:S->bool) (w:real) <=>
    !(J:idx->bool) L TT.
      FINITE J /\ tr_tensor_layout_supp L SUBSET s /\
      (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
             ==> TT i x IN ring_carrier k)
      ==> rh_bot_le (P L (\x. ring_sum k J (\i. TT i x)))
                    (rh_soft J w (\i. P L (TT i)))`;;

let RH_FLEX_PRICE_CRUDE = prove
 (`!(k:A ring) (P:flex_price) s.
        rh_flex_price_crude k P s
        ==> ?c. &0 <= c /\
                !(J:B->bool) L TT b.
                  FINITE J /\ tr_tensor_layout_supp L SUBSET s /\
                  (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
                         ==> TT i x IN ring_carrier k) /\
                  (!i. i IN J ==> rh_bot_le (P L (TT i)) b)
                  ==> rh_bot_le (P L (\x. ring_sum k J (\i. TT i x)))
                                (rh_bot_add b
                                   (SOME(c * lib_rlog(&(CARD J)))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_flex_price_crude] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN ABBREV_TAC `N = CARD(J:B->bool)` THEN
  MP_TAC(SPEC_ALL RH_FLEX_PRICE_DIRECT_ENUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_SUM_IMAGE th; o_DEF]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ixnums N`; `L:(S)layout`; `\m:idx. (TT:B->idx->A) ((e:idx->B) m)`;
    `b:real option`]) THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS; IN_IMAGE]);;

let RH_FLEX_PRICE_FOLD = prove
 (`!(k:A ring) (P:flex_price) s w (J:B->bool) L TT.
        rh_flex_price_fold k P s w /\
        FINITE J /\ tr_tensor_layout_supp L SUBSET s /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k)
        ==> rh_bot_le (P L (\x. ring_sum k J (\i. TT i x)))
                      (rh_soft J w (\i. P L (TT i)))`,
  REWRITE_TAC[rh_flex_price_fold] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `N = CARD(J:B->bool)` THEN
  MP_TAC(SPEC_ALL RH_FLEX_PRICE_DIRECT_ENUM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->B` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_SUM_IMAGE th;
                                    MATCH_MP RH_PRICE_DEFS_SOFT_IMAGE th;
                                    o_DEF]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ixnums N`; `L:(S)layout`; `\m:idx. (TT:B->idx->A) ((e:idx->B) m)`]) THEN
  ASM_SMT_TAC[TR_BASIC_FINITE_IXNUMS; IN_IMAGE]);;

let RH_FLEX_PRICE_FOLD_CRUDE = prove
 (`!(k:A ring) (P:flex_price) s w.
        rh_flex_price_fold k P s w /\ &0 <= w
        ==> rh_flex_price_crude k P s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_flex_price_crude] THEN
  EXISTS_TAC `w:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN TRANS_TAC RH_BOT_LE_TRANS `rh_soft J w (\i. (P:flex_price) L
    ((TT:idx->idx->A) i))` THEN
  ASM_SMT_TAC[rh_flex_price_fold; RH_SOFT_EMPTY; LIB_RLOG_NUM; CARD_EQ_0;
    RH_SOFT_LE_ADD_LOG_CARD]);;

(* ------------------------------------------------------------------------- *)
(* From shared labels to the soft sum laws.                                  *)
(* ------------------------------------------------------------------------- *)

let RH_FLEX_PRICE_DIRECT_WORD_IRES = prove
 (`!(k:A ring) R (L:(S)layout) (TT:B->idx->A) n f g.
        tr_tensor_word_type n f = tr_tensor_word_type n g
        ==> tr_tensor_layout_i_res k R (tr_tensor_layout_pow L n)
              (tr_tensor_tpi k {j | j < n} (\j. TT (f j)))
              (tr_tensor_layout_pow L n)
              (tr_tensor_tpi k {j | j < n} (\j. TT (g j)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_PERM_OF_WORD_TYPE_EQ) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `R:A->bool`; `tr_tensor_layout_pow (L:(S)layout) n`;
    `tr_tensor_tpi k {j:num | j < n} (\j. (TT:B->idx->A) ((f:num->B) j))`;
    `tr_tensor_layout_pow (L:(S)layout) n`;
    `\y. ixfun {i:num | i < n} (\i. ixapp {i:num | i < n} y ((e:num->num) i))`]
   TR_TENSOR_LAYOUT_I_RES_PULL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_tpi; RING_PRODUCT; TR_TENSOR_PRICE_POWER_LOCAL_REINDEX; BIJ; INJ];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_layout_i_res] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `h:idx->A` THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> p /\ q ==> p /\ r`) THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `y:idx` THEN
  MATCH_MP_TAC(TAUT `(p ==> q ==> r) ==> (p ==> q) ==> (p ==> r)`) THEN
  DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[TR_TENSOR_TPI_APPLY] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k {j:num | j < n}
      (\j. (TT:B->idx->A) ((f:num->B) j)
             (ixapp {j | j < n} y ((e:num->num) j)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC RING_PRODUCT_EQ THEN
    SIMP_TAC[IN_ELIM_THM; TR_TENSOR_PRICE_POWER_IXAPP_IXFUN]] THEN
  SUBGOAL_THEN `IMAGE (e:num->num) {j | j < n} = {j | j < n}` MP_TAC THENL
   [UNDISCH_TAC `BIJ (e:num->num) {j | j < n} {j | j < n}` THEN
    REWRITE_TAC[BIJ; INJ; SURJ] THEN SET_TAC[];
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM th])] THEN
  ASM_SMT_TAC[RING_PRODUCT_IMAGE; BIJ; INJ; RING_PRODUCT_EQ; o_THM]);;

let RH_FLEX_PRICE_DIRECT_POT_EQ = prove
 (`!(k:A ring) v (P:flex_price) (L:(S)layout)
    (TT:B->idx->A) n w (Fb:(num->B)->bool) f0.
        rh_flex_price k v P /\ FINITE Fb /\ f0 IN Fb /\
        (!g. g IN Fb ==> tr_tensor_word_type n g = tr_tensor_word_type n f0)
        ==> rh_soft Fb w
              (\g. P (tr_tensor_layout_pow L n)
                     (tr_tensor_tpi k {j | j < n} (\j. TT (g j)))) =
            rh_bot_add
              (P (tr_tensor_layout_pow L n)
                 (tr_tensor_tpi k {j | j < n} (\j. TT (f0 j))))
              (SOME(w * log(&(CARD Fb))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Fb:(num->B)->bool = {})` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RH_SOFT_CONST] THEN
  MATCH_MP_TAC RH_SOFT_CONGR THEN X_GEN_TAC `g:num->B` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THEN
  TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_IRES THEN
  EXISTS_TAC `{}:A->bool` THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY; TR_TENSOR_TPI_APPLY; RING_PRODUCT] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_DIRECT_WORD_IRES THEN ASM_SMT_TAC[]);;

let RH_FLEX_PRICE_DIRECT_POW_EXPAND = prove
 (`!(k:A ring) (L:(S)layout) (J:B->bool) (TT:B->idx->A) n x.
        FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k) /\
        x IN tr_tensor_layout_fmt (tr_tensor_layout_pow L n)
        ==> tr_tensor_tpow k (\x. ring_sum k J (\i. TT i x)) n x =
            ring_sum k (cartesian_product {j | j < n} (\j. J))
              (\g. tr_tensor_tpi k {j | j < n} (\j. TT (g j)) x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tpow; TR_TENSOR_TPI_APPLY] THEN
  CONV_TAC SYM_CONV THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_PRODUCT_CARTESIAN_PRODUCT o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_NUMSEG_LT; TR_TENSOR_PRICE_POWER_IXPOW_APP; TR_TENSOR_LAYOUT_REL_POW]);;

let RH_FLEX_PRICE_DIRECT_TYPES_LEMMA = prove
 (`!(J:B->bool) n.
        FINITE J
        ==> FINITE (cartesian_product {j | j < n} (\j. J)) /\
            FINITE {a:B->num | !i. if i IN J then a i <= n else a i = 0} /\
            ~({a:B->num | !i. if i IN J then a i <= n else a i = 0} = {}) /\
            (!g. g IN cartesian_product {j | j < n} (\j. J)
                 ==> tr_tensor_word_type n g IN
                     {a:B->num | !i. if i IN J then a i <= n else a i = 0})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
  ASM_SIMP_TAC[HAS_SIZE] THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE; FINITE_NUMSEG_LT]; ALL_TAC] THEN
  REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
  X_GEN_TAC `g:num->B` THEN STRIP_TAC THEN
  X_GEN_TAC `i:B` THEN COND_CASES_TAC THENL
   [REWRITE_TAC[TR_TENSOR_WORD_TYPE_LE]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_word_type] THEN
  SUBGOAL_THEN `{j:num | j < n /\ (g:num->B) j = i} = {}`
    (fun th -> REWRITE_TAC[th; CARD_CLAUSES]) THEN
  ASM_SMT_TAC[]);;

let RH_FLEX_PRICE_DIRECT_SOFT_EXPAND = prove
 (`!(k:A ring) v (P:flex_price) (L:(S)layout)
    (J:B->bool) (TT:B->idx->A) n w.
        rh_flex_price k v P /\ FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k)
        ==> rh_bot_sum {i | i < n} (\i. rh_soft J w (\i. P L (TT i))) =
            rh_soft {a:B->num | !i. if i IN J then a i <= n else a i = 0} w
              (\a. rh_soft {g | g IN cartesian_product {j | j < n} (\j. J) /\
                                tr_tensor_word_type n g = a} w
                     (\g. P (tr_tensor_layout_pow L n)
                            (tr_tensor_tpi k {j | j < n} (\j. TT (g j)))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_NSMUL_SOFT] THEN
  TRANS_TAC EQ_TRANS
   `rh_soft (cartesian_product {j:num | j < n} (\j. J:B->bool)) w
      (\g. (P:flex_price) (tr_tensor_layout_pow L n)
             (tr_tensor_tpi k {j | j < n} (\j. (TT:B->idx->A) (g j))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_SOFT_CONGR THEN
    REWRITE_TAC[cartesian_product; IN_ELIM_THM] THEN
    X_GEN_TAC `g:num->B` THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_layout_pow] THEN ASM_SMT_TAC[RH_FLEX_PRICE_VAL_TPI; FINITE_NUMSEG_LT];
    MATCH_MP_TAC RH_SOFT_FIBERWISE THEN ASM_SIMP_TAC[RH_FLEX_PRICE_DIRECT_TYPES_LEMMA]]);;

let RH_FLEX_PRICE_DIRECT_SUM_TYPES = prove
 (`!(k:A ring) (J:B->bool) n (h:(num->B)->A).
        FINITE J
        ==> ring_sum k (cartesian_product {j | j < n} (\j. J)) h =
            ring_sum k {a:B->num | !i. if i IN J then a i <= n else a i = 0}
              (\a. ring_sum k {g | g IN cartesian_product {j | j < n} (\j. J) /\
                                   tr_tensor_word_type n g = a} h)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_FLEX_PRICE_DIRECT_TYPES_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_word_type n:(num->B)->B->num`;
                 `h:(num->B)->A`;
                 `cartesian_product {j:num | j < n} (\j. J:B->bool)`]
         RING_SUM_IMAGE_GEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
  CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `a:B->num` THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{g | g IN cartesian_product {j:num | j < n} (\j. J:B->bool) /\
                     tr_tensor_word_type n g = (a:B->num)} = {}`
   (fun th -> REWRITE_TAC[th; RING_SUM_CLAUSES]) THEN
  ASM SET_TAC[]);;

let RH_FLEX_PRICE_DIRECT_LE_OF_TYPES = prove
 (`!(J:B->bool) x y c.
        FINITE J /\ &0 <= c /\
        (!n. rh_bot_le (rh_bot_sum {i | i < n} (\i. x))
               (rh_bot_add (rh_bot_sum {i | i < n} (\i. y))
                  (SOME(c * log(&(CARD {a:B->num | !i. if i IN J then a i <= n
                                                         else a i = 0}))))))
        ==> rh_bot_le x y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RH_EXP_BOT_LE_EXP_BOT] THEN
  MATCH_MP_TAC(ISPEC `J:B->bool` TR_TENSOR_FLAT_PROFILE_LE_OF_SLOW) THEN
  EXISTS_TAC `c:real` THEN
  ASM_REWRITE_TAC[RH_EXP_BOT_NONNEG] THEN X_GEN_TAC `n:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  SIMP_TAC[GSYM RH_EXP_BOT_LE_EXP_BOT; RH_EXP_BOT_ADD; RH_EXP_BOT_SUM; FINITE_NUMSEG_LT;
    PRODUCT_CONST; CARD_NUMSEG_LT] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_PRICE_SUMS_TYPES_LEMMA) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_bits; rh_exp_bot] THEN
  MATCH_MP_TAC(MESON[] `(a:real) = b ==> (x <= y * a ==> x <= y * b)`) THEN
  REWRITE_TAC[rpow; REAL_ARITH `&0 < &2`] THEN AP_TERM_TAC THEN
  MP_TAC(SPEC `&2` LOG_POS_LT) THEN REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN
  CONV_TAC REAL_FIELD);;

let RH_FLEX_PRICE_DIRECT_WORD_BLOCK = prove
 (`!(k:A ring) s (L:(S)layout) (J:B->bool) (TT:B->idx->A) n.
        rh_is_block k s L J TT
        ==> rh_is_block k s (tr_tensor_layout_pow L n)
              (cartesian_product {j | j < n} (\j. J))
              (\g. tr_tensor_tpi k {j | j < n} (\j. TT (g j)))`,
  REWRITE_TAC[rh_is_block; TR_TENSOR_TPI_APPLY] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(fun blk ->
    MAP_EVERY X_GEN_TAC [`a:S`; `g:num->B`; `h:num->B`; `x:idx`; `y:idx`] THEN
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM;
                TR_TENSOR_LAYOUT_REL_POW] THEN
    STRIP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
    ASM_CASES_TAC `(m:num) < n` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    MATCH_MP_TAC blk THEN
    MAP_EVERY EXISTS_TAC
     [`a:S`; `ixapp {j:num | j < n} x m`; `ixapp {j:num | j < n} y m`] THEN
    ASM_SIMP_TAC[] THEN CONJ_TAC THEN DISCH_TAC THENL
     [UNDISCH_TAC `~(ring_product k {j:num | j < n}
                      (\j. (TT:B->idx->A) ((g:num->B) j)
                             (ixapp {j | j < n} x j)) = ring_0 k)`;
      UNDISCH_TAC `~(ring_product k {j:num | j < n}
                      (\j. (TT:B->idx->A) ((h:num->B) j)
                             (ixapp {j | j < n} y j)) = ring_0 k)`] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC RING_PRODUCT_ZERO THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM]));;

let RH_FLEX_PRICE_DIRECT_SHARED_CARRIER = prove
 (`!(k:A ring) (s:S->bool) p. tr_tensor_shared k s p IN ring_carrier k`,
  ASM_SMT_TAC[TR_TENSOR_SHARED_APPLY; RING_0; RING_1]);;

let RH_FLEX_PRICE_DIRECT_FIBER_LE = prove
 (`!(k:A ring) v (P:flex_price) s w (L:(S)layout)
    (TT:B->idx->A) n (Fb:(num->B)->bool) f0.
        rh_flex_price k v P /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!Ja:idx->bool.
            FINITE Ja /\ ~(Ja = {})
            ==> rh_bot_le
                  (P (tr_tensor_layout_shared s (\a. a) Ja)
                     (tr_tensor_shared k s))
                  (SOME(w * log(&(CARD Ja))))) /\
        FINITE Fb /\ f0 IN Fb /\
        (!g. g IN Fb ==> tr_tensor_word_type n g = tr_tensor_word_type n f0)
        ==> rh_bot_le
              (P (tr_tensor_layout_pow L n)
                 (\x. ring_sum k Fb
                        (\g. tr_tensor_tpi k {j | j < n} (\j. TT (g j)) x)))
              (rh_soft Fb w
                 (\g. P (tr_tensor_layout_pow L n)
                        (tr_tensor_tpi k {j | j < n} (\j. TT (g j)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_FLEX_PRICE_DIRECT_POT_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `N = CARD(Fb:(num->B)->bool)` THEN
  MP_TAC(ISPEC `Fb:(num->B)->bool` RH_FLEX_PRICE_DIRECT_ENUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->num->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i IN ixnums N
                    ==> tr_tensor_word_type n ((e:idx->num->B) i) =
                        tr_tensor_word_type n (f0:num->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ixnums N = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[IMAGE_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_supp (tr_tensor_layout_pow (L:(S)layout) n) SUBSET s`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_LAYOUT_SUPP_POW; SUBSET_TRANS]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ixnums N`) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN
  DISCH_TAC THEN
  TRANS_TAC RH_BOT_LE_TRANS `(P:flex_price) (tr_tensor_layout_prod
    (tr_tensor_layout_pow L n) (tr_tensor_layout_shared s (\a. a) (ixnums N))) (tr_tensor_tmul k
    (tr_tensor_tpi k {j | j < n} (\j. (TT:B->idx->A) ((f0:num->B) j))) (tr_tensor_shared k s))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_TMUL; TR_TENSOR_TPI_APPLY; RING_PRODUCT;
                 RH_FLEX_PRICE_DIRECT_SHARED_CARRIER] THEN
    MATCH_MP_TAC RH_BOT_LE_ADD2 THEN ASM_REWRITE_TAC[RH_BOT_LE_REFL]] THEN
  UNDISCH_TAC `Fb = IMAGE (e:idx->num->B) (ixnums N)` THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RING_SUM_IMAGE th; o_DEF]) THEN
  TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_IRES THEN
  EXISTS_TAC `{}:A->bool` THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [SIMP_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_TPI_APPLY; RING_MUL; RING_PRODUCT;
      RH_FLEX_PRICE_DIRECT_SHARED_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_I_RES_SUM_SHARED THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; ETA_AX] THEN CONJ_TAC THENL
   [REWRITE_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT]; ALL_TAC] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_FLEX_PRICE_DIRECT_WORD_IRES THEN
  ASM_SMT_TAC[]);;

let RH_FLEX_PRICE_DIRECT_FIBER_GE = prove
 (`!(k:A ring) v (P:flex_price) s w (L:(S)layout)
    (J:B->bool) (TT:B->idx->A) n (Fb:(num->B)->bool) f0.
        rh_flex_price k v P /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!Ja:idx->bool.
            FINITE Ja /\ ~(Ja = {})
            ==> rh_bot_le (SOME(w * log(&(CARD Ja))))
                  (P (tr_tensor_layout_shared s (\a. a) Ja)
                     (tr_tensor_shared k s))) /\
        FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k) /\
        rh_is_block k s L J TT /\
        FINITE Fb /\ f0 IN Fb /\
        Fb SUBSET cartesian_product {j | j < n} (\j. J) /\
        (!g. g IN Fb ==> tr_tensor_word_type n g = tr_tensor_word_type n f0)
        ==> rh_bot_le
              (rh_soft Fb w
                 (\g. P (tr_tensor_layout_pow L n)
                        (tr_tensor_tpi k {j | j < n} (\j. TT (g j)))))
              (P (tr_tensor_layout_pow L n)
                 (\x. ring_sum k (cartesian_product {j | j < n} (\j. J))
                        (\g. tr_tensor_tpi k {j | j < n} (\j. TT (g j)) x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_FLEX_PRICE_DIRECT_POT_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL RH_FLEX_PRICE_DIRECT_TYPES_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `N = CARD(Fb:(num->B)->bool)` THEN
  MP_TAC(ISPEC `Fb:(num->B)->bool` RH_FLEX_PRICE_DIRECT_ENUM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:idx->num->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(ixnums N = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[IMAGE_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_supp (tr_tensor_layout_pow (L:(S)layout) n) SUBSET s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ixnums N`) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN
  DISCH_TAC THEN
  TRANS_TAC RH_BOT_LE_TRANS `(P:flex_price) (tr_tensor_layout_prod
    (tr_tensor_layout_pow L n) (tr_tensor_layout_shared s (\a. a) (ixnums N))) (tr_tensor_tmul k
    (tr_tensor_tpi k {j | j < n} (\j. (TT:B->idx->A) ((f0:num->B) j))) (tr_tensor_shared k s))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_TMUL; TR_TENSOR_TPI_APPLY; RING_PRODUCT;
                 RH_FLEX_PRICE_DIRECT_SHARED_CARRIER] THEN
    MATCH_MP_TAC RH_BOT_LE_ADD2 THEN ASM_REWRITE_TAC[RH_BOT_LE_REFL];
    ALL_TAC] THEN
  TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_IRES THEN
  EXISTS_TAC `{}:A->bool` THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [SIMP_TAC[RING_SUM]; ALL_TAC] THEN
  MATCH_MP_TAC RH_IS_BLOCK_EXTRACT THEN EXISTS_TAC `e:idx->num->B` THEN
  ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_DIRECT_WORD_BLOCK THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT];
    ASM SET_TAC[];
    X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_FLEX_PRICE_DIRECT_WORD_IRES THEN
    ASM_SMT_TAC[IN_IMAGE]]);;

let RH_FLEX_PRICE_CRUDE_FOLD_OF_SHARED = prove
 (`!(k:A ring) v (P:flex_price) s w.
        rh_flex_price k v P /\ rh_flex_price_crude k P s /\
        FINITE s /\ ~(s = {}) /\ &0 <= w /\
        (!Ja:idx->bool.
            FINITE Ja /\ ~(Ja = {})
            ==> rh_bot_le
                  (P (tr_tensor_layout_shared s (\a. a) Ja)
                     (tr_tensor_shared k s))
                  (SOME(w * log(&(CARD Ja)))))
        ==> rh_flex_price_fold k P s w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_flex_price_fold] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC o
    MATCH_MP (INST_TYPE [`:idx->num`,`:B`] RH_FLEX_PRICE_CRUDE)) THEN
  MATCH_MP_TAC(ISPEC `J:idx->bool` RH_FLEX_PRICE_DIRECT_LE_OF_TYPES) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN
  MP_TAC(ISPECL [`J:idx->bool`; `n:num`] RH_FLEX_PRICE_DIRECT_TYPES_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_layout_supp (tr_tensor_layout_pow (L:(S)layout) n) SUBSET s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_POW]; ALL_TAC] THEN
  SUBGOAL_THEN
   `rh_bot_sum {i | i < n}
      (\i. (P:flex_price) L
             (\x. ring_sum k J (\i. (TT:idx->idx->A) i x))) =
    P (tr_tensor_layout_pow L n)
      (\x. ring_sum k {a:idx->num | !i. if i IN J then a i <= n else a i = 0}
             (\a. ring_sum k
                    {g | g IN cartesian_product {j:num | j < n} (\j. J) /\
                         tr_tensor_word_type n g = a}
                    (\g. tr_tensor_tpi k {j:num | j < n} (\j. TT (g j)) x)))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RH_FLEX_PRICE_VAL_TPOW o lhand o snd) THEN
    ASM_SIMP_TAC[RING_SUM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    ASM_REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RH_FLEX_PRICE_DIRECT_POW_EXPAND o rand o snd) THEN
    ASM_SIMP_TAC[RH_FLEX_PRICE_DIRECT_SUM_TYPES];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_FLEX_PRICE_DIRECT_SOFT_EXPAND] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`{a:idx->num | !i. if i IN J then a i <= n else a i = 0}`;
    `tr_tensor_layout_pow (L:(S)layout) n`;
    `\(a:idx->num) x. ring_sum k
        {g | g IN cartesian_product {j:num | j < n} (\j. J:idx->bool) /\
             tr_tensor_word_type n g = a}
        (\g. tr_tensor_tpi k {j:num | j < n} (\j. (TT:idx->idx->A) (g j)) x)`;
    `rh_soft {a:idx->num | !i. if i IN J then a i <= n else a i = 0} w
       (\a. rh_soft
              {g | g IN cartesian_product {j:num | j < n} (\j. J:idx->bool) /\
                   tr_tensor_word_type n g = a} w
              (\g. (P:flex_price)
                     (tr_tensor_layout_pow L n)
                     (tr_tensor_tpi k {j:num | j < n}
                        (\j. (TT:idx->idx->A) (g j)))))`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `a:idx->num` THEN DISCH_TAC THEN
    TRANS_TAC RH_BOT_LE_TRANS `rh_soft {g | g IN cartesian_product {j:num | j < n} (\j. J:idx->bool)
      /\ tr_tensor_word_type n g = (a:idx->num)} w (\g. (P:flex_price)
      (tr_tensor_layout_pow L n) (tr_tensor_tpi k {j:num | j < n} (\j. (TT:idx->idx->A) (g j))))`
      THEN
    CONJ_TAC THENL
     [ASM_CASES_TAC
       `{g | g IN cartesian_product {j:num | j < n} (\j. J:idx->bool) /\
             tr_tensor_word_type n g = (a:idx->num)} = {}` THENL
       [ASM_REWRITE_TAC[RING_SUM_CLAUSES] THEN
        FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_FLEX_PRICE_VAL_ZERO th]) THEN
        REWRITE_TAC[RH_BOT_LE];
        ALL_TAC] THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `f0:num->idx` o
        REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
      TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_DIRECT_FIBER_LE THEN
      ASM_SMT_TAC[FINITE_SUBSET];
      ASM_SMT_TAC[RH_LE_SOFT]];
    ASM_SIMP_TAC[LIB_RLOG_NUM; CARD_EQ_0]]);;

let RH_FLEX_PRICE_LE_BLOCK_OF_SHARED = prove
 (`!(k:A ring) v (P:flex_price) s w L (J:B->bool) TT.
        rh_flex_price k v P /\ FINITE s /\ ~(s = {}) /\ &0 <= w /\
        (!Ja:idx->bool.
            FINITE Ja /\ ~(Ja = {})
            ==> rh_bot_le (SOME(w * log(&(CARD Ja))))
                  (P (tr_tensor_layout_shared s (\a. a) Ja)
                     (tr_tensor_shared k s))) /\
        tr_tensor_layout_supp L SUBSET s /\ FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k) /\
        rh_is_block k s L J TT
        ==> rh_bot_le (rh_soft J w (\i. P L (TT i)))
                      (P L (\x. ring_sum k J (\i. TT i x)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `J:B->bool` RH_FLEX_PRICE_DIRECT_LE_OF_TYPES) THEN
  EXISTS_TAC `w:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[RH_FLEX_PRICE_DIRECT_SOFT_EXPAND] THEN
  SUBGOAL_THEN
   `rh_bot_sum {i | i < n}
      (\i. (P:flex_price) L
             (\x. ring_sum k J (\i. (TT:B->idx->A) i x))) =
    P (tr_tensor_layout_pow L n)
      (\x. ring_sum k (cartesian_product {j:num | j < n} (\j. J))
             (\g. tr_tensor_tpi k {j:num | j < n} (\j. TT (g j)) x))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RH_FLEX_PRICE_VAL_TPOW o lhand o snd) THEN
    ASM_SMT_TAC[RING_SUM; RH_FLEX_PRICE_CONGR; RH_FLEX_PRICE_DIRECT_POW_EXPAND];
    ALL_TAC] THEN
  MATCH_MP_TAC RH_SOFT_LE_ADD_LOG_CARD THEN ASM_SIMP_TAC[RH_FLEX_PRICE_DIRECT_TYPES_LEMMA] THEN
  X_GEN_TAC `a:B->num` THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `{g | g IN cartesian_product {j:num | j < n} (\j. J:B->bool) /\
         tr_tensor_word_type n g = (a:B->num)} = {}` THENL
   [ASM_SIMP_TAC[RH_SOFT_EMPTY; RH_BOT_LE]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `f0:num->B` o
    REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  TR_ASM_MATCH_MP_TAC RH_FLEX_PRICE_DIRECT_FIBER_GE THEN
  ASM_SMT_TAC[FINITE_SUBSET; RH_FLEX_PRICE_DIRECT_TYPES_LEMMA]);;
