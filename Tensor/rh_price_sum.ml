(* ========================================================================= *)
(* Sum rules and labels for prices. Tagging summands with basis vectors      *)
(* that are distinguishable at every site of s gives a direct sum            *)
(* (RH_PRICE_DIRECT_TAGS); hence the folding bound: a sum costs at most the  *)
(* soft maximum of its terms at the width W s (RH_PRICE_VAL_SUM_LE_SOFT),    *)
(* the convenient forms RH_PRICE_VAL_SUM_LE and RH_PRICE_EXISTS_TERM (a      *)
(* summand losing at most W s times the log of the number of terms),         *)
(* RH_PRICE_VAL_ADD_LE, and the entry bound RH_PRICE_VAL_LE_OF_ENTRY_LE;     *)
(* the prices of distinguishable labels (RH_PRICE_VAL_LABEL_SOFT), of        *)
(* shared labels (RH_PRICE_VAL_SHARED) and of wires (RH_PRICE_VAL_WIRE).     *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml and                      *)
(* Tensor/rh_price_basic.ml).                                                *)
(* - A price is the value function P with rh_price k W v P; the field is a   *)
(*   ring k:A ring; W:(S->bool)->real. The set of sites is a FINITE set s    *)
(*   with ~(s = {}).                                                         *)
(* - The summands are indexed by a FINITE set J of any type; they are        *)
(*   TT:I->idx->A with values in ring_carrier k on the format; their sum is  *)
(*   \x. ring_sum k J (\i. TT i x).                                          *)
(* - Labels f map J into the format; the basis vector of the label f i is    *)
(*   \y. if y = f i then ring_1 k else ring_0 k.                             *)
(* - RH_PRICE_VAL_SHARED, RH_PRICE_VAL_WIRE: the shared layout of f:I->S is  *)
(*   tr_tensor_layout_shared J f X and the shared tensor is                  *)
(*   tr_tensor_shared k J, with the set of sites IMAGE f J; the wire layout  *)
(*   and the wire tensor are tr_tensor_layout_wire a b X and                 *)
(*   tr_tensor_wire k; the alphabet X is a FINITE set of idx, nonempty for   *)
(*   the closed forms.                                                       *)
(* - The sum of two tensors and the max of two values are ring_add k and     *)
(*   rh_bot_max; the size of the format of L is                              *)
(*   CARD (tr_tensor_layout_fmt L).                                          *)
(* - The logarithm of a cardinal that may be 0 (RH_PRICE_VAL_SUM_LE: J may   *)
(*   be empty; RH_PRICE_VAL_LE_OF_ENTRY_LE: the format may be empty) is      *)
(*   lib_rlog of Tensor/lib_real_log.ml (0 at 0); where the set is not empty *)
(*   (RH_PRICE_VAL_SHARED, RH_PRICE_VAL_WIRE, RH_PRICE_EXISTS_TERM,          *)
(*   RH_PRICE_EXISTS_TERM_REAL) it is log.                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_real_log.ml";;
needs "Tensor/rh_price_basic.ml";;
needs "Tensor/rh_price_soft.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Direct sums with tags; the soft sum bound.                                *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_SUM_TAG_LEMMA = prove
 (`!(k:A ring) a (b:B) c.
        a IN ring_carrier k /\
        ~(ring_mul k a (if b = c then ring_1 k else ring_0 k) = ring_0 k)
        ==> b = c`,
  ASM_SMT_TAC[RING_MUL_RZERO]);;

let RH_PRICE_SUM_TAGS_BLOCK_LEMMA = prove
 (`!(k:A ring) (s:S->bool) L M (J:I->bool) f TT.
        (!a i j. a IN s /\ i IN J /\ j IN J /\
                 tr_tensor_layout_rel M a (f i) (f j) ==> i = j) /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k)
        ==> rh_is_block k s (tr_tensor_layout_prod L M) J
              (\i. tr_tensor_tmul k (TT i)
                     (\y. if y = f i then ring_1 k else ring_0 k))`,
  ASM_SMT_TAC[rh_is_block; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_TMUL_APPLY;
    TR_BASIC_IXPROD_FST_SND; RH_PRICE_SUM_TAG_LEMMA]);;

let RH_PRICE_DIRECT_TAGS = prove
 (`!(k:A ring) W v (P:flex_price) (J:I->bool) s L M
    f TT.
        rh_price k W v P /\ FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        tr_tensor_layout_supp M SUBSET s /\
        (!i. i IN J ==> f i IN tr_tensor_layout_fmt M) /\
        (!a i j. a IN s /\ i IN J /\ j IN J /\
                 tr_tensor_layout_rel M a (f i) (f j) ==> i = j) /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k)
        ==> P (tr_tensor_layout_prod L M)
              (\p. ring_sum k J
                     (\i. tr_tensor_tmul k (TT i)
                            (\y. if y = f i then ring_1 k else ring_0 k) p)) =
            rh_soft J (W s) (\i. P L (TT i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `J:I->bool`; `s:S->bool`;
                 `tr_tensor_layout_prod L (M:(S)layout)`;
                 `\i:I. tr_tensor_tmul k ((TT:I->idx->A) i)
                          (\y. if y = (f:I->idx) i then ring_1 k else ring_0 k)`]
         RH_PRICE_DIRECT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD];
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_TMUL_APPLY; RING_MUL;
        TR_BASIC_IXPROD_FST_SND; RING_0; RING_1];
      MATCH_MP_TAC RH_PRICE_SUM_TAGS_BLOCK_LEMMA THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RH_SOFT_CONGR THEN
    ASM_SMT_TAC[RH_FLEX_PRICE_VAL_TMUL; RING_0; RING_1; RH_FLEX_PRICE_VAL_DELTA;
      RH_BOT_ADD_LID]]);;

let RH_PRICE_SUM_SHARED_LEMMA = prove
 (`!(J:B->bool) (f:B->S) X.
        FINITE J /\ FINITE X
        ==> tr_tensor_layout_fmt (tr_tensor_layout_shared J f X) =
              ixpi J (\i. X) /\
            tr_tensor_layout_supp (tr_tensor_layout_shared J f X) SUBSET
              IMAGE f J /\
            (!i x y. i IN J /\ x IN X /\ y IN X /\
                     tr_tensor_layout_rel (tr_tensor_layout_shared J f X) (f i)
                       (ixfun J (\j. x)) (ixfun J (\j. y))
                     ==> x = y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `f:B->S` o
              MATCH_MP TR_TENSOR_LAYOUT_REL_SHARED) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_layout_supp; SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN] THEN MESON_TAC[]]);;

let RH_PRICE_SUM_INJ_IDX_LEMMA = prove
 (`!J:B->bool.
        FINITE J
        ==> ?g:B->idx. (!i. i IN J ==> g i IN ixnums (CARD J)) /\
                       (!i j. i IN J /\ j IN J /\ g i = g j ==> i = j)`,
  ASM_SMT_TAC[TR_TENSOR_ENUM_LEMMA; BIJ; SURJ]);;

let RH_PRICE_SUM_CONTRACT_LEMMA = prove
 (`!(k:A ring) (Y:idx->bool) (J:I->bool) (t:I->A) (f:I->idx).
        FINITE Y /\ FINITE J /\
        (!i. i IN J ==> t i IN ring_carrier k /\ f i IN Y)
        ==> ring_sum k Y
              (\y. ring_sum k J
                     (\i. ring_mul k (t i)
                            (if y = f i then ring_1 k else ring_0 k))) =
            ring_sum k J t`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SIMP_TAC[RING_MUL; TR_TENSOR_LAYOUT_COND_01] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k Y (\y. if y = (f:I->idx) i then (t:I->A) i else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA]]);;

let RH_PRICE_VAL_SUM_LE_SOFT = prove
 (`!(k:A ring) W v (P:flex_price) (J:I->bool) s L TT.
        rh_price k W v P /\ FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k)
        ==> rh_bot_le (P L (\x. ring_sum k J (\i. TT i x)))
                      (rh_soft J (W s) (\i. P L (TT i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:I->idx` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "inj")) o MATCH_MP RH_PRICE_SUM_INJ_IDX_LEMMA) THEN
  MP_TAC(ISPECL [`s:S->bool`; `\a:S. a`; `ixnums (CARD (J:I->bool))`]
    RH_PRICE_SUM_SHARED_LEMMA) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; IMAGE_ID] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dist"))) THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `J:I->bool`; `s:S->bool`; `L:(S)layout`;
                 `tr_tensor_layout_shared s (\a:S. a)
                    (ixnums (CARD (J:I->bool)))`;
                 `\i:I. ixfun (s:S->bool) (\a. (g:I->idx) i)`;
                 `TT:I->idx->A`] RH_PRICE_DIRECT_TAGS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC(MESON[RH_BOT_LE_TRANS]
   `!a b c. a = b /\ rh_bot_le b c ==> rh_bot_le a c`) THEN
  EXISTS_TAC
   `(P:flex_price) L
      (\x. ring_sum k
             (tr_tensor_layout_fmt
                (tr_tensor_layout_shared s (\a:S. a)
                   (ixnums (CARD (J:I->bool)))))
             (\y. (\p. ring_sum k J
                     (\i. tr_tensor_tmul k ((TT:I->idx->A) i)
                            (\y. if y = ixfun s (\a. (g:I->idx) i)
                                 then ring_1 k else ring_0 k) p))
                  (ixpair x y)))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THEN
    ASM_REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[TR_TENSOR_TMUL_APPLY] THEN
    ASM_SIMP_TAC[RH_PRICE_SUM_CONTRACT_LEMMA; TR_BASIC_IXFUN_IN_IXPI;
      TR_BASIC_FINITE_IXPI; TR_BASIC_FINITE_IXNUMS];
    ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_CONTRACT_LE; RING_SUM]]);;

let RH_PRICE_VAL_LABEL_SOFT = prove
 (`!(k:A ring) W v (P:flex_price) (J:I->bool) s L f.
        rh_price k W v P /\ FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!i. i IN J ==> f i IN tr_tensor_layout_fmt L) /\
        (!a i j. a IN s /\ i IN J /\ j IN J /\
                 tr_tensor_layout_rel L a (f i) (f j) ==> i = j)
        ==> P L (\x. ring_sum k J
                       (\i. if x = f i then ring_1 k else ring_0 k)) =
            rh_soft J (W s) (\i. SOME(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `J:I->bool`; `s:S->bool`; `L:(S)layout`;
                 `\i:I x. if x = (f:I->idx) i then ring_1 k else ring_0 (k:A ring)`]
         RH_PRICE_DIRECT) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_COND_01; rh_is_block; RH_SOFT_CONGR;
    RH_FLEX_PRICE_VAL_DELTA]);;

(* ------------------------------------------------------------------------- *)
(* Shared labels and wires.                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_SUM_SHARED_DELTA_LEMMA = prove
 (`!(k:A ring) (J:B->bool) X p.
        FINITE J /\ ~(J = {}) /\ FINITE X /\ p IN ixpi J (\i. X)
        ==> tr_tensor_shared k J p =
            ring_sum k X (\x. if p = ixfun J (\j. x)
                              then ring_1 k else ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `h:B->idx` STRIP_ASSUME_TAC o
    REWRITE_RULE[TR_BASIC_IN_IXPI]) THEN
  ASM_SIMP_TAC[TR_TENSOR_SHARED_APPLY; TR_BASIC_IXFUN_EQ;
               TR_BASIC_IXAPP_IXFUN] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(X_CHOOSE_TAC `i0:B` o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    SUBGOAL_THEN `!a. (!i. i IN J ==> (h:B->idx) i = a) <=> a = h i0`
     (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[];
      ASM_SIMP_TAC[RING_SUM_DELTA; RING_1]];
    ASM_SMT_TAC[RING_SUM_EQ_0]]);;

let RH_PRICE_SUM_WIRE_DELTA_LEMMA = prove
 (`!(k:A ring) X p.
        FINITE X /\ p IN ixprod X X
        ==> tr_tensor_wire k p =
            ring_sum k X (\x. if p = ixpair x x then ring_1 k else ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `u:idx` (X_CHOOSE_THEN `w:idx`
    STRIP_ASSUME_TAC) o REWRITE_RULE[TR_BASIC_IN_IXPROD]) THEN
  ASM_REWRITE_TAC[TR_TENSOR_WIRE_APPLY; TR_BASIC_IXPAIR] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `!a. (u = a /\ u = a) <=> a = (u:idx)`
     (fun th -> REWRITE_TAC[th]) THENL
     [MESON_TAC[]; ASM_SIMP_TAC[RING_SUM_DELTA; RING_1]];
    ASM_SMT_TAC[RING_SUM_EQ_0]]);;

let RH_PRICE_VAL_SHARED_SOFT = prove
 (`!(k:A ring) W v (P:flex_price) (J:I->bool) f X.
        rh_price k W v P /\ FINITE J /\ ~(J = {}) /\ FINITE X
        ==> P (tr_tensor_layout_shared J f X) (tr_tensor_shared k J) =
            rh_soft X (W (IMAGE f J)) (\x. SOME(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  MP_TAC(ISPECL [`J:I->bool`; `f:I->S`; `X:idx->bool`]
    RH_PRICE_SUM_SHARED_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dist"))) THEN
  TRANS_TAC EQ_TRANS
   `(P:flex_price)
      (tr_tensor_layout_shared J (f:I->S) X)
      (\p. ring_sum k X (\x. if p = ixfun J (\j:I. x)
                             then ring_1 k else ring_0 k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THEN
    ASM_SIMP_TAC[RING_SUM; RH_PRICE_SUM_SHARED_DELTA_LEMMA];
    MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                   `P:flex_price`; `X:idx->bool`;
                   `IMAGE (f:I->S) J`; `tr_tensor_layout_shared J (f:I->S) X`;
                   `\x:idx. ixfun (J:I->bool) (\j. x)`]
           RH_PRICE_VAL_LABEL_SOFT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; TR_BASIC_IXFUN_IN_IXPI] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[]]);;

let RH_PRICE_VAL_WIRE_SOFT = prove
 (`!(k:A ring) W v (P:flex_price) a b X.
        rh_price k W v P /\ FINITE X
        ==> P (tr_tensor_layout_wire a b X) (tr_tensor_wire k) =
            rh_soft X (W {a,b}) (\x. SOME(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  TRANS_TAC EQ_TRANS
   `(P:flex_price) (tr_tensor_layout_wire a b X)
      (\p. ring_sum k X (\x. if p = ixpair x x
                             then ring_1 k else ring_0 k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; RING_SUM;
     RH_PRICE_SUM_WIRE_DELTA_LEMMA; TR_TENSOR_LAYOUT_REL_WIRE];
    MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                   `P:flex_price`; `X:idx->bool`;
                   `{a:S,b}`; `tr_tensor_layout_wire (a:S) b X`;
                   `\x:idx. ixpair x x`]
           RH_PRICE_VAL_LABEL_SOFT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; TR_BASIC_IXPAIR_IN_IXPROD;
      tr_tensor_layout_wire;
      TR_TENSOR_LAYOUT_SUPP_PROD; TR_TENSOR_LAYOUT_SUPP_ATOM;
        TR_TENSOR_LAYOUT_REL_WIRE]]);;

let RH_PRICE_VAL_SHARED = prove
 (`!(k:A ring) W v (P:flex_price) (J:I->bool) f X.
        rh_price k W v P /\ FINITE J /\ ~(J = {}) /\ FINITE X /\ ~(X = {})
        ==> P (tr_tensor_layout_shared J f X) (tr_tensor_shared k J) =
            SOME(W (IMAGE f J) * log(&(CARD X)))`,
  ASM_SMT_TAC[RH_PRICE_VAL_SHARED_SOFT; RH_SOFT_CONST; RH_BOT_ADD_LID]);;

let RH_PRICE_VAL_WIRE = prove
 (`!(k:A ring) W v (P:flex_price) a b X.
        rh_price k W v P /\ FINITE X /\ ~(X = {})
        ==> P (tr_tensor_layout_wire a b X) (tr_tensor_wire k) =
            SOME(W {a,b} * log(&(CARD X)))`,
  ASM_SMT_TAC[RH_PRICE_VAL_WIRE_SOFT; RH_SOFT_CONST; RH_BOT_ADD_LID]);;

(* ------------------------------------------------------------------------- *)
(* Convenient forms of the sum bound.                                        *)
(* ------------------------------------------------------------------------- *)

let RH_PRICE_SUM_RLOG_CARD_LEMMA = prove
 (`!J:B->bool. FINITE J /\ ~(J = {}) ==> lib_rlog(&(CARD J)) = log(&(CARD J))`,
  SIMP_TAC[LIB_RLOG_NUM; CARD_EQ_0]);;

let RH_PRICE_VAL_SUM_LE = prove
 (`!(k:A ring) W v (P:flex_price) (J:I->bool) s L TT b.
        rh_price k W v P /\ FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k) /\
        (!i. i IN J ==> rh_bot_le (P L (TT i)) b)
        ==> rh_bot_le (P L (\x. ring_sum k J (\i. TT i x)))
                      (rh_bot_add b (SOME(W s * lib_rlog(&(CARD J)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  ASM_CASES_TAC `J:I->bool = {}` THENL
   [ASM_REWRITE_TAC[RING_SUM_CLAUSES] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP RH_FLEX_PRICE_VAL_ZERO th]) THEN
    REWRITE_TAC[RH_BOT_LE];
    ASM_SIMP_TAC[RH_PRICE_SUM_RLOG_CARD_LEMMA] THEN
    TRANS_TAC RH_BOT_LE_TRANS `rh_soft (J:I->bool) (W(s:S->bool)) (\i.
      (P:flex_price) L (TT i))` THEN
    ASM_SIMP_TAC[RH_PRICE_VAL_SUM_LE_SOFT; RH_SOFT_LE_ADD_LOG_CARD;
      RH_PRICE_WIDTH_NONNEG]]);;

let RH_PRICE_SUM_EXISTS_MAX_LEMMA = prove
 (`!(J:I->bool) (c:I->real option).
        FINITE J /\ ~(J = {})
        ==> ?i. i IN J /\ !j. j IN J ==> rh_bot_le (c j) (c i)`,
  ASM_SMT_TAC[RH_BOT_SUP_EQ_NONE; RH_SOFT_BOT_SUP_ATTAINED;
    RH_BOT_LE_SUP]);;

let RH_PRICE_EXISTS_TERM = prove
 (`!(k:A ring) W v (P:flex_price) (J:I->bool) s L TT.
        rh_price k W v P /\ FINITE J /\ ~(J = {}) /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k)
        ==> ?i. i IN J /\
                rh_bot_le (P L (\x. ring_sum k J (\j. TT j x)))
                          (rh_bot_add (P L (TT i))
                                      (SOME(W s * log(&(CARD J)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`J:I->bool`; `\i:I. (P:flex_price) L (TT i)`]
         RH_PRICE_SUM_EXISTS_MAX_LEMMA) THEN
  ASM_SMT_TAC[RH_PRICE_SUM_RLOG_CARD_LEMMA; RH_PRICE_VAL_SUM_LE]);;

let RH_PRICE_EXISTS_TERM_REAL = prove
 (`!(k:A ring) W v (P:flex_price) (J:I->bool) s L TT.
        rh_price k W v P /\ FINITE J /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt L
               ==> TT i x IN ring_carrier k) /\
        (?x. x IN tr_tensor_layout_fmt L /\
             ~(ring_sum k J (\i. TT i x) = ring_0 k))
        ==> ?i. i IN J /\
                (?x. x IN tr_tensor_layout_fmt L /\ ~(TT i x = ring_0 k)) /\
                rh_flex_price_real P L (\x. ring_sum k J (\j. TT j x)) <=
                rh_flex_price_real P L (TT i) + W s * log(&(CARD J))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  SUBGOAL_THEN `~(J:I->bool = {})` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_PRICE_EXISTS_TERM) THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQ_REAL; RING_SUM; RH_BOT_ADD; RH_BOT_LE;
    RH_FLEX_PRICE_VAL_EQ_BOT]);;

let RH_PRICE_SUM_RING_SUM_2_LEMMA = prove
 (`!(k:A ring) a b.
        a IN ring_carrier k /\ b IN ring_carrier k
        ==> ring_sum k {0,1} (\i. if i = 0 then a else b) = ring_add k a b`,
  ASM_SMT_TAC[RING_SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; RING_ADD_RZERO]);;

let RH_PRICE_VAL_ADD_LE = prove
 (`!(k:A ring) W v (P:flex_price) s L TT U.
        rh_price k W v P /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> U x IN ring_carrier k)
        ==> rh_bot_le (P L (\x. ring_add k (TT x) (U x)))
                      (rh_bot_add (rh_bot_max (P L TT) (P L U))
                                  (SOME(W s * log(&2))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`;
                 `P:flex_price`; `{0,1}`; `s:S->bool`; `L:(S)layout`;
                 `\i:num. if i = 0 then (TT:idx->A) else U`;
                 `rh_bot_max ((P:flex_price) L TT)
                             (P L U)`] RH_PRICE_VAL_SUM_LE) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; FORALL_IN_INSERT; NOT_IN_EMPTY;
    ARITH_EQ; RH_BOT_LE_MAX; RH_BOT_LE_REFL] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
               NOT_IN_EMPTY; ARITH_EQ; ARITH_SUC] THEN
  SIMP_TAC[LIB_RLOG_POS; REAL_ARITH `&0 < &2`] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ARITH_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[COND_RATOR] THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; RING_ADD; RH_PRICE_SUM_RING_SUM_2_LEMMA]);;

let RH_PRICE_VAL_LE_OF_ENTRY_LE = prove
 (`!(k:A ring) W v (P:flex_price) s L TT b.
        rh_price k W v P /\ FINITE s /\ ~(s = {}) /\
        tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> rh_bot_le (rh_log_bot (v (TT x))) b)
        ==> rh_bot_le (P L TT)
              (rh_bot_add b
                 (SOME(W s * lib_rlog(&(CARD (tr_tensor_layout_fmt L))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RH_PRICE_FLEX_PRICE) THEN
  MP_TAC(ISPECL [`k:A ring`; `W:(S->bool)->real`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_fmt (L:(S)layout)`;
                 `s:S->bool`; `L:(S)layout`;
                 `\(x:idx) (y:idx). ring_mul k ((TT:idx->A) x)
                              (if y = x then ring_1 k else ring_0 k)`;
                 `b:real option`] RH_PRICE_VAL_SUM_LE) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL; TR_TENSOR_LAYOUT_COND_01];
      X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`; `L:(S)layout`;
                     `(TT:idx->A) x`;
                     `\y. if y = (x:idx) then ring_1 k else ring_0 (k:A ring)`]
             RH_FLEX_PRICE_VAL_SMUL) THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_COND_01; RH_FLEX_PRICE_VAL_DELTA;
                  RH_BOT_ADD_LID]];
    MATCH_MP_TAC(MESON[]
     `a = b ==> rh_bot_le a c ==> rh_bot_le b c`) THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_FLEX_PRICE_CONGR THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THEN
    ASM_REWRITE_TAC[RING_SUM] THEN X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
        (\x. if x = y then (TT:idx->A) y else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO];
      ASM_SIMP_TAC[RING_SUM_DELTA]]]);;
