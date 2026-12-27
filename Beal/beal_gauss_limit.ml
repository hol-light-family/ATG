(* ========================================================================= *)
(* Compactness of price sets: along an ultrafilter and a model, a family of  *)
(* prices for absolute values that are bounded on every element has a limit  *)
(* price for the limit absolute value. The file follows                      *)
(* Tensor/rh_price_limit.ml: the hypothesis rh_price_tracks there (the       *)
(* absolute values are eventually constant) is relaxed to convergence, with  *)
(* a kernel inequality for the transition.                                   *)
(*                                                                           *)
(* The file has no definition.                                               *)
(*   BEAL_GAUSS_KERNEL         monotonicity under a kernel that is pure but  *)
(*                             not bounded by one                            *)
(*   BEAL_GAUSS_AV_LIMIT       the limit of bounded absolute values along an *)
(*                             ultrafilter is an absolute value              *)
(*   BEAL_GAUSS_FLEX_PRICE     a pointwise limit of flexible prices along a  *)
(*                             model whose absolute values converge is a     *)
(*                             flexible price (compare                       *)
(*                             RH_PRICE_MODEL_FLEX_PRICE)                    *)
(*   BEAL_GAUSS_PRICE_LIMIT    the limit price                               *)
(*                                                                           *)
(* Encoding (that of Tensor/rh_price_limit.ml, which see).                   *)
(* - The limit field is a ring a:A ring; the family of fields is a family    *)
(*   of rings kk:I->B ring on one type B, with the maps ph:I->A->B; a model  *)
(*   is rh_price_model a kk l ph; convergence of prices is                   *)
(*   rh_price_converges a l ph P Q.                                          *)
(* - Filters are nets, an ultrafilter is a net with lib_ultrafilter, a net   *)
(*   that is not trivial has ~trivial_limit; a limit of reals is --->        *)
(*   (tendsto_real; files of Tensor/ and RH/ write limit euclideanreal, the  *)
(*   same by LIM_EQ_LIFT and TENDSTO_REAL), a limit of reals with a bottom   *)
(*   element is limit rh_bot_topology (inside rh_price_converges).           *)
(* - Absolute values w i on kk i and v on a are functions w:I->B->real,      *)
(*   v:A->real; prices are value functions (rh_flex_price, rh_price).        *)
(* - BEAL_GAUSS_KERNEL: the kernel on the product of the two formats is      *)
(*   f:idx->A on the codes ixpair x y; the soft maximum at width 0 is        *)
(*   rh_soft over ixprod of the formats.                                     *)
(* - Typing is explicit: field a; the absolute value hypotheses; elements    *)
(*   x in ring_carrier a; tensors with values in the carrier.                *)
(* Proofs. BEAL_GAUSS_KERNEL: the kernel is divided by an entry of maximal   *)
(* absolute value c and RH_FLEX_PRICE_MONO_KERNEL is applied to the rescaled *)
(* kernel and the tensor c T; the soft maximum at width 0 dominates          *)
(* rh_log_bot (v c). BEAL_GAUSS_FLEX_PRICE: one lemma per condition          *)
(* (BEAL_GAUSS_LIMIT_FLEX_ULTRA, _FLEX_BOT, _FLEX_SMUL, _FLEX_KERNEL), the   *)
(* limits of rh_log_bot by RH_CONTINUOUS_LOG_BOT. BEAL_GAUSS_PRICE_LIMIT: as *)
(* RH_PRICE_MODEL_PRICE_LIMIT (Tensor/rh_price_limit.ml), with               *)
(* RH_PRICE_LIMIT_COMPACT, RH_BOT_TOPOLOGY_COMPACT_LE, RH_LIMIT_SOFT,        *)
(* RH_PRICE_VAL_LE_OF_ENTRY_LE; the bound of the entries comes from the      *)
(* hypothesis of boundedness.                                                *)
(* Lemmas: BEAL_GAUSS_LIMIT_PURE_SMUL, _FIELD_LEMMA, _REAL_LIMIT, _LOG_BOT   *)
(* and the four above.                                                       *)
(* Inputs: Tensor/rh_price_limit.ml, Tensor/rh_price_soft.ml,                *)
(* Tensor/rh_price_sum.ml, Tensor/lib_nets.ml through Beal/beal_prelude.ml.  *)
(* Used in Beal/beal_gauss_extend.ml and Beal/beal_gauss_box.ml              *)
(* (BEAL_GAUSS_PRICE_LIMIT).                                                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A scalar multiple of a pure tensor is pure *)
let BEAL_GAUSS_LIMIT_PURE_SMUL = prove
 (`!(k:A ring) (L:(S)layout) f c.
        tr_tensor_layout_pure k L f /\ c IN ring_carrier k
        ==> tr_tensor_layout_pure k L (\z. ring_mul k c (f z))`,
  ASM_SMT_TAC[tr_tensor_layout_pure; RING_MUL; RING_MUL_ASSOC; RING_PRODUCT]);;

(* The rescaling identity of the kernel step *)
let BEAL_GAUSS_LIMIT_FIELD_LEMMA = prove
 (`!f (c:A) a b.
        field f /\ c IN ring_carrier f /\ ~(c = ring_0 f) /\
        a IN ring_carrier f /\ b IN ring_carrier f
        ==> ring_mul f a b =
            ring_mul f (ring_mul f c a) (ring_mul f (ring_inv f c) b)`,
  FIELD_TAC);;

(* Monotonicity under a kernel that is pure but not bounded by one           *)
let BEAL_GAUSS_KERNEL = prove
 (`!(k:A ring) v (P:flex_price) L M TT U f.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y = ring_sum k (tr_tensor_layout_fmt L)
                         (\x. ring_mul k (TT x) (f (ixpair x y))))
        ==> rh_bot_le (P M U)
              (rh_bot_add (P L TT)
                 (rh_soft (ixprod (tr_tensor_layout_fmt L)
                                  (tr_tensor_layout_fmt M)) (&0)
                          (\z. rh_log_bot (v (f z)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring) /\ absolute_value k (v:A->real)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_flex_price; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN ixprod (tr_tensor_layout_fmt (L:(S)layout))
                    (tr_tensor_layout_fmt (M:(S)layout))
        ==> (f:idx->A) z IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `!z. z IN ixprod (tr_tensor_layout_fmt (L:(S)layout))
                    (tr_tensor_layout_fmt (M:(S)layout))
        ==> (f:idx->A) z = ring_0 k`
  THENL
   [ASM_SMT_TAC[RH_BOT_LE; RH_FLEX_PRICE_VAL_EQ_BOT; RING_SUM_EQ_0;
     TR_BASIC_IXPAIR_IN_IXPROD; RING_MUL_RZERO; RING_SUM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `z0:idx` STRIP_ASSUME_TAC o
    REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
  MP_TAC(ISPECL
   [`ixprod (tr_tensor_layout_fmt (L:(S)layout))
            (tr_tensor_layout_fmt (M:(S)layout))`;
    `\z:idx. SOME((v:A->real) (f z))`] RH_PRICE_SUM_EXISTS_MAX_LEMMA) THEN
  ANTS_TAC THENL
   [SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_TENSOR_LAYOUT_FINITE] THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RH_BOT_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z1:idx` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `c = (f:idx->A) z1` THEN
  SUBGOAL_THEN `(c:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  TRANS_TAC RH_BOT_LE_TRANS `rh_bot_add (rh_log_bot ((v:A->real) c))
    ((P:flex_price) L TT)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL RH_FLEX_PRICE_VAL_SMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RH_FLEX_PRICE_MONO_KERNEL THEN
    MAP_EVERY EXISTS_TAC
     [`k:A ring`; `v:A->real`;
      `\z:idx. ring_mul k (ring_inv k c) ((f:idx->A) z)`] THEN
    ASM_SIMP_TAC[RING_MUL; BEAL_GAUSS_LIMIT_PURE_SMUL; RING_INV] THEN
    CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; RING_INV; ABSOLUTE_VALUE_INV;
        TR_BASIC_IXPAIR_IN_IXPROD] THEN
      ASM_SMT_TAC[REAL_MUL_SYM; real_div; REAL_LE_LDIV_EQ;
        TR_BASIC_IXPAIR_IN_IXPROD; ABSOLUTE_VALUE_POS_LT];
      ASM_SMT_TAC[RING_SUM_EQ; BEAL_GAUSS_LIMIT_FIELD_LEMMA;
        TR_BASIC_IXPAIR_IN_IXPROD; ABSOLUTE_VALUE_0; ABSOLUTE_VALUE_POS_LT]];
    ASM_SMT_TAC[RH_BOT_ADD_SYM; RH_BOT_LE_ADD2; RH_BOT_LE_REFL; RH_LE_SOFT;
      TR_BASIC_FINITE_IXPROD; TR_TENSOR_LAYOUT_FINITE]]);;

(* A bounded real family converges along an ultrafilter (the statement of    *)
(* BEAL_NETS_ULTRAFILTER_REAL_LIMIT, from RH_PRICE_LIMIT_COMPACT)            *)
let BEAL_GAUSS_LIMIT_REAL_LIMIT = prove
 (`!(u:(I)net) f a b.
        lib_ultrafilter u /\ eventually (\i. a <= f i /\ f i <= b) u
        ==> ?c. a <= c /\ c <= b /\ (f ---> c) u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:(I)net`; `euclideanreal`; `f:I->real`;
                 `real_interval[a,b]`] RH_PRICE_LIMIT_COMPACT) THEN
  ASM_REWRITE_TAC[COMPACT_IN_EUCLIDEANREAL_INTERVAL; IN_REAL_INTERVAL;
                  GSYM tendsto_real_def] THEN
  MESON_TAC[]);;

(* The limit of bounded absolute values along an ultrafilter is an absolute  *)
(* value                                                                     *)
let BEAL_GAUSS_AV_LIMIT = prove
 (`!(a:A ring) (kk:I->B ring) u ph w.
        field a /\ (!i. field (kk i)) /\ lib_ultrafilter u /\
        rh_price_model a kk u ph /\
        (!i. absolute_value (kk i) (w i)) /\
        (!x. x IN ring_carrier a
             ==> ?b. eventually (\i. w i (ph i x) <= b) u)
        ==> ?v. absolute_value a v /\
                !x. x IN ring_carrier a
                    ==> ((\i. w i (ph i x)) ---> v x) u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~trivial_limit (u:(I)net)` ASSUME_TAC THENL
   [ASM_SMT_TAC[lib_ultrafilter]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier a
        ==> eventually (\i. &0 <= (w:I->B->real) i ((ph:I->A->B) i x)) u`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_LIMIT_CARRIER; EVENTUALLY_MONO;
     ABSOLUTE_VALUE_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier a
        ==> ?l. ((\i. (w:I->B->real) i ((ph:I->A->B) i x)) ---> l) u`
  MP_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_LIMIT_REAL_LIMIT; EVENTUALLY_AND];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `v:A->real`) THEN EXISTS_TAC `v:A->real` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier a /\ y IN ring_carrier a
          ==> (v:A->real) (ring_mul a x y) = v x * v y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`u:(I)net`; `\i. (w:I->B->real) i ((ph:I->A->B) i (ring_mul a x y))`]
     REALLIM_UNIQUE) THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC `\i. (w:I->B->real) i ((ph:I->A->B) i x) * w i (ph i y)` THEN
    CONJ_TAC THENL
     [MP_TAC(INST [`u:(I)net`,`l:(I)net`] (SPEC_ALL RH_PRICE_LIMIT_MUL)) THEN
      MAP_EVERY (fun t -> MP_TAC(INST [`u:(I)net`,`l:(I)net`; t,`x:A`]
        (SPEC_ALL RH_PRICE_LIMIT_CARRIER))) [`x:A`; `y:A`] THEN
      ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
      ASM_SMT_TAC[EVENTUALLY_MONO; ABSOLUTE_VALUE_MUL];
      MATCH_MP_TAC REALLIM_MUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(v:A->real) (ring_0 a) = &0 /\ v (ring_1 a) = &1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`u:(I)net`; `\i. (w:I->B->real) i ((ph:I->A->B) i (ring_0 a))`]
       REALLIM_UNIQUE);
      MATCH_MP_TAC(ISPECL
       [`u:(I)net`; `\i. (w:I->B->real) i ((ph:I->A->B) i (ring_1 a))`]
       REALLIM_UNIQUE)] THEN
    ASM_SMT_TAC[RING_0; RING_1; REALLIM_EVENTUALLY; RH_PRICE_LIMIT_ZERO;
      RH_PRICE_LIMIT_ONE; EVENTUALLY_MONO; ABSOLUTE_VALUE_0;
      ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[absolute_value] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL
       [`u:(I)net`; `\i. (w:I->B->real) i ((ph:I->A->B) i x)`]
       REALLIM_LBOUND) THEN
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[RING_INV; FIELD_MUL_RINV]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL
     [`u:(I)net`; `\i. (w:I->B->real) i ((ph:I->A->B) i (ring_add a x y))`;
      `\i. (w:I->B->real) i ((ph:I->A->B) i x) + w i (ph i y)`]
     REALLIM_LE) THEN
    ASM_SIMP_TAC[RING_ADD; REALLIM_ADD] THEN
    MP_TAC(INST [`u:(I)net`,`l:(I)net`] (SPEC_ALL RH_PRICE_LIMIT_ADD)) THEN
    MAP_EVERY (fun t -> MP_TAC(INST [`u:(I)net`,`l:(I)net`; t,`x:A`]
      (SPEC_ALL RH_PRICE_LIMIT_CARRIER))) [`x:A`; `y:A`] THEN
    ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; ABSOLUTE_VALUE_TRIANGLE]]);;

(* The continuity of rh_log_bot (RH_CONTINUOUS_LOG_BOT) along a net *)
let BEAL_GAUSS_LIMIT_LOG_BOT = prove
 (`!(l:(I)net) g c.
        (g ---> c) l
        ==> limit rh_bot_topology (\i. rh_log_bot (g i)) (rh_log_bot c) l`,
  ASM_SMT_TAC[tendsto_real_def; CONTINUOUS_MAP_LIMIT; RH_CONTINUOUS_LOG_BOT;
    o_DEF]);;

(* The conditions of a flexible price for the limit, one lemma each (after   *)
(* RH_PRICE_LIMIT_FLEX_ULTRA, _FLEX_BOT, _FLEX_SMUL, _FLEX_KERNEL with       *)
(* convergence of the absolute values in place of tracking): the absolute    *)
(* value is ultrametric                                                      *)
let BEAL_GAUSS_LIMIT_FLEX_ULTRA = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option).
        absolute_value a v /\ ~trivial_limit l /\
        rh_price_model a kk l ph /\
        (!x. x IN ring_carrier a ==> ((\i. w i (ph i x)) ---> v x) l) /\
        (!i. rh_flex_price (kk i) (w i) (P i))
        ==> nonarchimedean_absolute_value a v`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[nonarchimedean_absolute_value] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`l:(I)net`; `\i. (w:I->B->real) i ((ph:I->A->B) i (ring_add a x y))`;
    `\i. max ((w:I->B->real) i ((ph:I->A->B) i x)) (w i (ph i y))`]
   REALLIM_LE) THEN
  ASM_SIMP_TAC[RING_ADD; REALLIM_MAX] THEN
  MP_TAC(SPEC_ALL RH_PRICE_LIMIT_ADD) THEN
  MP_TAC(SPEC_ALL RH_PRICE_LIMIT_CARRIER) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `y:A`] RH_PRICE_LIMIT_CARRIER) THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; RH_FLEX_PRICE_ULTRA;
    nonarchimedean_absolute_value]);;

(* the price is bottom exactly for the zero tensor *)
let BEAL_GAUSS_LIMIT_FLEX_BOT = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option) p L TT.
        absolute_value a v /\ ~trivial_limit l /\
        rh_price_model a kk l ph /\
        (!x. x IN ring_carrier a ==> ((\i. w i (ph i x)) ---> v x) l) /\
        (!i. rh_flex_price (kk i) (w i) (P i)) /\
        rh_price_converges a l ph P p /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a)
        ==> (p L TT = NONE <=>
             !x. x IN tr_tensor_layout_fmt L ==> TT x = ring_0 a)`,
  REPEAT GEN_TAC THEN INTRO_TAC "av ntriv mod vlim flex conv typ" THEN
  REMOVE_THEN "conv" (MP_TAC o SPECL [`L:(S)layout`; `TT:idx->A`] o
    REWRITE_RULE[rh_price_converges]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`]
         RH_PRICE_LIMIT_CARRIER_ALL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN DISCH_THEN(LABEL_TAC "car") THEN
  EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `rh_bot_le (rh_log_bot ((v:A->real) (TT (x0:idx)))) ((p:flex_price) L TT)`
    MP_TAC THENL
     [MATCH_MP_TAC RH_PRICE_LIMIT_LE THEN
      MAP_EVERY EXISTS_TAC
       [`l:(I)net`;
        `\i:I. rh_log_bot ((w:I->B->real) i ((ph:I->A->B) i (TT (x0:idx))))`;
        `\i. (P:I->(S)layout->(idx->B)->real option) i L
               (\x. (ph:I->A->B) i (TT x))`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC BEAL_GAUSS_LIMIT_LOG_BOT THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      USE_THEN "car" MP_TAC THEN
      MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
      ASM_SMT_TAC[RH_FLEX_PRICE_ENTRY_LE_VAL];
      ALL_TAC] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_EQ_0; RH_LOG_BOT_OF_NE_ZERO; RH_BOT_LE];
    DISCH_TAC THEN MATCH_MP_TAC RH_PRICE_LIMIT_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`l:(I)net`;
      `\i. (P:I->(S)layout->(idx->B)->real option) i L
             (\x. (ph:I->A->B) i ((TT:idx->A) x))`;
      `\i:I. (NONE:real option)`] THEN
    ASM_REWRITE_TAC[LIMIT_CONST; RH_BOT_TOPOLOGY_TOPSPACE; IN_UNIV] THEN
    ASM_SMT_TAC[RH_PRICE_LIMIT_ZERO; EVENTUALLY_MONO; RH_FLEX_PRICE_VAL_EQ_BOT;
      RING_0]]);;

(* the price of a scalar multiple *)
let BEAL_GAUSS_LIMIT_FLEX_SMUL = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option) p L c TT.
        ~trivial_limit l /\ rh_price_model a kk l ph /\
        (!x. x IN ring_carrier a ==> ((\i. w i (ph i x)) ---> v x) l) /\
        (!i. rh_flex_price (kk i) (w i) (P i)) /\
        rh_price_converges a l ph P p /\
        c IN ring_carrier a /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a)
        ==> p L (\x. ring_mul a c (TT x)) =
            rh_bot_add (rh_log_bot (v c)) (p L TT)`,
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_price_converges]) THEN
  MATCH_MP_TAC RH_PRICE_LIMIT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`l:(I)net`;
    `\i. (P:I->(S)layout->(idx->B)->real option) i L
           (\x. (ph:I->A->B) i (ring_mul a c ((TT:idx->A) x)))`;
    `\i. rh_bot_add (rh_log_bot ((w:I->B->real) i ((ph:I->A->B) i c)))
           ((P:I->(S)layout->(idx->B)->real option) i L
              (\x. (ph:I->A->B) i ((TT:idx->A) x)))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL];
    ASM_SMT_TAC[RH_LIMIT_BOT_ADD; BEAL_GAUSS_LIMIT_LOG_BOT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`]
         RH_PRICE_LIMIT_CARRIER_ALL) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `c:A`] RH_PRICE_LIMIT_CARRIER) THEN
  MP_TAC(ISPECL [`l:(I)net`;
     `\(x:idx) (i:I). (ph:I->A->B) i (ring_mul a c ((TT:idx->A) x)) =
                      ring_mul ((kk:I->B ring) i) (ph i c) (ph i (TT x))`;
     `tr_tensor_layout_fmt (L:(S)layout)`] RH_PRICE_LIMIT_FORALL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_LIMIT_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; RING_MUL; RH_FLEX_PRICE_VAL_SMUL]);;

(* monotonicity under a kernel bounded by 1: the limit of BEAL_GAUSS_KERNEL *)
let BEAL_GAUSS_LIMIT_FLEX_KERNEL = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option) p L M TT U f.
        absolute_value a v /\ ~trivial_limit l /\
        rh_price_model a kk l ph /\
        (!x. x IN ring_carrier a ==> ((\i. w i (ph i x)) ---> v x) l) /\
        (!i. rh_flex_price (kk i) (w i) (P i)) /\
        rh_price_converges a l ph P p /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a) /\
        tr_tensor_layout_pure a (tr_tensor_layout_prod L M) f /\
        (!x y. x IN tr_tensor_layout_fmt L /\ y IN tr_tensor_layout_fmt M
               ==> v (f (ixpair x y)) <= &1) /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y = ring_sum a (tr_tensor_layout_fmt L)
                         (\x. ring_mul a (TT x) (f (ixpair x y))))
        ==> rh_bot_le (p M U) (p L TT)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x y. x IN tr_tensor_layout_fmt (L:(S)layout) /\
          y IN tr_tensor_layout_fmt (M:(S)layout)
          ==> (f:idx->A) (ixpair x y) IN ring_carrier a`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_prod (L:(S)layout) M`; `f:idx->A`]
         RH_PRICE_MODEL_PURE) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(S)layout)`;
                 `tr_tensor_layout_fmt (M:(S)layout)`;
                 `TT:idx->A`; `U:idx->A`; `f:idx->A`]
         RH_PRICE_MODEL_TRANSFER) THEN
  MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `l:(I)net`; `ph:I->A->B`;
                 `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`]
         RH_PRICE_LIMIT_CARRIER_ALL) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; IMP_IMP;
    GSYM EVENTUALLY_AND] THEN DISCH_THEN(LABEL_TAC "ev") THEN
  RULE_ASSUM_TAC(REWRITE_RULE[rh_price_converges]) THEN
  TRANS_TAC RH_BOT_LE_TRANS `rh_bot_add ((p:flex_price) L TT)
    (rh_soft (ixprod (tr_tensor_layout_fmt (L:(S)layout)) (tr_tensor_layout_fmt
    (M:(S)layout))) (&0) (\z. rh_log_bot ((v:A->real) ((f:idx->A) z))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRICE_LIMIT_LE THEN
    MAP_EVERY EXISTS_TAC
     [`l:(I)net`;
      `\i. (P:I->(S)layout->(idx->B)->real option) i M
             (\y. (ph:I->A->B) i ((U:idx->A) y))`;
      `\i. rh_bot_add
             ((P:I->(S)layout->(idx->B)->real option) i L
                (\x. (ph:I->A->B) i ((TT:idx->A) x)))
             (rh_soft (ixprod (tr_tensor_layout_fmt (L:(S)layout))
                              (tr_tensor_layout_fmt (M:(S)layout))) (&0)
                (\z. rh_log_bot ((w:I->B->real) i (ph i ((f:idx->A) z)))))`] THEN
    ASM_SIMP_TAC[RING_SUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RH_LIMIT_BOT_ADD THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC RH_LIMIT_SOFT THEN
      ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_TENSOR_LAYOUT_FINITE; REAL_LE_REFL;
        TR_BASIC_FORALL_IN_IXPROD; BEAL_GAUSS_LIMIT_LOG_BOT];
      ALL_TAC] THEN
    USE_THEN "ev" MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(kk:I->B ring) i`; `(w:I->B->real) i`;
      `(P:I->(S)layout->(idx->B)->real option) i`;
      `L:(S)layout`; `M:(S)layout`;
      `\x. (ph:I->A->B) i ((TT:idx->A) x)`;
      `\y. (ph:I->A->B) i ((U:idx->A) y)`;
      `\z. (ph:I->A->B) i ((f:idx->A) z)`] BEAL_GAUSS_KERNEL) THEN
    ASM_SIMP_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM(CONJUNCT2(SPEC_ALL RH_BOT_ADD_LID))] THEN
    MATCH_MP_TAC RH_BOT_LE_ADD2 THEN
    SIMP_TAC[RH_BOT_LE_REFL; RH_SOFT_ZERO; RH_PRICE_DEFS_SUP_LE_LEMMA;
      TR_BASIC_FINITE_IXPROD; TR_TENSOR_LAYOUT_FINITE;
      TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[RH_LOG_BOT_ONE; RH_LOG_BOT_MONO; ABSOLUTE_VALUE_POS]]);;

(* A pointwise limit of flexible prices along a model whose absolute values  *)
(* converge is a flexible price                                              *)
let BEAL_GAUSS_FLEX_PRICE = prove
 (`!(a:A ring) (kk:I->B ring) l ph w v
    (P:I->(S)layout->(idx->B)->real option) p.
        field a /\ absolute_value a v /\ ~trivial_limit l /\
        rh_price_model a kk l ph /\
        (!x. x IN ring_carrier a ==> ((\i. w i (ph i x)) ---> v x) l) /\
        (!i. rh_flex_price (kk i) (w i) (P i)) /\
        rh_price_converges a l ph P p
        ==> rh_flex_price a v p`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[rh_flex_price] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_LIMIT_FLEX_ULTRA];
    ASM_SMT_TAC[BEAL_GAUSS_LIMIT_FLEX_BOT];
    ASM_SMT_TAC[RH_PRICE_LIMIT_FLEX_TMUL];
    ASM_SMT_TAC[BEAL_GAUSS_LIMIT_FLEX_SMUL];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_GAUSS_LIMIT_FLEX_KERNEL THEN
    ASM_SMT_TAC[]]);;

let BEAL_GAUSS_PRICE_LIMIT = prove
 (`!(a:A ring) (kk:I->B ring) u ph w (W:(S->bool)->real)
    (P:I->(S)layout->(idx->B)->real option).
        field a /\ lib_ultrafilter u /\ rh_price_model a kk u ph /\
        (!x. x IN ring_carrier a
             ==> ?b. eventually (\i. w i (ph i x) <= b) u) /\
        (!i. rh_price (kk i) W (w i) (P i))
        ==> ?v Q. rh_price a W v Q /\
                  (!x. x IN ring_carrier a
                       ==> ((\i. w i (ph i x)) ---> v x) u) /\
                  rh_price_converges a u ph P Q`,
  REPEAT GEN_TAC THEN INTRO_TAC "fld ultra mod bdd price" THEN
  SUBGOAL_THEN `~trivial_limit (u:(I)net)` ASSUME_TAC THENL
   [ASM_SMT_TAC[lib_ultrafilter]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. rh_flex_price ((kk:I->B ring) i) ((w:I->B->real) i)
                      ((P:I->(S)layout->(idx->B)->real option) i)`
  ASSUME_TAC THENL [ASM_SMT_TAC[RH_PRICE_FLEX_PRICE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. field ((kk:I->B ring) i)) /\
    (!i. absolute_value (kk i) ((w:I->B->real) i))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_FIELD; RH_FLEX_PRICE_ULTRA;
                  NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_GAUSS_AV_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:A->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `v:A->real` THEN
  REMOVE_THEN "bdd" (X_CHOOSE_TAC `d:A->real` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  SUBGOAL_THEN
   `!(L:(S)layout) (TT:idx->A).
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier a)
        ==> ?y. limit rh_bot_topology
                  (\i. (P:I->(S)layout->(idx->B)->real option) i L
                         (\x. (ph:I->A->B) i (TT x))) y u`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`u:(I)net`; `rh_bot_topology`;
      `\i. (P:I->(S)layout->(idx->B)->real option) i L
             (\x. (ph:I->A->B) i ((TT:idx->A) x))`;
      `{y | rh_bot_le y
              (SOME(sum (tr_tensor_layout_fmt (L:(S)layout))
                     (\y. abs(rh_bot_unbot (&0)
                            (rh_log_bot ((d:A->real) ((TT:idx->A) y))))) +
                    (W:(S->bool)->real)
                      ((ARB:S) INSERT tr_tensor_layout_supp L) *
                    lib_rlog(&(CARD (tr_tensor_layout_fmt L)))))}`]
     RH_PRICE_LIMIT_COMPACT) THEN
    ANTS_TAC THENL [ALL_TAC; SMT_TAC[]] THEN
    ASM_REWRITE_TAC[RH_BOT_TOPOLOGY_COMPACT_LE; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`u:(I)net`;
       `\(x:idx) (i:I). (w:I->B->real) i ((ph:I->A->B) i ((TT:idx->A) x)) <=
                        (d:A->real) (TT x)`;
       `tr_tensor_layout_fmt (L:(S)layout)`] RH_PRICE_LIMIT_FORALL) THEN
    MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `u:(I)net`; `ph:I->A->B`;
                   `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`]
           RH_PRICE_LIMIT_CARRIER_ALL) THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM RH_BOT_ADD] THEN
    MATCH_MP_TAC RH_PRICE_VAL_LE_OF_ENTRY_LE THEN
    MAP_EVERY EXISTS_TAC [`(kk:I->B ring) i`; `(w:I->B->real) i`] THEN
    ASM_SIMP_TAC[FINITE_INSERT; TR_TENSOR_LAYOUT_FINITE_SUPP; ETA_AX;
                 NOT_INSERT_EMPTY; SET_RULE `!(a:S) s. s SUBSET (a INSERT s)`] THEN
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    MATCH_MP_TAC RH_BOT_LE_TRANS THEN
    EXISTS_TAC `rh_log_bot ((d:A->real) ((TT:idx->A) x))` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_LOG_BOT_MONO; ABSOLUTE_VALUE_POS];
      MP_TAC(ISPECL [`tr_tensor_layout_fmt (L:(S)layout)`;
                     `\y. (d:A->real) ((TT:idx->A) y)`; `x:idx`]
             RH_PRICE_LIMIT_LOG_BOUND) THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE]];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV o BINDER_CONV)
   [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:flex_price` (LABEL_TAC "lim")) THEN
  EXISTS_TAC `Q:flex_price` THEN
  SUBGOAL_THEN
   `rh_price_converges a u (ph:I->A->B)
      (P:I->(S)layout->(idx->B)->real option)
      (Q:flex_price)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[rh_price_converges]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "price" (MP_TAC o SPEC `i0:I`) THEN
  REWRITE_TAC[rh_price] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_GAUSS_FLEX_PRICE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  MATCH_MP_TAC RH_PRICE_LIMIT_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`u:(I)net`;
    `\i. (P:I->(S)layout->(idx->B)->real option) i L
           (\x. (ph:I->A->B) i (ring_sum a J (\j. (TT:idx->idx->A) j x)))`;
    `\i. rh_soft J ((W:(S->bool)->real) s)
           (\j. (P:I->(S)layout->(idx->B)->real option) i L
                  (\x. (ph:I->A->B) i ((TT:idx->idx->A) j x)))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM];
    MATCH_MP_TAC RH_LIMIT_SOFT THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_PRICE_LIMIT_ZERO) THEN
  MP_TAC(ISPECL [`u:(I)net`;
     `\(x:idx) (i:I). (ph:I->A->B) i (ring_sum a J (\j. (TT:idx->idx->A) j x)) =
                      ring_sum ((kk:I->B ring) i) J (\j. ph i (TT j x))`;
     `tr_tensor_layout_fmt (L:(S)layout)`] RH_PRICE_LIMIT_FORALL) THEN
  MP_TAC(ISPECL [`u:(I)net`;
     `\(j:idx) (i:I). !x. x IN tr_tensor_layout_fmt (L:(S)layout)
                          ==> (ph:I->A->B) i ((TT:idx->idx->A) j x) IN
                              ring_carrier ((kk:I->B ring) i)`;
     `J:idx->bool`] RH_PRICE_LIMIT_FORALL) THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`a:A ring`; `kk:I->B ring`; `u:(I)net`; `ph:I->A->B`;
                   `tr_tensor_layout_fmt (L:(S)layout)`;
                   `(TT:idx->idx->A) j`] RH_PRICE_LIMIT_CARRIER_ALL) THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "typ") THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RH_PRICE_MODEL_SUM];
    ALL_TAC] THEN
  USE_THEN "typ" MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `(P:I->(S)layout->(idx->B)->real option) i L
      (\x. ring_sum ((kk:I->B ring) i) J
             (\j. (ph:I->A->B) i ((TT:idx->idx->A) j x)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; RING_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(kk:I->B ring) i`; `W:(S->bool)->real`; `(w:I->B->real) i`;
                 `(P:I->(S)layout->(idx->B)->real option) i`;
                 `J:idx->bool`; `s:S->bool`; `L:(S)layout`;
                 `\(j:idx) (x:idx). (ph:I->A->B) i ((TT:idx->idx->A) j x)`]
         RH_PRICE_DIRECT) THEN
  ASM_SMT_TAC[rh_is_block]);;

type_invention_error := false;;
