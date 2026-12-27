(* ========================================================================= *)
(* Pricing a tagged family. A tagged object is the object of the stamp of    *)
(* its payloads (RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_EQ_STAMP); if every      *)
(* payload is nonzero of price r, the tagged object costs at least r plus    *)
(* the width of the tag sites times the bits of the tags                     *)
(* (RH_REFLECTION_MIRROR_TWIST_TAG_LOWER, the uniform case of the copy       *)
(* law); some part of a partition of the tags keeps the price up to the      *)
(* width of a site family covering the support times the bits of the parts   *)
(* (RH_REFLECTION_MIRROR_TWIST_TAG_PARTITION).                               *)
(*                                                                           *)
(* Encoding (RH/rh_reflection_mirror_twist_tag.ml,                           *)
(* Tensor/rh_tensor_rate_basic.ml, Tensor/rh_tensor_rate_price_laws.ml and   *)
(* Tensor/rh_tensor_rate_copy_law.ml).                                       *)
(* - Coefficients are a ring k:A ring with field k; the price p is a log     *)
(*   price (tr_schanuel_tensor_price_is_price k p); the tag sites are        *)
(*   b:B->S on a finite nonempty set Bs of any type; the tags are a finite   *)
(*   set Is of idx (not empty in RH_REFLECTION_MIRROR_TWIST_TAG_LOWER); the  *)
(*   payloads are t:idx->idx->A with values in the carrier on the format.    *)
(*   The tagged object is rh_reflection_mirror_twist_tag_obj k Bs b Is L t;  *)
(*   the stamp is rh_tensor_rate_stamp k L Is t Bs b; the width of the tag   *)
(*   sites is tr_schanuel_tensor_price_price_width k p Bs b; the bits are    *)
(*   tr_tensor_bits.                                                         *)
(* - RH_REFLECTION_MIRROR_TWIST_TAG_LOWER: that the price has rates          *)
(*   (rh_tensor_rate_is_rates k (:S) p) and the copy law are no hypotheses:  *)
(*   the proof cites RH_TENSOR_RATE_FULL_RATES                               *)
(*   (Tensor/rh_tensor_rate_full_width.ml) and the theorem                   *)
(*   RH_TENSOR_RATE_ENTROPY_COPY_LAW, which states                           *)
(*   rh_tensor_rate_copy_law (:A) (:S) (RH/rh_tensor_rate_entropy.ml).       *)
(* - RH_REFLECTION_MIRROR_TWIST_TAG_PARTITION: the parts and the covering    *)
(*   sites are indexed by finite nonempty sets Fs:F->bool and Ds:D->bool of  *)
(*   any types, with f mapping the tags into Fs and sites:D->S; the set of   *)
(*   the covering sites is IMAGE sites Ds; the tags of the part a are the    *)
(*   i IN Is with f i = a (the family t restricted to it).                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_twist_tag.ml";;
needs "Tensor/rh_tensor_rate_price_laws.ml";;
needs "Tensor/rh_tensor_rate_copy_law.ml";;
needs "Tensor/rh_tensor_rate_blocks.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
needs "Tensor/rh_tensor_rate_full_width.ml";;
needs "RH/rh_tensor_rate_entropy.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_EQ_STAMP = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) (L:(S)layout) (Is:idx->bool)
    (t:idx->idx->A).
        field k /\ FINITE Bs /\ FINITE Is /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k)
        ==> rh_reflection_mirror_twist_tag_obj k Bs b Is L t =
            tr_schanuel_tensor_price_raw_obj k
              (rh_tensor_rate_stamp k L Is t Bs b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_tag_obj; rh_tensor_rate_stamp] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO THEN
  EXISTS_TAC `\x:idx. x` THEN REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_ID] THEN
  CONJ_TAC THENL [REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; rh_reflection_mirror_twist_tag;
              TR_TENSOR_TMUL_APPLY] THEN
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_ENUM_INJ = prove
 (`!(s:F->bool).
        FINITE s /\ ~(s = {})
        ==> ?Js (g:idx->F). FINITE Js /\ ~(Js = {}) /\ IMAGE g Js = s /\
                            (!x y. x IN Js /\ y IN Js /\ g x = g y ==> x = y) /\
                            CARD Js = CARD s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ixnums (CARD (s:F->bool))`; `s:F->bool`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:idx->F` (X_CHOOSE_THEN `h:F->idx` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`ixnums (CARD (s:F->bool))`; `g:idx->F`] THEN
  REWRITE_TAC[TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[TR_BASIC_CARD_IXNUMS; CARD_CLAUSES; CARD_EQ_0];
    ASM SET_TAC[];
    ASM_MESON_TAC[]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_ENUM = prove
 (`!(s:S->bool).
        FINITE s /\ ~(s = {})
        ==> ?Ia (a:idx->S). FINITE Ia /\ ~(Ia = {}) /\ IMAGE a Ia = s`,
  ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_ENUM_INJ]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_DELTA = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Bs:B->bool) (b:B->S) Is j.
        tr_schanuel_tensor_price_is_price k p /\ FINITE Bs /\ FINITE Is /\ j IN Is
        ==> tr_schanuel_tensor_price_raw k
              (tr_tensor_layout_shared Bs b Is,
               \y. if y = ixfun Bs (\i. j) then ring_1 k else ring_0 k) /\
            ~(tr_schanuel_tensor_price_raw_obj k
                (tr_tensor_layout_shared Bs b Is,
                 \y. if y = ixfun Bs (\i. j) then ring_1 k else ring_0 k) =
              tr_schanuel_tensor_price_obj_zero k) /\
            p (tr_schanuel_tensor_price_raw_obj k
                 (tr_tensor_layout_shared Bs b Is,
                  \y. if y = ixfun Bs (\i. j) then ring_1 k else ring_0 k)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_raw (k:A ring)
      (tr_tensor_layout_shared (Bs:B->bool) (b:B->S) Is,
       \y. if y = ixfun Bs (\i. j) then ring_1 k else ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw; RING_0; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE; TR_TENSOR_LAYOUT_REL_SHARED;
      TR_BASIC_IXFUN_IN_IXPI; FIELD_NONTRIVIAL; tr_schanuel_tensor_price_is_price];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_PRICE_PURE_COST THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_EQ; TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_LOCAL_CONST;
      TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXFUN_IN_IXPI]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_LOWER = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Bs:B->bool) (b:B->S)
    (L:(S)layout) (Is:idx->bool) (t:idx->idx->A) (r:real).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\ ~(Is = {}) /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k) /\
        (!i. i IN Is
             ==> ~(tr_schanuel_tensor_price_raw_obj k (L,t i) =
                   tr_schanuel_tensor_price_obj_zero k)) /\
        (!i. i IN Is ==> p (tr_schanuel_tensor_price_raw_obj k (L,t i)) = r)
        ==> tr_schanuel_tensor_price_price_width k p Bs b * tr_tensor_bits Is +
            r <= p (rh_reflection_mirror_twist_tag_obj k Bs b Is L t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_is_price]; ALL_TAC] THEN
  SUBGOAL_THEN `rh_tensor_rate_is_rates (k:A ring) (:S) p` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_TENSOR_RATE_FULL_RATES]; ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (b:B->S) Bs` RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_ENUM) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ia:idx->bool` (X_CHOOSE_THEN `a:idx->S`
    STRIP_ASSUME_TAC)) THEN
  ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_EQ_STAMP] THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_price_width (k:A ring) p Bs (b:B->S) =
    rh_tensor_rate_rates_width k p (Ia:idx->bool) (a:idx->S)`
  SUBST1_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_rates_width; GSYM tr_schanuel_tensor_price_price_width;
      GSYM REAL_LE_ANTISYM] THEN ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_WIDTH_MONO];
    ALL_TAC] THEN
  REWRITE_TAC[rh_tensor_rate_stamp] THEN
  MP_TAC(SPECL
   [`k:A ring`; `p:(S)layout#(idx->A)->real`;
    `tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_shared (Bs:B->bool) (b:B->S) Is)`;
    `Is:idx->bool`;
    `\j. tr_tensor_tmul (k:A ring) ((t:idx->idx->A) j)
           (\y. if y = ixfun (Bs:B->bool) (\i. j) then ring_1 k else ring_0 k)`;
    `Ia:idx->bool`; `a:idx->S`]
   (REWRITE_RULE[rh_tensor_rate_copy_law]
     RH_TENSOR_RATE_ENTROPY_COPY_LAW)) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_LAYOUT_REL_PROD; RING_MUL;
         TR_BASIC_IXPROD_FST_SND; RING_0; RING_1];
        ALL_TAC] THEN
      ASM_SMT_TAC[rh_tensor_rate_reads; TR_TENSOR_LAYOUT_REL_PROD;
        TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_TMUL_APPLY; RING_MUL_RZERO; TR_BASIC_IXPROD_FST_SND;
        EXTENSION; IN_IMAGE; TR_BASIC_IXAPP_IXFUN];
    SUBGOAL_THEN
       `!j. j IN Is
            ==> p (tr_schanuel_tensor_price_raw_obj (k:A ring)
                     (tr_tensor_layout_prod (L:(S)layout)
                        (tr_tensor_layout_shared (Bs:B->bool) (b:B->S) Is),
                      tr_tensor_tmul k ((t:idx->idx->A) j)
                        (\y. if y = ixfun Bs (\i. j) then ring_1 k else ring_0 k))) = r:real`
      ASSUME_TAC THENL
    [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
     MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_DELTA) THEN
         ASM_SMT_TAC[tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
           tr_schanuel_tensor_price_raw_prod; TR_SCHANUEL_TENSOR_PRICE_PRICE_MUL;
           TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
     DISCH_THEN(MP_TAC o SPEC `\j:idx. inv(&(CARD (Is:idx->bool)))` o CONJUNCT2) THEN
       REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN CONJ_TAC THENL
      [X_GEN_TAC `j:idx` THEN STRIP_TAC THEN
         MP_TAC(MP (SPEC `j:idx` (ASSUME
          `!i. i IN Is
               ==> ~(tr_schanuel_tensor_price_raw_obj (k:A ring) (L:(S)layout,(t:idx->idx->A) i) =
                     tr_schanuel_tensor_price_obj_zero k)`)) (ASSUME `(j:idx) IN Is`)) THEN
         REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE] THEN
         DISCH_THEN(X_CHOOSE_THEN `x0:idx` STRIP_ASSUME_TAC) THEN
         EXISTS_TAC `ixpair x0 (ixfun (Bs:B->bool) (\i. (j:idx)))` THEN
         ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
                      TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
                      TR_TENSOR_TMUL_APPLY; RING_MUL_RID];
       ASM_SIMP_TAC[SUM_CONST; REAL_MUL_RINV; REAL_OF_NUM_EQ; CARD_EQ_0]];
      DISCH_THEN(fun th -> MATCH_MP_TAC(MATCH_MP
          (REAL_ARITH `!a b c:real. a <= c ==> b = a ==> b <= c`) th)) THEN
        SUBGOAL_THEN
         `sum Is (\j. inv (&(CARD (Is:idx->bool))) *
                      (p:(S)layout#(idx->A)->real)
                      (tr_schanuel_tensor_price_raw_obj (k:A ring)
                         (tr_tensor_layout_prod (L:(S)layout)
                            (tr_tensor_layout_shared (Bs:B->bool) (b:B->S) Is),
                          tr_tensor_tmul k ((t:idx->idx->A) j)
                            (\y. if y = ixfun Bs (\i. j) then ring_1 k else ring_0 k)))) =
          sum Is (\j. inv (&(CARD Is)) * r)`
        SUBST1_TAC THENL
         [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[SUM_CONST; tr_tensor_bits; rh_tensor_rate_logb2; LIB_RLOG_INV;
                     LIB_RLOG_NUM; CARD_EQ_0] THEN
        SUBGOAL_THEN `&(CARD (Is:idx->bool)) * inv (&(CARD Is)) = &1` MP_TAC THENL
         [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0]; ALL_TAC] THEN
        CONV_TAC REAL_FIELD]]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_DECOMP = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) (L:(S)layout) Is (t:idx->idx->A)
    (Fs:F->bool) (f:idx->F) Js (g:idx->F).
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\ FINITE Js /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k) /\
        (!i. i IN Is ==> f i IN Fs) /\ IMAGE g Js = Fs /\
        (!x y. x IN Js /\ y IN Js /\ g x = g y ==> x = y)
        ==> rh_reflection_mirror_twist_tag_obj k Bs b Is L t =
            tr_schanuel_tensor_price_raw_obj k
              (tr_tensor_layout_prod L (tr_tensor_layout_shared Bs b Is),
               \z. ring_sum k Js
                     (\j. rh_reflection_mirror_twist_tag k Bs Is
                            (\i x. if f i = g j then t i x else ring_0 k) z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[rh_reflection_mirror_twist_tag_obj] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO THEN
  EXISTS_TAC `\x:idx. x` THEN REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_ID] THEN
  CONJ_TAC THENL [REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
               TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY X_GEN_TAC [`x:idx`; `r:idx`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`; `t:idx->idx->A`;
                 `x:idx`; `r:idx`; `b0:B`] RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!j. rh_reflection_mirror_twist_tag (k:A ring) (Bs:B->bool) Is
          (\i x. if (f:idx->F) i = (g:idx->F) (j:idx) then (t:idx->idx->A) i x else ring_0 k)
          (ixpair x r) =
        if (!a. a IN Bs ==> ixapp Bs r a = ixapp Bs r b0)
        then (if f (ixapp Bs r b0) = g j then t (ixapp Bs r b0) x else ring_0 k)
        else ring_0 k`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`;
      `\i x. if (f:idx->F) i = g (j:idx) then (t:idx->idx->A) i x else ring_0 (k:A ring)`;
      `x:idx`; `r:idx`; `b0:B`] RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA)) THEN
    ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ABBREV_TAC `i0 = ixapp (Bs:B->bool) r b0` THEN
    SUBGOAL_THEN `(i0:idx) IN Is` ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
      ALL_TAC] THEN
    SUBGOAL_THEN `?j0. j0 IN Js /\ (g:idx->F) j0 = f (i0:idx)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum (k:A ring) (Js:idx->bool) (\j. if j = (j0:idx) then (t:idx->idx->A) i0 x else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA];
      ASM_SMT_TAC[RING_SUM_EQ]];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN SIMP_TAC[]]);;
let RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_PART = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) (L:(S)layout) (Is:idx->bool)
    (t:idx->idx->A) (f:idx->F) a.
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k)
        ==> tr_schanuel_tensor_price_obj_res k
              (rh_reflection_mirror_twist_tag_obj k Bs b {i | i IN Is /\ f i = a} L t)
              (tr_schanuel_tensor_price_raw_obj (k:A ring) (tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_shared (Bs:B->bool) (b:B->S) (Is:idx->bool)), rh_reflection_mirror_twist_tag k Bs Is (\i x. if (f:idx->F) i = a then (t:idx->idx->A) i x else ring_0 k))) /\
            tr_schanuel_tensor_price_obj_res k (tr_schanuel_tensor_price_raw_obj (k:A ring) (tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_shared (Bs:B->bool) (b:B->S) (Is:idx->bool)), rh_reflection_mirror_twist_tag k Bs Is (\i x. if (f:idx->F) i = a then (t:idx->idx->A) i x else ring_0 k)))
              (rh_reflection_mirror_twist_tag_obj k Bs b {i | i IN Is /\ f i = a} L t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `b0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `FINITE {i | i IN Is /\ (f:idx->F) i = a}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT]; ALL_TAC] THEN
  SIMP_TAC[rh_reflection_mirror_twist_tag_obj; GSYM(ISPECL [`k:A ring`;
    `(:S)`] RH_TENSOR_RATE_TENSOR_CLASS_EQ); RH_TENSOR_RATE_OBJS_UNIV;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; tr_schanuel_tensor_price_raw;
    RH_REFLECTION_MIRROR_TWIST_TAG_IN] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_TENSOR_CLASS_EMBED THEN
  EXISTS_TAC `\x:idx. x` THEN ASM_SIMP_TAC[SUBSET_UNIV; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_SHARED] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
     TR_BASIC_IN_IXPROD; TR_BASIC_IN_IXPI];
    REWRITE_TAC[rh_reflection_mirror_twist_tag; RING_SUM];
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `r:idx`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ixapp (Bs:B->bool) r b0 IN Is /\ (f:idx->F) (ixapp Bs r b0) = a`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`;
                   `\i x. if (f:idx->F) i = a then (t:idx->idx->A) i x else ring_0 (k:A ring)`;
                   `x:idx`; `r:idx`; `b0:B`] RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
    ASM_SMT_TAC[RING_0; RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA; TR_BASIC_IN_IXPI];
    REWRITE_TAC[IMP_CONJ; TR_BASIC_FORALL_IN_IXPROD] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `r:idx`] THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`;
                   `\i x. if (f:idx->F) i = a then (t:idx->idx->A) i x else ring_0 (k:A ring)`;
                   `x:idx`; `r:idx`; `b0:B`] RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
    ASM_SMT_TAC[RING_0; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_IN_IXPI]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_PARTITION = prove
 (`!(k:A ring) (p:(S)layout#(idx->A)->real) (Bs:B->bool) (b:B->S)
    (L:(S)layout) (Is:idx->bool) (t:idx->idx->A) (Fs:F->bool) (f:idx->F)
    (Ds:D->bool) (sites:D->S).
        tr_schanuel_tensor_price_is_price k p /\
        FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        FINITE Fs /\ ~(Fs = {}) /\ FINITE Ds /\ ~(Ds = {}) /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k) /\
        (!i. i IN Is ==> f i IN Fs) /\
        tr_tensor_layout_supp
          (tr_tensor_layout_prod L (tr_tensor_layout_shared Bs b Is))
        SUBSET IMAGE sites Ds /\
        ~(rh_reflection_mirror_twist_tag_obj k Bs b Is L t =
          tr_schanuel_tensor_price_obj_zero k)
        ==> ?a. a IN Fs /\
                ~(rh_reflection_mirror_twist_tag_obj k Bs b
                    {i | i IN Is /\ f i = a} L t =
                  tr_schanuel_tensor_price_obj_zero k) /\
                p (rh_reflection_mirror_twist_tag_obj k Bs b Is L t) <=
                p (rh_reflection_mirror_twist_tag_obj k Bs b
                     {i | i IN Is /\ f i = a} L t) +
                tr_schanuel_tensor_price_price_width k p Ds sites *
                tr_tensor_bits Fs`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:A ring)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_is_price]; ALL_TAC] THEN
  MP_TAC(ISPEC `Fs:F->bool` RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_ENUM_INJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Js:idx->bool` (X_CHOOSE_THEN `g:idx->F` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_DECOMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
   [`k:A ring`; `p:(S)layout#(idx->A)->real`; `tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_shared (Bs:B->bool) (b:B->S) (Is:idx->bool))`; `Js:idx->bool`;
    `\j. rh_reflection_mirror_twist_tag (k:A ring) (Bs:B->bool) Is
           (\i x. if (f:idx->F) i = (g:idx->F) j then (t:idx->idx->A) i x
                  else ring_0 k)`;
    `Ds:D->bool`; `sites:D->S`] TR_SCHANUEL_TENSOR_PRICE_PRICE_SUM_HIT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[rh_reflection_mirror_twist_tag; RING_SUM];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(g:idx->F) j` THEN
  MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `b:B->S`; `L:(S)layout`; `Is:idx->bool`;
                 `t:idx->idx->A`; `f:idx->F`; `(g:idx->F) j`]
    RH_REFLECTION_MIRROR_TWIST_TAG_PRICE_PART) THEN
  ABBREV_TAC `m = tr_schanuel_tensor_price_raw_obj (k:A ring)
     (tr_tensor_layout_prod (L:(S)layout) (tr_tensor_layout_shared (Bs:B->bool) (b:B->S) Is),
      rh_reflection_mirror_twist_tag k Bs Is
        (\i x. if (f:idx->F) i = (g:idx->F) j then (t:idx->idx->A) i x else ring_0 k))` THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_reflection_mirror_twist_tag_obj (k:A ring) (Bs:B->bool) (b:B->S)
      {i | i IN Is /\ (f:idx->F) i = g (j:idx)} (L:(S)layout) (t:idx->idx->A) IN
    tr_schanuel_tensor_price_obj k /\
    (m:(S)layout#(idx->A)) IN tr_schanuel_tensor_price_obj k`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[rh_reflection_mirror_twist_tag_obj] THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN THEN
    REWRITE_TAC[tr_schanuel_tensor_price_raw; rh_reflection_mirror_twist_tag; RING_SUM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_NE];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_PRICE_RES; tr_tensor_bits]]);;
