(* ========================================================================= *)
(* Tagging a family of tensors. A tag is a branch label copied to a set of   *)
(* control sites (as in rh_tensor_rate_stamp of                              *)
(* Tensor/rh_tensor_rate_basic.ml): at each tag value there is an ordinary   *)
(* payload tensor. Calculus of tagged objects: nonvanishing                  *)
(* (RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_NE), tag-dependent and fixed          *)
(* reindexing of payloads (_OBJ_CONTROL, _OBJ_CONGR), reindexing of tags     *)
(* (_OBJ_REINDEX), constant families (_OBJ_CONST), products (pairing the     *)
(* tags; _OBJ_PROD), grouping of tags (_OBJ_GROUP), powers (_OBJ_POW), and   *)
(* restrictions independent of the tag (_OBJ_RES).                           *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_tensor.ml).                     *)
(*  - Coefficients: a ring k:A ring with field k.                            *)
(*  - Formats are sets of idx. The tag values are a FINITE set Is of idx,    *)
(*    the copies of the tag are indexed by a FINITE nonempty set Bs:B->bool  *)
(*    of any type, with sites b:B->S. A payload family is t:idx->idx->A      *)
(*    (t i x for i IN Is, x in the format of L); that its values lie in the  *)
(*    carrier is a hypothesis.                                               *)
(*  - The tagged tensor is rh_reflection_mirror_twist_tag k Bs Is t, a       *)
(*    tensor on the format ixprod (fmt L) (ixpi Bs (\c. Is)): a ring_sum     *)
(*    over Is, in which the assignment of the tag value i to every copy is   *)
(*    the code ixfun Bs (\c. i).                                             *)
(*  - The tagged object is rh_reflection_mirror_twist_tag_obj k Bs b Is L t, *)
(*    the canonical representative tr_schanuel_tensor_price_raw_obj of the   *)
(*    raw tensor on tr_tensor_layout_prod L (tr_tensor_layout_shared Bs b    *)
(*    Is). Zero, products and powers of objects, the object of a raw tensor  *)
(*    and of the label, and the restriction of objects are                   *)
(*    tr_schanuel_tensor_price_obj_zero, tr_schanuel_tensor_price_obj_mul,   *)
(*    tr_schanuel_tensor_price_obj_pow,                                      *)
(*    tr_schanuel_tensor_price_raw_obj k (L,t), the same of                  *)
(*    tr_schanuel_tensor_price_raw_label k Bs b Is, and                      *)
(*    tr_schanuel_tensor_price_obj_res.                                      *)
(*  - Product tags are codes ixpair i j in ixprod Is Js; tags of powers are  *)
(*    codes in ixpi Ns (\n. Is) for a FINITE set Ns of any type, and the     *)
(*    exponent is CARD Ns.                                                   *)
(*  - Reindexings: e in _OBJ_CONTROL is e:idx->idx->idx with                 *)
(*    BIJ (e r) (fmt L) (fmt M) for every tag code r; e in _OBJ_CONGR is a   *)
(*    BIJ from fmt L to fmt M; e in _OBJ_REINDEX is a BIJ from Is to Js.     *)
(*  - Tag codes r range over ixpi Bs (\c. Is).                               *)
(*                                                                           *)
(* Overload priority: prioritize_num (stated in the preamble).               *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_tensor.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Tagged coefficients.                                                      *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_tag = new_definition
 `rh_reflection_mirror_twist_tag (k:A ring) (Bs:B->bool) (Is:idx->bool)
                                 (t:idx->idx->A) =
    \z. ring_sum k Is
          (\i. if ixsnd z = ixfun Bs (\c:B. i) then t i (ixfst z)
               else ring_0 k)`;;

let RH_REFLECTION_MIRROR_TWIST_TAG_IXFUN_CONST = prove
 (`!(Bs:B->bool) Is r i.
        FINITE Bs /\ r IN ixpi Bs (\c. Is)
        ==> (r = ixfun Bs (\c. i) <=> !a. a IN Bs ==> ixapp Bs r a = i)`,
  ASM_SMT_TAC[TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_EQ]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_BIJ_INV = prove
 (`!(f:idx->idx) s t.
        BIJ f s t
        ==> ?g. (!y. y IN t ==> g y IN s /\ f (g y) = y) /\
                (!x. x IN s ==> g (f x) = x)`,
  ASM_SMT_TAC[BIJ; INJ; SURJ]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_BIJ = prove
 (`!(f:idx->idx) g s t.
        (!x. x IN s ==> f x IN t) /\ (!y. y IN t ==> g y IN s) /\
        (!x. x IN s ==> g (f x) = x) /\ (!y. y IN t ==> f (g y) = y)
        ==> BIJ f s t`,
  REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO = prove
 (`!(k:A ring) (L1:(S)layout) T1 L2 T2 e.
        BIJ e (tr_tensor_layout_fmt L1) (tr_tensor_layout_fmt L2) /\
        tr_tensor_layout_local L1 L2 e /\
        (!x. x IN tr_tensor_layout_fmt L1 ==> T1 x = T2 (e x))
        ==> tr_schanuel_tensor_price_raw_obj k (L1,T1) =
            tr_schanuel_tensor_price_raw_obj k (L2,T2)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; tr_schanuel_tensor_price_raw_rel;
    tr_schanuel_tensor_price_raw_iso]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA = prove
 (`!(k:A ring) (Bs:B->bool) Is t x r b.
        FINITE Bs /\ FINITE Is /\ b IN Bs /\ r IN ixpi Bs (\c. Is) /\
        (!i. i IN Is ==> t i x IN ring_carrier k)
        ==> rh_reflection_mirror_twist_tag k Bs Is t (ixpair x r) =
            if (!a. a IN Bs ==> ixapp Bs r a = ixapp Bs r b)
            then t (ixapp Bs r b) x else ring_0 k`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_tag; TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `!i. r = ixfun Bs (\c:B. i) <=> (!a. a IN Bs ==> ixapp Bs r a = i)`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ixapp Bs r (b:B) IN Is` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k Is (\i. if i = ixapp Bs r (b:B)
                         then (t:idx->idx->A) (ixapp Bs r b) x
                         else ring_0 k)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ];
      REWRITE_TAC[RING_SUM_DELTA] THEN
      SUBGOAL_THEN `(t:idx->idx->A) (ixapp Bs r (b:B)) x IN ring_carrier k`
      ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]];
    ASM_SMT_TAC[RING_SUM_EQ_0]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_NONCONST = prove
 (`!(k:A ring) (Bs:B->bool) Is t x r.
        (!i. i IN Is ==> ~(r = ixfun Bs (\c. i)))
        ==> rh_reflection_mirror_twist_tag k Bs Is t (ixpair x r) = ring_0 k`,
  ASM_SIMP_TAC[rh_reflection_mirror_twist_tag; TR_BASIC_IXPAIR; RING_SUM_EQ_0]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_IN = prove
 (`!(k:A ring) (Bs:B->bool) Is t z.
        rh_reflection_mirror_twist_tag k Bs Is t z IN ring_carrier k`,
  REWRITE_TAC[rh_reflection_mirror_twist_tag; RING_SUM]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_AT_CONST = prove
 (`!(k:A ring) (Bs:B->bool) Is t x i.
        FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\ i IN Is /\
        t i x IN ring_carrier k
        ==> rh_reflection_mirror_twist_tag k Bs Is t
              (ixpair x (ixfun Bs (\c. i))) = t i x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_reflection_mirror_twist_tag; TR_BASIC_IXPAIR] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN
  SUBGOAL_THEN `!j:idx. (!c:B. c IN Bs ==> i = j) <=> j = i` (fun th -> REWRITE_TAC[th]) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_DELTA]);;

(* ------------------------------------------------------------------------- *)
(* Tagged objects.                                                           *)
(* ------------------------------------------------------------------------- *)

let rh_reflection_mirror_twist_tag_obj = new_definition
 `rh_reflection_mirror_twist_tag_obj (k:A ring) (Bs:B->bool) (b:B->S)
                                     (Is:idx->bool) (L:(S)layout)
                                     (t:idx->idx->A) =
    tr_schanuel_tensor_price_raw_obj k
      (tr_tensor_layout_prod L (tr_tensor_layout_shared Bs b Is),
       rh_reflection_mirror_twist_tag k Bs Is t)`;;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_NE = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is (L:(S)layout) t.
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k)
        ==> (~(rh_reflection_mirror_twist_tag_obj k Bs b Is L t =
               tr_schanuel_tensor_price_obj_zero k) <=>
             ?i x. i IN Is /\ x IN tr_tensor_layout_fmt L /\
                   ~(t i x = ring_0 k))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_tag_obj; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE;
    TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_EXISTS_IN_IXPROD] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `r:idx`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`; `t:idx->idx->A`;
                   `x:idx`; `r:idx`; `c0:B`]
      RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
    ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`x:idx`; `ixfun Bs (\c:B. i)`] THEN
    ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI;
                 RH_REFLECTION_MIRROR_TWIST_TAG_AT_CONST]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONTROL = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is (L:(S)layout) (M:(S)layout) t u
    (e:idx->idx->idx).
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k) /\
        (!i y. i IN Is /\ y IN tr_tensor_layout_fmt M
               ==> u i y IN ring_carrier k) /\
        (!r. r IN ixpi Bs (\c. Is)
             ==> BIJ (e r) (tr_tensor_layout_fmt L)
                     (tr_tensor_layout_fmt M)) /\
        (!s r r' x x'.
            r IN ixpi Bs (\c. Is) /\ r' IN ixpi Bs (\c. Is) /\
            (!c. c IN Bs /\ s = b c ==> ixapp Bs r c = ixapp Bs r' c) /\
            tr_tensor_layout_rel L s x x'
            ==> tr_tensor_layout_rel M s (e r x) (e r' x')) /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x = u i (e (ixfun Bs (\c. i)) x))
        ==> rh_reflection_mirror_twist_tag_obj k Bs b Is L t =
            rh_reflection_mirror_twist_tag_obj k Bs b Is M u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN
   `!r. ?g. r IN ixpi Bs (\c:B. Is)
            ==> (!y. y IN tr_tensor_layout_fmt (M:(S)layout)
                     ==> g y IN tr_tensor_layout_fmt (L:(S)layout) /\
                         (e:idx->idx->idx) r (g y) = y) /\
                (!x. x IN tr_tensor_layout_fmt L ==> g (e r x) = x)`
  MP_TAC THENL
   [ASM_SIMP_TAC[RIGHT_EXISTS_IMP_THM; RH_REFLECTION_MIRROR_TWIST_TAG_BIJ_INV; ETA_AX];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `e':idx->idx->idx`)] THEN
  SUBGOAL_THEN
   `!r x. r IN ixpi Bs (\c:B. Is) /\ x IN tr_tensor_layout_fmt (L:(S)layout)
          ==> (e:idx->idx->idx) r x IN tr_tensor_layout_fmt (M:(S)layout)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  REWRITE_TAC[rh_reflection_mirror_twist_tag_obj] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO THEN
  EXISTS_TAC `\z. ixpair ((e:idx->idx->idx) (ixsnd z) (ixfst z)) (ixsnd z)` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
    EXISTS_TAC `\z. ixpair ((e':idx->idx->idx) (ixsnd z) (ixfst z)) (ixsnd z)` THEN
    ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD];
    ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_SHARED] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD];
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `r:idx`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`; `t:idx->idx->A`;
                   `x:idx`; `r:idx`; `c0:B`]
      RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`; `u:idx->idx->A`;
                   `(e:idx->idx->idx) r x`; `r:idx`; `c0:B`]
      RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ABBREV_TAC `i0 = ixapp Bs r (c0:B)` THEN
    COND_CASES_TAC THEN ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_IXFUN_CONST;
      TR_BASIC_IXAPP_IN_IXPI]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONGR = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is (L:(S)layout) (M:(S)layout) t u
    (e:idx->idx).
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k) /\
        (!i y. i IN Is /\ y IN tr_tensor_layout_fmt M
               ==> u i y IN ring_carrier k) /\
        BIJ e (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M) /\
        tr_tensor_layout_local L M e /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L ==> t i x = u i (e x))
        ==> rh_reflection_mirror_twist_tag_obj k Bs b Is L t =
            rh_reflection_mirror_twist_tag_obj k Bs b Is M u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONTROL THEN
  EXISTS_TAC `\r:idx. (e:idx->idx)` THEN ASM_SMT_TAC[tr_tensor_layout_local]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_REINDEX = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is Js (L:(S)layout) u (e:idx->idx).
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\ FINITE Js /\
        (!j x. j IN Js /\ x IN tr_tensor_layout_fmt L
               ==> u j x IN ring_carrier k) /\
        BIJ e Is Js
        ==> rh_reflection_mirror_twist_tag_obj k Bs b Is L (\i. u (e i)) =
            rh_reflection_mirror_twist_tag_obj k Bs b Js L u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e':idx->idx` STRIP_ASSUME_TAC o
              MATCH_MP RH_REFLECTION_MIRROR_TWIST_TAG_BIJ_INV) THEN
  SUBGOAL_THEN `!i. i IN Is ==> (e:idx->idx) i IN Js` ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  REWRITE_TAC[rh_reflection_mirror_twist_tag_obj] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO THEN
  EXISTS_TAC `\z. ixpair (ixfst z)
                    (ixfun Bs (\c:B. (e:idx->idx) (ixapp Bs (ixsnd z) c)))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
  EXISTS_TAC `\z. ixpair (ixfst z)
                    (ixfun Bs (\c:B. (e':idx->idx) (ixapp Bs (ixsnd z) c)))` THEN
  ASM_SIMP_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
    TR_BASIC_IXFUN_IN_IXPI; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_IXFUN_COMP THENL
     [EXISTS_TAC `\c:B. (Is:idx->bool)`; EXISTS_TAC `\c:B. (Js:idx->bool)`] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_SHARED] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
      TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; TR_BASIC_IXAPP_IXFUN];
    REWRITE_TAC[TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `r:idx`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`;
                   `\i:idx. (u:idx->idx->A) (e i)`; `x:idx`; `r:idx`; `c0:B`]
      RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Js:idx->bool`; `u:idx->idx->A`;
                   `x:idx`; `ixfun Bs (\c:B. (e:idx->idx) (ixapp Bs r c))`; `c0:B`]
      RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
    ASM_SMT_TAC[TR_BASIC_IXAPP_IXFUN; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST;
      TR_BASIC_IXFUN_IN_IXPI]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_CONST = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is (L:(S)layout) (t:idx->A).
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k)
        ==> rh_reflection_mirror_twist_tag_obj k Bs b Is L (\i. t) =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_raw_obj k (L,t))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k Bs b Is))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; tr_schanuel_tensor_price_raw;
    TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW; rh_reflection_mirror_twist_tag_obj;
    tr_schanuel_tensor_price_raw_prod; tr_schanuel_tensor_price_raw_label] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO THEN
  EXISTS_TAC `\z:idx. z` THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_ID] THEN
  CONJ_TAC THENL [REWRITE_TAC[BIJ; INJ; SURJ] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
               TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY X_GEN_TAC [`x:idx`; `r:idx`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`;
                 `\i:idx. (t:idx->A)`; `x:idx`; `r:idx`; `c0:B`]
    RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
  ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_SHARED_APPLY; RING_MUL_RID;
    RING_MUL_RZERO]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_FACTOR = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is (L:(S)layout) (M:(S)layout) t
    (u:idx->A).
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> u y IN ring_carrier k)
        ==> rh_reflection_mirror_twist_tag_obj k Bs b Is
              (tr_tensor_layout_prod L M) (\i. tr_tensor_tmul k (t i) u) =
            tr_schanuel_tensor_price_obj_mul k
              (rh_reflection_mirror_twist_tag_obj k Bs b Is L t)
              (tr_schanuel_tensor_price_raw_obj k (M,u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  ASM_SIMP_TAC[rh_reflection_mirror_twist_tag_obj; GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
    tr_schanuel_tensor_price_raw; RH_REFLECTION_MIRROR_TWIST_TAG_IN;
    tr_schanuel_tensor_price_raw_prod] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO THEN
  EXISTS_TAC `\z. ixpair (ixpair (ixfst (ixfst z)) (ixsnd z)) (ixsnd (ixfst z))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
  EXISTS_TAC `\z. ixpair (ixpair (ixfst (ixfst z)) (ixsnd z)) (ixsnd (ixfst z))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; IMP_CONJ;
    RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
    TR_BASIC_IXPAIR_IN_IXPROD];
    TR_TENSOR_LAYOUT_LOCAL_TAC;
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED; IMP_CONJ;
      RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
      TR_TENSOR_TMUL_APPLY] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`;
                   `\i:idx. tr_tensor_tmul k ((t:idx->idx->A) i) (u:idx->A)`;
                   `ixpair x y`; `y':idx`; `c0:B`]
      RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `Is:idx->bool`;
                   `t:idx->idx->A`; `x:idx`; `y':idx`; `c0:B`]
      RH_REFLECTION_MIRROR_TWIST_TAG_FORMULA) THEN
    ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL_LZERO]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_IXAPP_IXPROD = prove
 (`!(Bs:B->bool) Is Js r c.
        FINITE Bs /\ r IN ixpi Bs (\c. ixprod Is Js) /\ c IN Bs
        ==> ixfst (ixapp Bs r c) IN Is /\ ixsnd (ixapp Bs r c) IN Js /\
            ixpair (ixfst (ixapp Bs r c)) (ixsnd (ixapp Bs r c)) = ixapp Bs r c`,
  ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_PROD = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is Js (L:(S)layout) (M:(S)layout) t u.
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\ FINITE Js /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k) /\
        (!j y. j IN Js /\ y IN tr_tensor_layout_fmt M
               ==> u j y IN ring_carrier k)
        ==> rh_reflection_mirror_twist_tag_obj k Bs b (ixprod Is Js)
              (tr_tensor_layout_prod L M)
              (\ij. tr_tensor_tmul k (t (ixfst ij)) (u (ixsnd ij))) =
            tr_schanuel_tensor_price_obj_mul k
              (rh_reflection_mirror_twist_tag_obj k Bs b Is L t)
              (rh_reflection_mirror_twist_tag_obj k Bs b Js M u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SIMP_TAC[rh_reflection_mirror_twist_tag_obj; GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
    tr_schanuel_tensor_price_raw; RH_REFLECTION_MIRROR_TWIST_TAG_IN;
    tr_schanuel_tensor_price_raw_prod] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO THEN
  EXISTS_TAC
   `\z. ixpair (ixpair (ixfst (ixfst z))
                       (ixfun Bs (\c:B. ixfst (ixapp Bs (ixsnd z) c))))
               (ixpair (ixsnd (ixfst z))
                       (ixfun Bs (\c:B. ixsnd (ixapp Bs (ixsnd z) c))))` THEN
  MP_TAC(ISPECL [`Bs:B->bool`; `Is:idx->bool`; `Js:idx->bool`]
    RH_REFLECTION_MIRROR_TWIST_TAG_IXAPP_IXPROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
  EXISTS_TAC `\w. ixpair (ixpair (ixfst (ixfst w)) (ixfst (ixsnd w)))
                   (ixfun Bs (\c:B. ixpair (ixapp Bs (ixsnd (ixfst w)) c)
                                           (ixapp Bs (ixsnd (ixsnd w)) c)))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
               TR_BASIC_FINITE_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST;
               TR_BASIC_IXPAIR_IN_IXPROD] THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR];
    ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_FINITE_IXPROD] THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
      TR_BASIC_IXAPP_IXFUN];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
      TR_BASIC_FINITE_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
      TR_BASIC_IXPAIR; TR_TENSOR_TMUL_APPLY] THEN
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `?ij. ij IN ixprod Is Js /\ y' = ixfun Bs (\c:B. ij)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `ij:idx`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      SUBGOAL_THEN
       `ixfun Bs (\c:B. ixfst (ixapp Bs (ixfun Bs (\c. ij)) c)) =
        ixfun Bs (\c. ixfst ij) /\
        ixfun Bs (\c:B. ixsnd (ixapp Bs (ixfun Bs (\c. ij)) c)) =
        ixfun Bs (\c. ixsnd ij)`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN]; ALL_TAC] THEN
      SUBGOAL_THEN `ixfst ij IN Is /\ ixsnd ij IN Js` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND]; ALL_TAC] THEN
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_AT_CONST; TR_TENSOR_TMUL_APPLY;
                   RING_MUL; TR_BASIC_FINITE_IXPROD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `ixprod Is Js`;
                   `\ij. tr_tensor_tmul k ((t:idx->idx->A) (ixfst ij))
                                          ((u:idx->idx->A) (ixsnd ij))`;
                   `ixpair x y`; `y':idx`] RH_REFLECTION_MIRROR_TWIST_TAG_NONCONST) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `?i. i IN Is /\ !c:B. c IN Bs ==> ixfst (ixapp Bs y' c) = i` THENL
     [ASM_CASES_TAC `?j. j IN Js /\ !c:B. c IN Bs ==> ixsnd (ixapp Bs y' c) = j` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) THEN
        UNDISCH_TAC `~(?ij. ij IN ixprod Is Js /\ y' = ixfun Bs (\c:B. ij))` THEN
        MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN EXISTS_TAC `ixpair i j` THEN
        ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD;
          RH_REFLECTION_MIRROR_TWIST_TAG_IXFUN_CONST] THEN
        ASM_SMT_TAC[];
        ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_NONCONST; TR_BASIC_IXFUN_EQ;
          RING_MUL_RZERO; RH_REFLECTION_MIRROR_TWIST_TAG_IN]];
      ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_NONCONST; TR_BASIC_IXFUN_EQ; RING_MUL_LZERO;
        RH_REFLECTION_MIRROR_TWIST_TAG_IN]]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_GROUP = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is Js (L:(S)layout)
    (t:idx->idx->idx->A).
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\ FINITE Js /\
        (!i j x. i IN Is /\ j IN Js /\ x IN tr_tensor_layout_fmt L
                 ==> t i j x IN ring_carrier k)
        ==> rh_reflection_mirror_twist_tag_obj k Bs b (ixprod Is Js) L
              (\ij. t (ixfst ij) (ixsnd ij)) =
            rh_reflection_mirror_twist_tag_obj k Bs b Is
              (tr_tensor_layout_prod L (tr_tensor_layout_shared Bs b Js))
              (\i. rh_reflection_mirror_twist_tag k Bs Js (t i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[rh_reflection_mirror_twist_tag_obj] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO THEN
  EXISTS_TAC
   `\z. ixpair (ixpair (ixfst z)
                       (ixfun Bs (\c:B. ixsnd (ixapp Bs (ixsnd z) c))))
               (ixfun Bs (\c:B. ixfst (ixapp Bs (ixsnd z) c)))` THEN
  MP_TAC(ISPECL [`Bs:B->bool`; `Is:idx->bool`; `Js:idx->bool`]
    RH_REFLECTION_MIRROR_TWIST_TAG_IXAPP_IXPROD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
  EXISTS_TAC `\w. ixpair (ixfst (ixfst w))
                   (ixfun Bs (\c:B. ixpair (ixapp Bs (ixsnd w) c)
                                           (ixapp Bs (ixsnd (ixfst w)) c)))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_FINITE_IXPROD;
    IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
    TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
    TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST] THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXPAIR];
    ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_FINITE_IXPROD] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI;
    TR_BASIC_IXAPP_IXFUN];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
      TR_BASIC_FINITE_IXPROD; IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD;
      TR_BASIC_IXPAIR] THEN
  REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `?ij. ij IN ixprod Is Js /\ y = ixfun Bs (\c:B. ij)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `ij:idx`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      SUBGOAL_THEN
       `ixfun Bs (\c:B. ixfst (ixapp Bs (ixfun Bs (\c. ij)) c)) =
        ixfun Bs (\c. ixfst ij) /\
        ixfun Bs (\c:B. ixsnd (ixapp Bs (ixfun Bs (\c. ij)) c)) =
        ixfun Bs (\c. ixsnd ij)`
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN]; ALL_TAC] THEN
      SUBGOAL_THEN `ixfst ij IN Is /\ ixsnd ij IN Js` STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC[TR_BASIC_IXPROD_FST_SND]; ALL_TAC] THEN
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_AT_CONST;
                   TR_BASIC_FINITE_IXPROD];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `Bs:B->bool`; `ixprod Is Js`;
                   `\ij. (t:idx->idx->idx->A) (ixfst ij) (ixsnd ij)`;
                   `x:idx`; `y:idx`] RH_REFLECTION_MIRROR_TWIST_TAG_NONCONST) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `?i. i IN Is /\ !c:B. c IN Bs ==> ixfst (ixapp Bs y c) = i` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `i:idx` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `ixfun Bs (\c:B. ixfst (ixapp Bs y c)) = ixfun Bs (\c. i)`
      SUBST1_TAC THENL [ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ]; ALL_TAC] THEN
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_AT_CONST;
                   RH_REFLECTION_MIRROR_TWIST_TAG_IN] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_NONCONST THEN
      X_GEN_TAC `j:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `~(?ij. ij IN ixprod Is Js /\ y = ixfun Bs (\c:B. ij))` THEN
      MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN EXISTS_TAC `ixpair i j` THEN
      ASM_SIMP_TAC[TR_BASIC_IXPAIR_IN_IXPROD; RH_REFLECTION_MIRROR_TWIST_TAG_IXFUN_CONST] THEN
      ASM_SMT_TAC[];
      ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_NONCONST; TR_BASIC_IXFUN_EQ]]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_POW = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is (L:(S)layout) t (Ns:N->bool).
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\ FINITE Ns /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k)
        ==> rh_reflection_mirror_twist_tag_obj k Bs b (ixpi Ns (\n. Is))
              (tr_tensor_layout_pi Ns (\n. L))
              (\sg. tr_tensor_tpi k Ns (\n. t (ixapp Ns sg n))) =
            tr_schanuel_tensor_price_obj_pow k
              (rh_reflection_mirror_twist_tag_obj k Bs b Is L t) (CARD Ns)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  ABBREV_TAC `n = CARD(Ns:N->bool)` THEN
  MP_TAC(ISPECL [`{m:num | m < n}`; `Ns:N->bool`] CARD_EQ_BIJECTIONS) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->N` (X_CHOOSE_THEN `h:N->num` STRIP_ASSUME_TAC)) THEN
  SIMP_TAC[rh_reflection_mirror_twist_tag_obj; GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_POWER_OBJ;
    tr_schanuel_tensor_price_raw; RH_REFLECTION_MIRROR_TWIST_TAG_IN;
    tr_schanuel_tensor_price_raw_power; tr_schanuel_tensor_price_raw_pi] THEN
  MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_RAW_OBJ_ISO THEN
  EXISTS_TAC
   `\z. ixfun {m | m < n}
          (\m. ixpair (ixapp Ns (ixfst z) ((g:num->N) m))
                      (ixfun Bs (\c:B. ixapp Ns (ixapp Bs (ixsnd z) c) (g m))))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_BIJ THEN
  EXISTS_TAC
   `\w. ixpair (ixfun Ns (\a:N. ixfst (ixapp {m | m < n} w ((h:N->num) a))))
               (ixfun Bs (\c:B. ixfun Ns (\a:N.
                   ixapp Bs (ixsnd (ixapp {m | m < n} w (h a))) c)))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
    TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_FINITE_IXPI; FINITE_NUMSEG_LT;
    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_BASIC_IXFUN_IN_IXPI; FINITE_NUMSEG_LT; IN_ELIM_THM;
        TR_BASIC_IXPAIR_IN_IXPROD; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
      SUBGOAL_THEN
       `!w m. w IN ixpi {i | i < n}
                    (\i. ixprod (tr_tensor_layout_fmt (L:(S)layout))
                                (ixpi (Bs:B->bool) (\i. Is))) /\ m < n
              ==> ixfst (ixapp {m | m < n} w m) IN tr_tensor_layout_fmt L /\
                  ixsnd (ixapp {m | m < n} w m) IN ixpi Bs (\i. Is)`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN
        MATCH_MP_TAC(MESON[TR_BASIC_IXPROD_FST_SND]
         `a IN ixprod X Y ==> ixfst a IN X /\ ixsnd a IN Y`) THEN
        ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; FINITE_NUMSEG_LT; IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST];
      REPEAT STRIP_TAC THENL
       [ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ_IXAPP; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT;
                     IN_ELIM_THM; TR_BASIC_IXPAIR];
        ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ_IXAPP] THEN X_GEN_TAC `c:B` THEN DISCH_TAC THEN
        SUBGOAL_THEN `ixapp Bs y (c:B) IN ixpi (Ns:N->bool) (\n. Is)` ASSUME_TAC THENL
         [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST]; ALL_TAC] THEN
        ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ_IXAPP; TR_BASIC_IXAPP_IXFUN; FINITE_NUMSEG_LT;
                     IN_ELIM_THM; TR_BASIC_IXPAIR]];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ_IXAPP; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `m:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN] THEN
      MP_TAC(ISPECL [`tr_tensor_layout_fmt (L:(S)layout)`; `ixpi (Bs:B->bool) (\i. Is)`;
                     `ixapp {m | m < n} y m`] TR_BASIC_IXPROD_FST_SND) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; FINITE_NUMSEG_LT; IN_ELIM_THM];
        STRIP_TAC] THEN
      ASM_SMT_TAC[TR_BASIC_IXPAIR; TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_EQ;
        TR_BASIC_IXAPP_IXFUN]];
    ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_SHARED; TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_FINITE_IXPI;
      FINITE_NUMSEG_LT; IN_ELIM_THM; TR_BASIC_IXPAIR; TR_BASIC_IXFUN_IN_IXPI;
        TR_BASIC_IXPAIR_IN_IXPROD;
      TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; TR_BASIC_IXAPP_IXFUN];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
      TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_FINITE_IXPI; TR_BASIC_FORALL_IN_IXPROD;
      TR_BASIC_IXPAIR] THEN
    MAP_EVERY X_GEN_TAC [`sg:idx`; `r:idx`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[TR_TENSOR_TPI_APPLY; FINITE_NUMSEG_LT] THEN
    ASM_CASES_TAC `?sg0. sg0 IN ixpi Ns (\n:N. Is) /\ r = ixfun Bs (\c:B. sg0)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `sg0:idx`
        (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
      ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_AT_CONST; TR_BASIC_FINITE_IXPI;
                   TR_TENSOR_TPI_APPLY; RING_PRODUCT] THEN
      TRANS_TAC EQ_TRANS
       `ring_product k {i | i < n}
          (\i. (t:idx->idx->A) (ixapp Ns sg0 ((g:num->N) i)) (ixapp Ns sg (g i)))` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `IMAGE (g:num->N) {i | i < n} = Ns` ASSUME_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_SMT_TAC[];
          ALL_TAC] THEN
        ASM_SMT_TAC[RING_PRODUCT_IMAGE; o_DEF];
        MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `i:num` THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `ixfun Bs (\c:B. ixapp Ns (ixapp Bs (ixfun Bs (\c. sg0)) c) ((g:num->N) i)) =
          ixfun Bs (\c. ixapp Ns sg0 (g i))`
        SUBST1_TAC THENL
         [ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ; TR_BASIC_IXAPP_IXFUN]; ALL_TAC] THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RH_REFLECTION_MIRROR_TWIST_TAG_AT_CONST THEN
        ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!sg0. sg0 IN ixpi Ns (\n:N. Is) ==> ~(r = ixfun Bs (\c:B. sg0))`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_NONCONST] THEN
    CONV_TAC SYM_CONV THEN
    ASM_CASES_TAC
     `!i. i < n ==> ?j. j IN Is /\
                        !c:B. c IN Bs ==> ixapp Ns (ixapp Bs r c) ((g:num->N) i) = j`
    THENL
     [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
      ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXFUN_IXAPP; TR_BASIC_IXFUN_EQ];
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC RING_PRODUCT_ZERO THEN EXISTS_TAC `i:num` THEN
      ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_NONCONST; TR_BASIC_IXFUN_EQ]]]);;

let RH_REFLECTION_MIRROR_TWIST_TAG_OBJ_RES = prove
 (`!(k:A ring) (Bs:B->bool) (b:B->S) Is (L:(S)layout) (M:(S)layout) t u
    (f:idx->A).
        field k /\ FINITE Bs /\ ~(Bs = {}) /\ FINITE Is /\
        (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
               ==> t i x IN ring_carrier k) /\
        (!i y. i IN Is /\ y IN tr_tensor_layout_fmt M
               ==> u i y IN ring_carrier k) /\
        tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f /\
        (!i y. i IN Is /\ y IN tr_tensor_layout_fmt M
               ==> u i y = ring_sum k (tr_tensor_layout_fmt L)
                             (\x. ring_mul k (t i x) (f (ixpair x y))))
        ==> tr_schanuel_tensor_price_obj_res k
              (rh_reflection_mirror_twist_tag_obj k Bs b Is L t)
              (rh_reflection_mirror_twist_tag_obj k Bs b Is M u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `c0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN
   `!x y. x IN tr_tensor_layout_fmt (L:(S)layout) /\
          y IN tr_tensor_layout_fmt (M:(S)layout)
          ==> (f:idx->A) (ixpair x y) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  SIMP_TAC[rh_reflection_mirror_twist_tag_obj; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ;
    tr_schanuel_tensor_price_raw; RH_REFLECTION_MIRROR_TWIST_TAG_IN;
    tr_tensor_layout_res] THEN
  EXISTS_TAC
   `\p. ring_mul k ((f:idx->A) (ixpair (ixfst (ixfst p)) (ixfst (ixsnd p))))
                   (if ixsnd (ixfst p) = ixsnd (ixsnd p)
                    then ring_1 k else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THEN
    EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) M` THEN ASM_REWRITE_TAC[] THEN
    TR_TENSOR_LAYOUT_LOCAL_TAC;
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN
    EXISTS_TAC `tr_tensor_layout_shared (Bs:B->bool) (b:B->S) Is` THEN
    CONJ_TAC THEN TR_TENSOR_LAYOUT_LOCAL_TAC];
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
      TR_BASIC_FORALL_IN_IXPROD] THEN
    MAP_EVERY X_GEN_TAC [`y:idx`; `r:idx`] THEN STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
        (\x. ring_mul k (rh_reflection_mirror_twist_tag k (Bs:B->bool) Is
                           (t:idx->idx->A) (ixpair x r))
                        ((f:idx->A) (ixpair x y)))` THEN
    CONJ_TAC THENL
     [ASM_CASES_TAC `?i. i IN Is /\ r = ixfun Bs (\c:B. i)` THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `i:idx`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
        ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_AT_CONST] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_AT_CONST];
        ASM_SMT_TAC[RH_REFLECTION_MIRROR_TWIST_TAG_NONCONST; RING_SUM_EQ_0; RING_MUL_LZERO]];
      CONV_TAC SYM_CONV THEN
      W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
        lhand o snd) THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; TR_BASIC_FINITE_IXPI; TR_BASIC_IXPAIR; RING_MUL;
        RH_REFLECTION_MIRROR_TWIST_TAG_IN; TR_TENSOR_LAYOUT_COND_01;
          TR_TENSOR_LAYOUT_SUM_DELTA_LEMMA]]]);;
