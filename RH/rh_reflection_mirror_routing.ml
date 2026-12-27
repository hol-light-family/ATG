(* ========================================================================= *)
(* Routing labels. Two diagonals sharing a site supply a diagonal on the     *)
(* union by local enforcement of equality (RH_REFLECTION_MIRROR_LABEL_JOIN); *)
(* two wires with a common end supply the wire between the other ends        *)
(* (RH_REFLECTION_MIRROR_EDGE_ROUTE); every object on the two pages is       *)
(* supplied by a product of two one-page objects                             *)
(* (RH_REFLECTION_MIRROR_SUPPLY_PAGES).                                      *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_tensor.ml,                      *)
(* Tensor/tr_schanuel_tensor_price_labels.ml,                                *)
(* RH/rh_reflection_mirror_pages.ml): coefficients are a ring k:A ring       *)
(* with field k; the diagonals and the wires are                             *)
(* tr_schanuel_tensor_price_raw_label k Is f D and                           *)
(* tr_schanuel_tensor_price_raw_edge k a b D with the alphabet D a finite    *)
(* (nonempty for edges) set of idx; objects, products, restriction and site  *)
(* maps are tr_schanuel_tensor_price_raw_obj,                                *)
(* tr_schanuel_tensor_price_obj_mul, tr_schanuel_tensor_price_obj_res and    *)
(* tr_schanuel_tensor_price_obj_map. In RH_REFLECTION_MIRROR_LABEL_JOIN the  *)
(* index sets Is, Js are finite sets of idx and the diagonal on the union    *)
(* is that of ixcase f g on ixsum Is Js (the convention of                   *)
(* Tensor/rh_tensor_rate_price_laws.ml). In                                  *)
(* RH_REFLECTION_MIRROR_SUPPLY_PAGES the object x is an object with support  *)
(* (tr_schanuel_tensor_price_obj_supp) in the page sites (the objects of     *)
(* rh_tensor_rate_objs k (rh_reflection_mirror_pages S) of                   *)
(* Tensor/rh_tensor_rate_basic.ml, written out), S is nonempty, and y, z are *)
(* objects on real^2.                                                        *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_mirror_pages.ml";;
needs "Tensor/tr_schanuel_tensor_price_labels.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_REFLECTION_MIRROR_ROUTING_COND3 = prove
 (`!(k:A ring) p q s.
        (if p /\ q /\ s then ring_1 k else ring_0 k) =
        ring_mul k (ring_mul k (if p then ring_1 k else ring_0 k)
                               (if q then ring_1 k else ring_0 k))
                   (if s then ring_1 k else ring_0 k)`,
  ASM_SMT_TAC[RING_MUL_RID; RING_MUL_RZERO; RING_0; RING_1]);;
let RH_REFLECTION_MIRROR_ROUTING_ENUM = prove
 (`!(s:B->bool). FINITE s ==> ?Is (f:idx->B). FINITE Is /\ IMAGE f Is = s`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE Ixn {i | i < CARD (s:B->bool)}` THEN
  EXISTS_TAC `\x. EL (@i. x = Ixn i) (list_of_set (s:B->bool))` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; GSYM IMAGE_o; o_DEF; TR_BASIC_IDX_INJ] THEN
  ASM_SMT_TAC[LIST_OF_SET_PROPERTIES; IN_IMAGE; IN_SET_OF_LIST; MEM_EXISTS_EL]);;

let RH_REFLECTION_MIRROR_LABEL_JOIN = prove
 (`!(k:A ring) (Is:idx->bool) (Js:idx->bool) (f:idx->S) (g:idx->S)
    (D:idx->bool) i j.
        field k /\ FINITE Is /\ FINITE Js /\ FINITE D /\
        i IN Is /\ j IN Js /\ f i = g j
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_label k Is f D))
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_label k Js g D)))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k (ixsum Is Js)
                    (ixcase f g) D))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ixsum (Is:idx->bool) Js)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_prod;
              tr_schanuel_tensor_price_raw_label] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC
   `\x. ring_mul (k:A ring)
          (tr_tensor_tmul k (tr_tensor_shared k (Is:idx->bool))
                            (tr_tensor_shared k (Js:idx->bool))
             (ixpair (ixfun Is (\a. ixapp (ixsum Is Js) x (ixinl a)))
                     (ixfun Js (\b. ixapp (ixsum Is Js) x (ixinr b)))))
          (if ixapp (ixsum Is Js) x (ixinl i) = ixapp (ixsum Is Js) x (ixinr j)
           then ring_1 k else ring_0 k)` THEN
  CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`k:A ring`;
      `tr_tensor_layout_prod (tr_tensor_layout_shared (Is:idx->bool) (f:idx->S) D)
                             (tr_tensor_layout_shared (Js:idx->bool) (g:idx->S) D)`;
      `tr_tensor_layout_shared (ixsum (Is:idx->bool) Js) (ixcase (f:idx->S) g) D`;
      `tr_tensor_tmul (k:A ring) (tr_tensor_shared k (Is:idx->bool))
                                 (tr_tensor_shared k (Js:idx->bool))`;
      `\x. ixpair (ixfun (Is:idx->bool) (\a. ixapp (ixsum Is Js) x (ixinl a)))
                  (ixfun (Js:idx->bool) (\b. ixapp (ixsum Is Js) x (ixinr b)))`;
      `\x. if ixapp (ixsum (Is:idx->bool) Js) x (ixinl i) =
              ixapp (ixsum Is Js) x (ixinr (j:idx))
           then ring_1 (k:A ring) else ring_0 k`]
     TR_TENSOR_LAYOUT_RES_PULL_MUL)) THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_SHARED_APPLY; RING_MUL; TR_TENSOR_LAYOUT_COND_01];
      ASM_SIMP_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD; TR_TENSOR_LAYOUT_REL_SHARED;
        TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXFUN_IN_IXPI; TR_BASIC_IXAPP_IXFUN;
        TR_SCHANUEL_TENSOR_PRICE_IXAPP_IN_CONST; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE];
      MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN
      EXISTS_TAC `(f:idx->S) i` THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_COND_01; tr_tensor_layout_at;
        TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_SHARED; TR_BASIC_FORALL_IN_IXPI] THEN
  X_GEN_TAC `h:idx->idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_SHARED_APPLY;
               TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXINL_IN_IXSUM] THEN
  SUBGOAL_THEN
   `(!c d. c IN ixsum Is Js /\ d IN ixsum Is Js ==> (h:idx->idx) c = h d) <=>
    (!a b. a IN Is /\ b IN Is ==> h (ixinl a) = h (ixinl b)) /\
    (!a b. a IN Js /\ b IN Js ==> h (ixinr a) = h (ixinr b)) /\
    h (ixinl i) = h (ixinr j)`
  SUBST1_TAC THENL
   [REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RH_REFLECTION_MIRROR_ROUTING_COND3]);;

let RH_REFLECTION_MIRROR_EDGE_ROUTE = prove
 (`!(k:A ring) (a:S) (b:S) (c:S) (D:idx->bool).
        field k /\ FINITE D /\ ~(D = {})
        ==> tr_schanuel_tensor_price_obj_res k
              (tr_schanuel_tensor_price_obj_mul k
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_edge k a b D))
                 (tr_schanuel_tensor_price_raw_obj k
                    (tr_schanuel_tensor_price_raw_edge k c b D)))
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_edge k a c D))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_EDGE_LABEL] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS THEN
  EXISTS_TAC
   `tr_schanuel_tensor_price_obj_mul (k:A ring)
      (tr_schanuel_tensor_price_raw_obj k
         (tr_schanuel_tensor_price_raw_label k {Ixn 0, Ixn 1}
            (\i:idx. if i = Ixn 1 then (b:S) else a) D))
      (tr_schanuel_tensor_price_raw_obj k
         (tr_schanuel_tensor_price_raw_label k {Ixn 0, Ixn 1}
            (\i:idx. if i = Ixn 1 then (b:S) else c) D))` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
               TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL THEN
    SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW] THEN
    CONJ_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_DROP THEN
    ASM_SIMP_TAC[FINITE_BOOL; FINITE_INSERT; FINITE_EMPTY; SUBSET; FORALL_IN_IMAGE;
      FORALL_IN_INSERT; NOT_IN_EMPTY; IN_IMAGE; IN_UNIV; TR_BASIC_IDX_INJ; ARITH_EQ] THEN
    (CONJ_TAC THENL [EXISTS_TAC `F`; EXISTS_TAC `T`] THEN REWRITE_TAC[]);
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS THEN
  EXISTS_TAC
   `tr_schanuel_tensor_price_raw_obj (k:A ring)
      (tr_schanuel_tensor_price_raw_label k (ixsum {Ixn 0, Ixn 1} {Ixn 0, Ixn 1})
         (ixcase (\i:idx. if i = Ixn 1 then (b:S) else a)
                 (\i:idx. if i = Ixn 1 then (b:S) else c)) D)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
               TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_LABEL_JOIN THEN
    MAP_EVERY EXISTS_TAC [`Ixn 1`; `Ixn 1`] THEN ASM_SIMP_TAC[IN_INSERT; FINITE_INSERT;
      FINITE_EMPTY];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_DROP THEN
    ASM_SIMP_TAC[FINITE_BOOL; TR_BASIC_FINITE_IXSUM; FINITE_INSERT; FINITE_EMPTY; SUBSET;
      FORALL_IN_IMAGE; IN_UNIV; FORALL_BOOL_THM; IN_IMAGE] THEN
    CONJ_TAC THENL [EXISTS_TAC `ixinr (Ixn 0)`; EXISTS_TAC `ixinl (Ixn 0)`] THEN
    REWRITE_TAC[TR_BASIC_IXCASE; TR_BASIC_IXINL_IN_IXSUM; IN_INSERT;
                TR_BASIC_IDX_INJ; ARITH_EQ]]);;

let RH_REFLECTION_MIRROR_SUPPLY_PAGES = prove
 (`!(k:A ring) (S:real^2->bool) (x:(real^2+real^2)layout#(idx->A)).
        field k /\ FINITE S /\ ~(S = {}) /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_supp k x SUBSET rh_reflection_mirror_pages S
        ==> ?y z. y IN tr_schanuel_tensor_price_obj k /\
                  z IN tr_schanuel_tensor_price_obj k /\
                  tr_schanuel_tensor_price_obj_res k
                    (tr_schanuel_tensor_price_obj_mul k
                       (tr_schanuel_tensor_price_obj_map k
                          rh_reflection_mirror_page1 y)
                       (tr_schanuel_tensor_price_obj_map k
                          (rh_reflection_mirror_page2 S) z))
                    x`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(real^2+real^2)layout#(idx->A)` THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ZERO;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `r:(real^2+real^2)layout#(idx->A)` STRIP_ASSUME_TAC o
    MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_EXISTS_REP) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `~(tr_tensor_layout_fmt (FST (r:(real^2+real^2)layout#(idx->A))) = {})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:real^2` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  MP_TAC(ISPEC `(a:real^2) INSERT
                IMAGE rh_reflection_mirror_fold_pages
                  (tr_tensor_layout_supp (FST (r:(real^2+real^2)layout#(idx->A))))`
    RH_REFLECTION_MIRROR_ROUTING_ENUM) THEN
  REWRITE_TAC[FINITE_INSERT] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Is:idx->bool` (X_CHOOSE_THEN `f:idx->real^2`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `?i0. i0 IN Is /\ (f:idx->real^2) i0 = a` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_layout_fmt (FST (r:(real^2+real^2)layout#(idx->A))))` ASSUME_TAC THENL
   [REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE]; ALL_TAC] THEN
  ABBREV_TAC `X = tr_tensor_layout_fmt (FST (r:(real^2+real^2)layout#(idx->A)))` THEN
  (fun t -> MAP_EVERY EXISTS_TAC [t; t])
   `tr_schanuel_tensor_price_raw_obj (k:A ring)
      (tr_schanuel_tensor_price_raw_label k Is (f:idx->real^2) X)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW;
    GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_LABEL] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_TRANS THEN
  EXISTS_TAC
   `tr_schanuel_tensor_price_raw_obj (k:A ring)
      (tr_schanuel_tensor_price_raw_label k (ixsum Is Is)
         (ixcase (\i. rh_reflection_mirror_page1 ((f:idx->real^2) i))
                 (\i. rh_reflection_mirror_page2 S (f i))) X)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
               TR_SCHANUEL_TENSOR_PRICE_RAW_LABEL_RAW] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_REFLECTION_MIRROR_LABEL_JOIN THEN
    MAP_EVERY EXISTS_TAC [`i0:idx`; `i0:idx`] THEN ASM_SMT_TAC[RH_REFLECTION_MIRROR_PAGE_EQ];
    EXPAND_TAC "X" THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_RAW_FORMAT THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXSUM; SUBSET] THEN
    X_GEN_TAC `s:real^2+real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `rh_reflection_mirror_fold_pages s IN IMAGE (f:idx->real^2) Is`
    MP_TAC THENL
     [ASM_SMT_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    ASM_SMT_TAC[RH_REFLECTION_MIRROR_PAGES; TR_BASIC_IXCASE; TR_BASIC_IXINL_IN_IXSUM;
      rh_reflection_mirror_fold_pages; rh_reflection_mirror_page1;
      RH_REFLECTION_MIRROR_PAGE2_OF_NOT_MEM; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ]]);;
