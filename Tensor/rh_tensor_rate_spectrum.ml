(* ========================================================================= *)
(* Spectral points and the semiring. Shared labels expand into constant      *)
(* summands (RH_TENSOR_RATE_SHARED_EXPANSION); pure tensors are the classes  *)
(* at most 1 (RH_TENSOR_RATE_TENSOR_CLASS_PURE_IFF); nonzero classes are at  *)
(* least 1 (RH_TENSOR_RATE_TENSOR_CLASS_ONE_LE); the label over all sites    *)
(* with alphabet X is the natural number |X|                                 *)
(* (RH_TENSOR_RATE_TENSOR_CLASS_DIAG); the class operations satisfy          *)
(* rh_tensor_rate_tensor_class_ops (RH_TENSOR_RATE_TENSOR_CLASS_OPS);        *)
(* spectral points are the monotone semiring maps to the nonnegative reals   *)
(* (RH_TENSOR_RATE_POINT_IFF).                                               *)
(*                                                                           *)
(* Encoding (Tensor/rh_tensor_rate_direct_sum.ml).                           *)
(* - The shared label tr_tensor_shared k Is is taken on the format           *)
(*   ixpi Is (\i. X) (Is of any type); the constant family with value x is   *)
(*   ixfun Is (\i. x).                                                       *)
(* - The sites are a finite nonempty site set s; the label over all sites    *)
(*   is tr_schanuel_tensor_price_raw_label k s (\a. a) X, the label over s   *)
(*   with the identity map; the class of the natural number n is             *)
(*   rh_tensor_rate_tensor_class_nat k s n.                                  *)
(* - RH_TENSOR_RATE_POINT_IFF holds for an arbitrary commutative semiring    *)
(*   structure z u ad mu on the classes (rh_tensor_rate_comm_semiring) that  *)
(*   satisfies rh_tensor_rate_tensor_class_ops, as in                        *)
(*   Tensor/rh_tensor_rate_semiring.ml; g is a semiring homomorphism         *)
(*   (rh_tensor_rate_semiring_hom) with nonnegative values on the classes.   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 18 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_tensor_rate_direct_sum.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_TENSOR_RATE_SHARED_EXPANSION = prove
 (`!(k:A ring) (Is:B->bool) (X:idx->bool).
        FINITE Is /\ ~(Is = {}) /\ FINITE X
        ==> !y. y IN ixpi Is (\i. X)
                ==> tr_tensor_shared k Is y =
                    ring_sum k X (\x. if y = ixfun Is (\i. x) then ring_1 k else ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TR_BASIC_FORALL_IN_IXPI] THEN X_GEN_TAC `g:B->idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[tr_tensor_shared; TR_BASIC_IXAPP_IXFUN; TR_BASIC_IXFUN_EQ] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `i0:B`) THEN
    MP_TAC(ISPECL [`k:A ring`; `X:idx->bool`; `(g:B->idx) i0`; `ring_1 (k:A ring)`]
      RING_SUM_DELTA) THEN
    ASM_SMT_TAC[RING_1; RING_SUM_EQ];
    ASM_SMT_TAC[RING_SUM_EQ_0]]);;

let RH_TENSOR_RATE_TENSOR_CLASS_PURE_IFF = prove
 (`!(k:A ring) (s:S->bool) (L:(S)layout) t.
        field k /\ tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k)
        ==> (tr_tensor_layout_pure k L t <=>
             rh_tensor_rate_tensor_class_le k s
               (rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (L,t)))
               (rh_tensor_rate_tensor_class_one k s))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_tensor_rate_tensor_class_one; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE;
               RH_TENSOR_RATE_OBJS_RAW; RH_TENSOR_RATE_OBJS_CLAUSES] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_PURE; tr_schanuel_tensor_price_raw;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_NE_ZERO];
    ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_OBJ; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_OBJ;
      TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW; tr_schanuel_tensor_price_raw] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_RES; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT;
      TR_TENSOR_LAYOUT_PURE_CONST; RING_1]]);;

let RH_TENSOR_RATE_TENSOR_CLASS_ONE_LE = prove
 (`!(k:A ring) (s:S->bool) x.
        field k /\ x IN rh_tensor_rate_objs k s /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> rh_tensor_rate_tensor_class_le k s (rh_tensor_rate_tensor_class_one k s)
              (rh_tensor_rate_tensor_class k s x)`,
  ASM_SMT_TAC[rh_tensor_rate_tensor_class_one; RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_LE;
    RH_TENSOR_RATE_OBJS_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_ONE;
      RH_TENSOR_RATE_OBJS_OBJ]);;

let RH_TENSOR_RATE_TENSOR_CLASS_PURE_TENSOR_CLASS = prove
 (`!(k:A ring) (s:S->bool) (L:(S)layout) t.
        field k /\ tr_tensor_layout_supp L SUBSET s /\
        (!x. x IN tr_tensor_layout_fmt L ==> t x IN ring_carrier k) /\
        tr_tensor_layout_pure k L t /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(t x = ring_0 k))
        ==> rh_tensor_rate_tensor_class k s (tr_schanuel_tensor_price_raw_obj k (L,t)) =
            rh_tensor_rate_tensor_class_one k s`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_PARTIAL_ORDER; RH_TENSOR_RATE_TENSOR_CLASS_PURE_IFF;
    RH_TENSOR_RATE_TENSOR_CLASS_ONE_LE; RH_TENSOR_RATE_OBJS_RAW;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_NE]);;

let RH_TENSOR_RATE_SEMIRING_NSMUL_IN = prove
 (`!(C:B->bool) z u ad mu a.
        rh_tensor_rate_comm_semiring C z u ad mu /\ a IN C
        ==> !n. rh_tensor_rate_semiring_nsmul z ad n a IN C`,
  REWRITE_TAC[rh_tensor_rate_comm_semiring] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[rh_tensor_rate_semiring_nsmul]);;

let RH_TENSOR_RATE_SEMIRING_ITLIST_CONST = prove
 (`!(C:B->bool) z u ad mu a.
        rh_tensor_rate_comm_semiring C z u ad mu /\ a IN C
        ==> !l:(D)list. ITLIST (\j b. ad a b) l z =
                        rh_tensor_rate_semiring_nsmul z ad (LENGTH l) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ITLIST; LENGTH; rh_tensor_rate_semiring_nsmul] THEN
  ASM_SMT_TAC[RH_TENSOR_RATE_SEMIRING_NSMUL_IN; rh_tensor_rate_comm_semiring]);;

let RH_TENSOR_RATE_SEMIRING_SUM_EQ = prove
 (`!(z:B) ad (J:D->bool) f g.
        FINITE J /\ (!j. j IN J ==> f j = g j)
        ==> rh_tensor_rate_semiring_sum z ad J f = rh_tensor_rate_semiring_sum z ad J g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_semiring_sum] THEN
  SUBGOAL_THEN
   `!l:(D)list. (!j. MEM j l ==> (f:D->B) j = g j)
                ==> ITLIST (\j a. (ad:B->B->B) (f j) a) l z = ITLIST (\j a. ad (g j) a) l z`
  MATCH_MP_TAC THENL
   [LIST_INDUCT_TAC THEN ASM_SMT_TAC[ITLIST; MEM];
    ASM_SIMP_TAC[MEM_LIST_OF_SET]]);;

let RH_TENSOR_RATE_TENSOR_CLASS_DIAG = prove
 (`!(k:A ring) (s:S->bool) (X:idx->bool).
        field k /\ FINITE s /\ ~(s = {}) /\ FINITE X
        ==> rh_tensor_rate_tensor_class k s
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k s (\a. a) X)) =
            rh_tensor_rate_tensor_class_nat k s (CARD X)`,
  REPEAT STRIP_TAC THEN
   REWRITE_TAC[tr_schanuel_tensor_price_raw_label; tr_tensor_layout_shared] THEN
   SUBGOAL_THEN `tr_tensor_layout_pi s (\i. tr_tensor_layout_atom i X) =
                 rh_tensor_rate_cart (s:S->bool) (\a. X)` SUBST1_TAC THENL
    [REWRITE_TAC[rh_tensor_rate_cart]; ALL_TAC] THEN
   MP_TAC(ISPECL [`s:S->bool`; `(\a. X):S->idx->bool`] RH_TENSOR_RATE_REL_CART) THEN
   MP_TAC(ISPECL [`s:S->bool`; `(\a. X):S->idx->bool`] RH_TENSOR_RATE_SUPP_CART) THEN
   ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
   SUBGOAL_THEN
    `tr_schanuel_tensor_price_raw_obj k (rh_tensor_rate_cart s (\a. X),tr_tensor_shared k s) =
     tr_schanuel_tensor_price_raw_obj k (rh_tensor_rate_cart s (\a. X),
       \y. ring_sum k X (\j. (\x:idx y:idx. if y = ixfun (s:S->bool) (\i. x)
                                            then ring_1 (k:A ring) else ring_0 k) j y))`
   SUBST1_TAC THENL
    [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_RAW_OBJ_CONGR; RH_TENSOR_RATE_SHARED_EXPANSION];
     ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:S->bool`; `X:idx->bool`;
                  `rh_tensor_rate_cart (s:S->bool) (\a. X)`;
                  `\x:idx y:idx. if y = ixfun (s:S->bool) (\i. x)
                                 then ring_1 (k:A ring) else ring_0 k`]
     RH_TENSOR_RATE_TENSOR_CLASS_DIRECT) THEN
   ANTS_TAC THENL
    [ASM_SMT_TAC[RING_0; RING_1; rh_tensor_rate_reads; TR_BASIC_IXAPP_IXFUN];
     DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[rh_tensor_rate_tensor_class_sum; rh_tensor_rate_tensor_class_nat;
               rh_tensor_rate_semiring_nat] THEN
   TRANS_TAC EQ_TRANS
    `rh_tensor_rate_semiring_sum (rh_tensor_rate_tensor_class_zero k s)
       (rh_tensor_rate_tensor_class_add k s) (X:idx->bool)
       (\j:idx. rh_tensor_rate_tensor_class_one (k:A ring) (s:S->bool))` THEN
   CONJ_TAC THENL
    [MATCH_MP_TAC RH_TENSOR_RATE_SEMIRING_SUM_EQ THEN ASM_REWRITE_TAC[] THEN
     X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
     MATCH_MP_TAC RH_TENSOR_RATE_TENSOR_CLASS_PURE_TENSOR_CLASS THEN ASM_SMT_TAC[RING_0; RING_1;
       TR_TENSOR_LAYOUT_PURE_EQ; TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_LOCAL_CONST;
       TR_BASIC_IXFUN_IN_IXPI; FIELD_NONTRIVIAL];
     ASM_SMT_TAC[rh_tensor_rate_semiring_sum; RH_TENSOR_RATE_SEMIRING_ITLIST_CONST;
       RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING; rh_tensor_rate_tensor_class_one;
       RH_TENSOR_RATE_TENSOR_CLASS_IN; RH_TENSOR_RATE_OBJS_CLAUSES; LENGTH_LIST_OF_SET]]);;

let RH_TENSOR_RATE_TENSOR_CLASS_DIAG_FIN = prove
 (`!(k:A ring) (s:S->bool) n.
        field k /\ FINITE s /\ ~(s = {})
        ==> rh_tensor_rate_tensor_class k s
              (tr_schanuel_tensor_price_raw_obj k
                 (tr_schanuel_tensor_price_raw_label k s (\a. a) (ixnums n))) =
            rh_tensor_rate_tensor_class_nat k s n`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_DIAG; TR_BASIC_FINITE_IXNUMS; TR_BASIC_CARD_IXNUMS]);;

let RH_TENSOR_RATE_SEMIRING_NAT_MUL = prove
 (`!(C:B->bool) z u ad mu c.
        rh_tensor_rate_comm_semiring C z u ad mu /\ c IN C
        ==> !n. mu (rh_tensor_rate_semiring_nat z u ad n) c =
                rh_tensor_rate_semiring_nsmul z ad n c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o ISPECL [`u:B`] o
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_SEMIRING_NSMUL_IN)) THEN
  UNDISCH_TAC `rh_tensor_rate_comm_semiring (C:B->bool) z u ad mu` THEN
  REWRITE_TAC[rh_tensor_rate_comm_semiring] THEN STRIP_TAC THEN
  DISCH_TAC THEN REWRITE_TAC[rh_tensor_rate_semiring_nat] THEN
  MP_TAC(ISPECL [`C:B->bool`; `z:B`; `u:B`; `ad:B->B->B`; `mu:B->B->B`; `c:B`]
    RH_TENSOR_RATE_SEMIRING_NSMUL_IN) THEN
  DISCH_TAC THEN
  INDUCT_TAC THEN ASM_SMT_TAC[rh_tensor_rate_semiring_nsmul]);;

let RH_TENSOR_RATE_LABEL_IN_OBJS = prove
 (`!(k:A ring) (s:S->bool) X.
        FINITE s /\ FINITE X
        ==> tr_schanuel_tensor_price_raw_obj k
              (tr_schanuel_tensor_price_raw_label k s (\a. a) X) IN rh_tensor_rate_objs k s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_raw_label; tr_tensor_layout_shared] THEN
  MATCH_MP_TAC RH_TENSOR_RATE_OBJS_RAW THEN CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_shared; RING_0; RING_1];
    MP_TAC(ISPECL [`s:S->bool`; `(\a. X):S->idx->bool`] RH_TENSOR_RATE_SUPP_CART) THEN
    ASM_REWRITE_TAC[rh_tensor_rate_cart]]);;

let RH_TENSOR_RATE_TENSOR_CLASS_OPS = prove
 (`!(k:A ring) (s:S->bool).
        field k /\ FINITE s /\ ~(s = {})
        ==> rh_tensor_rate_tensor_class_ops k s
              (rh_tensor_rate_tensor_class_zero k s) (rh_tensor_rate_tensor_class_one k s)
              (rh_tensor_rate_tensor_class_add k s) (rh_tensor_rate_tensor_class_mul k s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_tensor_class_ops] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[rh_tensor_rate_tensor_class_zero];
    REWRITE_TAC[rh_tensor_rate_tensor_class_one];
    ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_MUL];
    ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_DIRECT; rh_tensor_rate_tensor_class_sum];
    ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_DIAG; rh_tensor_rate_tensor_class_nat];
    ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_TENSOR_CLASS_MUL; RH_TENSOR_RATE_LABEL_IN_OBJS;
      TR_BASIC_FINITE_IXNUMS; RH_TENSOR_RATE_TENSOR_CLASS_DIAG_FIN;
      rh_tensor_rate_tensor_class_nat; RH_TENSOR_RATE_SEMIRING_NAT_MUL;
      RH_TENSOR_RATE_TENSOR_CLASS_COMM_SEMIRING; RH_TENSOR_RATE_TENSOR_CLASS_IN]]);;

let RH_TENSOR_RATE_SEMIRING_ITLIST_IN = prove
 (`!(C:B->bool) z u ad mu (f:D->B).
        rh_tensor_rate_comm_semiring C z u ad mu
        ==> !l. (!j. MEM j l ==> f j IN C)
                ==> ITLIST (\j a. ad (f j) a) l z IN C`,
  REWRITE_TAC[rh_tensor_rate_comm_semiring] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THEN ASM_SIMP_TAC[ITLIST; MEM]);;

let RH_TENSOR_RATE_SEMIRING_HOM_ITLIST = prove
 (`!(C:B->bool) z u ad mu g (f:D->B).
        rh_tensor_rate_comm_semiring C z u ad mu /\
        rh_tensor_rate_semiring_hom C z u ad mu g
        ==> !l. CARD (set_of_list l) = LENGTH l /\ (!j. MEM j l ==> f j IN C)
                ==> g (ITLIST (\j a. ad (f j) a) l z) = sum (set_of_list l) (\j. g (f j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  LIST_INDUCT_TAC THENL
   [ASM_SMT_TAC[ITLIST; set_of_list; SUM_CLAUSES; rh_tensor_rate_semiring_hom]; ALL_TAC] THEN
  REWRITE_TAC[ITLIST; set_of_list; LENGTH; MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((h:D) IN set_of_list t) /\ CARD (set_of_list t) = LENGTH (t:D list)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_SET_OF_LIST_LE; CARD_CLAUSES; FINITE_SET_OF_LIST]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES; FINITE_SET_OF_LIST] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPEC `t:D list` (MATCH_MP (SPEC_ALL RH_TENSOR_RATE_SEMIRING_ITLIST_IN)
     (ASSUME `rh_tensor_rate_comm_semiring (C:B->bool) z u ad mu`))) THEN
  ASM_SMT_TAC[rh_tensor_rate_semiring_hom]);;

let RH_TENSOR_RATE_SEMIRING_HOM_SUM = prove
 (`!(C:B->bool) z u ad mu g (J:D->bool) f.
        rh_tensor_rate_comm_semiring C z u ad mu /\
        rh_tensor_rate_semiring_hom C z u ad mu g /\
        FINITE J /\ (!j. j IN J ==> f j IN C)
        ==> g (rh_tensor_rate_semiring_sum z ad J f) = sum J (\j. g (f j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_tensor_rate_semiring_sum] THEN
  MP_TAC(SPEC `list_of_set (J:D->bool)` (MATCH_MP (SPEC_ALL RH_TENSOR_RATE_SEMIRING_HOM_ITLIST)
     (CONJ (ASSUME `rh_tensor_rate_comm_semiring (C:B->bool) z u ad mu`)
           (ASSUME `rh_tensor_rate_semiring_hom (C:B->bool) z u ad mu g`)))) THEN
  ASM_SIMP_TAC[SET_OF_LIST_OF_SET; LENGTH_LIST_OF_SET; MEM_LIST_OF_SET]);;

let RH_TENSOR_RATE_SEMIRING_SUM_2 = prove
 (`!(C:B->bool) z u ad mu (f:D->B) a b.
        rh_tensor_rate_comm_semiring C z u ad mu /\ ~(a = b) /\ f a IN C /\ f b IN C
        ==> rh_tensor_rate_semiring_sum z ad {a,b} f = ad (f a) (f b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_tensor_rate_comm_semiring] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_tensor_rate_semiring_sum] THEN
  MP_TAC(ISPEC `{a:D,b}` SET_OF_LIST_OF_SET) THEN
  MP_TAC(ISPEC `{a:D,b}` LENGTH_LIST_OF_SET) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; CARD_CLAUSES; IN_INSERT; NOT_IN_EMPTY] THEN
  SPEC_TAC(`list_of_set {a:D,b}`,`l:D list`) THEN
  REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ITLIST] THEN
  UNDISCH_TAC `set_of_list (l:D list) = {a,b}` THEN
  ASM_REWRITE_TAC[set_of_list] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:D = a /\ h' = b) \/ (h = b /\ h' = a)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `{h:D,h'} = {a,b}` THEN UNDISCH_TAC `~(a:D = b)` THEN SET_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

let RH_TENSOR_RATE_POINT_CLASS_EQ = prove
 (`!(k:A ring) (s:S->bool) f x y.
        rh_tensor_rate_is_point k s f /\
        x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
        rh_tensor_rate_tensor_class k s x = rh_tensor_rate_tensor_class k s y
        ==> f x = f y`,
  ASM_SMT_TAC[RH_TENSOR_RATE_TENSOR_CLASS_EQ; rh_tensor_rate_is_point]);;

let RH_TENSOR_RATE_POINT_IFF = prove
 (`!(k:A ring) (s:S->bool) z u ad mu f.
        field k /\ FINITE s /\ ~(s = {}) /\
        rh_tensor_rate_comm_semiring (rh_tensor_rate_tensor_classes k s) z u ad mu /\
        rh_tensor_rate_tensor_class_ops k s z u ad mu
        ==> (rh_tensor_rate_is_point k s f <=>
             ?g. rh_tensor_rate_semiring_hom (rh_tensor_rate_tensor_classes k s)
                   z u ad mu g /\
                 (!c. c IN rh_tensor_rate_tensor_classes k s ==> &0 <= g c) /\
                 (!x. x IN rh_tensor_rate_objs k s
                      ==> f x = g (rh_tensor_rate_tensor_class k s x)) /\
                 (!x y. x IN rh_tensor_rate_objs k s /\ y IN rh_tensor_rate_objs k s /\
                        tr_schanuel_tensor_price_obj_res k x y
                        ==> g (rh_tensor_rate_tensor_class k s y) <=
                            g (rh_tensor_rate_tensor_class k s x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `rh_tensor_rate_tensor_class_ops (k:A ring) (s:S->bool) z u ad mu` THEN
  REWRITE_TAC[rh_tensor_rate_tensor_class_ops] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM)) THEN
  EQ_TAC THENL
   [DISCH_THEN(fun th -> ASSUME_TAC th THEN
      STRIP_ASSUME_TAC(REWRITE_RULE[rh_tensor_rate_is_point] th)) THEN
    EXISTS_TAC `\c. (f:(S)layout#(idx->A)->real)
                      (@x. x IN rh_tensor_rate_objs (k:A ring) (s:S->bool) /\
                           rh_tensor_rate_tensor_class k s x = c)` THEN
    SUBGOAL_THEN
     `!x. x IN rh_tensor_rate_objs (k:A ring) (s:S->bool)
          ==> (f:(S)layout#(idx->A)->real)
                (@y. y IN rh_tensor_rate_objs k s /\
                     rh_tensor_rate_tensor_class k s y = rh_tensor_rate_tensor_class k s x) =
              f x`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_TENSOR_RATE_POINT_CLASS_EQ]; ALL_TAC] THEN
    REWRITE_TAC[rh_tensor_rate_semiring_hom] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_CLAUSES];
      ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_CLAUSES];
      MAP_EVERY X_GEN_TAC [`c:((S)layout#(idx->A))->bool`; `d:((S)layout#(idx->A))->bool`] THEN
      STRIP_TAC THEN
      RH_TENSOR_RATE_CLASS_ELIM_TAC `y:(S)layout#(idx->A)` THEN
      RH_TENSOR_RATE_CLASS_ELIM_TAC `x:(S)layout#(idx->A)` THEN
      ASM_SIMP_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(SPEC_ALL RH_TENSOR_RATE_READING_RULES) THEN
        ASM_REWRITE_TAC[rh_tensor_rate_reading_rules] THEN
        DISCH_THEN(MP_TAC o SPECL
          [`{Ixn 0, Ixn 1}`;
           `\j:idx. if j = Ixn 0 then rh_tensor_rate_tensor_class (k:A ring) (s:S->bool) x
                    else rh_tensor_rate_tensor_class k s y`] o
          CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
        ANTS_TAC THENL
         [ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; RH_TENSOR_RATE_TENSOR_CLASS_IN]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `L:(S)layout`
          (X_CHOOSE_THEN `t:idx->idx->A` STRIP_ASSUME_TAC)) THEN
        FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `Ixn 0` th) THEN MP_TAC(SPEC `Ixn 1` th)) THEN
        REWRITE_TAC[IN_INSERT; injectivity "idx"; ARITH_EQ] THEN REPEAT DISCH_TAC THEN
        SUBGOAL_THEN
         `(ad:((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool))
            (rh_tensor_rate_tensor_class k s x) (rh_tensor_rate_tensor_class k s y) =
          rh_tensor_rate_tensor_class (k:A ring) (s:S->bool)
            (tr_schanuel_tensor_price_raw_obj k
               (L,\z. ring_sum k {Ixn 0, Ixn 1} (\j. (t:idx->idx->A) j z)))`
        SUBST1_TAC THENL
         [FIRST_ASSUM(fun sem -> ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; RH_TENSOR_RATE_IXN01;
           RH_TENSOR_RATE_TENSOR_CLASS_IN;
            MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_SEMIRING_SUM_2) sem]);
          ALL_TAC] THEN
        ASM_SIMP_TAC[FINITE_INSERT; FINITE_EMPTY; RH_TENSOR_RATE_OBJS_RAW; RING_SUM; SUM_CLAUSES;
          IN_INSERT; NOT_IN_EMPTY; injectivity "idx"; ARITH_EQ; REAL_ADD_RID] THEN
        BINOP_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_POINT_CLASS_EQ THEN
        MAP_EVERY EXISTS_TAC [`k:A ring`; `s:S->bool`] THEN
        ASM_SIMP_TAC[IN_INSERT; RH_TENSOR_RATE_OBJS_RAW];
        SUBGOAL_THEN
         `(mu:((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool)->((S)layout#(idx->A)->bool))
            (rh_tensor_rate_tensor_class k s x) (rh_tensor_rate_tensor_class k s y) =
          rh_tensor_rate_tensor_class (k:A ring) (s:S->bool)
            (tr_schanuel_tensor_price_obj_mul k x y)` SUBST1_TAC THENL
         [ASM_SIMP_TAC[]; ALL_TAC] THEN
        ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_CLAUSES]];
      X_GEN_TAC `c:((S)layout#(idx->A))->bool` THEN DISCH_TAC THEN
      RH_TENSOR_RATE_CLASS_ELIM_TAC `x:(S)layout#(idx->A)` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `g:((S)layout#(idx->A)->bool)->real`
      (CONJUNCTS_THEN2
         (fun th -> ASSUME_TAC th THEN
                    STRIP_ASSUME_TAC(REWRITE_RULE[rh_tensor_rate_semiring_hom] th))
         STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[rh_tensor_rate_is_point] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_IN];
      ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_CLAUSES];
      ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_CLAUSES];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[RH_TENSOR_RATE_OBJS_CLAUSES; RH_TENSOR_RATE_TENSOR_CLASS_IN];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!j. j IN J
          ==> tr_schanuel_tensor_price_raw_obj k (L,(t:idx->idx->A) j) IN
              rh_tensor_rate_objs (k:A ring) (s:S->bool)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_TENSOR_RATE_OBJS_RAW THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `sum J (\j. (g:((S)layout#(idx->A)->bool)->real)
                   (rh_tensor_rate_tensor_class (k:A ring) (s:S->bool)
                      (tr_schanuel_tensor_price_raw_obj k (L,(t:idx->idx->A) j))))` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun sem -> ASM_SIMP_TAC[RH_TENSOR_RATE_TENSOR_CLASS_IN;
        MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_TENSOR_RATE_SEMIRING_HOM_SUM) sem;
          RH_TENSOR_RATE_OBJS_RAW; RING_SUM]);
      ASM_SMT_TAC[SUM_EQ]]]);;
