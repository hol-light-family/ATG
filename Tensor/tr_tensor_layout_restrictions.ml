(* ========================================================================= *)
(* Pure tensors are closed under local pullback, products and contraction    *)
(* (TR_TENSOR_LAYOUT_PURE_PULL, _PURE_MUL, _PURE_PROD, _PURE_CONTRACT); the  *)
(* calculus of restrictions (TR_TENSOR_LAYOUT_RES_...); multiplexing         *)
(* restrictions with a shared control label                                  *)
(* (TR_TENSOR_LAYOUT_RES_SUM_SHARED).                                        *)
(*                                                                           *)
(* Coefficients are in a ring k : A ring. Hypotheses that tensor values lie  *)
(* in the carrier on the format are explicit (they are trivial for           *)
(* complex_ring, whose carrier is UNIV).                                     *)
(*                                                                           *)
(* Notes on the statements:                                                  *)
(* - tr_tensor_layout_pure, tr_tensor_layout_res and the other predicates    *)
(*   depend only on values on the format (TR_TENSOR_LAYOUT_PURE_CONGR,       *)
(*   TR_TENSOR_LAYOUT_RES_CONGR);                                            *)
(* - TR_TENSOR_LAYOUT_PURE_PROD is over a finite set of any type;            *)
(* - TR_TENSOR_LAYOUT_PURE_HOM takes a ring homomorphism (k,k') h;           *)
(* - formats are finite by the layout type; that a format is not empty is a  *)
(*   hypothesis where it is needed;                                          *)
(* - TR_TENSOR_LAYOUT_SUM_FACTOR sums over the legs                          *)
(*   tr_tensor_layout_leg L i;                                               *)
(* - TR_TENSOR_LAYOUT_RES_SUM_SHARED is over a finite site set s, the shared *)
(*   layout tr_tensor_layout_shared s (\a. a) J and the tensor               *)
(*   tr_tensor_shared k s.                                                   *)
(* Arithmetic priority: num (prioritize_num).                                *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 41 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_layout_basic.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Pure tensors.                                                             *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_PURE_IN_CARRIER = prove
 (`!k (L:(S)layout) (TT:idx->A) x.
     tr_tensor_layout_pure k L TT /\ x IN tr_tensor_layout_fmt L
     ==> TT x IN ring_carrier k`,
  ASM_SMT_TAC[tr_tensor_layout_pure; RING_MUL; RING_PRODUCT]);;

let TR_TENSOR_LAYOUT_PURE_CONGR = prove
 (`!k (L:(S)layout) (TT:idx->A) TT'.
     tr_tensor_layout_pure k L TT /\
     (!x. x IN tr_tensor_layout_fmt L ==> TT x = TT' x)
     ==> tr_tensor_layout_pure k L TT'`,
  ASM_SMT_TAC[tr_tensor_layout_pure]);;

let TR_TENSOR_LAYOUT_PURE_CONST = prove
 (`!k (L:(S)layout) (c:A).
     c IN ring_carrier k ==> tr_tensor_layout_pure k L (\x. c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_pure] THEN
  MAP_EVERY EXISTS_TAC [`{}:S->bool`; `c:A`; `\(i:S) (x:idx). ring_1 k:A`] THEN
  ASM_SIMP_TAC[FINITE_EMPTY; NOT_IN_EMPTY; RING_PRODUCT_CLAUSES; RING_MUL_RID]);;

let TR_TENSOR_LAYOUT_AT_PURE = prove
 (`!k (L:(S)layout) s (TT:idx->A).
     tr_tensor_layout_at L s TT /\
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
     ==> tr_tensor_layout_pure k L TT`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_pure] THEN
  MAP_EVERY EXISTS_TAC
   [`{s:S}`; `ring_1 k:A`; `\(i:S) (x:idx). (TT:idx->A) x`] THEN
  ASM_SIMP_TAC[FINITE_SING; IN_SING; RING_PRODUCT_SING; RING_MUL_LID;
               RING_1; ETA_AX]);;

let TR_TENSOR_LAYOUT_PRODUCT_RESTRICT_LEMMA = prove
 (`!k s t (f:B->A).
     s SUBSET t
     ==> ring_product k t (\i. if i IN s then f i else ring_1 k) =
         ring_product k s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RING_PRODUCT_RESTRICT_SET] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

let TR_TENSOR_LAYOUT_PURE_MUL = prove
 (`!k (L:(S)layout) (TT:idx->A) TT'.
     tr_tensor_layout_pure k L TT /\ tr_tensor_layout_pure k L TT'
     ==> tr_tensor_layout_pure k L (\x. ring_mul k (TT x) (TT' x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_pure] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
     (X_CHOOSE_THEN `f:S->idx->A` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `t:S->bool` (X_CHOOSE_THEN `d:A`
     (X_CHOOSE_THEN `g:S->idx->A` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`(s:S->bool) UNION t`; `ring_mul k (c:A) d`;
    `\i x. ring_mul k (if i IN s then (f:S->idx->A) i x else ring_1 k)
                      (if i IN t then (g:S->idx->A) i x else ring_1 k)`] THEN
  ASM_SIMP_TAC[FINITE_UNION; RING_MUL] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_1];
    ASM_SMT_TAC[tr_tensor_layout_at];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_MUL o
      rand o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[FINITE_UNION; RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PRODUCT_RESTRICT_LEMMA; SUBSET_UNION] THEN
    MATCH_MP_TAC(RING_RULE
     `!a b c d. a IN ring_carrier (r:A ring) /\ b IN ring_carrier r /\
                c IN ring_carrier r /\ d IN ring_carrier r
                ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
                    ring_mul r (ring_mul r a c) (ring_mul r b d)`) THEN
    ASM_REWRITE_TAC[RING_PRODUCT]]);;

let TR_TENSOR_LAYOUT_PURE_PROD = prove
 (`!k (L:(S)layout) (s:B->bool) (TT:B->idx->A).
     FINITE s /\ (!i. i IN s ==> tr_tensor_layout_pure k L (TT i))
     ==> tr_tensor_layout_pure k L (\x. ring_product k s (\i. TT i x))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_PRODUCT_CLAUSES; TR_TENSOR_LAYOUT_PURE_CONST; RING_1];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `TT:B->idx->A` THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
  EXISTS_TAC
   `\x. ring_mul k ((TT:B->idx->A) a x) (ring_product k s (\i. TT i x))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_MUL; ETA_AX; RING_PRODUCT_CLAUSES;
    TR_TENSOR_LAYOUT_PURE_IN_CARRIER]);;

let TR_TENSOR_LAYOUT_PURE_PULL = prove
 (`!k (L:(S)layout) M (TT:idx->A) f.
     tr_tensor_layout_pure k L TT /\ tr_tensor_layout_local M L f
     ==> tr_tensor_layout_pure k M (\y. TT (f y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_pure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
    (X_CHOOSE_THEN `g:S->idx->A` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`s:S->bool`; `c:A`; `\i (y:idx). (g:S->idx->A) i ((f:idx->idx) y)`] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_LOCAL_IN; TR_TENSOR_LAYOUT_AT_PULL]);;

let TR_TENSOR_LAYOUT_PURE_TMUL = prove
 (`!k (L:(S)layout) M (TT:idx->A) U.
     tr_tensor_layout_pure k L TT /\ tr_tensor_layout_pure k M U
     ==> tr_tensor_layout_pure k (tr_tensor_layout_prod L M)
           (tr_tensor_tmul k TT U)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tmul] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_PULL;
    TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_LAYOUT_LOCAL_SND]);;

let TR_TENSOR_LAYOUT_PURE_TPI = prove
 (`!k J (D:B->(S)layout) (TT:B->idx->A).
     FINITE J /\ (!i. i IN J ==> tr_tensor_layout_pure k (D i) (TT i))
     ==> tr_tensor_layout_pure k (tr_tensor_layout_pi J D)
           (tr_tensor_tpi k J TT)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_tpi] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PROD THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_PULL;
    TR_TENSOR_LAYOUT_LOCAL_EVAL]);;

let TR_TENSOR_LAYOUT_PURE_MAP = prove
 (`!k (L:(S)layout) (TT:idx->A) (f:S->S').
     tr_tensor_layout_pure k L TT
     ==> tr_tensor_layout_pure k (tr_tensor_layout_map L f) TT`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [tr_tensor_layout_pure] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
     (X_CHOOSE_THEN `g:S->idx->A` STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
  EXISTS_TAC
   `\x. ring_mul k (c:A) (ring_product k s (\i. (g:S->idx->A) i x))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_MAP] THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONST THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PROD THEN ASM_SMT_TAC[TR_TENSOR_LAYOUT_AT_PURE;
      TR_TENSOR_LAYOUT_REL_MAP; TR_TENSOR_LAYOUT_AT_MAP]]);;

let TR_TENSOR_LAYOUT_PURE_HOM = prove
 (`!k k' (L:(S)layout) (TT:idx->A) (h:A->B).
     tr_tensor_layout_pure k L TT /\ ring_homomorphism (k,k') h
     ==> tr_tensor_layout_pure k' L (\x. h (TT x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_pure] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
     (X_CHOOSE_THEN `g:S->idx->A` STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`s:S->bool`; `(h:A->B) c`; `\i x. (h:A->B) ((g:S->idx->A) i x)`] THEN
  ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_AT_THEN_APPLY];
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_PRODUCT; RING_HOMOMORPHISM_PRODUCT; o_DEF]]);;

let TR_TENSOR_LAYOUT_PURE_FACTOR = prove
 (`!k (L:(S)layout) (TT:idx->A) s.
     tr_tensor_layout_pure k L TT /\ FINITE s /\
     tr_tensor_layout_supp L SUBSET s
     ==> ?c f. c IN ring_carrier k /\
               (!i x. i IN s /\ x IN tr_tensor_layout_fmt L
                      ==> f i x IN ring_carrier k) /\
               (!i. i IN s ==> tr_tensor_layout_at L i (f i)) /\
               (!x. x IN tr_tensor_layout_fmt L
                    ==> TT x = ring_mul k c (ring_product k s (\i. f i x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_pure] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `t:S->bool` (X_CHOOSE_THEN `c:A`
     (X_CHOOSE_THEN `g:S->idx->A` STRIP_ASSUME_TAC))) STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `tr_tensor_layout_fmt (L:(S)layout) = {}` THENL
   [MAP_EVERY EXISTS_TAC [`ring_1 k:A`; `\(i:S) (x:idx). ring_1 k:A`] THEN
    ASM_REWRITE_TAC[NOT_IN_EMPTY; RING_1; tr_tensor_layout_at];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:idx` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul k (c:A)
       (ring_product k {i | i IN t /\ ~(i IN s)} (\i. (g:S->idx->A) i a))`;
    `\i x. if i IN t then (g:S->idx->A) i x else ring_1 k`] THEN
  ASM_SIMP_TAC[RING_MUL; RING_PRODUCT] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[RING_1];
    ASM_SMT_TAC[tr_tensor_layout_at];
    ALL_TAC] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM RING_PRODUCT_RESTRICT_SET] THEN
  MP_TAC(ISPECL [`k:A ring`; `t:S->bool`; `\i:S. i IN s`;
                 `\i. (g:S->idx->A) i x`; `\i. (g:S->idx->A) i x`]
    RING_PRODUCT_CASES) THEN
  ASM_REWRITE_TAC[COND_ID] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_product k {i | i IN t /\ ~(i IN s)} (\i. (g:S->idx->A) i x) =
    ring_product k {i | i IN t /\ ~(i IN s)} (\i. g i a)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SMT_TAC[tr_tensor_layout_at;
     TR_TENSOR_LAYOUT_REL_OF_NOT_MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN `{i:S | i IN s /\ i IN t} = {i | i IN t /\ i IN s}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(RING_RULE
   `!c p q. c IN ring_carrier (r:A ring) /\ p IN ring_carrier r /\
            q IN ring_carrier r
            ==> ring_mul r c (ring_mul r p q) =
                ring_mul r (ring_mul r c q) p`) THEN
  ASM_REWRITE_TAC[RING_PRODUCT]);;

let TR_TENSOR_LAYOUT_PURE_FACTOR_NONEMPTY = prove
 (`!k (L:(S)layout) (TT:idx->A) s.
     tr_tensor_layout_pure k L TT /\ FINITE s /\ ~(s = {}) /\
     tr_tensor_layout_supp L SUBSET s
     ==> ?f. (!i x. i IN s /\ x IN tr_tensor_layout_fmt L
                    ==> f i x IN ring_carrier k) /\
             (!i. i IN s ==> tr_tensor_layout_at L i (f i)) /\
             (!x. x IN tr_tensor_layout_fmt L
                  ==> TT x = ring_product k s (\i. f i x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_LAYOUT_PURE_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` (X_CHOOSE_THEN `f:S->idx->A`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `a:S` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  EXISTS_TAC `\i x. ring_mul k (if i = a then c else ring_1 k)
                               ((f:S->idx->A) i x)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_1];
    ASM_SMT_TAC[tr_tensor_layout_at];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_PRODUCT_MUL o rand o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[RING_1];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[RING_PRODUCT_DELTA]]);;

let TR_TENSOR_LAYOUT_PURE_EQ = prove
 (`!k (L:(S)layout) M f g.
     tr_tensor_layout_local L M f /\ tr_tensor_layout_local L M g
     ==> tr_tensor_layout_pure k L
           (\x. if f x = g x then ring_1 k else ring_0 k:A)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_pure] THEN
  MAP_EVERY EXISTS_TAC
   [`tr_tensor_layout_supp (M:(S)layout)`; `ring_1 k:A`;
    `\i x. if tr_tensor_layout_coord (M:(S)layout) i ((f:idx->idx) x) =
              tr_tensor_layout_coord M i ((g:idx->idx) x)
           then ring_1 k else ring_0 k:A`] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP; RING_1] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_COORD_EQ_IFF;
      tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_IN];
    X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    SIMP_TAC[RING_MUL_LID; RING_PRODUCT] THEN
    COND_CASES_TAC THENL
     [ASM_SMT_TAC[RING_PRODUCT_EQ_1];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_PRODUCT_ZERO THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE_SUPP; TR_TENSOR_LAYOUT_SEPARATE;
        TR_TENSOR_LAYOUT_COORD_EQ_IFF; TR_TENSOR_LAYOUT_REL_OF_NOT_MEM;
        TR_TENSOR_LAYOUT_LOCAL_IN]]]);;

let TR_TENSOR_LAYOUT_PRODUCT_SUM_LEMMA = prove
 (`!(k:A ring) (s:K->bool) (C:K->B->bool) (h:K->B->A).
     FINITE s /\ (!i. i IN s ==> FINITE (C i)) /\
     (!i y. i IN s /\ y IN C i ==> h i y IN ring_carrier k)
     ==> ring_product k s (\i. ring_sum k (C i) (h i)) =
         ring_sum k (cartesian_product s C)
           (\g. ring_product k s (\i. h i (g i)))`,
  ASM_SMT_TAC[RING_SUM_PRODUCT_CARTESIAN_PRODUCT]);;

let TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI = prove
 (`!(k:A ring) (J:B->bool) (C:B->idx->bool) (h:B->idx->A).
     FINITE J /\ (!i. i IN J ==> FINITE (C i)) /\
     (!i y. i IN J /\ y IN C i ==> h i y IN ring_carrier k)
     ==> ring_product k J (\i. ring_sum k (C i) (h i)) =
         ring_sum k (ixpi J C) (\z. ring_product k J (\i. h i (ixapp J z i)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PRODUCT_SUM_LEMMA;
    TR_BASIC_IXPI_IMAGE] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; TR_BASIC_IXFUN_EQ; EXTENSIONAL;
                 IN_ELIM_THM; FUN_EQ_THM] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ; o_THM; RING_PRODUCT_EQ;
    TR_BASIC_IXAPP_IXFUN]);;

let TR_TENSOR_LAYOUT_SUM_FACTOR = prove
 (`!k (L:(S)layout) s (f:S->idx->A).
     ~(tr_tensor_layout_fmt L = {}) /\ FINITE s /\
     tr_tensor_layout_supp L SUBSET s /\
     (!i. i IN s ==> tr_tensor_layout_at L i (f i)) /\
     (!i x. i IN s /\ x IN tr_tensor_layout_fmt L ==> f i x IN ring_carrier k)
     ==> ring_sum k (tr_tensor_layout_fmt L) (\x. ring_product k s (\i. f i x)) =
         ring_product k s (\i. ring_sum k (tr_tensor_layout_leg L i) (f i))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI; TR_TENSOR_LAYOUT_LEG_SUBSET;
    TR_TENSOR_LAYOUT_COORD_OUT] THEN
  MP_TAC(ISPECL [`L:(S)layout`; `s:S->bool`] TR_TENSOR_LAYOUT_LEG_EQUIV_ON) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ixpi s (tr_tensor_layout_leg (L:(S)layout)) =
    IMAGE (tr_tensor_layout_leg_equiv_on L s) (tr_tensor_layout_fmt L)`
  SUBST1_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_SUM_IMAGE; BIJ; INJ; RING_SUM_EQ; o_THM; RING_PRODUCT_EQ;
    TR_TENSOR_LAYOUT_LEG_EQUIV_ON_APPLY; TR_TENSOR_LAYOUT_AT_LIFT_COORD]);;

let TR_TENSOR_LAYOUT_PURE_CONTRACT = prove
 (`!k (L:(S)layout) M (TT:idx->A).
     tr_tensor_layout_pure k (tr_tensor_layout_prod L M) TT
     ==> tr_tensor_layout_pure k L
           (\x. ring_sum k (tr_tensor_layout_fmt M) (\y. TT (ixpair x y)))`,
  (REPEAT GEN_TAC THEN
  ASM_CASES_TAC `tr_tensor_layout_fmt (M:(S)layout) = {}` THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; TR_TENSOR_LAYOUT_PURE_CONST; RING_0];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [tr_tensor_layout_pure] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:S->bool` (X_CHOOSE_THEN `c:A`
    (X_CHOOSE_THEN `f:S->idx->A` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[tr_tensor_layout_pure] THEN
  MAP_EVERY EXISTS_TAC
   [`(s:S->bool) UNION tr_tensor_layout_supp (M:(S)layout)`; `c:A`;
    `\i x. ring_sum k (tr_tensor_layout_leg (M:(S)layout) i)
             (\y. if i IN s then (f:S->idx->A) i (ixpair x y) else ring_1 k)`] THEN
  ASM_SIMP_TAC[FINITE_UNION; TR_TENSOR_LAYOUT_FINITE_SUPP; RING_SUM] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:S` THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_layout_at] THEN
    MAP_EVERY X_GEN_TAC [`x:idx`; `x':idx`] THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `tr_tensor_layout_rel (tr_tensor_layout_prod (L:(S)layout) M) (i:S)
        (ixpair x z) (ixpair x' z)`
    MP_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD_PAIR; TR_TENSOR_LAYOUT_REFL;
       TR_TENSOR_LAYOUT_COORD_OUT];
      ASM_SMT_TAC[tr_tensor_layout_at]];
    ALL_TAC]) THEN
  (X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (M:(S)layout))
      (\y. ring_mul k (c:A)
             (ring_product k ((s:S->bool) UNION tr_tensor_layout_supp M)
                (\i. if i IN s then (f:S->idx->A) i (ixpair x y)
                     else ring_1 k)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PRODUCT_RESTRICT_LEMMA;
      SUBSET_UNION; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC]) THEN
  (W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_LMUL o lhand o snd)) THEN
  (ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; RING_PRODUCT]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC) THEN
  (MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
   [`k:A ring`; `M:(S)layout`;
    `(s:S->bool) UNION tr_tensor_layout_supp (M:(S)layout)`;
    `\i y. if i IN s then (f:S->idx->A) i (ixpair x y) else ring_1 k`]
   TR_TENSOR_LAYOUT_SUM_FACTOR)) THEN
  ASM_SIMP_TAC[FINITE_UNION; TR_TENSOR_LAYOUT_FINITE_SUPP; SUBSET_UNION] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD_PAIR;
     TR_TENSOR_LAYOUT_REFL];
    ASM_SMT_TAC[RING_1; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD]]));;

(* ------------------------------------------------------------------------- *)
(* The restriction calculus.                                                 *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_RES_KERNEL = prove
 (`!k (L:(S)layout) M (TT:idx->A) f.
     tr_tensor_layout_pure k (tr_tensor_layout_prod L M) f
     ==> tr_tensor_layout_res k L TT M
           (\y. ring_sum k (tr_tensor_layout_fmt L)
                  (\x. ring_mul k (TT x) (f (ixpair x y))))`,
  REWRITE_TAC[tr_tensor_layout_res] THEN MESON_TAC[]);;

let TR_TENSOR_LAYOUT_RES_TRANS = prove
 (`!k (L:(S)layout) M N (TT:idx->A) U V.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     tr_tensor_layout_res k L TT M U /\ tr_tensor_layout_res k M U N V
     ==> tr_tensor_layout_res k L TT N V`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_res] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `f:idx->A` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `g:idx->A` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC
   `\q. ring_sum k (tr_tensor_layout_fmt (M:(S)layout))
          (\y. ring_mul k ((f:idx->A) (ixpair (ixfst q) y))
                          ((g:idx->A) (ixpair y (ixsnd q))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `tr_tensor_layout_prod (L:(S)layout) N`; `M:(S)layout`;
      `\p. ring_mul k ((f:idx->A) (ixpair (ixfst (ixfst p)) (ixsnd p)))
                      ((g:idx->A) (ixpair (ixsnd p) (ixsnd (ixfst p))))`]
     TR_TENSOR_LAYOUT_PURE_CONTRACT) THEN
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THENL
     [EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) M`;
      EXISTS_TAC `tr_tensor_layout_prod (M:(S)layout) N`] THEN
    ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR;
      TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_LAYOUT_REL_IN];
    ALL_TAC] THEN
  X_GEN_TAC `z:idx` THEN DISCH_TAC THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (M:(S)layout))
      (\y. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
             (\x. ring_mul k ((TT:idx->A) x)
                    (ring_mul k ((f:idx->A) (ixpair x y))
                                ((g:idx->A) (ixpair y z)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_SUM_RMUL; RING_MUL; TR_TENSOR_LAYOUT_FINITE;
      RING_MUL_ASSOC; TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_SUM_EQ; RING_SUM_LMUL;
    TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
    TR_BASIC_IXPAIR_IN_IXPROD]);;

let TR_TENSOR_LAYOUT_SUM_DELTA_LEMMA = prove
 (`!k s (TT:idx->A) c a.
     a IN s /\ c IN ring_carrier k /\
     (!x. x IN s ==> TT x IN ring_carrier k)
     ==> ring_sum k s
           (\x. ring_mul k (TT x)
                  (ring_mul k c (if x = a then ring_1 k else ring_0 k))) =
         ring_mul k (TT a) c`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k s (\x. if x = a then ring_mul k ((TT:idx->A) a) c
                      else ring_0 k)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL]]);;

let TR_TENSOR_LAYOUT_COND_01 = prove
 (`!k p. (if p then ring_1 k else ring_0 k:A) IN ring_carrier k`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1]);;

let TR_TENSOR_LAYOUT_RES_CONGR = prove
 (`!k (L:(S)layout) M (TT:idx->A) U U'.
     tr_tensor_layout_res k L TT M U /\
     (!y. y IN tr_tensor_layout_fmt M ==> U y = U' y)
     ==> tr_tensor_layout_res k L TT M U'`,
  REWRITE_TAC[tr_tensor_layout_res] THEN MESON_TAC[]);;

let TR_TENSOR_LAYOUT_RING_SUM_IXPROD = prove
 (`!k X Y (H:idx->A).
     FINITE X /\ FINITE Y /\
     (!x y. x IN X /\ y IN Y ==> H (ixpair x y) IN ring_carrier k)
     ==> ring_sum k (ixprod X Y) H =
         ring_sum k X (\x. ring_sum k Y (\y. H (ixpair x y)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_BASIC_IXPROD_IMAGE; RING_SUM_IMAGE;
    FORALL_PAIR_THM; TR_BASIC_IXPAIR] THEN
  MP_TAC(ISPECL [`k:A ring`; `X:idx->bool`; `\x:idx. (Y:idx->bool)`;
                 `\x y. (H:idx->A) (ixpair x y)`] RING_SUM_SUM_PRODUCT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CROSS] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]);;

let TR_TENSOR_LAYOUT_RES_PULL_CONTRACT = prove
 (`!k (L:(S)layout) M N (TT:idx->A) f g.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     tr_tensor_layout_local (tr_tensor_layout_prod M N) L f /\
     tr_tensor_layout_pure k (tr_tensor_layout_prod M N) g
     ==> tr_tensor_layout_res k L TT M
           (\y. ring_sum k (tr_tensor_layout_fmt N)
                  (\z. ring_mul k (TT (f (ixpair y z))) (g (ixpair y z))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_res] THEN
  EXISTS_TAC
   `\q. ring_sum k (tr_tensor_layout_fmt (N:(S)layout))
          (\z. ring_mul k ((g:idx->A) (ixpair (ixsnd q) z))
                 (if ixfst q = (f:idx->idx) (ixpair (ixsnd q) z)
                  then ring_1 k else ring_0 k))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `tr_tensor_layout_prod (L:(S)layout) M`; `N:(S)layout`;
      `\p. ring_mul k ((g:idx->A) (ixpair (ixsnd (ixfst p)) (ixsnd p)))
             (if ixfst (ixfst p) = (f:idx->idx) (ixpair (ixsnd (ixfst p)) (ixsnd p))
              then ring_1 k else ring_0 k)`]
     TR_TENSOR_LAYOUT_PURE_CONTRACT) THEN
    REWRITE_TAC[TR_BASIC_IXPAIR] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THEN
      EXISTS_TAC `tr_tensor_layout_prod (M:(S)layout) N` THEN
      ASM_REWRITE_TAC[] THEN TR_TENSOR_LAYOUT_LOCAL_TAC;
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN EXISTS_TAC `L:(S)layout` THEN
      CONJ_TAC THENL
       [TR_TENSOR_LAYOUT_LOCAL_TAC;
        MATCH_MP_TAC TR_TENSOR_LAYOUT_LOCAL_COMP THEN
        EXISTS_TAC `tr_tensor_layout_prod (M:(S)layout) N` THEN
        ASM_REWRITE_TAC[] THEN TR_TENSOR_LAYOUT_LOCAL_TAC]];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `!z. z IN tr_tensor_layout_fmt (N:(S)layout)
        ==> (g:idx->A) (ixpair y z) IN ring_carrier k /\
            (f:idx->idx) (ixpair y z) IN tr_tensor_layout_fmt (L:(S)layout)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_LOCAL_IN;
      TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (N:(S)layout))
      (\z. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
             (\x. ring_mul k ((TT:idx->A) x)
                    (ring_mul k ((g:idx->A) (ixpair y z))
                       (if x = (f:idx->idx) (ixpair y z)
                        then ring_1 k else ring_0 k))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUM_DELTA_LEMMA];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; TR_TENSOR_LAYOUT_COND_01];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_SUM_LMUL; RING_MUL;
    TR_TENSOR_LAYOUT_COND_01; TR_TENSOR_LAYOUT_FINITE]);;

let TR_TENSOR_LAYOUT_RES_PULL_MUL = prove
 (`!k (L:(S)layout) M (TT:idx->A) f g.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     tr_tensor_layout_local M L f /\ tr_tensor_layout_pure k M g
     ==> tr_tensor_layout_res k L TT M (\y. ring_mul k (TT (f y)) (g y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_layout_res] THEN
  EXISTS_TAC
   `\p. ring_mul k ((g:idx->A) (ixsnd p))
          (if ixfst p = (f:idx->idx) (ixsnd p) then ring_1 k else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_PULL; TR_TENSOR_LAYOUT_LOCAL_SND];
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN EXISTS_TAC `L:(S)layout` THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST] THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_COMP; TR_TENSOR_LAYOUT_LOCAL_SND]];
    ASM_SIMP_TAC[TR_BASIC_IXPAIR; TR_TENSOR_LAYOUT_SUM_DELTA_LEMMA;
      TR_TENSOR_LAYOUT_LOCAL_IN; TR_TENSOR_LAYOUT_PURE_IN_CARRIER]]);;

let TR_TENSOR_LAYOUT_RES_PULL = prove
 (`!k (L:(S)layout) M (TT:idx->A) f.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     tr_tensor_layout_local M L f
     ==> tr_tensor_layout_res k L TT M (\y. TT (f y))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_PULL_MUL; TR_TENSOR_LAYOUT_PURE_CONST; RING_1;
    RING_MUL_RID; TR_TENSOR_LAYOUT_LOCAL_IN]);;

let TR_TENSOR_LAYOUT_RES_REFL = prove
 (`!k (L:(S)layout) (TT:idx->A).
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
     ==> tr_tensor_layout_res k L TT L TT`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_PULL; TR_TENSOR_LAYOUT_LOCAL_ID; ETA_AX]);;

let TR_TENSOR_LAYOUT_RES_CONTRACT = prove
 (`!k (L:(S)layout) M (TT:idx->A).
     (!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
          ==> TT x IN ring_carrier k)
     ==> tr_tensor_layout_res k (tr_tensor_layout_prod L M) TT L
           (\x. ring_sum k (tr_tensor_layout_fmt M) (\y. TT (ixpair x y)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_RES_CONGR THEN
  EXISTS_TAC
   `\y. ring_sum k (tr_tensor_layout_fmt (M:(S)layout))
          (\z. ring_mul k ((TT:idx->A) ((\p:idx. p) (ixpair y z)))
                 ((\p:idx. ring_1 k) (ixpair y z)))` THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_RES_PULL_CONTRACT; TR_TENSOR_LAYOUT_LOCAL_ID;
    TR_TENSOR_LAYOUT_PURE_CONST; RING_1; RING_MUL_RID;
    TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD]);;

let TR_TENSOR_LAYOUT_RES_MUL = prove
 (`!k (L:(S)layout) (TT:idx->A) TT'.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     tr_tensor_layout_pure k L TT'
     ==> tr_tensor_layout_res k L TT L (\x. ring_mul k (TT x) (TT' x))`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_PULL_MUL; TR_TENSOR_LAYOUT_LOCAL_ID]);;

let TR_TENSOR_LAYOUT_RES_MAP = prove
 (`!k (L:(S)layout) M (TT:idx->A) U (f:S->S').
     tr_tensor_layout_res k L TT M U
     ==> tr_tensor_layout_res k (tr_tensor_layout_map L f) TT
           (tr_tensor_layout_map M f) U`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_res] THEN
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_MAP_PROD; TR_TENSOR_LAYOUT_REL_MAP;
    TR_TENSOR_LAYOUT_PURE_MAP]);;

let TR_TENSOR_LAYOUT_RES_HOM = prove
 (`!k k' (L:(S)layout) M (TT:idx->A) U (h:A->B).
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     tr_tensor_layout_res k L TT M U /\ ring_homomorphism (k,k') h
     ==> tr_tensor_layout_res k' L (\x. h (TT x)) M (\y. h (U y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_res] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `f:idx->A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  EXISTS_TAC `\p. (h:A->B) ((f:idx->A) p)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_HOM];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `k':B ring`; `h:A->B`;
                   `tr_tensor_layout_fmt (L:(S)layout)`; `TT:idx->A`;
                   `\x. (f:idx->A) (ixpair x y)`] RING_HOMOMORPHISM_SUM_MUL) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; TR_TENSOR_LAYOUT_PURE_IN_CARRIER;
      TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD]]);;

let TR_TENSOR_LAYOUT_RES_TMUL = prove
 (`!k (L:(S)layout) M L' M' (TT:idx->A) U TT' U'.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     (!x. x IN tr_tensor_layout_fmt L' ==> TT' x IN ring_carrier k) /\
     tr_tensor_layout_res k L TT M U /\ tr_tensor_layout_res k L' TT' M' U'
     ==> tr_tensor_layout_res k (tr_tensor_layout_prod L L') (tr_tensor_tmul k TT TT')
           (tr_tensor_layout_prod M M') (tr_tensor_tmul k U U')`,
  (REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_res] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `f:idx->A` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `g:idx->A` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC
   `\p. ring_mul k ((f:idx->A) (ixpair (ixfst (ixfst p)) (ixfst (ixsnd p))))
                   ((g:idx->A) (ixpair (ixsnd (ixfst p)) (ixsnd (ixsnd p))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THENL
     [EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) M`;
      EXISTS_TAC `tr_tensor_layout_prod (L':(S)layout) M'`] THEN
    ASM_REWRITE_TAC[] THEN TR_TENSOR_LAYOUT_LOCAL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY X_GEN_TAC [`y:idx`; `y':idx`] THEN STRIP_TAC THEN
  REWRITE_TAC[TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR]) THEN
  (SUBGOAL_THEN
   `(!x. x IN tr_tensor_layout_fmt (L:(S)layout)
         ==> (f:idx->A) (ixpair x y) IN ring_carrier k) /\
    (!x. x IN tr_tensor_layout_fmt (L':(S)layout)
         ==> (g:idx->A) (ixpair x y') IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; TR_BASIC_IXPAIR; RING_MUL];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
      (\x. ring_mul k (ring_mul k ((TT:idx->A) x) ((f:idx->A) (ixpair x y)))
             (ring_sum k (tr_tensor_layout_fmt (L':(S)layout))
                (\x'. ring_mul k ((TT':idx->A) x') ((g:idx->A) (ixpair x' y')))))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_RMUL; RING_SUM; RING_MUL; TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL; TR_TENSOR_LAYOUT_FINITE] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x':idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  RING_TAC THEN ASM_SIMP_TAC[]));;

let TR_TENSOR_LAYOUT_RES_TPI = prove
 (`!k J (L:B->(S)layout) M (TT:B->idx->A) U.
     FINITE J /\
     (!i. i IN J
          ==> (!x. x IN tr_tensor_layout_fmt (L i) ==> TT i x IN ring_carrier k) /\
              tr_tensor_layout_res k (L i) (TT i) (M i) (U i))
     ==> tr_tensor_layout_res k (tr_tensor_layout_pi J L) (tr_tensor_tpi k J TT)
           (tr_tensor_layout_pi J M) (tr_tensor_tpi k J U)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ?f. i IN J
            ==> tr_tensor_layout_pure k
                  (tr_tensor_layout_prod ((L:B->(S)layout) i) (M i)) f /\
                !y. y IN tr_tensor_layout_fmt (M i)
                    ==> (U:B->idx->A) i y =
                        ring_sum k (tr_tensor_layout_fmt (L i))
                          (\x. ring_mul k ((TT:B->idx->A) i x) (f (ixpair x y)))`
  MP_TAC THENL
   [X_GEN_TAC `i:B` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
   ASM_SMT_TAC[tr_tensor_layout_res];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `f:B->idx->A`)] THEN
  REWRITE_TAC[tr_tensor_layout_res] THEN
  EXISTS_TAC
   `\p. ring_product k J
          (\i. (f:B->idx->A) i (ixpair (ixapp J (ixfst p) i) (ixapp J (ixsnd p) i)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THEN
    ASM_SMT_TAC[tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
      TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_IXPAIR; TR_BASIC_IXPAIR_IN_IXPROD;
      TR_TENSOR_LAYOUT_REL_IN];
    ALL_TAC]) THEN
  (ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PI; TR_BASIC_FORALL_IN_IXPI] THEN
  X_GEN_TAC `v:B->idx` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_tpi; TR_BASIC_IXPAIR]) THEN
  (TRANS_TAC EQ_TRANS
   `ring_product k J
      (\i. ring_sum k (tr_tensor_layout_fmt ((L:B->(S)layout) i))
             (\x. ring_mul k ((TT:B->idx->A) i x)
                    ((f:B->idx->A) i (ixpair x ((v:B->idx) i)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_PRODUCT_EQ; TR_BASIC_IXAPP_IXFUN];
    ALL_TAC]) THEN
  (W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_PRODUCT_SUM_IXPI o
    lhand o snd)) THEN
  (ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; TR_TENSOR_LAYOUT_PURE_IN_CARRIER;
      TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `ring_product k J
      (\i. ring_mul k ((TT:B->idx->A) i (ixapp J z i))
             ((f:B->idx->A) i (ixpair (ixapp J z i) (ixapp J (ixfun J v) i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN];
    ASM_SMT_TAC[RING_PRODUCT_MUL; TR_BASIC_IXAPP_IXFUN; TR_TENSOR_LAYOUT_PURE_IN_CARRIER;
      TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD; TR_BASIC_IXAPP_IN_IXPI]]));;

let TR_TENSOR_LAYOUT_RES_TPOW = prove
 (`!k (L:(S)layout) M (TT:idx->A) U n.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     tr_tensor_layout_res k L TT M U
     ==> tr_tensor_layout_res k (tr_tensor_layout_pow L n) (tr_tensor_tpow k TT n)
           (tr_tensor_layout_pow M n) (tr_tensor_tpow k U n)`,
  ASM_SMT_TAC[tr_tensor_layout_pow; tr_tensor_tpow; TR_TENSOR_LAYOUT_RES_TPI;
    FINITE_NUMSEG_LT]);;

let TR_TENSOR_LAYOUT_PURE_RES = prove
 (`!k (L:(S)layout) M (TT:idx->A) U.
     tr_tensor_layout_pure k L TT /\ tr_tensor_layout_res k L TT M U
     ==> tr_tensor_layout_pure k M U`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_layout_res] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `f:idx->A` STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONGR THEN
  EXISTS_TAC
   `\y. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
          (\x. (\p. ring_mul k ((TT:idx->A) (ixsnd p))
                       ((f:idx->A) (ixpair (ixsnd p) (ixfst p)))) (ixpair y x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONTRACT THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PULL THENL
     [EXISTS_TAC `L:(S)layout` THEN
      ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND];
      EXISTS_TAC `tr_tensor_layout_prod (L:(S)layout) M` THEN
      ASM_REWRITE_TAC[] THEN TR_TENSOR_LAYOUT_LOCAL_TAC];
    ASM_SIMP_TAC[TR_BASIC_IXPAIR]]);;

(* ------------------------------------------------------------------------- *)
(* Multiplexing restrictions.                                                *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_LAYOUT_SUM_SHARED_MUL = prove
 (`!k J X (g:idx->A).
     FINITE (J:B->bool) /\ ~(J = {}) /\ FINITE X /\
     (!x. x IN ixpi J (\i. X) ==> g x IN ring_carrier k)
     ==> ring_sum k (ixpi J (\i. X))
           (\x. ring_mul k (tr_tensor_shared k J x) (g x)) =
         ring_sum k X (\a. g (ixfun J (\i. a)))`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `j0:B` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (ixpi J (\i:B. X))
      (\x. if x IN IMAGE (\a. ixfun J (\i:B. a)) X then (g:idx->A) x
           else ring_0 k)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC[TR_BASIC_FORALL_IN_IXPI] THEN
    ASM_SMT_TAC[TR_TENSOR_SHARED_APPLY; IN_IMAGE; TR_BASIC_IXFUN_EQ;
      TR_BASIC_IXFUN_IN_IXPI; RING_MUL_LID; RING_MUL_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RING_SUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{x | x IN ixpi J (\i:B. X) /\ x IN IMAGE (\a. ixfun J (\i:B. a)) X} =
    IMAGE (\a. ixfun J (\i:B. a)) X`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; TR_BASIC_IXFUN_IN_IXPI];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_BASIC_IXFUN_EQ] THEN ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]));;

let TR_TENSOR_LAYOUT_RES_SUM_SHARED = prove
 (`!k (L:(S)layout) M (TT:idx->A) (U:idx->idx->A) s J.
     (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
     FINITE s /\ tr_tensor_layout_supp L SUBSET s /\
     tr_tensor_layout_supp M SUBSET s /\ FINITE J /\
     (!i. i IN J ==> tr_tensor_layout_res k L TT M (U i))
     ==> tr_tensor_layout_res k
           (tr_tensor_layout_prod L (tr_tensor_layout_shared s (\a. a) J))
           (tr_tensor_tmul k TT (tr_tensor_shared k s)) M
           (\y. ring_sum k J (\i. U i y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ?f. i IN J
            ==> tr_tensor_layout_pure k (tr_tensor_layout_prod (L:(S)layout) M) f /\
                !y. y IN tr_tensor_layout_fmt M
                    ==> (U:idx->idx->A) i y =
                        ring_sum k (tr_tensor_layout_fmt L)
                          (\x. ring_mul k ((TT:idx->A) x) (f (ixpair x y)))`
  MP_TAC THENL
   [X_GEN_TAC `i:idx` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
   ASM_SMT_TAC[tr_tensor_layout_res];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `f:idx->idx->A`)] THEN
  SUBGOAL_THEN
   `tr_tensor_layout_supp (tr_tensor_layout_prod (L:(S)layout) M) SUBSET s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUPP_PROD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i x y. i IN J /\ x IN tr_tensor_layout_fmt (L:(S)layout) /\
            y IN tr_tensor_layout_fmt (M:(S)layout)
            ==> (f:idx->idx->A) i (ixpair x y) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:S->bool`; `\a:S. a`; `J:idx->bool`]
    TR_TENSOR_LAYOUT_REL_SHARED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_layout_res] THEN
  ASM_CASES_TAC `s:S->bool = {}` THENL
   [((FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `!i. ?c. i IN J
            ==> c IN ring_carrier k /\
                !p. p IN tr_tensor_layout_fmt (tr_tensor_layout_prod (L:(S)layout) M)
                    ==> (f:idx->idx->A) i p = c`
  MP_TAC THENL
   [X_GEN_TAC `i:idx` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_FACTOR; RING_PRODUCT_CLAUSES; RING_MUL_RID];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `c:idx->A`)] THEN
  EXISTS_TAC `\p:idx. ring_sum k J (c:idx->A)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_CONST THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPI_EMPTY]) THEN
   (W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; FINITE_SING; TR_TENSOR_TMUL_APPLY;
     TR_TENSOR_SHARED_APPLY; NOT_IN_EMPTY;
                 RING_MUL; RING_SUM; RING_1];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_SUM_SING; TR_TENSOR_TMUL_APPLY; TR_TENSOR_SHARED_APPLY;
               NOT_IN_EMPTY; RING_MUL; RING_SUM; RING_MUL_RID] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k J (\i. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
                        (\x. ring_mul k ((TT:idx->A) x) ((c:idx->A) i)))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RING_SUM_LMUL]));
   ((SUBGOAL_THEN
   `!i. ?h. i IN J
            ==> (!a p. a IN s /\
                       p IN tr_tensor_layout_fmt (tr_tensor_layout_prod (L:(S)layout) M)
                       ==> h a p IN ring_carrier k) /\
                (!a. a IN s
                     ==> tr_tensor_layout_at (tr_tensor_layout_prod L M) a (h a)) /\
                (!p. p IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
                     ==> (f:idx->idx->A) i p = ring_product k s (\a. h a p))`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_FACTOR_NONEMPTY];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `g:idx->S->idx->A`)]) THEN
   (EXISTS_TAC
   `\p. ring_product k s
          (\a. (g:idx->S->idx->A) (ixapp s (ixsnd (ixfst p)) a) a
                 (ixpair (ixfst (ixfst p)) (ixsnd p)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_PROD THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:S` THEN DISCH_TAC THEN
    MATCH_MP_TAC TR_TENSOR_LAYOUT_AT_PURE THEN EXISTS_TAC `a:S` THEN
    REWRITE_TAC[tr_tensor_layout_at] THEN
    SUBGOAL_THEN
     `!p q. p IN tr_tensor_layout_fmt
              (tr_tensor_layout_prod
                (tr_tensor_layout_prod (L:(S)layout)
                   (tr_tensor_layout_shared s (\a. a) J)) M) /\
            q IN tr_tensor_layout_fmt
              (tr_tensor_layout_prod
                (tr_tensor_layout_prod L (tr_tensor_layout_shared s (\a. a) J)) M)
            ==> (tr_tensor_layout_rel
                  (tr_tensor_layout_prod
                    (tr_tensor_layout_prod L (tr_tensor_layout_shared s (\a. a) J)) M)
                  a p q
                 ==> (g:idx->S->idx->A) (ixapp s (ixsnd (ixfst p)) a) a
                        (ixpair (ixfst (ixfst p)) (ixsnd p)) =
                     g (ixapp s (ixsnd (ixfst q)) a) a
                        (ixpair (ixfst (ixfst q)) (ixsnd q))) /\
                (g (ixapp s (ixsnd (ixfst p)) a) a
                   (ixpair (ixfst (ixfst p)) (ixsnd p)) IN ring_carrier k)`
    MP_TAC THENL
     [ALL_TAC;
      MESON_TAC[TR_TENSOR_LAYOUT_REL_IN; TR_TENSOR_LAYOUT_REFL]] THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                    TR_BASIC_FORALL_IN_IXPROD; TR_BASIC_IXPAIR;
                    TR_BASIC_IXPAIR_IN_IXPROD] THEN
    (REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `ixapp s (y:idx) a = ixapp s (y'':idx) (a:S)` SUBST1_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[tr_tensor_layout_at; TR_TENSOR_LAYOUT_REL_PROD_PAIR;
      TR_BASIC_IXAPP_IN_IXPI];
    ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; TR_TENSOR_LAYOUT_REL_PROD;
      TR_BASIC_IXPAIR_IN_IXPROD]]);
    ALL_TAC]) THEN
   (X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR] THEN
  SUBGOAL_THEN
   `!w. w IN ixpi s (\i:S. J) ==> tr_tensor_shared (k:A ring) s w IN ring_carrier k`
  ASSUME_TAC THENL
   [REWRITE_TAC[TR_TENSOR_SHARED_APPLY; TR_TENSOR_LAYOUT_COND_01]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; TR_BASIC_FINITE_IXPI; TR_TENSOR_TMUL_APPLY;
     RING_MUL; RING_PRODUCT];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
      (\x. ring_mul k ((TT:idx->A) x)
             (ring_sum k J (\i. (f:idx->idx->A) i (ixpair x y))))` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ring_sum k J (\i. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
                          (\x. ring_mul k ((TT:idx->A) x)
                                 ((f:idx->idx->A) i (ixpair x y))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_SUM_EQ; RING_SUM_LMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[]) THEN
   (TRANS_TAC EQ_TRANS
   `ring_sum k (ixpi s (\i:S. J))
      (\w. ring_mul k ((TT:idx->A) x)
             (ring_mul k (tr_tensor_shared k s w)
                (ring_product k s
                   (\a. (g:idx->S->idx->A) (ixapp s w a) a (ixpair x y)))))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_ASSOC; RING_PRODUCT]] THEN
  ASM_SIMP_TAC[RING_SUM_LMUL; TR_BASIC_FINITE_IXPI; RING_MUL; RING_PRODUCT] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_SUM_SHARED_MUL; RING_PRODUCT] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_REL_PROD; TR_BASIC_IXPAIR_IN_IXPROD] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IXFUN]))]);;
