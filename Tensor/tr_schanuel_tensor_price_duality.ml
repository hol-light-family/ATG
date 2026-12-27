(* ========================================================================= *)
(* Dual bounds for words of tensors. Short entries (monotone, products,      *)
(* sums, integers), dual tickets (zero, families, reindexing to any          *)
(* representative, monotonicity, pruning, transitivity, sums),               *)
(* the combinatorics of words over an alphabet of packets (single letters,   *)
(* products, induction, the monoid closure of the generators, unions,        *)
(* singleton alphabets, packets of words), light objects (a nonzero scalar   *)
(* making all entries short) and the product of dual tickets, exact-cost     *)
(* tickets (tr_schanuel_tensor_price_single, _complete) and descent of       *)
(* words along site maps.                                                    *)
(*                                                                           *)
(*   tr_schanuel_tensor_price_raw_light k r c     a nonzero scalar makes     *)
(*                                    the entries of the raw pair r short    *)
(*   tr_schanuel_tensor_price_obj_light k x c     x is the object of such a  *)
(*                                    raw pair                               *)
(*   tr_schanuel_tensor_price_word_monoid k       the monoid of the pairs    *)
(*                                    of a length and an object              *)
(*   tr_schanuel_tensor_price_alpha_generators Al the pairs of Al of         *)
(*                                    positive length                        *)
(*   tr_schanuel_tensor_price_single k Al m x p   x has, for every c, the    *)
(*                                    dual bound p from the words of length  *)
(*                                    m over a finite part of Al             *)
(*   tr_schanuel_tensor_price_complete k Al       every object has this for  *)
(*                                    every m > 0 and some p >= 0            *)
(*   tr_schanuel_tensor_price_alpha_pre k Al f    the alphabet pulled back   *)
(*                                    along the site map f                   *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_price_basic.ml and                    *)
(* Tensor/tr_schanuel_tensor_price_tensor.ml).                               *)
(* - The field K is a ring k:A ring with the hypothesis field k. Objects     *)
(*   are the canonical representatives in tr_schanuel_tensor_price_obj k; a  *)
(*   raw pair is (L,t) with tr_schanuel_tensor_price_raw k (L,t) (values in  *)
(*   K); sums over a format are ring sums over tr_tensor_layout_fmt L. Sets  *)
(*   of objects are sets U (with U SUBSET tr_schanuel_tensor_price_obj k     *)
(*   where it matters).                                                      *)
(* - An alphabet is a set Al of pairs num # object. Since a set of pairs     *)
(*   may contain non-objects, the statements about words assume that the     *)
(*   entries of the alphabet are objects (the hypothesis                     *)
(*   !n y. (n,y) IN Al ==> y IN tr_schanuel_tensor_price_obj k) where the    *)
(*   proof multiplies them.                                                  *)
(* - The index sets of families and sums are finite sets of any type;        *)
(*   cardinalities are CARD.                                                 *)
(* - The monoid closure of TR_SCHANUEL_TENSOR_PRICE_WORDS_IFF is             *)
(*   tr_schanuel_tensor_height_closure of                                    *)
(*   Tensor/tr_schanuel_tensor_height_finite_generation.ml for the monoid    *)
(*   tr_schanuel_tensor_price_word_monoid k (carrier (:num) CROSS            *)
(*   tr_schanuel_tensor_price_obj k, unit                                    *)
(*   (0,tr_schanuel_tensor_price_obj_one k), componentwise operation).       *)
(*   tr_schanuel_tensor_price_alpha_generators Al is the subset of the       *)
(*   pairs of positive length.                                               *)
(* - A left inverse g of f is !a. g (f a) = a.                               *)
(*   tr_schanuel_tensor_price_alpha_pre k Al f keeps the objects y with      *)
(*   (n,tr_schanuel_tensor_price_obj_map k f y) IN Al.                       *)
(* - tr_schanuel_tensor_price_raw_light uses the bits of the format of       *)
(*   FST r.                                                                  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 75 of the 88 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_price_basic.ml";;
needs "Tensor/tr_schanuel_tensor_height_finite_generation.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Short entries.                                                            *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_SET_POW_ADD_MEM = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) a b x y.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        x IN tr_schanuel_tensor_price_set_pow k U a /\
        y IN tr_schanuel_tensor_price_set_pow k U b
        ==> tr_schanuel_tensor_price_obj_mul k x y IN
            tr_schanuel_tensor_price_set_pow k U (a + b)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RID;
     TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_SET_POW_POW_MEM = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) m y n.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_set_pow k U m
        ==> tr_schanuel_tensor_price_obj_pow k y n IN
            tr_schanuel_tensor_price_set_pow k U (m * n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
                tr_schanuel_tensor_price_set_pow; IN_SING];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
    TR_SCHANUEL_TENSOR_PRICE_DUALITY_SET_POW_ADD_MEM]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_INTEGRAL_SUM = prove
 (`!(k:A ring) (J:B->bool) (f:B->A).
        FINITE J /\
        (!i. i IN J ==> integral_element (integer_ring,k) (ring_of_int k) (f i))
        ==> integral_element (integer_ring,k) (ring_of_int k) (ring_sum k J f)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RING_SUM_CLAUSES; INTEGRAL_ELEMENT_0;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGRAL_ELEMENT_ADD]);;

let TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_MONO = prove
 (`!(k:A ring) a b x.
        tr_schanuel_tensor_price_short_entry k a x /\ a <= b
        ==> tr_schanuel_tensor_price_short_entry k b x`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_short_entry; REAL_LE_TRANS; RPOW_MONO_LE]);;

let TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_MUL = prove
 (`!(k:A ring) a b x y.
        tr_schanuel_tensor_price_short_entry k a x /\
        tr_schanuel_tensor_price_short_entry k b y
        ==> tr_schanuel_tensor_price_short_entry k (a + b) (ring_mul k x y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_short_entry] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `number_field (k:A ring)`)) THEN
  FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `number_field (k:A ring)`)) THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_ELEMENT_MUL; RING_HOMOMORPHISM_INTEGER_RING_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) IN ring_carrier k /\ (y:A) IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL] THEN
  ASM_SMT_TAC[RPOW_ADD; REAL_LE_MUL2; NORM_POS_LE]);;

let TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_ONE = prove
 (`!k:A ring. tr_schanuel_tensor_price_short_entry k (&0) (ring_1 k)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_short_entry; INTEGRAL_ELEMENT_1;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_HOMOMORPHISM_1; COMPLEX_RING_CLAUSES; RPOW_0;
    COMPLEX_NORM_CX]);;

let TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_ZERO = prove
 (`!(k:A ring) a. tr_schanuel_tensor_price_short_entry k a (ring_0 k)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_short_entry; INTEGRAL_ELEMENT_0;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT; RING_HOMOMORPHISM_0; COMPLEX_RING_CLAUSES;
    COMPLEX_NORM_CX; RPOW_POS_LE]);;

let TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_INT = prove
 (`!(k:A ring) (n:int) a.
        abs(real_of_int n) <= &2 rpow a
        ==> tr_schanuel_tensor_price_short_entry k a (ring_of_int k n)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_short_entry; INTEGRAL_ELEMENT_IMAGE;
    RING_HOMOMORPHISM_INTEGER_RING_OF_INT; INTEGER_RING; RING_HOMOMORPHISM_RING_OF_INT;
    COMPLEX_RING_OF_INT; COMPLEX_NORM_CX]);;

let TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_SUM = prove
 (`!(k:A ring) (J:B->bool) (f:B->A) a.
        FINITE J /\
        (!i. i IN J ==> tr_schanuel_tensor_price_short_entry k a (f i))
        ==> tr_schanuel_tensor_price_short_entry k (tr_tensor_bits J + a)
              (ring_sum k J f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_short_entry] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUALITY_INTEGRAL_SUM THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `sg:A->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i:B. i IN J ==> (f:B->A) i IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[INTEGRAL_ELEMENT_IN_CARRIER]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_SUM th]) THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; RPOW_ADD; REAL_ARITH `&0 < &2`] THEN
  TRANS_TAC REAL_LE_TRANS `sum (J:B->bool) (\i. &2 rpow a)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC[o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[SUM_CONST; REAL_LE_RMUL; TR_TENSOR_CARD_LE_RPOW_BITS; RPOW_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Dual tickets.                                                             *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_TESTS_ZERO_ON = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) c b (L:(S)layout) t.
        (!x. x IN tr_tensor_layout_fmt L ==> t x = ring_0 k)
        ==> tr_schanuel_tensor_price_tests k As c b L t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
  EXISTS_TAC `{}:(idx->A)->bool` THEN
  ASM_SMT_TAC[FINITE_EMPTY; CARD_CLAUSES; RPOW_POS_LE; RING_SUM_EQ_0; RING_MUL_RZERO]);;

let TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_TESTS = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) c b x r.
        tr_schanuel_tensor_price_dual_bound k As c b x /\
        tr_schanuel_tensor_price_raw k r /\
        tr_schanuel_tensor_price_raw_obj k r = x
        ==> tr_schanuel_tensor_price_tests k As c b (FST r) (SND r)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_dual_bound]);;

let TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_ZERO = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) c b.
        tr_schanuel_tensor_price_dual_bound k As c b
          (tr_schanuel_tensor_price_obj_zero k)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_dual_bound; TR_SCHANUEL_TENSOR_PRICE_DUALITY_TESTS_ZERO_ON;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF]);;

let TR_SCHANUEL_TENSOR_PRICE_TESTS_OF_FAMILY = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) c b (L:(S)layout) t
    (u:B->bool) (w:B->idx->A).
        FINITE u /\ &(CARD u) <= &2 rpow b /\
        (!i. i IN u
             ==> tr_schanuel_tensor_price_raw k (L,w i) /\
                 tr_schanuel_tensor_price_raw_obj k (L,w i) IN As) /\
        (!f:idx->A.
            (!x. x IN tr_tensor_layout_fmt L
                 ==> f x IN ring_carrier k /\
                     tr_schanuel_tensor_price_short_entry k c (f x)) /\
            (!i. i IN u
                 ==> ring_sum k (tr_tensor_layout_fmt L)
                       (\x. ring_mul k (f x) (w i x)) = ring_0 k)
            ==> ring_sum k (tr_tensor_layout_fmt L)
                  (\x. ring_mul k (f x) (t x)) = ring_0 k)
        ==> tr_schanuel_tensor_price_tests k As c b L t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
  EXISTS_TAC `IMAGE (w:B->idx->A) u` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[CARD_IMAGE_LE]);;

let TR_SCHANUEL_TENSOR_PRICE_TESTS_TICKET = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) c b (L:(S)layout) t.
        field k /\ tr_schanuel_tensor_price_raw k (L,t) /\
        tr_schanuel_tensor_price_tests k As c b L t
        ==> tr_schanuel_tensor_price_dual_bound k As c b
              (tr_schanuel_tensor_price_raw_obj k (L,t))`,
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_DUAL_BOUND_TICKET]);;

let TR_SCHANUEL_TENSOR_PRICE_TICKET_OBJ = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) c b (L:(S)layout) t.
        field k /\ tr_schanuel_tensor_price_raw k (L,t)
        ==> (tr_schanuel_tensor_price_dual_bound k As c b
               (tr_schanuel_tensor_price_raw_obj k (L,t)) <=>
             tr_schanuel_tensor_price_tests k As c b L t)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_dual_bound; TR_SCHANUEL_TENSOR_PRICE_TESTS_TICKET]);;

let TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_REFL = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) c x.
        x IN As ==> tr_schanuel_tensor_price_dual_bound k As c (&0) x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_dual_bound; tr_schanuel_tensor_price_tests] THEN
  ASM_SMT_TAC[FINITE_SING; CARD_SING; RPOW_0]);;

let TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) Bs c b c' b' x.
        tr_schanuel_tensor_price_dual_bound k As c b x /\
        As SUBSET Bs /\ c' <= c /\ b <= b'
        ==> tr_schanuel_tensor_price_dual_bound k Bs c' b' x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_dual_bound; tr_schanuel_tensor_price_tests] THEN
  STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`L:(S)layout`; `t:idx->A`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(idx->A)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "imp"))))) THEN
  EXISTS_TAC `W:(idx->A)->bool` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; RPOW_MONO_LE];
    ASM SET_TAC[];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_MONO]]);;

let TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_PRUNE = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) Bs c b x.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_dual_bound k As c b x /\
        (!y. y IN As /\ y IN tr_schanuel_tensor_price_obj k /\
             ~(y = tr_schanuel_tensor_price_obj_zero k) /\
             tr_schanuel_tensor_price_obj_supp k y SUBSET
             tr_schanuel_tensor_price_obj_supp k x
             ==> y IN Bs)
        ==> tr_schanuel_tensor_price_dual_bound k Bs c b x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "db") ASSUME_TAC))) THEN
  ASM_CASES_TAC `x = tr_schanuel_tensor_price_obj_zero (k:A ring):(S)layout#(idx->A)` THENL
   [ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_ZERO]; ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_dual_bound] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "db" (MP_TAC o SPECL [`L:(S)layout`; `t:idx->A`] o
    REWRITE_RULE[tr_schanuel_tensor_price_dual_bound]) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(idx->A)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "imp"))))) THEN
  EXISTS_TAC `{w | w IN W /\ ~(tr_schanuel_tensor_price_raw_obj k (L:(S)layout,w:idx->A) =
                              tr_schanuel_tensor_price_obj_zero k)}` THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_SUBSET];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OBJ];
    X_GEN_TAC `f:idx->A` THEN STRIP_TAC THEN USE_THEN "imp" MATCH_MP_TAC THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF; RING_SUM_EQ_0; RING_MUL_RZERO]]);;

let TR_SCHANUEL_TENSOR_PRICE_TESTS_MONO = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) Bs c b c' b' (L:(S)layout) t.
        field k /\ tr_schanuel_tensor_price_raw k (L,t) /\
        tr_schanuel_tensor_price_tests k As c b L t /\
        As SUBSET Bs /\ c' <= c /\ b <= b'
        ==> tr_schanuel_tensor_price_tests k Bs c' b' L t`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_TICKET_OBJ; TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_CARD_UNIONS_LE = prove
 (`!(f:B->C->bool) s.
        FINITE s /\ (!x. x IN s ==> FINITE (f x))
        ==> CARD (UNIONS (IMAGE f s)) <= nsum s (\x. CARD (f x))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT; CARD_CLAUSES; NSUM_CLAUSES;
           LE_REFL; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[CARD_UNION_LE; FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE]);;

let TR_SCHANUEL_TENSOR_PRICE_TESTS_TRANS = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) Bs c b b' (L:(S)layout) t.
        field k /\
        tr_schanuel_tensor_price_tests k As c b L t /\
        (!w. tr_schanuel_tensor_price_raw k (L,w) /\
             tr_schanuel_tensor_price_raw_obj k (L,w) IN As
             ==> tr_schanuel_tensor_price_tests k Bs c b' L w)
        ==> tr_schanuel_tensor_price_tests k Bs c (b + b') L t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "g"))) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:(idx->A)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Wel") (LABEL_TAC "imp"))))) THEN
  SUBGOAL_THEN
   `!w:idx->A. ?V. w IN W
        ==> FINITE V /\ &(CARD V) <= &2 rpow b' /\
            (!v. v IN V ==> tr_schanuel_tensor_price_raw k (L:(S)layout,v) /\
                            tr_schanuel_tensor_price_raw_obj k (L,v) IN Bs) /\
            (!f:idx->A.
               (!x. x IN tr_tensor_layout_fmt L
                    ==> f x IN ring_carrier k /\
                        tr_schanuel_tensor_price_short_entry k c (f x)) /\
               (!v. v IN V ==> ring_sum k (tr_tensor_layout_fmt L)
                                  (\x. ring_mul k (f x) (v x)) = ring_0 k)
               ==> ring_sum k (tr_tensor_layout_fmt L) (\x. ring_mul k (f x) (w x)) =
                   ring_0 k)`
  MP_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_tests];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(idx->A)->(idx->A)->bool` (LABEL_TAC "V")) THEN
  EXISTS_TAC `UNIONS (IMAGE (V:(idx->A)->(idx->A)->bool) W)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    TRANS_TAC REAL_LE_TRANS `&(nsum W (\w:idx->A. CARD((V:(idx->A)->(idx->A)->bool) w)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUALITY_CARD_UNIONS_LE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUM] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum (W:(idx->A)->bool) (\w. &2 rpow b')` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CONST; RPOW_ADD; REAL_ARITH `&0 < &2`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_ARITH `&0 <= &2`];
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN ASM_SMT_TAC[];
    ASM_SIMP_TAC[IN_UNIONS; EXISTS_IN_IMAGE]]);;

let TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_TRANS = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) Bs c b b' x.
        field k /\
        tr_schanuel_tensor_price_dual_bound k As c b x /\
        (!y. y IN As ==> tr_schanuel_tensor_price_dual_bound k Bs c b' y)
        ==> tr_schanuel_tensor_price_dual_bound k Bs c (b + b') x`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_dual_bound; TR_SCHANUEL_TENSOR_PRICE_TESTS_TRANS]);;

let TR_SCHANUEL_TENSOR_PRICE_TESTS_OF_SUM = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) c b (L:(S)layout) t
    (u:B->bool) (w:B->idx->A) d.
        FINITE u /\ &(CARD u) <= &2 rpow b /\
        (!j. j IN u
             ==> d j IN ring_carrier k /\
                 tr_schanuel_tensor_price_raw k (L,w j) /\
                 tr_schanuel_tensor_price_raw_obj k (L,w j) IN As) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> t x = ring_sum k u (\j. ring_mul k (d j) (w j x)))
        ==> tr_schanuel_tensor_price_tests k As c b L t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "dw") ASSUME_TAC))) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_TESTS_OF_FAMILY THEN
  MAP_EVERY EXISTS_TAC [`u:B->bool`; `w:B->idx->A`] THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `f:idx->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j x. j IN u /\ x IN tr_tensor_layout_fmt (L:(S)layout)
                      ==> (w:B->idx->A) j x IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
      (\x. ring_sum k (u:B->bool)
             (\j. ring_mul k ((d:B->A) j) (ring_mul k ((f:idx->A) x) ((w:B->idx->A) j x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    RING_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
    [`k:A ring`; `\x j. ring_mul k ((d:B->A) j) (ring_mul k ((f:idx->A) x) ((w:B->idx->A) j x))`;
     `tr_tensor_layout_fmt (L:(S)layout)`; `u:B->bool`] RING_SUM_SWAP)) THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL; RING_SUM_EQ_0; RING_SUM_LMUL; RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Alphabet combinatorics.                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_UNION = prove
 (`!(k:A ring) (s:C->bool) t (f:C->(S)layout#(idx->A)).
        FINITE s /\ FINITE t /\ DISJOINT s t /\
        (!x. x IN s UNION t ==> f x IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_obj_product k (s UNION t) f =
            tr_schanuel_tensor_price_obj_mul k
              (tr_schanuel_tensor_price_obj_product k s f)
              (tr_schanuel_tensor_price_obj_product k t f)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[UNION_EMPTY; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY;
     TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:C`; `s:C->bool`] THEN STRIP_TAC THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~((a:C) IN t) /\ DISJOINT (s:C->bool) t` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SET_RULE `((a:C) INSERT s) UNION t = a INSERT (s UNION t)`] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT; FINITE_UNION;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_IMAGE = prove
 (`!(k:A ring) (g:C->D) (s:C->bool) (f:D->(S)layout#(idx->A)).
        FINITE s /\ (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y) /\
        (!x. x IN s ==> f (g x) IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_obj_product k (IMAGE g s) f =
            tr_schanuel_tensor_price_obj_product k s (\x. f (g x))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[IMAGE_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY; IN_IMAGE;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT; FINITE_IMAGE]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_SING = prove
 (`!(k:A ring) (i:B) (f:B->(S)layout#(idx->A)).
        f i IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_product k {i} f = f i`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT; FINITE_EMPTY;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RID]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_DELETE = prove
 (`!(k:A ring) (J:B->bool) (w:B->(S)layout#(idx->A)) i.
        FINITE J /\ i IN J /\
        (!j. j IN J ==> w j IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_obj_product k J w =
            tr_schanuel_tensor_price_obj_mul k (w i)
              (tr_schanuel_tensor_price_obj_product k (J DELETE i) w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `J = (i:B) INSERT (J DELETE i)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT; FINITE_DELETE; IN_DELETE]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_POW_ADD = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) m n.
        x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_mul k (tr_schanuel_tensor_price_obj_pow k x m)
              (tr_schanuel_tensor_price_obj_pow k x n) =
            tr_schanuel_tensor_price_obj_pow k x (m + n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ADD_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
                 TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RID; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN]]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_SET_POW_MONO = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V n.
        U SUBSET V
        ==> tr_schanuel_tensor_price_set_pow k U n SUBSET
            tr_schanuel_tensor_price_set_pow k V n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_set_pow; SUBSET;
    TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN ASM SET_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_WORD_SINGLE = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m x.
        (m,x) IN Al /\ 0 < m /\ x IN tr_schanuel_tensor_price_obj k
        ==> x IN tr_schanuel_tensor_price_words k Al m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`{Ixn 0}`; `\i:idx. (m:num)`; `\i:idx. (x:(S)layout#(idx->A))`] THEN
  ASM_SIMP_TAC[FINITE_SING; NSUM_SING; TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_SING]);;

let TR_SCHANUEL_TENSOR_PRICE_WORD_MUL = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m n x y.
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_words k Al m /\
        y IN tr_schanuel_tensor_price_words k Al n
        ==> tr_schanuel_tensor_price_obj_mul k x y IN
            tr_schanuel_tensor_price_words k Al (m + n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `l:idx->num`
      (X_CHOOSE_THEN `w:idx->(S)layout#(idx->A)` STRIP_ASSUME_TAC)))
    (X_CHOOSE_THEN `J':idx->bool` (X_CHOOSE_THEN `l':idx->num`
      (X_CHOOSE_THEN `w':idx->(S)layout#(idx->A)` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`IMAGE ixinl (J:idx->bool) UNION IMAGE ixinr (J':idx->bool)`;
    `ixcase (l:idx->num) (l':idx->num)`;
    `ixcase (w:idx->(S)layout#(idx->A)) (w':idx->(S)layout#(idx->A))`] THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FORALL_IN_UNION; FORALL_IN_IMAGE; TR_BASIC_IXCASE] THEN
  SUBGOAL_THEN `DISJOINT (IMAGE ixinl (J:idx->bool)) (IMAGE ixinr (J':idx->bool))` ASSUME_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
    MESON_TAC[TR_BASIC_IXSUM_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i IN J ==> (w:idx->(S)layout#(idx->A)) i IN tr_schanuel_tensor_price_obj k) /\
    (!i. i IN J' ==> (w':idx->(S)layout#(idx->A)) i IN tr_schanuel_tensor_price_obj k)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_UNION; NSUM_IMAGE; FINITE_IMAGE; FORALL_IN_UNION; FORALL_IN_IMAGE;
               TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_UNION;
               TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_IMAGE;
               TR_BASIC_IXSUM_INJ; TR_BASIC_IXCASE; o_DEF; ETA_AX]);;

let TR_SCHANUEL_TENSOR_PRICE_WORD_ONE = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool).
        tr_schanuel_tensor_price_obj_one k IN
        tr_schanuel_tensor_price_words k Al 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`{}:idx->bool`; `\i:idx. 0`; `\i:idx. tr_schanuel_tensor_price_obj_one (k:A ring):(S)layout#(idx->A)`] THEN
  REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; NSUM_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY]);;

let TR_SCHANUEL_TENSOR_PRICE_WORDS_SUBSET = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) n.
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_words k Al n SUBSET
            tr_schanuel_tensor_price_obj k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN]);;

let TR_SCHANUEL_TENSOR_PRICE_WORDS_MUL = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m n.
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_set_mul k
              (tr_schanuel_tensor_price_words k Al m)
              (tr_schanuel_tensor_price_words k Al n) SUBSET
            tr_schanuel_tensor_price_words k Al (m + n)`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL; TR_SCHANUEL_TENSOR_PRICE_WORD_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_WORDS_MONO = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) Bl n.
        Al SUBSET Bl
        ==> tr_schanuel_tensor_price_words k Al n SUBSET
            tr_schanuel_tensor_price_words k Bl n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
  ASM SET_TAC[]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_WORDS_MUL_UNION = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) Bl m n.
        (!l z. (l,z) IN Al UNION Bl ==> z IN tr_schanuel_tensor_price_obj k)
        ==> tr_schanuel_tensor_price_set_mul k
              (tr_schanuel_tensor_price_words k Al m)
              (tr_schanuel_tensor_price_words k Bl n) SUBSET
            tr_schanuel_tensor_price_words k (Al UNION Bl) (m + n)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC SUBSET_TRANS
   `tr_schanuel_tensor_price_set_mul (k:A ring)
      (tr_schanuel_tensor_price_words k
         ((Al:num#((S)layout#(idx->A))->bool) UNION Bl) m)
      (tr_schanuel_tensor_price_words k (Al UNION Bl) n)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_WORDS_MUL; SUBSET; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN
  MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_WORDS_MONO; SUBSET_UNION; SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_WORD_INDUCTION = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) P n x.
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_words k Al n /\
        P 0 (tr_schanuel_tensor_price_obj_one k) /\
        (!m y. 0 < m /\ (m,y) IN Al ==> P m y) /\
        (!m y n z. y IN tr_schanuel_tensor_price_obj k /\
                   z IN tr_schanuel_tensor_price_obj k /\ P m y /\ P n z
                   ==> P (m + n) (tr_schanuel_tensor_price_obj_mul k y z))
        ==> P n x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "atom") (LABEL_TAC "mul"))))) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `l:idx->num`
    (X_CHOOSE_THEN `w:idx->(S)layout#(idx->A)` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY (fun t -> FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rand(concl th) = t))) [`x:(S)layout#(idx->A)`; `n:num`] THEN
  UNDISCH_TAC `!i. i IN J ==> 0 < (l:idx->num) i /\ (l i,(w:idx->(S)layout#(idx->A)) i) IN Al` THEN
  UNDISCH_TAC `FINITE(J:idx->bool)` THEN
  SPEC_TAC(`J:idx->bool`,`J:idx->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_REWRITE_TAC[NSUM_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY] THEN
  MAP_EVERY X_GEN_TAC [`i:idx`; `J:idx->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[NSUM_CLAUSES;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_INSERT; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN]);;

let tr_schanuel_tensor_price_word_monoid = new_definition
 `tr_schanuel_tensor_price_word_monoid (k:A ring) =
    ((:num) CROSS (tr_schanuel_tensor_price_obj k:(S)layout#(idx->A)->bool),
     (0,(tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A))),
     (\(a:num#((S)layout#(idx->A))) (b:num#((S)layout#(idx->A))).
         (FST a + FST b:num,
          tr_schanuel_tensor_price_obj_mul k (SND a) (SND b))))`;;

let tr_schanuel_tensor_price_alpha_generators = new_definition
 `tr_schanuel_tensor_price_alpha_generators
    (Al:num#((S)layout#(idx->A))->bool) =
    {p | p IN Al /\ 0 < FST p}`;;

let TR_SCHANUEL_TENSOR_PRICE_WORD_MONOID = prove
 (`!k:A ring.
        tr_schanuel_tensor_height_monoid
          (tr_schanuel_tensor_price_word_monoid k:
           (num#((S)layout#(idx->A))->bool)#(num#((S)layout#(idx->A)))#
           (num#((S)layout#(idx->A))->num#((S)layout#(idx->A))->
            num#((S)layout#(idx->A))))`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_monoid; tr_schanuel_tensor_price_word_monoid;
    IN_CROSS; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_SYM; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_ASSOC]);;

let TR_SCHANUEL_TENSOR_PRICE_ALPHA_GENERATORS_FINITE = prove
 (`!Al:num#((S)layout#(idx->A))->bool.
        FINITE Al ==> FINITE (tr_schanuel_tensor_price_alpha_generators Al)`,
  SIMP_TAC[tr_schanuel_tensor_price_alpha_generators; FINITE_RESTRICT]);;

let TR_SCHANUEL_TENSOR_PRICE_WORDS_IFF = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m x.
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k)
        ==> (x IN tr_schanuel_tensor_price_words k Al m <=>
             (m,x) IN tr_schanuel_tensor_height_closure
                        (tr_schanuel_tensor_price_word_monoid k)
                        (tr_schanuel_tensor_price_alpha_generators Al))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_alpha_generators (Al:num#((S)layout#(idx->A))->bool) SUBSET
                (:num) CROSS tr_schanuel_tensor_price_obj k` ASSUME_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_price_alpha_generators; SUBSET; IN_ELIM_THM;
                FORALL_PAIR_THM; IN_CROSS; IN_UNIV] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `tr_schanuel_tensor_price_alpha_generators (Al:num#((S)layout#(idx->A))->bool)`
   (MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] TR_SCHANUEL_TENSOR_HEIGHT_CLOSURE)
     (REWRITE_RULE[tr_schanuel_tensor_price_word_monoid]
       (SPEC `k:A ring` (INST_TYPE [`:S`,`:S`] TR_SCHANUEL_TENSOR_PRICE_WORD_MONOID))))) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_height_submonoid;
    GSYM tr_schanuel_tensor_price_word_monoid] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cl")))
    (CONJUNCTS_THEN2 (LABEL_TAC "inc") (LABEL_TAC "min"))) THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `Al:num#((S)layout#(idx->A))->bool`;
      `\n (y:(S)layout#(idx->A)). (n,y) IN tr_schanuel_tensor_height_closure
         (tr_schanuel_tensor_price_word_monoid k)
         (tr_schanuel_tensor_price_alpha_generators Al)`;
      `m:num`; `x:(S)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_WORD_INDUCTION) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN USE_THEN "inc" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[tr_schanuel_tensor_price_alpha_generators; IN_ELIM_THM];
      ASM_SMT_TAC[]];
    DISCH_TAC THEN
    USE_THEN "min" (MP_TAC o SPEC
      `{p:num#((S)layout#(idx->A)) | p IN (:num) CROSS tr_schanuel_tensor_price_obj k /\
                                     SND p IN tr_schanuel_tensor_price_words k Al (FST p)}`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; FORALL_PAIR_THM; IN_CROSS; IN_UNIV;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_WORD_ONE;
        TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN; TR_SCHANUEL_TENSOR_PRICE_WORD_MUL;
        tr_schanuel_tensor_price_alpha_generators; TR_SCHANUEL_TENSOR_PRICE_WORD_SINGLE];
      ASM_SMT_TAC[]]]);;

let TR_SCHANUEL_TENSOR_PRICE_WORDS_ZERO = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool).
        tr_schanuel_tensor_price_words k Al 0 =
        {tr_schanuel_tensor_price_obj_one k}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_SING] THEN
  X_GEN_TAC `x:(S)layout#(idx->A)` THEN EQ_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `l:idx->num`
      (X_CHOOSE_THEN `w:idx->(S)layout#(idx->A)` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN `J:idx->bool = {}` SUBST_ALL_TAC THENL
     [ASM_SMT_TAC[NSUM_EQ_0_IFF];
      ASM_MESON_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_EMPTY]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_WORD_ONE]]);;

let TR_SCHANUEL_TENSOR_PRICE_WORDS_EMPTY = prove
 (`!(k:A ring) m.
        0 < m
        ==> tr_schanuel_tensor_price_words k
              ({}:num#((S)layout#(idx->A))->bool) m = {}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
  X_GEN_TAC `x:(S)layout#(idx->A)` THEN
  DISCH_THEN(X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `l:idx->num`
    (X_CHOOSE_THEN `w:idx->(S)layout#(idx->A)` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `J:idx->bool = {}` SUBST_ALL_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_CLAUSES]);;

let TR_SCHANUEL_TENSOR_PRICE_WORD_UNION = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) Bl m x.
        (!l z. (l,z) IN Al UNION Bl ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_words k (Al UNION Bl) m
        ==> ?i j. i + j = m /\
                  x IN tr_schanuel_tensor_price_set_mul k
                         (tr_schanuel_tensor_price_words k Al i)
                         (tr_schanuel_tensor_price_words k Bl j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(!l z. (l,z) IN (Al:num#((S)layout#(idx->A))->bool) ==> z IN tr_schanuel_tensor_price_obj k) /\
                (!l z. (l,z) IN (Bl:num#((S)layout#(idx->A))->bool) ==> z IN tr_schanuel_tensor_price_obj k)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_UNION]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `(Al:num#((S)layout#(idx->A))->bool) UNION Bl`;
    `\n (y:(S)layout#(idx->A)). ?i j. i + j = n /\
        y IN tr_schanuel_tensor_price_set_mul k (tr_schanuel_tensor_price_words k Al i)
                                                (tr_schanuel_tensor_price_words k Bl j)`;
    `m:num`; `x:(S)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_WORD_INDUCTION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL] THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[ADD_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_WORD_ONE;
              TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID; TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_WORD_SINGLE;
      TR_SCHANUEL_TENSOR_PRICE_WORD_ONE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RID;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID];
    MAP_EVERY X_GEN_TAC [`m1:num`; `y:(S)layout#(idx->A)`; `m2:num`; `z:(S)layout#(idx->A)`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `i1:num` (X_CHOOSE_THEN `j1:num` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `a1:(S)layout#(idx->A)`
          (X_CHOOSE_THEN `b1:(S)layout#(idx->A)` STRIP_ASSUME_TAC)))))
      (X_CHOOSE_THEN `i2:num` (X_CHOOSE_THEN `j2:num` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `a2:(S)layout#(idx->A)`
          (X_CHOOSE_THEN `b2:(S)layout#(idx->A)` STRIP_ASSUME_TAC)))))))) THEN
    MAP_EVERY EXISTS_TAC [`i1 + i2:num`; `j1 + j2:num`] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_WORD_MUL; TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_MUL_SWAP4;
      TR_SCHANUEL_TENSOR_PRICE_WORDS_SUBSET]]);;

let TR_SCHANUEL_TENSOR_PRICE_WORD_SINGLETON = prove
 (`!(k:A ring) n (y:(S)layout#(idx->A)) m x.
        y IN tr_schanuel_tensor_price_obj k /\
        x IN tr_schanuel_tensor_price_words k {(n,y)} m
        ==> ?j. j <= m /\ m = n * j /\ x = tr_schanuel_tensor_price_obj_pow k y j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `{(n:num,y:(S)layout#(idx->A))}`;
    `\m (x:(S)layout#(idx->A)). ?j. j <= m /\ m = n * j /\
        x = tr_schanuel_tensor_price_obj_pow k (y:(S)layout#(idx->A)) j`;
    `m:num`; `x:(S)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_WORD_INDUCTION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[IN_SING; PAIR_EQ] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    EXISTS_TAC `0` THEN REWRITE_TAC[LE_REFL; MULT_CLAUSES; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_POW_ADD]]);;

let TR_SCHANUEL_TENSOR_PRICE_GOODS_OF_WORD = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) m x.
        U SUBSET tr_schanuel_tensor_price_obj k /\
        x IN tr_schanuel_tensor_price_words k (tr_schanuel_tensor_price_packets k U) m
        ==> (m,x) IN tr_schanuel_tensor_price_packets k U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_schanuel_tensor_price_packets k (U:(S)layout#(idx->A)->bool)`;
    `\m (x:(S)layout#(idx->A)). (m,x) IN tr_schanuel_tensor_price_packets k U`;
    `m:num`; `x:(S)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_WORD_INDUCTION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[tr_schanuel_tensor_price_packets;
    IN_ELIM_THM] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [SIMP_TAC[tr_schanuel_tensor_price_set_pow; IN_SING; UNWIND_THM2;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_ONE_IN; TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_REFL];
    ALL_TAC] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`m1:num`; `y:(S)layout#(idx->A)`; `m2:num`; `z:(S)layout#(idx->A)`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y1:(S)layout#(idx->A)` STRIP_ASSUME_TAC))
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `z1:(S)layout#(idx->A)` STRIP_ASSUME_TAC))))) THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_IN] THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_mul (k:A ring) (y1:(S)layout#(idx->A)) z1` THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUALITY_SET_POW_ADD_MEM;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_MUL; TR_SCHANUEL_TENSOR_PRICE_SET_POW_SUBSET]);;

let TR_SCHANUEL_TENSOR_PRICE_PACKETS_MONO = prove
 (`!(k:A ring) (U:(S)layout#(idx->A)->bool) V.
        U SUBSET V
        ==> tr_schanuel_tensor_price_packets k U SUBSET
            tr_schanuel_tensor_price_packets k V`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; tr_schanuel_tensor_price_packets; IN_ELIM_THM] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_DUALITY_SET_POW_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Light objects and the product of tickets.                                 *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_raw_light = new_definition
 `tr_schanuel_tensor_price_raw_light (k:A ring) (r:(S)layout#(idx->A)) c <=>
    ?d. d IN ring_carrier k /\ ~(d = ring_0 k) /\
        !i. i IN tr_tensor_layout_fmt (FST r)
            ==> tr_schanuel_tensor_price_short_entry k
                  (c - tr_tensor_bits (tr_tensor_layout_fmt (FST r)))
                  (ring_mul k d (SND r i))`;;

let tr_schanuel_tensor_price_obj_light = new_definition
 `tr_schanuel_tensor_price_obj_light (k:A ring) (x:(S)layout#(idx->A)) c <=>
    ?r. tr_schanuel_tensor_price_raw k r /\
        tr_schanuel_tensor_price_raw_obj k r = x /\
        tr_schanuel_tensor_price_raw_light k r c`;;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_OBJ = prove
 (`!(k:A ring) (r:(S)layout#(idx->A)) c.
        field k /\ tr_schanuel_tensor_price_raw k r
        ==> (tr_schanuel_tensor_price_obj_light k
               (tr_schanuel_tensor_price_raw_obj k r) c <=>
             tr_schanuel_tensor_price_raw_light k r c)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[tr_schanuel_tensor_price_obj_light] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:(S)layout#(idx->A)` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `tr_schanuel_tensor_price_raw_obj k (s:(S)layout#(idx->A)) =
                 tr_schanuel_tensor_price_raw_obj k r` THEN
    REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; tr_schanuel_tensor_price_raw_rel] THEN
    ASM_SMT_TAC[tr_schanuel_tensor_price_raw_light; tr_schanuel_tensor_price_raw_iso;
      TR_TENSOR_BITS_CONGR; BIJ; SURJ; RING_MUL_RZERO;
      TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_ZERO];
    ASM_SMT_TAC[tr_schanuel_tensor_price_obj_light]]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_MONO = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) a b.
        tr_schanuel_tensor_price_obj_light k x a /\ a <= b
        ==> tr_schanuel_tensor_price_obj_light k x b`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_light; tr_schanuel_tensor_price_raw_light;
    TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_MONO]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_ONE = prove
 (`!k:A ring.
        field k
        ==> tr_schanuel_tensor_price_obj_light k
              (tr_schanuel_tensor_price_obj_one k:(S)layout#(idx->A)) (&0)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_obj_light; tr_schanuel_tensor_price_raw_light;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_OBJ; RING_1;
    FIELD_NONTRIVIAL; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT; TR_TENSOR_BITS_SUBSINGLETON;
    RING_MUL_LID; TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_ONE]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_MUL = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y a b.
        field k /\
        tr_schanuel_tensor_price_obj_light k x a /\
        tr_schanuel_tensor_price_obj_light k y b
        ==> tr_schanuel_tensor_price_obj_light k
              (tr_schanuel_tensor_price_obj_mul k x y) (a + b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_obj_light; tr_schanuel_tensor_price_raw_light] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `r:(S)layout#(idx->A)` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `s:(S)layout#(idx->A)` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_raw_prod k (r:(S)layout#(idx->A)) s` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ] THEN
  EXISTS_TAC `ring_mul k (d:A) d'` THEN ASM_SIMP_TAC[RING_MUL; FIELD_MUL_EQ_0;
    TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD] THEN
  MAP_EVERY X_GEN_TAC [`i:idx`; `j:idx`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_layout_fmt (FST (r:(S)layout#(idx->A)))`;
                 `tr_tensor_layout_fmt (FST (s:(S)layout#(idx->A)))`]
    (CONJUNCT1 TR_TENSOR_BITS_PROD)) THEN
  REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `SND (r:(S)layout#(idx->A)) i IN ring_carrier k /\
                SND (s:(S)layout#(idx->A)) j IN ring_carrier k` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (ring_mul k (d:A) d')
      (ring_mul k (SND (r:(S)layout#(idx->A)) i) (SND (s:(S)layout#(idx->A)) j)) =
    ring_mul k (ring_mul k d (SND r i)) (ring_mul k d' (SND s j))`
  SUBST1_TAC THENL
   [RING_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `(a + b) - (c + d):real = (a - c) + (b - d)`;
    TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_POW = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) a n.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_obj_light k x a
        ==> tr_schanuel_tensor_price_obj_light k
              (tr_schanuel_tensor_price_obj_pow k x n) (a * &n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0; REAL_MUL_RZERO;
                 TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_ONE];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC; REAL_OF_NUM_SUC; REAL_ADD_LDISTRIB;
      REAL_MUL_RID; TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_MUL]]);;

let TR_SCHANUEL_TENSOR_PRICE_OBJ_EXISTS_LIGHT = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        field k /\ x IN tr_schanuel_tensor_price_obj k
        ==> ?a. &0 <= a /\ tr_schanuel_tensor_price_obj_light k x a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_CASES_TAC `number_field (k:A ring)` THENL
   [ALL_TAC;
    ASM_SMT_TAC[tr_schanuel_tensor_price_obj_light;
      tr_schanuel_tensor_price_raw_light; RING_1; FIELD_NONTRIVIAL;
      tr_schanuel_tensor_price_short_entry]] THEN
  MP_TAC(ISPECL [`k:A ring`; `tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A)))`;
                 `SND (x:(S)layout#(idx->A))`] RING_OF_INTEGERS_COMMON_DENOMINATOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; tr_schanuel_tensor_price_raw];
    ALL_TAC] THEN
  REWRITE_TAC[RING_OF_INTEGERS_CARRIER; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\p:(A->complex)#idx. norm(FST p (ring_mul k (d:A) (SND (x:(S)layout#(idx->A)) (SND p))))`;
                 `complex_embeddings (k:A ring) CROSS tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A)))`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_COMPLEX_EMBEDDINGS; TR_TENSOR_LAYOUT_FINITE; FORALL_IN_CROSS] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  MP_TAC(SPECL [`&2`; `C:real`] REAL_ARCH_POW) THEN
  REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
  EXISTS_TAC `&n + tr_tensor_bits (tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A))))` THEN
  ASM_SMT_TAC[TR_TENSOR_BITS_NONNEG; tr_schanuel_tensor_price_obj_light;
    tr_schanuel_tensor_price_raw_light; INTEGRAL_ELEMENT_IN_CARRIER;
    tr_schanuel_tensor_price_short_entry; COMPLEX_EMBEDDINGS_RESTRICTION; RPOW_POW]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_PIERCE = prove
 (`!(k:A ring) c a (X:idx->bool) (t:idx->A) (W:(idx->A)->bool) (Y:idx->bool)
    (rv:idx->A) (f:idx->idx->A).
     field k /\ FINITE X /\ FINITE Y /\
     (!i. i IN X ==> t i IN ring_carrier k) /\
     (!w i. w IN W /\ i IN X ==> w i IN ring_carrier k) /\
     (!F. (!i. i IN X ==> F i IN ring_carrier k /\
                          tr_schanuel_tensor_price_short_entry k (c + a) (F i)) /\
          (!w. w IN W ==> ring_sum k X (\i. ring_mul k (F i) (w i)) = ring_0 k)
          ==> ring_sum k X (\i. ring_mul k (F i) (t i)) = ring_0 k) /\
     (?d. d IN ring_carrier k /\ ~(d = ring_0 k) /\
          !j. j IN Y ==> tr_schanuel_tensor_price_short_entry k (a - tr_tensor_bits Y)
                           (ring_mul k d (rv j))) /\
     (!j. j IN Y ==> rv j IN ring_carrier k) /\
     (!i j. i IN X /\ j IN Y
            ==> f i j IN ring_carrier k /\ tr_schanuel_tensor_price_short_entry k c (f i j)) /\
     (!w. w IN W
          ==> ring_sum k X (\i. ring_sum k Y
                (\j. ring_mul k (f i j) (ring_mul k (w i) (rv j)))) = ring_0 k)
     ==> ring_sum k X (\i. ring_sum k Y
           (\j. ring_mul k (f i j) (ring_mul k (t i) (rv j)))) = ring_0 k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "H")
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC)
        (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "hw")))))))))) THEN
  SUBGOAL_THEN
   `!v:idx->A. (!i. i IN X ==> v i IN ring_carrier k)
        ==> ring_sum k X (\i. ring_mul k
                (ring_sum k Y (\j. ring_mul k ((f:idx->idx->A) i j) (ring_mul k (d:A) ((rv:idx->A) j))))
                (v i)) =
            ring_mul k d (ring_sum k X (\i. ring_sum k Y
                (\j. ring_mul k (f i j) (ring_mul k (v i) (rv j)))))`
  (LABEL_TAC "id") THENL
   [REPEAT STRIP_TAC THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand) RING_SUM_LMUL (rand w))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand) RING_SUM_LMUL (rand w))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (rand o rand) RING_SUM_RMUL (lhand w))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    RING_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul k (d:A) (ring_sum k X (\i. ring_sum k Y
       (\j. ring_mul k ((f:idx->idx->A) i j) (ring_mul k ((t:idx->A) i) ((rv:idx->A) j))))) =
    ring_0 k`
  MP_TAC THENL
   [USE_THEN "id" (fun th -> W(fun (asl,w) -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME
      `!i. i IN X ==> (t:idx->A) i IN ring_carrier k`))])) THEN
    USE_THEN "H" MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN REWRITE_TAC[RING_SUM] THEN
      SUBGOAL_THEN `c + a = tr_tensor_bits (Y:idx->bool) + (c + (a - tr_tensor_bits Y))`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_SUM;
        TR_SCHANUEL_TENSOR_PRICE_SHORT_ENTRY_MUL];
      ASM_SMT_TAC[RING_MUL_RZERO]];
    ASM_SIMP_TAC[FIELD_MUL_EQ_0; RING_SUM]]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_SUM_SWAP_COMM = prove
 (`!(k:A ring) (X:idx->bool) (Y:idx->bool) (g:idx->idx->A) (u:idx->A) (v:idx->A).
        FINITE X /\ FINITE Y /\
        (!i j. i IN X /\ j IN Y ==> g i j IN ring_carrier k) /\
        (!i. i IN X ==> u i IN ring_carrier k) /\
        (!j. j IN Y ==> v j IN ring_carrier k)
        ==> ring_sum k X (\i. ring_sum k Y (\j. ring_mul k (g i j) (ring_mul k (u i) (v j)))) =
            ring_sum k Y (\j. ring_sum k X (\i. ring_mul k (g i j) (ring_mul k (v j) (u i))))`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) RING_SUM_SWAP (lhand w))) THEN
  ASM_SMT_TAC[RING_MUL; RING_SUM_EQ; RING_MUL_SYM]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_SUM_IXPROD_MUL = prove
 (`!(k:A ring) (X:idx->bool) (Y:idx->bool) (f:idx->A) (u:idx->A) (v:idx->A) (P:idx->A).
        FINITE X /\ FINITE Y /\
        (!i j. i IN X /\ j IN Y ==> f (ixpair i j) IN ring_carrier k) /\
        (!i. i IN X ==> u i IN ring_carrier k) /\
        (!j. j IN Y ==> v j IN ring_carrier k) /\
        (!i j. P (ixpair i j) = ring_mul k (u i) (v j))
        ==> ring_sum k (ixprod X Y) (\p. ring_mul k (f p) (P p)) =
            ring_sum k X (\i. ring_sum k Y
              (\j. ring_mul k (f (ixpair i j)) (ring_mul k (u i) (v j))))`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD (lhand w))) THEN
  ASM_SIMP_TAC[RING_MUL]);;

let TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MUL = prove
 (`!(k:A ring) (As:(S)layout#(idx->A)->bool) Bs c a b p q x y.
        field k /\
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_dual_bound k As (c + a) p x /\
        tr_schanuel_tensor_price_dual_bound k Bs (c + b) q y /\
        tr_schanuel_tensor_price_obj_light k y a /\
        (!z. z IN As ==> tr_schanuel_tensor_price_obj_light k z b)
        ==> tr_schanuel_tensor_price_dual_bound k
              (tr_schanuel_tensor_price_set_mul k As Bs) c (p + q)
              (tr_schanuel_tensor_price_obj_mul k x y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  MP_TAC(ISPECL [`k:A ring`; `y:(S)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `y:(S)layout#(idx->A)`; `a:real`]
    TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_OBJ) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_raw_light] THEN
  DISCH_THEN(X_CHOOSE_THEN `dy:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `As:(S)layout#(idx->A)->bool`; `c + a:real`; `p:real`;
                 `x:(S)layout#(idx->A)`; `x:(S)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_TESTS) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:(idx->A)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Uel") (LABEL_TAC "Hx"))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `Bs:(S)layout#(idx->A)->bool`; `c + b:real`; `q:real`;
                 `y:(S)layout#(idx->A)`; `y:(S)layout#(idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_TESTS) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(idx->A)->bool` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Vel") (LABEL_TAC "Gy"))))) THEN
  SUBGOAL_THEN
   `tr_schanuel_tensor_price_obj_mul k (x:(S)layout#(idx->A)) y =
    tr_schanuel_tensor_price_raw_obj k
      (FST (tr_schanuel_tensor_price_raw_prod k x y), SND (tr_schanuel_tensor_price_raw_prod k x y))`
  SUBST1_TAC THENL [REWRITE_TAC[tr_schanuel_tensor_price_obj_mul]; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_TESTS_TICKET THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW] THEN
  SUBGOAL_THEN
   `!u v. tr_tensor_layout_fmt (FST (tr_schanuel_tensor_price_raw_prod k
             (FST (x:(S)layout#(idx->A)),u:idx->A) (FST (y:(S)layout#(idx->A)),v:idx->A))) =
          ixprod (tr_tensor_layout_fmt (FST x)) (tr_tensor_layout_fmt (FST y)) /\
          FST (tr_schanuel_tensor_price_raw_prod k (FST x,u) (FST y,v)) =
          FST (tr_schanuel_tensor_price_raw_prod k x y) /\
          (!i j. SND (tr_schanuel_tensor_price_raw_prod k (FST x,u) (FST y,v)) (ixpair i j) =
                 ring_mul k (u i) (v j))`
  (LABEL_TAC "pf") THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; tr_schanuel_tensor_price_raw_prod];
    ALL_TAC] THEN
  MATCH_MP_TAC(INST_TYPE [`:(idx->A)#(idx->A)`,`:B`] TR_SCHANUEL_TENSOR_PRICE_TESTS_OF_FAMILY) THEN
  MAP_EVERY EXISTS_TAC
   [`(U:(idx->A)->bool) CROSS (V:(idx->A)->bool)`;
    `\uv:(idx->A)#(idx->A). SND (tr_schanuel_tensor_price_raw_prod k
        (FST (x:(S)layout#(idx->A)),FST uv) (FST (y:(S)layout#(idx->A)),SND uv))`] THEN
  ASM_SIMP_TAC[FINITE_CROSS; FORALL_PAIR_THM; IN_CROSS] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[CARD_CROSS; REAL_OF_NUM_MUL; RPOW_ADD; REAL_LE_MUL2];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ;
      TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL];
    ALL_TAC] THEN
  X_GEN_TAC `f:idx->A` THEN
  USE_THEN "pf" (fun th -> REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(SPEC_ALL th)))]) THEN
  REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_FMT; TR_BASIC_FORALL_IN_IXPROD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uv")) THEN
  SUBGOAL_THEN
   `!u v. (!i. i IN tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A))) ==> (u:idx->A) i IN ring_carrier k) /\
          (!j. j IN tr_tensor_layout_fmt (FST (y:(S)layout#(idx->A))) ==> (v:idx->A) j IN ring_carrier k)
          ==> ring_sum k (ixprod (tr_tensor_layout_fmt (FST x)) (tr_tensor_layout_fmt (FST y)))
                (\p. ring_mul k ((f:idx->A) p)
                        (SND (tr_schanuel_tensor_price_raw_prod k (FST x,u) (FST y,v)) p)) =
              ring_sum k (tr_tensor_layout_fmt (FST x)) (\i. ring_sum k (tr_tensor_layout_fmt (FST y))
                (\j. ring_mul k (f (ixpair i j)) (ring_mul k (u i) (v j))))`
  (LABEL_TAC "sp") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUALITY_SUM_IXPROD_MUL THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw_prod k (x:(S)layout#(idx->A)) y =
                tr_schanuel_tensor_price_raw_prod k (FST x,SND x) (FST y,SND y)`
  SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(!i. i IN tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A))) ==> SND x i IN ring_carrier k) /\
                (!j. j IN tr_tensor_layout_fmt (FST (y:(S)layout#(idx->A))) ==> SND y j IN ring_carrier k)`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[tr_schanuel_tensor_price_raw]; ALL_TAC] THEN
  USE_THEN "sp" (fun th -> ASM_SIMP_TAC[]) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUALITY_PIERCE THEN
  MAP_EVERY EXISTS_TAC [`c:real`; `a:real`; `U:(idx->A)->bool`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw];
    EXISTS_TAC `dy:A` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:idx->A` THEN DISCH_TAC THEN
    USE_THEN "Uel" (fun th -> MP_TAC(MP (SPEC `w:idx->A` th) (ASSUME `(w:idx->A) IN U`))) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw; FST; SND] th)) ASSUME_TAC) THEN
    SUBGOAL_THEN `tr_schanuel_tensor_price_raw_light k (FST (x:(S)layout#(idx->A)),w:idx->A) b` MP_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_OBJ];
      ALL_TAC] THEN
    REWRITE_TAC[tr_schanuel_tensor_price_raw_light] THEN
    DISCH_THEN(X_CHOOSE_THEN `dw:A` STRIP_ASSUME_TAC) THEN
    W(fun (asl,g) -> MP_TAC(PART_MATCH (lhand o rand) TR_SCHANUEL_TENSOR_PRICE_DUALITY_SUM_SWAP_COMM (lhand g))) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE]; DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUALITY_PIERCE THEN
    MAP_EVERY EXISTS_TAC [`c:real`; `b:real`; `V:(idx->A)->bool`] THEN
    ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[tr_schanuel_tensor_price_raw];
      EXISTS_TAC `dw:A` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[];
      X_GEN_TAC `v:idx->A` THEN DISCH_TAC THEN
      USE_THEN "Vel" (fun th -> MP_TAC(MP (SPEC `v:idx->A` th) (ASSUME `(v:idx->A) IN V`))) THEN
      DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
        ASSUME_TAC(REWRITE_RULE[tr_schanuel_tensor_price_raw; FST; SND] th)) ASSUME_TAC) THEN
      W(fun (asl,g) -> MP_TAC(PART_MATCH (rand o rand) TR_SCHANUEL_TENSOR_PRICE_DUALITY_SUM_SWAP_COMM (lhand g))) THEN
      ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE]]]);;

let TR_SCHANUEL_TENSOR_PRICE_WORDS_LIGHT = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool).
        field k /\ FINITE Al /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k)
        ==> ?R. &0 <= R /\
                !n x. x IN tr_schanuel_tensor_price_words k Al n
                      ==> tr_schanuel_tensor_price_obj_light k x (R * &n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!p:num#((S)layout#(idx->A)). ?a. p IN Al
        ==> &0 <= a /\ tr_schanuel_tensor_price_obj_light k (SND p) a` MP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_EXISTS_LIGHT];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `aa:num#((S)layout#(idx->A))->real` (LABEL_TAC "aa")) THEN
  MP_TAC(ISPECL [`aa:num#((S)layout#(idx->A))->real`; `Al:num#((S)layout#(idx->A))->bool`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `max (&0) C` THEN REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `Al:num#((S)layout#(idx->A))->bool`;
    `\n (x:(S)layout#(idx->A)). tr_schanuel_tensor_price_obj_light k x (max (&0) C * &n)`;
    `n:num`; `x:(S)layout#(idx->A)`] TR_SCHANUEL_TENSOR_PRICE_WORD_INDUCTION) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_RZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_ONE];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REMOVE_THEN "aa" (MP_TAC o SPEC `(m:num,y:(S)layout#(idx->A))`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_MONO THEN
    EXISTS_TAC `(aa:num#((S)layout#(idx->A))->real) (m,y)` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `max (&0) C` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      MATCH_MP_TAC(REAL_ARITH `x * &1 <= x * y ==> x <= x * y`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC]];
    ASM_SMT_TAC[REAL_OF_NUM_ADD; REAL_ADD_LDISTRIB; TR_SCHANUEL_TENSOR_PRICE_OBJ_LIGHT_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Exact-cost tickets.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_price_single = new_definition
 `tr_schanuel_tensor_price_single (k:A ring)
    (Al:num#((S)layout#(idx->A))->bool) m x p <=>
    ?D. FINITE D /\ D SUBSET Al /\
        !c. tr_schanuel_tensor_price_dual_bound k
              (tr_schanuel_tensor_price_words k D m) c p x`;;

let tr_schanuel_tensor_price_complete = new_definition
 `tr_schanuel_tensor_price_complete (k:A ring)
    (Al:num#((S)layout#(idx->A))->bool) <=>
    !m x. 0 < m /\ x IN tr_schanuel_tensor_price_obj k
          ==> ?p. &0 <= p /\ tr_schanuel_tensor_price_single k Al m x p`;;

let TR_SCHANUEL_TENSOR_PRICE_SINGLE_MONO = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) Bl m x p q.
        tr_schanuel_tensor_price_single k Al m x p /\ Al SUBSET Bl /\ p <= q
        ==> tr_schanuel_tensor_price_single k Bl m x q`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_single; TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO]);;

let TR_SCHANUEL_TENSOR_PRICE_SINGLE_ATOM = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m x.
        (m,x) IN Al /\ 0 < m /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_single k Al m x (&0)`,
  ASM_SMT_TAC[tr_schanuel_tensor_price_single; FINITE_SING;
    TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_REFL; TR_SCHANUEL_TENSOR_PRICE_WORD_SINGLE]);;

let TR_SCHANUEL_TENSOR_PRICE_SINGLE_POWERS = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m x p.
        field k /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_single k Al m x p
        ==> ?D. FINITE D /\ D SUBSET Al /\
                !n c. tr_schanuel_tensor_price_dual_bound k
                        (tr_schanuel_tensor_price_words k D (m * n)) c (p * &n)
                        (tr_schanuel_tensor_price_obj_pow k x n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_single] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `D:num#((S)layout#(idx->A))->bool` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `D:num#((S)layout#(idx->A))->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_OBJ_EXISTS_LIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `D:num#((S)layout#(idx->A))->bool`]
    TR_SCHANUEL_TENSOR_PRICE_WORDS_LIGHT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:real` STRIP_ASSUME_TAC) THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_0;
     TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_REFL; TR_SCHANUEL_TENSOR_PRICE_WORD_ONE];
    ALL_TAC] THEN
  X_GEN_TAC `c:real` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_SUC] THEN
  SUBGOAL_THEN `m * SUC n = m * n + m /\ p * &(SUC n) = p * &n + p` (CONJUNCTS_THEN SUBST1_TAC)
  THENL [REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN CONJ_TAC THENL [ARITH_TAC; REAL_ARITH_TAC];
         ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`tr_schanuel_tensor_price_set_mul k
       (tr_schanuel_tensor_price_words k (D:num#((S)layout#(idx->A))->bool) (m * n))
       (tr_schanuel_tensor_price_words k D m)`;
    `c:real`; `p * &n + p:real`] THEN
  REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MUL THEN
    MAP_EVERY EXISTS_TAC [`a:real`; `R * &(m * n)`] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_WORDS_MUL THEN ASM SET_TAC[]]);;

let TR_SCHANUEL_TENSOR_PRICE_SINGLE_OF_FINITE = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) U m x p q.
        field k /\ FINITE U /\
        (!c. tr_schanuel_tensor_price_dual_bound k U c p x) /\
        (!z. z IN U ==> tr_schanuel_tensor_price_single k Al m z q)
        ==> tr_schanuel_tensor_price_single k Al m x (p + q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_price_single] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM])))) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `DD:(S)layout#(idx->A)->num#((S)layout#(idx->A))->bool`
    (LABEL_TAC "DD")) THEN
  EXISTS_TAC `UNIONS (IMAGE (DD:(S)layout#(idx->A)->num#((S)layout#(idx->A))->bool) U)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[];
    X_GEN_TAC `c:real` THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_TRANS THEN
    EXISTS_TAC `U:(S)layout#(idx->A)->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `z:(S)layout#(idx->A)` THEN DISCH_TAC THEN
    USE_THEN "DD" (fun th -> MP_TAC(MP (SPEC `z:(S)layout#(idx->A)` th)
                                        (ASSUME `(z:(S)layout#(idx->A)) IN U`))) THEN STRIP_TAC THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`tr_schanuel_tensor_price_words k
         ((DD:(S)layout#(idx->A)->num#((S)layout#(idx->A))->bool) z) m`; `c:real`; `q:real`] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_WORDS_MONO THEN
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN ASM_MESON_TAC[]]);;

let TR_SCHANUEL_TENSOR_PRICE_SINGLE_OF_SUM = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool) m (L:(S)layout) t
    (J:B->bool) (w:B->idx->A) d q.
        field k /\ FINITE J /\
        (!j. j IN J
             ==> d j IN ring_carrier k /\
                 tr_schanuel_tensor_price_raw k (L,w j) /\
                 tr_schanuel_tensor_price_single k Al m
                   (tr_schanuel_tensor_price_raw_obj k (L,w j)) q) /\
        (!x. x IN tr_tensor_layout_fmt L
             ==> t x = ring_sum k J (\j. ring_mul k (d j) (w j x)))
        ==> tr_schanuel_tensor_price_single k Al m
              (tr_schanuel_tensor_price_raw_obj k (L,t))
              (tr_tensor_bits J + q)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SINGLE_OF_FINITE THEN
  EXISTS_TAC `IMAGE (\j. tr_schanuel_tensor_price_raw_obj k (L:(S)layout,(w:B->idx->A) j)) J` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `c:real` THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_TESTS_TICKET THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_price_raw; RING_SUM];
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_TESTS_OF_SUM THEN
    MAP_EVERY EXISTS_TAC [`J:B->bool`; `w:B->idx->A`; `d:B->A`] THEN
    ASM_SMT_TAC[TR_TENSOR_CARD_LE_RPOW_BITS; IN_IMAGE]]);;

let TR_SCHANUEL_TENSOR_PRICE_COMPLETE_OF_BASIS = prove
 (`!(k:A ring) (Al:num#((S)layout#(idx->A))->bool).
        field k /\
        (!m (L:(S)layout) i.
            0 < m /\ i IN tr_tensor_layout_fmt L
            ==> ?d. d IN ring_carrier k /\ ~(d = ring_0 k) /\
                    (m,tr_schanuel_tensor_price_raw_obj k
                         (L,(\j. if j = i then d else ring_0 k))) IN Al)
        ==> tr_schanuel_tensor_price_complete k Al`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b")) THEN
  REWRITE_TAC[tr_schanuel_tensor_price_complete] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "b" (MP_TAC o SPECL [`m:num`; `FST(x:(S)layout#(idx->A))`]) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:idx->A` (LABEL_TAC "dd")) THEN
  EXISTS_TAC `tr_tensor_bits (tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A)))) + &0` THEN
  CONJ_TAC THENL [SIMP_TAC[TR_TENSOR_BITS_NONNEG; REAL_ADD_RID]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:(S)layout#(idx->A)) = tr_schanuel_tensor_price_raw_obj k (FST x,SND x)`
  (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_SINGLE_OF_SUM THEN
  MAP_EVERY EXISTS_TAC
   [`\i:idx. (\j:idx. if j = i then (dd:idx->A) i else ring_0 k)`;
    `\i:idx. ring_mul k (SND (x:(S)layout#(idx->A)) i) (ring_inv k ((dd:idx->A) i))`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_INV; tr_schanuel_tensor_price_raw; RING_0;
     TR_SCHANUEL_TENSOR_PRICE_SINGLE_ATOM; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[COND_RAND] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum k (tr_tensor_layout_fmt (FST (x:(S)layout#(idx->A))))
        (\i. if i = y then ring_mul k (ring_mul k (SND x y) (ring_inv k ((dd:idx->A) y))) (dd y)
             else ring_0 k)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING_SUM_DELTA] THEN
      ASM_SMT_TAC[RING_INV; RING_MUL_ASSOC; RING_MUL_LINV; FIELD_UNIT; RING_MUL_RID;
        tr_schanuel_tensor_price_raw];
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RZERO; RING_MUL; RING_INV;
        tr_schanuel_tensor_price_raw]]]);;

let TR_SCHANUEL_TENSOR_PRICE_LIVE_COMPLETE = prove
 (`!(k:A ring) (V:(S)layout#(idx->A)->bool).
        field k /\ V SUBSET tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_live k V
        ==> tr_schanuel_tensor_price_complete k
              (tr_schanuel_tensor_price_packets k V)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_COMPLETE_OF_BASIS THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `ring_1 k:A` THEN ASM_SIMP_TAC[RING_1; FIELD_NONTRIVIAL] THEN
  SUBGOAL_THEN `tr_schanuel_tensor_price_raw k
      (L:(S)layout,(\j:idx. if j = i then ring_1 k else ring_0 k:A))` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw; RING_0; RING_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_schanuel_tensor_price_packets; IN_ELIM_THM;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x0:(S)layout#(idx->A)` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [tr_schanuel_tensor_price_live]) THEN
  EXISTS_TAC `tr_schanuel_tensor_price_obj_pow k (x0:(S)layout#(idx->A)) m` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `V:(S)layout#(idx->A)->bool`; `1`; `x0:(S)layout#(idx->A)`; `m:num`]
      TR_SCHANUEL_TENSOR_PRICE_DUALITY_SET_POW_POW_MEM) THEN
    ASM_SMT_TAC[ONE; tr_schanuel_tensor_price_set_pow; TR_SCHANUEL_TENSOR_PRICE_IN_SET_MUL;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LID];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_RES_PURE; TR_SCHANUEL_TENSOR_PRICE_OBJ_POW_IN;
      TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_POW_NE_ZERO; TR_TENSOR_LAYOUT_PURE_EQ;
        TR_TENSOR_LAYOUT_LOCAL_ID;
      TR_TENSOR_LAYOUT_LOCAL_CONST]]);;

(* ------------------------------------------------------------------------- *)
(* Descending support on positive words.                                     *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_PRICE_OBJ_LEFT_INVERSE_MAP = prove
 (`!(k:A ring) (f:S->S') (g:S'->S) (x:(S)layout#(idx->A)).
        (!a. g (f a) = a) /\ x IN tr_schanuel_tensor_price_obj k
        ==> tr_schanuel_tensor_price_obj_map k g
              (tr_schanuel_tensor_price_obj_map k f x) = x`,
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID]);;

let tr_schanuel_tensor_price_alpha_pre = new_definition
 `tr_schanuel_tensor_price_alpha_pre (k:A ring)
    (Al:num#((S')layout#(idx->A))->bool) (f:S->S') =
    {p:num#((S)layout#(idx->A)) |
       SND p IN tr_schanuel_tensor_price_obj k /\
       (FST p,tr_schanuel_tensor_price_obj_map k f (SND p)) IN Al}`;;

let TR_SCHANUEL_TENSOR_PRICE_ALPHA_FINITE_PRE = prove
 (`!(k:A ring) (Al:num#((S')layout#(idx->A))->bool) (f:S->S') (g:S'->S).
        FINITE Al /\ (!a. g (f a) = a)
        ==> FINITE (tr_schanuel_tensor_price_alpha_pre k Al f)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\p:num#((S')layout#(idx->A)).
                       (FST p, tr_schanuel_tensor_price_obj_map (k:A ring) (g:S'->S) (SND p)))
                    (Al:num#((S')layout#(idx->A))->bool)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; SUBSET; tr_schanuel_tensor_price_alpha_pre; IN_ELIM_THM; IN_IMAGE] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_LEFT_INVERSE_MAP]);;

let TR_SCHANUEL_TENSOR_PRICE_DUALITY_WORD_UNMAP_ON = prove
 (`!(k:A ring) (i:S->S') (f:S'->S) (y:(S)layout#(idx->A))
    (Al:num#((S')layout#(idx->A))->bool) m s.
        field k /\ (!a. a IN s ==> f (i a) = a) /\
        y IN tr_schanuel_tensor_price_obj k /\
        ~(y = tr_schanuel_tensor_price_obj_zero k) /\
        tr_schanuel_tensor_price_obj_supp k y SUBSET s /\
        (!l z. (l,z) IN Al ==> z IN tr_schanuel_tensor_price_obj k) /\
        tr_schanuel_tensor_price_obj_map k i y IN tr_schanuel_tensor_price_words k Al m
        ==> y IN tr_schanuel_tensor_price_words k
                   {p | SND p IN tr_schanuel_tensor_price_obj k /\
                        tr_schanuel_tensor_price_obj_supp k (SND p) SUBSET s /\
                        (FST p,tr_schanuel_tensor_price_obj_map k i (SND p)) IN Al} m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    GEN_REWRITE_RULE RAND_CONV [tr_schanuel_tensor_price_words]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:idx->bool` (X_CHOOSE_THEN `l:idx->num`
    (X_CHOOSE_THEN `ow:idx->(S')layout#(idx->A)` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (LABEL_TAC "prod"))))))) THEN
  SUBGOAL_THEN `!j. j IN J ==> (ow:idx->(S')layout#(idx->A)) j IN tr_schanuel_tensor_price_obj k`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(tr_schanuel_tensor_price_obj_map (k:A ring) (i:S->S')
                    (y:(S)layout#(idx->A)) = tr_schanuel_tensor_price_obj_zero k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_EQ_ZERO]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN J
        ==> tr_schanuel_tensor_price_obj_supp (k:A ring) ((ow:idx->(S')layout#(idx->A)) j)
            SUBSET IMAGE (i:S->S') (tr_schanuel_tensor_price_obj_supp k y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_OF_DVD; TR_SCHANUEL_TENSOR_PRICE_OBJ_PRODUCT_IN;
      FINITE_DELETE; TR_SCHANUEL_TENSOR_PRICE_DUALITY_OBJ_PRODUCT_DELETE];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_words; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC
   [`J:idx->bool`; `l:idx->num`;
    `\j. tr_schanuel_tensor_price_obj_map (k:A ring) (f:S'->S)
           ((ow:idx->(S')layout#(idx->A)) j)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_IN] THEN
    SUBGOAL_THEN
     `tr_schanuel_tensor_price_obj_map (k:A ring) (i:S->S')
        (tr_schanuel_tensor_price_obj_map k (f:S'->S) ((ow:idx->(S')layout#(idx->A)) j)) =
      ow j` SUBST1_TAC THENL
     [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_MAP; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_CONGR;
       IN_IMAGE; TR_SCHANUEL_TENSOR_PRICE_OBJ_MAP_ID];
      ASM_SIMP_TAC[]] THEN
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_PRICE_OBJ_SUPP_MAP] THEN
    TRANS_TAC SUBSET_TRANS `IMAGE (f:S'->S) (IMAGE (i:S->S') (tr_schanuel_tensor_price_obj_supp (k:A
      ring) (y:(S)layout#(idx->A))))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC IMAGE_SUBSET THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
    TRANS_TAC EQ_TRANS
     `tr_schanuel_tensor_price_obj_map (k:A ring) (f:S'->S)
        (tr_schanuel_tensor_price_obj_product k J (ow:idx->(S')layout#(idx->A)))` THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_PRODUCT;
      TR_SCHANUEL_TENSOR_PRICE_BASIC_OBJ_MAP_RETRACT]]);;

let TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_UNMAP = prove
 (`!(k:A ring) (As:(S')layout#(idx->A)->bool) (Bs:(S)layout#(idx->A)->bool)
    x (f:S->S') c b.
        field k /\ x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_price_dual_bound k As c b
          (tr_schanuel_tensor_price_obj_map k f x) /\
        (!y. y IN tr_schanuel_tensor_price_obj k /\
             ~(y = tr_schanuel_tensor_price_obj_zero k) /\
             tr_schanuel_tensor_price_obj_map k f y IN As
             ==> y IN Bs)
        ==> tr_schanuel_tensor_price_dual_bound k Bs c b x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "db") ASSUME_TAC))) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_PRICE_DUAL_BOUND_PRUNE THEN
  EXISTS_TAC `{y:(S)layout#(idx->A) | y IN tr_schanuel_tensor_price_obj k /\
                 tr_schanuel_tensor_price_obj_map k (f:S->S') y IN As}` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; tr_schanuel_tensor_price_dual_bound] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "db" (MP_TAC o
    SPECL [`tr_tensor_layout_map (L:(S)layout) (f:S->S')`; `t:idx->A`] o
    REWRITE_RULE[tr_schanuel_tensor_price_dual_bound]) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:S->S'`; `(L:(S)layout,t:idx->A)`]
    TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[tr_schanuel_tensor_price_tests;
    TR_TENSOR_LAYOUT_REL_MAP] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_OBJ;
    tr_schanuel_tensor_price_raw_map; TR_SCHANUEL_TENSOR_PRICE_RAW_MAP_RAW]);;
