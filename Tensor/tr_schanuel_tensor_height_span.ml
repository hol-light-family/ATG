(* ========================================================================= *)
(* Local expansions (at each column, an integral tensor is a sum of at most  *)
(* 2^b pieces with local bounds at an offset by an integer weight, of total  *)
(* mass at most a, nonzero pieces eligible for payout), span bounds (a       *)
(* tensor spanned by at most 2^b tensors with local expansions, the mass     *)
(* increased by the bits of the format), span bounds of objects (for every   *)
(* representative); their monotonicity, products, pullbacks, the trivial and *)
(* unit cases, finiteness of the payouts needed, and the exit from a vault   *)
(* of negative mass with a dual ticket.                                      *)
(*                                                                           *)
(*   tr_schanuel_tensor_height_local_expansion k L v a b W                   *)
(*                                     a local expansion of the tensor v     *)
(*   tr_schanuel_tensor_height_span_bound k L v a b W   a span bound of v    *)
(*   tr_schanuel_tensor_height_has_span_bound k r a b W                      *)
(*                                     a span bound of the object r          *)
(*                                                                           *)
(* Encoding (Tensor/tr_schanuel_tensor_height_local.ml,                      *)
(* Tensor/tr_schanuel_tensor_price_basic.ml).                                *)
(* - The field is k:A ring with number_field k. Layouts L:(S)layout,         *)
(*   tensors v:idx->A with values in ring_carrier k on the format (assumed   *)
(*   where the proofs compute with entries); sums of tensors are ring sums;  *)
(*   the raw tensor of L and w is the pair (L,w), its object                 *)
(*   tr_schanuel_tensor_price_raw_obj k (L,w).                               *)
(* - A weight test W has the type (S)layout#(idx->A)->int->bool (no          *)
(*   constant).                                                              *)
(* - The index sets of the pieces and of the spanning vectors are finite     *)
(*   sets Is of idx with &(CARD Is) <= &2 rpow b; the local index and the    *)
(*   tax are those of Tensor/tr_schanuel_tensor_height_local.ml (statements  *)
(*   about all t quantify over t IN tr_schanuel_tensor_height_local_index    *)
(*   k); an integer weight j i as a real is real_of_int (j i).               *)
(* - That an object is not zero compares it with                             *)
(*   tr_schanuel_tensor_price_obj_zero k; the product of objects is          *)
(*   tr_schanuel_tensor_price_obj_mul. The hypotheses on weight tests are    *)
(*   required for objects r, s only.                                         *)
(* - A pullback is along a map e with                                        *)
(*   BIJ e (tr_tensor_layout_fmt M) (tr_tensor_layout_fmt L) and             *)
(*   tr_tensor_layout_local M L e.                                           *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_FINITE_MONO and               *)
(*   _HAS_SPAN_BOUND_FINITE_MONO state the finite form: a finite set Fs of   *)
(*   nonzero payouts (r,j) with W r j such that every weight test V          *)
(*   containing Fs works. The form for a family of weight tests V i (if      *)
(*   each nonzero payout r j eventually satisfies V i r j then eventually    *)
(*   the expansion holds for V i) follows at once.                           *)
(* - TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_EXIT and _SPAN_BOUND_EXIT:    *)
(*   the dual ticket is tr_schanuel_tensor_price_tests k As c b L v; the     *)
(*   bits of the local index are the bits of the set                         *)
(*   tr_schanuel_tensor_height_local_index k.                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/tr_schanuel_tensor_height_local.ml";;
needs "Tensor/tr_schanuel_tensor_price_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Local expansions, span bounds, span bounds of objects.                    *)
(* ------------------------------------------------------------------------- *)

let tr_schanuel_tensor_height_local_expansion = new_definition
 `tr_schanuel_tensor_height_local_expansion (k:A ring) (L:(S)layout) (v:idx->A)
     (a:real) (b:real) (W:(S)layout#(idx->A)->int->bool) <=>
    tr_schanuel_tensor_height_integral_entries k (tr_tensor_layout_fmt L) v /\
    ?u:(A->complex)option->real.
       tr_schanuel_tensor_height_tax k u <= a /\
       !t. t IN tr_schanuel_tensor_height_local_index k
           ==> ?(Is:idx->bool) (w:idx->idx->A) (j:idx->int).
                 FINITE Is /\ &(CARD Is) <= &2 rpow b /\
                 (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L
                        ==> w i x IN ring_carrier k) /\
                 (!x. x IN tr_tensor_layout_fmt L
                      ==> v x = ring_sum k Is (\i. w i x)) /\
                 !i. i IN Is
                     ==> tr_schanuel_tensor_height_local_bound k
                           (tr_tensor_layout_fmt L) t (w i)
                           (u t + real_of_int (j i)) /\
                         (~(tr_schanuel_tensor_price_raw_obj k (L,w i) =
                            tr_schanuel_tensor_price_obj_zero k)
                          ==> W (tr_schanuel_tensor_price_raw_obj k (L,w i)) (j i))`;;

let tr_schanuel_tensor_height_span_bound = new_definition
 `tr_schanuel_tensor_height_span_bound (k:A ring) (L:(S)layout) (v:idx->A)
     (a:real) (b:real) (W:(S)layout#(idx->A)->int->bool) <=>
    ?(Is:idx->bool) (c:idx->A) (y:idx->idx->A).
       FINITE Is /\ &(CARD Is) <= &2 rpow b /\
       (!i. i IN Is ==> c i IN ring_carrier k) /\
       (!i x. i IN Is /\ x IN tr_tensor_layout_fmt L ==> y i x IN ring_carrier k) /\
       (!x. x IN tr_tensor_layout_fmt L
            ==> v x = ring_sum k Is (\i. ring_mul k (c i) (y i x))) /\
       (!i. i IN Is
            ==> tr_schanuel_tensor_height_local_expansion k L (y i)
                  (a + tr_tensor_bits (tr_tensor_layout_fmt L)) b W)`;;

let tr_schanuel_tensor_height_has_span_bound = new_definition
 `tr_schanuel_tensor_height_has_span_bound (k:A ring) (r:(S)layout#(idx->A))
     (a:real) (b:real) (W:(S)layout#(idx->A)->int->bool) <=>
    !(L:(S)layout) (v:idx->A).
       tr_schanuel_tensor_price_raw k (L,v) /\
       tr_schanuel_tensor_price_raw_obj k (L,v) = r
       ==> tr_schanuel_tensor_height_span_bound k L v a b W`;;

(* ------------------------------------------------------------------------- *)
(* Local expansions.                                                         *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA = prove
 (`!k:A ring.
        number_field k
        ==> field k /\ ring_char k = 0 /\
            FINITE (tr_schanuel_tensor_height_local_index k) /\
            ~(tr_schanuel_tensor_height_local_index k = {})`,
  ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; number_field; tr_schanuel_tensor_height_local_index;
    FINITE_INSERT; FINITE_IMAGE; FINITE_COMPLEX_EMBEDDINGS]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_MONO = prove
 (`!(k:A ring) (L:(S)layout) v a b a' b' W W'.
        tr_schanuel_tensor_height_local_expansion k L v a b W /\
        a <= a' /\ b <= b' /\ (!r j. W r j ==> W' r j)
        ==> tr_schanuel_tensor_height_local_expansion k L v a' b' W'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_local_expansion] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `u:(A->complex)option->real` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:(A->complex)option`) THEN ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  ASM_SMT_TAC[REAL_LE_TRANS; TR_SCHANUEL_TENSOR_HEIGHT_TWO_MONO]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_TRIVIAL = prove
 (`!(k:A ring) (L:(S)layout) v a W.
        number_field k /\
        (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k) /\
        tr_schanuel_tensor_height_integral_entries k (tr_tensor_layout_fmt L) v /\
        (!t. t IN tr_schanuel_tensor_height_local_index k
             ==> tr_schanuel_tensor_height_local_bound k
                   (tr_tensor_layout_fmt L) t v a) /\
        W (tr_schanuel_tensor_price_raw_obj k (L,v)) (&0)
        ==> tr_schanuel_tensor_height_local_expansion k L v a (&0) W`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tr_schanuel_tensor_height_local_expansion] THEN
  EXISTS_TAC `\t:(A->complex)option. (a:real)` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TAX_CONST; REAL_LE_REFL] THEN
  X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`{ixunit}`; `\i:idx. (v:idx->A)`; `\i:idx. (&0:int)`] THEN
  ASM_SMT_TAC[FINITE_SING; CARD_SING; RING_SUM_SING; RPOW_0]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_TMUL_SUM_LEMMA = prove
 (`!(k:A ring) (Is:idx->bool) (Js:idx->bool) (w:idx->idx->A) (w':idx->idx->A) x y.
        FINITE Is /\ FINITE Js /\
        (!i. i IN Is ==> w i x IN ring_carrier k) /\
        (!i. i IN Js ==> w' i y IN ring_carrier k)
        ==> ring_mul k (ring_sum k Is (\i. w i x)) (ring_sum k Js (\i. w' i y)) =
            ring_sum k (ixprod Is Js)
              (\p. ring_mul k (w (ixfst p) x) (w' (ixsnd p) y))`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RING_SUM_IXPROD; TR_BASIC_IXPAIR; RING_MUL; RING_SUM_RMUL; RING_SUM;
    RING_SUM_LMUL; RING_SUM_EQ]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_PROD = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) v z a b a' b' W W' W''.
        number_field k /\
        (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> z y IN ring_carrier k) /\
        tr_schanuel_tensor_height_local_expansion k L v a b W /\
        tr_schanuel_tensor_height_local_expansion k M z a' b' W' /\
        (!r j s i. r IN tr_schanuel_tensor_price_obj k /\
                   s IN tr_schanuel_tensor_price_obj k /\ W r j /\ W' s i /\
                   ~(tr_schanuel_tensor_price_obj_mul k r s =
                     tr_schanuel_tensor_price_obj_zero k)
                   ==> W'' (tr_schanuel_tensor_price_obj_mul k r s) (j + i))
        ==> tr_schanuel_tensor_height_local_expansion k
              (tr_tensor_layout_prod L M) (tr_tensor_tmul k v z)
              (a + a') (b + b') W''`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_local_expansion;
    TR_TENSOR_LAYOUT_REL_PROD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:(A->complex)option->real`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U"))))
     (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u':(A->complex)option->real`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U'"))))
     (LABEL_TAC "W")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_ENTRIES_PROD];
    ALL_TAC] THEN
  EXISTS_TAC `\t:(A->complex)option. u t + u' t` THEN
  ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TAX_ADD; REAL_LE_ADD2] THEN
  X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN
  REMOVE_THEN "U" (MP_TAC o SPEC `t:(A->complex)option`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Is:idx->bool` (X_CHOOSE_THEN `w:idx->idx->A`
    (X_CHOOSE_THEN `j:idx->int` STRIP_ASSUME_TAC))) THEN
  REMOVE_THEN "U'" (MP_TAC o SPEC `t:(A->complex)option`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Js:idx->bool` (X_CHOOSE_THEN `w':idx->idx->A`
    (X_CHOOSE_THEN `j':idx->int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`ixprod Is Js`;
    `\p. tr_tensor_tmul k ((w:idx->idx->A) (ixfst p)) ((w':idx->idx->A) (ixsnd p))`;
    `\p. (j:idx->int) (ixfst p) + (j':idx->int) (ixsnd p)`] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_CARD_IXPROD; TR_BASIC_FORALL_IN_IXPROD;
    TR_BASIC_IXPAIR] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[REAL_OF_NUM_MUL; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD; REAL_POS; REAL_LE_MUL2];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR; RING_MUL];
    ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; TR_SCHANUEL_TENSOR_HEIGHT_SPAN_TMUL_SUM_LEMMA];
    MAP_EVERY X_GEN_TAC [`i:idx`; `i':idx`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `((u:(A->complex)option->real) t + u' t) +
        real_of_int ((j:idx->int) i + (j':idx->int) i') =
        (u t + real_of_int (j i)) + (u' t + real_of_int (j' i'))`
      SUBST1_TAC THENL [REWRITE_TAC[int_add_th] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_PROD; TR_TENSOR_LAYOUT_FINITE];
      ALL_TAC] THEN
    ASM_SMT_TAC[tr_schanuel_tensor_price_raw_prod; tr_schanuel_tensor_price_raw;
      TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_OBJ; TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_IN;
      TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_COMAP = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) v a b W e.
        number_field k /\
        (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k) /\
        tr_schanuel_tensor_height_local_expansion k L v a b W /\
        BIJ e (tr_tensor_layout_fmt M) (tr_tensor_layout_fmt L) /\
        tr_tensor_layout_local M L e
        ==> tr_schanuel_tensor_height_local_expansion k M (\y. v (e y)) a b W`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_local_expansion] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN tr_tensor_layout_fmt (M:(S)layout)
                    ==> (e:idx->idx) y IN tr_tensor_layout_fmt (L:(S)layout)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[tr_schanuel_tensor_height_integral_entries];
    ALL_TAC] THEN
  EXISTS_TAC `u:(A->complex)option->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:(A->complex)option`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Is:idx->bool` (X_CHOOSE_THEN `w:idx->idx->A`
    (X_CHOOSE_THEN `j:idx->int` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC
   [`Is:idx->bool`; `\i y. (w:idx->idx->A) i ((e:idx->idx) y)`; `j:idx->int`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_COMAP THEN
    EXISTS_TAC `tr_tensor_layout_fmt (L:(S)layout)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ; tr_schanuel_tensor_price_raw_rel;
    tr_schanuel_tensor_price_raw_iso]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_FINITE_MONO = prove
 (`!(k:A ring) (L:(S)layout) v a b W.
        number_field k /\
        tr_schanuel_tensor_height_local_expansion k L v a b W
        ==> ?Fs. FINITE Fs /\
                (!r j. (r,j) IN Fs
                       ==> ~(r = tr_schanuel_tensor_price_obj_zero k) /\ W r j) /\
                !V. (!r j. (r,j) IN Fs ==> V r j)
                    ==> tr_schanuel_tensor_height_local_expansion k L v a b V`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_local_expansion] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA)
    STRIP_ASSUME_TAC) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] o
    check (is_forall o concl)) THEN
  DISCH_THEN(X_CHOOSE_THEN `Is:(A->complex)option->idx->bool` (X_CHOOSE_THEN
    `w:(A->complex)option->idx->idx->A` (X_CHOOSE_THEN
    `j:(A->complex)option->idx->int` (LABEL_TAC "H")))) THEN
  EXISTS_TAC
   `{(tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(w:(A->complex)option->idx->idx->A) t i),
      (j:(A->complex)option->idx->int) t i) | t,i |
     t IN tr_schanuel_tensor_height_local_index k /\
     i IN (Is:(A->complex)option->idx->bool) t /\
     ~(tr_schanuel_tensor_price_raw_obj k (L,w t i) =
       tr_schanuel_tensor_price_obj_zero k)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\(t,i). (tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),(w:(A->complex)option->idx->idx->A) t i),
                      (j:(A->complex)option->idx->int) t i))
            {t,i | t IN tr_schanuel_tensor_height_local_index k /\
                   i IN (Is:(A->complex)option->idx->bool) t}` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_PRODUCT_DEPENDENT];
      ASM_SMT_TAC[IN_IMAGE]];
    ASM_SMT_TAC[];
    X_GEN_TAC `V:(S)layout#(idx->A)->int->bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `u:(A->complex)option->real` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`(Is:(A->complex)option->idx->bool) t`;
      `(w:(A->complex)option->idx->idx->A) t`;
      `(j:(A->complex)option->idx->int) t`] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Span bounds.                                                              *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_ZERO = prove
 (`!(k:A ring) (L:(S)layout) v a b W.
        (!x. x IN tr_tensor_layout_fmt L ==> v x = ring_0 k)
        ==> tr_schanuel_tensor_height_span_bound k L v a b W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_span_bound] THEN
  MAP_EVERY EXISTS_TAC [`{}:idx->bool`; `\i:idx. ring_0 (k:A ring)`;
                        `\i:idx x:idx. ring_0 (k:A ring)`] THEN
  ASM_SIMP_TAC[FINITE_EMPTY; CARD_CLAUSES; NOT_IN_EMPTY; RING_SUM_CLAUSES;
               RPOW_POS_LE; REAL_POS]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_MONO = prove
 (`!(k:A ring) (L:(S)layout) v a b a' b' W W'.
        tr_schanuel_tensor_height_span_bound k L v a b W /\
        a <= a' /\ b <= b' /\ (!r j. W r j ==> W' r j)
        ==> tr_schanuel_tensor_height_span_bound k L v a' b' W'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_span_bound] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`Is:idx->bool`; `c:idx->A`; `y:idx->idx->A`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; TR_SCHANUEL_TENSOR_HEIGHT_TWO_MONO];
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_MONO]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_PROD_SUM_LEMMA = prove
 (`!(k:A ring) (Is:idx->bool) (Js:idx->bool) (c:idx->A) (c':idx->A)
    (w:idx->idx->A) (w':idx->idx->A) x y.
        FINITE Is /\ FINITE Js /\
        (!i. i IN Is ==> c i IN ring_carrier k /\ w i x IN ring_carrier k) /\
        (!i. i IN Js ==> c' i IN ring_carrier k /\ w' i y IN ring_carrier k)
        ==> ring_mul k (ring_sum k Is (\i. ring_mul k (c i) (w i x)))
                       (ring_sum k Js (\i. ring_mul k (c' i) (w' i y))) =
            ring_sum k (ixprod Is Js)
              (\p. ring_mul k (ring_mul k (c (ixfst p)) (c' (ixsnd p)))
                     (ring_mul k (w (ixfst p) x) (w' (ixsnd p) y)))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    rand o snd) THEN
  ASM_SIMP_TAC[TR_BASIC_IXPAIR; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_RMUL; RING_SUM; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i':idx` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  RING_TAC THEN ASM_SIMP_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_PROD = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) v z a b a' b' W W' W''.
        number_field k /\
        ~(tr_tensor_layout_fmt L = {}) /\ ~(tr_tensor_layout_fmt M = {}) /\
        (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> z y IN ring_carrier k) /\
        tr_schanuel_tensor_height_span_bound k L v a b W /\
        tr_schanuel_tensor_height_span_bound k M z a' b' W' /\
        (!r j s i. r IN tr_schanuel_tensor_price_obj k /\
                   s IN tr_schanuel_tensor_price_obj k /\ W r j /\ W' s i /\
                   ~(tr_schanuel_tensor_price_obj_mul k r s =
                     tr_schanuel_tensor_price_obj_zero k)
                   ==> W'' (tr_schanuel_tensor_price_obj_mul k r s) (j + i))
        ==> tr_schanuel_tensor_height_span_bound k
              (tr_tensor_layout_prod L M) (tr_tensor_tmul k v z)
              (a + a') (b + b') W''`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_span_bound;
    TR_TENSOR_LAYOUT_REL_PROD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `Is:idx->bool` (X_CHOOSE_THEN `c:idx->A`
       (X_CHOOSE_THEN `w:idx->idx->A` STRIP_ASSUME_TAC)))
     (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `Js:idx->bool` (X_CHOOSE_THEN `c':idx->A`
       (X_CHOOSE_THEN `w':idx->idx->A` STRIP_ASSUME_TAC)))
     ASSUME_TAC))))))) THEN
  MAP_EVERY EXISTS_TAC
   [`ixprod Is Js`;
    `\p. ring_mul k ((c:idx->A) (ixfst p)) ((c':idx->A) (ixsnd p))`;
    `\p. tr_tensor_tmul k ((w:idx->idx->A) (ixfst p)) ((w':idx->idx->A) (ixsnd p))`] THEN
  ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_CARD_IXPROD; TR_BASIC_FORALL_IN_IXPROD;
    TR_BASIC_IXPAIR] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[REAL_OF_NUM_MUL; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD; REAL_POS; REAL_LE_MUL2];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC[];
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; TR_BASIC_FORALL_IN_IXPROD] THEN
    ASM_SMT_TAC[TR_TENSOR_TMUL_APPLY; TR_BASIC_IXPAIR; RING_MUL];
    ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; TR_SCHANUEL_TENSOR_HEIGHT_SPAN_PROD_SUM_LEMMA];
    MAP_EVERY X_GEN_TAC [`i:idx`; `i':idx`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(a + a') + tr_tensor_bits (ixprod (tr_tensor_layout_fmt (L:(S)layout))
                                        (tr_tensor_layout_fmt (M:(S)layout))) =
      (a + tr_tensor_bits (tr_tensor_layout_fmt L)) +
      (a' + tr_tensor_bits (tr_tensor_layout_fmt M))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_BITS_PROD; TR_TENSOR_LAYOUT_FINITE];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_PROD]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_COMAP = prove
 (`!(k:A ring) (L:(S)layout) (M:(S)layout) v a b W e.
        number_field k /\
        (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k) /\
        tr_schanuel_tensor_height_span_bound k L v a b W /\
        BIJ e (tr_tensor_layout_fmt M) (tr_tensor_layout_fmt L) /\
        tr_tensor_layout_local M L e
        ==> tr_schanuel_tensor_height_span_bound k M (\y. v (e y)) a b W`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_span_bound] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!y. y IN tr_tensor_layout_fmt (M:(S)layout)
                    ==> (e:idx->idx) y IN tr_tensor_layout_fmt (L:(S)layout)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`Is:idx->bool`; `c:idx->A`; `\i z. (y:idx->idx->A) i ((e:idx->idx) z)`] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP TR_TENSOR_BITS_CONGR) THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_COMAP THEN
  EXISTS_TAC `L:(S)layout` THEN ASM_SIMP_TAC[]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_CONGR_LEMMA = prove
 (`!(k:A ring) (L:(S)layout) v v' a b W.
        tr_schanuel_tensor_height_span_bound k L v a b W /\
        (!x. x IN tr_tensor_layout_fmt L ==> v' x = v x)
        ==> tr_schanuel_tensor_height_span_bound k L v' a b W`,
  ASM_SIMP_TAC[tr_schanuel_tensor_height_span_bound]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_LIQUID = prove
 (`!(k:A ring) (L:(S)layout) v a b W.
        number_field k /\ tr_schanuel_tensor_price_raw k (L,v) /\
        tr_schanuel_tensor_height_span_bound k L v a b W
        ==> tr_schanuel_tensor_height_has_span_bound k
              (tr_schanuel_tensor_price_raw_obj k (L,v)) a b W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_has_span_bound] THEN
  MAP_EVERY X_GEN_TAC [`M:(S)layout`; `z:idx->A`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_EQ]) THEN
  ASM_SMT_TAC[tr_schanuel_tensor_price_raw_rel; tr_schanuel_tensor_price_raw_iso;
    TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_CONGR_LEMMA; TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_COMAP;
    tr_schanuel_tensor_price_raw; TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* Span bounds of objects.                                                   *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_MONO = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) a b a' b' W W'.
        tr_schanuel_tensor_height_has_span_bound k x a b W /\
        a <= a' /\ b <= b' /\ (!r j. W r j ==> W' r j)
        ==> tr_schanuel_tensor_height_has_span_bound k x a' b' W'`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_has_span_bound;
    TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_MONO]);;

let TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_ZERO = prove
 (`!(k:A ring) a b (W:(S)layout#(idx->A)->int->bool).
        number_field k
        ==> tr_schanuel_tensor_height_has_span_bound k
              (tr_schanuel_tensor_price_obj_zero k) a b W`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_has_span_bound; TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_ZERO;
    TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF]);;

let TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_ONE = prove
 (`!(k:A ring) (W:(S)layout#(idx->A)->int->bool).
        number_field k /\ W (tr_schanuel_tensor_price_obj_one k) (&0)
        ==> tr_schanuel_tensor_height_has_span_bound k
              (tr_schanuel_tensor_price_obj_one k) (&0) (&0) W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `FST(tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A))`;
                 `SND(tr_schanuel_tensor_price_raw_one k:(S)layout#(idx->A))`;
                 `&0`; `&0`; `W:(S)layout#(idx->A)->int->bool`]
    TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_LIQUID) THEN
  ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_RAW; TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_OBJ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_height_span_bound;
              TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT; IN_SING] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MAP_EVERY EXISTS_TAC [`{ixunit}`; `\i:idx. ring_1 (k:A ring)`;
                        `\i:idx x:idx. ring_1 (k:A ring)`] THEN
  SIMP_TAC[FINITE_SING; CARD_SING; IN_SING; RPOW_0; REAL_LE_REFL; RING_1; FORALL_UNWIND_THM2;
    RING_SUM_SING; RING_MUL_LID] THEN
  ASM_SMT_TAC[TR_TENSOR_BITS_SUBSINGLETON; TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_TRIVIAL;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_FMT; RING_1;
    tr_schanuel_tensor_height_integral_entries;
    TR_SCHANUEL_TENSOR_HEIGHT_INTEGRAL_CLAUSES; TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_UNIT;
    TR_SCHANUEL_TENSOR_PRICE_RAW_ONE_OBJ]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_OBJ_NONEMPTY_LEMMA = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)).
        x IN tr_schanuel_tensor_price_obj k /\
        ~(x = tr_schanuel_tensor_price_obj_zero k)
        ==> ~(tr_tensor_layout_fmt (FST x) = {})`,
  MESON_TAC[NOT_IN_EMPTY; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP;
            TR_SCHANUEL_TENSOR_PRICE_RAW_EXISTS_NE]);;

let TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_MUL = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) y a b a' b' W W' W''.
        number_field k /\
        x IN tr_schanuel_tensor_price_obj k /\
        y IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_height_has_span_bound k x a b W /\
        tr_schanuel_tensor_height_has_span_bound k y a' b' W' /\
        (!r j s i. r IN tr_schanuel_tensor_price_obj k /\
                   s IN tr_schanuel_tensor_price_obj k /\ W r j /\ W' s i /\
                   ~(tr_schanuel_tensor_price_obj_mul k r s =
                     tr_schanuel_tensor_price_obj_zero k)
                   ==> W'' (tr_schanuel_tensor_price_obj_mul k r s) (j + i))
        ==> tr_schanuel_tensor_height_has_span_bound k
              (tr_schanuel_tensor_price_obj_mul k x y) (a + a') (b + b') W''`,
  ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_ZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_LZERO;
    TR_SCHANUEL_TENSOR_PRICE_OBJ_MUL_RZERO; TR_SCHANUEL_TENSOR_PRICE_OBJ_REP;
    tr_schanuel_tensor_price_obj_mul; tr_schanuel_tensor_price_raw_prod;
    TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_LIQUID; TR_SCHANUEL_TENSOR_PRICE_RAW_PROD_RAW;
    TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_PROD; tr_schanuel_tensor_price_raw;
    TR_SCHANUEL_TENSOR_HEIGHT_SPAN_OBJ_NONEMPTY_LEMMA; tr_schanuel_tensor_height_has_span_bound]);;

let TR_SCHANUEL_TENSOR_HEIGHT_HAS_SPAN_BOUND_FINITE_MONO = prove
 (`!(k:A ring) (x:(S)layout#(idx->A)) a b W.
        number_field k /\ x IN tr_schanuel_tensor_price_obj k /\
        tr_schanuel_tensor_height_has_span_bound k x a b W
        ==> ?Fs. FINITE Fs /\
                (!r j. (r,j) IN Fs
                       ==> ~(r = tr_schanuel_tensor_price_obj_zero k) /\ W r j) /\
                !V. (!r j. (r,j) IN Fs ==> V r j)
                    ==> tr_schanuel_tensor_height_has_span_bound k x a b V`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_PRICE_OBJ_REP) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`FST(x:(S)layout#(idx->A))`; `SND(x:(S)layout#(idx->A))`] o
    REWRITE_RULE[tr_schanuel_tensor_height_has_span_bound]) THEN
  ASM_REWRITE_TAC[tr_schanuel_tensor_height_span_bound] THEN
  DISCH_THEN(X_CHOOSE_THEN `Is:idx->bool` (X_CHOOSE_THEN `c:idx->A`
    (X_CHOOSE_THEN `y:idx->idx->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!i. ?F. i IN Is
            ==> FINITE F /\
                (!r j. (r,j) IN F
                       ==> ~(r = tr_schanuel_tensor_price_obj_zero k) /\ W r j) /\
                !V. (!r j. (r,j) IN F ==> V r j)
                    ==> tr_schanuel_tensor_height_local_expansion k
                          (FST(x:(S)layout#(idx->A))) ((y:idx->idx->A) i)
                          (a + tr_tensor_bits (tr_tensor_layout_fmt (FST x))) b V`
  MP_TAC THENL
   [ASM_SIMP_TAC[RIGHT_EXISTS_IMP_THM; TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_FINITE_MONO];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  X_GEN_TAC `Fi:idx->((S)layout#(idx->A))#int->bool` THEN DISCH_TAC THEN
  EXISTS_TAC `UNIONS (IMAGE (Fi:idx->((S)layout#(idx->A))#int->bool) Is)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE];
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN ASM_SMT_TAC[];
    X_GEN_TAC `V:(S)layout#(idx->A)->int->bool` THEN
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `FST(x:(S)layout#(idx->A))`; `SND(x:(S)layout#(idx->A))`;
                   `a:real`; `b:real`; `V:(S)layout#(idx->A)->int->bool`]
      TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_LIQUID) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[tr_schanuel_tensor_height_span_bound] THEN
    MAP_EVERY EXISTS_TAC [`Is:idx->bool`; `c:idx->A`; `y:idx->idx->A`] THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Exit from a vault of negative mass.                                       *)
(* ------------------------------------------------------------------------- *)

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_CARD_UNIONS_LEMMA = prove
 (`!(s:B->bool) (t:B->C->bool) n.
        FINITE s /\ (!x. x IN s ==> FINITE (t x) /\ &(CARD (t x)) <= n)
        ==> FINITE (UNIONS (IMAGE t s)) /\
            &(CARD (UNIONS (IMAGE t s))) <= &(CARD s) * n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; FINITE_EMPTY; CARD_CLAUSES; REAL_MUL_LZERO;
              REAL_LE_REFL; UNIONS_INSERT; FORALL_IN_INSERT] THEN
  ASM_SMT_TAC[FINITE_UNION; CARD_CLAUSES; CARD_UNION_LE]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EMB_SUM_LEMMA = prove
 (`!(k:A ring) g (s:B->bool) h.
        ring_homomorphism (k,complex_ring) g /\ FINITE s /\
        (!i. i IN s ==> h i IN ring_carrier k)
        ==> norm(g(ring_sum k s h)) <= sum s (\i. norm(g(h i)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (MATCH_MP RING_HOMOMORPHISM_SUM th)
    (CONJ (ASSUME `FINITE (s:B->bool)`)
          (ASSUME `!i:B. i IN s ==> (h:B->A) i IN ring_carrier k`))]) THEN
  ASM_SIMP_TAC[COMPLEX_RING_SUM; o_DEF; VSUM_NORM]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EXIT_EMB_LEMMA = prove
 (`!(k:A ring) g (X:idx->bool) f w c e.
        ring_homomorphism (k,complex_ring) g /\ FINITE X /\
        (!x. x IN X ==> f x IN ring_carrier k /\ w x IN ring_carrier k) /\
        (!x. x IN X ==> norm(g(f x)) <= &2 rpow c) /\
        tr_schanuel_tensor_height_local_bound k X (SOME g) w e
        ==> norm(g(ring_sum k X (\x. ring_mul k (f x) (w x)))) <=
            &2 rpow (tr_tensor_bits X) * (&2 rpow c * &2 rpow e)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum X (\x:idx. norm((g:A->complex)(ring_mul k (f x) (w x))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EMB_SUM_LEMMA];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (X:idx->bool) (\x. &2 rpow c * &2 rpow e)` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_MUL; COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL; NORM_POS_LE;
                 TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_ENTRY; SUM_LE; REAL_LE_MUL2];
    ASM_SIMP_TAC[SUM_CONST] THEN ASM_SMT_TAC[REAL_LE_RMUL; TR_TENSOR_CARD_LE_RPOW_BITS; RPOW_POS_LE;
      REAL_LE_MUL]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EXIT_DYADIC_LEMMA = prove
 (`!(k:A ring) (X:idx->bool) f w e.
        field k /\ ring_char k = 0 /\ FINITE X /\
        (!x. x IN X ==> integral_element (integer_ring,k) (ring_of_int k) (f x)) /\
        tr_schanuel_tensor_height_local_bound k X NONE w e
        ==> tr_schanuel_tensor_height_dyadic_bound k e
              (ring_sum k X (\x. ring_mul k (f x) (w x)))`,
  ASM_SMT_TAC[tr_schanuel_tensor_height_local_bound; TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_SUM;
    TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MUL; TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_OF_INT]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EXIT_COUNT_LEMMA = prove
 (`!(Ts:B->bool) (Is:B->idx->bool) (w:B->idx->C) (P:B->idx->bool) b.
        FINITE Ts /\ ~(Ts = {}) /\
        (!t. t IN Ts ==> FINITE (Is t) /\ &(CARD (Is t)) <= &2 rpow b)
        ==> FINITE {w t i | t,i | t IN Ts /\ i IN Is t /\ P t i} /\
            &(CARD {w t i | t,i | t IN Ts /\ i IN Is t /\ P t i}) <=
            &2 rpow (tr_tensor_bits Ts + b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Ts:B->bool`; `\t:B. IMAGE ((w:B->idx->C) t) (Is t)`; `&2 rpow b`]
    TR_SCHANUEL_TENSOR_HEIGHT_SPAN_CARD_UNIONS_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE; CARD_IMAGE_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{(w:B->idx->C) t i | t,i | t IN Ts /\ i IN Is t /\ P t i} SUBSET
    UNIONS (IMAGE (\t:B. IMAGE (w t) (Is t)) Ts)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIONS; EXISTS_IN_IMAGE; IN_IMAGE] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_SUBSET; CARD_SUBSET;
    TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD; TR_TENSOR_RPOW_BITS]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EXIT_EQ_LEMMA = prove
 (`!(k:A ring) (X:idx->bool) (Is:idx->bool) f v w.
        FINITE X /\ FINITE Is /\ (!x. x IN X ==> f x IN ring_carrier k) /\
        (!i x. i IN Is /\ x IN X ==> w i x IN ring_carrier k) /\
        (!x. x IN X ==> v x = ring_sum k Is (\i. w i x))
        ==> ring_sum k X (\x. ring_mul k (f x) (v x)) =
            ring_sum k Is (\i. ring_sum k X (\x. ring_mul k (f x) (w i x)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k X (\x:idx. ring_sum k (Is:idx->bool)
                    (\i. ring_mul k ((f:idx->A) x) ((w:idx->idx->A) i x)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_SUM_LMUL];
    W(MP_TAC o PART_MATCH (lhand o rand) RING_SUM_SWAP o lhand o snd) THEN
    ASM_SIMP_TAC[RING_MUL]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_EXIT = prove
 (`!(k:A ring) (L:(S)layout) v a b c As W.
        number_field k /\
        (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k) /\
        tr_schanuel_tensor_height_local_expansion k L v a b W /\
        &0 <= b /\ &0 <= c /\
        a + (b + c + tr_tensor_bits (tr_tensor_layout_fmt L)) < &0 /\
        (!r j. W r j /\ ~(r = tr_schanuel_tensor_price_obj_zero k) /\ &0 <= j
               ==> r IN As)
        ==> tr_schanuel_tensor_price_tests k As c
              (tr_tensor_bits (tr_schanuel_tensor_height_local_index k) + b) L v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_local_expansion] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `u:(A->complex)option->real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))
     STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "E") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_SPAN_NF_LEMMA) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_LAYOUT_FINITE) THEN DISCH_TAC THEN
  REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
  EXISTS_TAC
   `{(w:(A->complex)option->idx->idx->A) t i | t,i |
     t IN tr_schanuel_tensor_height_local_index k /\
     i IN (Is:(A->complex)option->idx->bool) t /\
     &0 <= (j:(A->complex)option->idx->int) t i /\
     ~(tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),w t i) =
       tr_schanuel_tensor_price_obj_zero k)}` THEN
  MP_TAC(ISPECL [`tr_schanuel_tensor_height_local_index (k:A ring)`;
                 `Is:(A->complex)option->idx->bool`;
                 `w:(A->complex)option->idx->idx->A`;
                 `\t i. &0 <= (j:(A->complex)option->idx->int) t i /\
                        ~(tr_schanuel_tensor_price_raw_obj k ((L:(S)layout),
                            (w:(A->complex)option->idx->idx->A) t i) =
                          tr_schanuel_tensor_price_obj_zero k)`;
                 `b:real`]
    TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EXIT_COUNT_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_raw];
    ALL_TAC] THEN
  X_GEN_TAC `f:idx->A` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Z")) THEN
  SUBGOAL_THEN
   `(!x. x IN tr_tensor_layout_fmt (L:(S)layout)
         ==> integral_element (integer_ring,k) (ring_of_int k) ((f:idx->A) x)) /\
    (!x g. x IN tr_tensor_layout_fmt L /\ ring_homomorphism (k,complex_ring) g
           ==> norm(g((f:idx->A) x)) <= &2 rpow c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_schanuel_tensor_price_short_entry];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN tr_schanuel_tensor_height_local_index k
        ==> ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
              (\x. ring_mul k ((f:idx->A) x) ((v:idx->A) x)) =
            ring_sum k ((Is:(A->complex)option->idx->bool) t)
              (\i. ring_sum k (tr_tensor_layout_fmt L)
                     (\x. ring_mul k (f x) ((w:(A->complex)option->idx->idx->A) t i x)))`
  (LABEL_TAC "eq") THENL
   [X_GEN_TAC `t:(A->complex)option` THEN DISCH_TAC THEN
    USE_THEN "E" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(t:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`)) THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EXIT_EQ_LEMMA THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t i. t IN tr_schanuel_tensor_height_local_index k /\
          i IN (Is:(A->complex)option->idx->bool) t
          ==> ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
                (\x. ring_mul k ((f:idx->A) x) ((w:(A->complex)option->idx->idx->A) t i x)) =
              ring_0 k \/
              tr_schanuel_tensor_height_local_bound k (tr_tensor_layout_fmt L) t
                (w t i) ((u:(A->complex)option->real) t)`
  (LABEL_TAC "cases") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "E" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(t:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`)) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(i:idx) IN Is (t:(A->complex)option)`)) THEN
    ASM_CASES_TAC `&0 <= (j:(A->complex)option->idx->int) t i` THENL
     [DISJ1_TAC THEN
      ASM_CASES_TAC `tr_schanuel_tensor_price_raw_obj k
                       ((L:(S)layout),(w:(A->complex)option->idx->idx->A) t i) =
                     tr_schanuel_tensor_price_obj_zero k` THENL
       [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
          [TR_SCHANUEL_TENSOR_PRICE_RAW_OBJ_ZERO_IFF]) THEN
        REWRITE_TAC[] THEN DISCH_TAC THEN
        TRANS_TAC EQ_TRANS `ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
                              (\x. ring_0 (k:A ring))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[RING_MUL_RZERO];
          REWRITE_TAC[RING_SUM_0]];
        ASM_SMT_TAC[]];
      ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_BOUND_MONO]];
    ALL_TAC] THEN
  MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_EXIT_ZERO THEN
  EXISTS_TAC `\t:(A->complex)option. (u:(A->complex)option->real) t +
                (b + c + tr_tensor_bits (tr_tensor_layout_fmt (L:(S)layout)))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_schanuel_tensor_height_integral_entries; TR_SCHANUEL_TENSOR_HEIGHT_SOLID_DOT];
    ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_TAX_ADD; TR_SCHANUEL_TENSOR_HEIGHT_TAX_CONST] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `SOME (g:A->complex) IN tr_schanuel_tensor_height_local_index k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[tr_schanuel_tensor_height_local_index; IN_IMAGE];
      ALL_TAC] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP TR_SCHANUEL_TENSOR_HEIGHT_EMBEDDING_HOM) THEN
    USE_THEN "eq" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `SOME (g:A->complex) IN tr_schanuel_tensor_height_local_index k`)]) THEN
    USE_THEN "E" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `SOME (g:A->complex) IN tr_schanuel_tensor_height_local_index k`)) THEN
    W(MP_TAC o PART_MATCH (lhand o rand) TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EMB_SUM_LEMMA o
      lhand o snd) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_SUM]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_LE_TRANS)) THEN
    TRANS_TAC REAL_LE_TRANS `sum ((Is:(A->complex)option->idx->bool) (SOME g))
                  (\i. &2 rpow tr_tensor_bits (tr_tensor_layout_fmt (L:(S)layout)) *
                       (&2 rpow c * &2 rpow (u:(A->complex)option->real) (SOME g)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:idx` THEN
      DISCH_TAC THEN
      REMOVE_THEN "cases" (MP_TAC o SPECL [`SOME (g:A->complex)`; `i:idx`]) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
       [ASM_SIMP_TAC[COMPLEX_RING_CLAUSES; COMPLEX_NORM_0; RPOW_POS_LE; REAL_POS;
                     RING_HOMOMORPHISM_0; REAL_LE_MUL];
        ASM_SIMP_TAC[TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EXIT_EMB_LEMMA; ETA_AX]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CONST; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD] THEN
    TRANS_TAC REAL_LE_TRANS `&2 rpow b * (&2 rpow tr_tensor_bits (tr_tensor_layout_fmt
      (L:(S)layout)) * (&2 rpow c * &2 rpow (u:(A->complex)option->real) (SOME g)))` THEN
    ASM_SMT_TAC[RPOW_POS_LE; REAL_LE_RMUL; REAL_LE_MUL];
    SUBGOAL_THEN `(NONE:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`
    ASSUME_TAC THENL
     [REWRITE_TAC[tr_schanuel_tensor_height_local_index; IN_INSERT]; ALL_TAC] THEN
    USE_THEN "eq" (fun th -> REWRITE_TAC[MATCH_MP th
      (ASSUME `(NONE:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`)]) THEN
    USE_THEN "E" (STRIP_ASSUME_TAC o C MATCH_MP
      (ASSUME `(NONE:(A->complex)option) IN tr_schanuel_tensor_height_local_index k`)) THEN
    MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_SUM THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    REMOVE_THEN "cases" (MP_TAC o SPECL [`NONE:(A->complex)option`; `i:idx`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_ZERO];
      MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_DYADIC_BOUND_MONO THEN
      EXISTS_TAC `(u:(A->complex)option->real) NONE` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[ETA_AX; TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EXIT_DYADIC_LEMMA];
        MP_TAC(ISPEC `tr_tensor_layout_fmt (L:(S)layout)` TR_TENSOR_BITS_NONNEG) THEN
        ASM_REAL_ARITH_TAC]]]);;

let TR_SCHANUEL_TENSOR_HEIGHT_SPAN_BOUND_EXIT = prove
 (`!(k:A ring) (L:(S)layout) v a b c As W.
        number_field k /\
        (!x. x IN tr_tensor_layout_fmt L ==> v x IN ring_carrier k) /\
        tr_schanuel_tensor_height_span_bound k L v a b W /\
        &0 <= b /\ &0 <= c /\
        a + b + c + &2 * tr_tensor_bits (tr_tensor_layout_fmt L) < &0 /\
        (!r j. W r j /\ ~(r = tr_schanuel_tensor_price_obj_zero k) /\ &0 <= j
               ==> r IN As)
        ==> tr_schanuel_tensor_price_tests k As c
              (b + (tr_tensor_bits (tr_schanuel_tensor_height_local_index k) + b))
              L v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_schanuel_tensor_height_span_bound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `Is:idx->bool` (X_CHOOSE_THEN `cc:idx->A`
       (X_CHOOSE_THEN `y:idx->idx->A` STRIP_ASSUME_TAC)))
     STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_LAYOUT_FINITE) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i IN Is
        ==> tr_schanuel_tensor_price_tests k As c
              (tr_tensor_bits (tr_schanuel_tensor_height_local_index k) + b)
              (L:(S)layout) ((y:idx->idx->A) i)`
  MP_TAC THENL
   [ASM_SMT_TAC[TR_SCHANUEL_TENSOR_HEIGHT_LOCAL_EXPANSION_EXIT];
    ALL_TAC] THEN
  REWRITE_TAC[tr_schanuel_tensor_price_tests] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `R:idx->(idx->A)->bool` THEN DISCH_THEN(LABEL_TAC "R") THEN
  EXISTS_TAC `UNIONS (IMAGE (R:idx->(idx->A)->bool) Is)` THEN
  MP_TAC(ISPECL [`Is:idx->bool`; `R:idx->(idx->A)->bool`;
                 `&2 rpow (tr_tensor_bits (tr_schanuel_tensor_height_local_index (k:A ring)) + b)`]
    TR_SCHANUEL_TENSOR_HEIGHT_SPAN_CARD_UNIONS_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_TRANS; TR_SCHANUEL_TENSOR_HEIGHT_TWO_ADD; REAL_LE_RMUL; RPOW_POS_LE];
    REWRITE_TAC[IN_UNIONS; EXISTS_IN_IMAGE] THEN X_GEN_TAC `w0:idx->A` THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `f:idx->A` THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum k (Is:idx->bool)
      (\i. ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
             (\x. ring_mul k ((f:idx->A) x)
                    (ring_mul k ((cc:idx->A) i) ((y:idx->idx->A) i x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_SCHANUEL_TENSOR_HEIGHT_SPAN_EXIT_EQ_LEMMA THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ring_sum k (Is:idx->bool) (\i. ring_0 (k:A ring))` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[RING_SUM_0]] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_mul k ((cc:idx->A) i)
      (ring_sum k (tr_tensor_layout_fmt (L:(S)layout))
         (\x. ring_mul k ((f:idx->A) x) ((y:idx->idx->A) i x)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM RING_SUM_LMUL; RING_MUL] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    RING_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_MUL_RZERO; IN_UNIONS; EXISTS_IN_IMAGE]]);;
