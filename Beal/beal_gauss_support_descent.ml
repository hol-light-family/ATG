(* ========================================================================= *)
(* Support file of Beal/beal_gauss_descent.ml: three statements on cold      *)
(* prices and on embeddings of fields.                                       *)
(*                                                                           *)
(*   BEAL_GAUSS_SUPPORT_PRODUCT_FORMULA_AT   the product formula of a cold   *)
(*                                           price at a number field of any  *)
(*                                           type                            *)
(*   BEAL_GAUSS_SUPPORT_EXISTS_COMP_EQ       an embedding into an            *)
(*                                           algebraically closed field      *)
(*                                           extends                         *)
(*   BEAL_GAUSS_SUPPORT_EXPECT_COMP          averages over the embeddings of *)
(*                                           a number field and of a         *)
(*                                           subfield                        *)
(*                                                                           *)
(* 1. The product formula. rh_cold_price_product_formula ka H quantifies     *)
(*    over the number fields subfield_generated complex_ring Kc inside C     *)
(*    only. BEAL_GAUSS_SUPPORT_PRODUCT_FORMULA_AT gives the product formula  *)
(*    at a number field e of any type with a homomorphism i into ka (every   *)
(*    number field is isomorphic to one inside C); BEAL_GAUSS_DESCEND        *)
(*    applies it to a subfield of ka on the type A.                          *)
(*    Proof: choose sg in complex_embeddings e                               *)
(*    (COMPLEX_EMBEDDINGS_NONEMPTY), let Kc be its image and i' = i o sg^-1; *)
(*    the field subfield_generated complex_ring Kc is a number field with    *)
(*    carrier Kc; apply RH_PRICE_DESCENT_FROM_SUBFIELD with l the image      *)
(*    field, jj = i', k = e and the embedding sg (the places and samples     *)
(*    transport, the archimedean term is that of e).                         *)
(*    The hypothesis rh_cold_price ka H is needed: the transport along the   *)
(*    isomorphism of e onto a subfield of C changes the tensor outside the   *)
(*    format of the layout, and only a (flexible) price is blind to that     *)
(*    (RH_FLEX_PRICE_CONGR).                                                 *)
(* 2. BEAL_GAUSS_SUPPORT_EXISTS_COMP_EQ: an embedding into an algebraically  *)
(*    closed field extends across an extension that is algebraic over its    *)
(*    prime field. From ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM                *)
(*    (Library/fieldtheory.ml) once algebraic over the prime field is turned *)
(*    into algebraic over the image of e. Used at the target complex_ring    *)
(*    (ALGEBRAICALLY_CLOSED_FIELD_COMPLEX_RING). It is the statement         *)
(*    BEAL_CYCLIC_SUPPORT_EXTEND_EXISTS_COMP_EQ of                           *)
(*    Beal/beal_cyclic_support_extend.ml, with the same proof.               *)
(* 3. BEAL_GAUSS_SUPPORT_EXPECT_COMP: the average over the complex           *)
(*    embeddings of a number field l of a function of the restriction to a   *)
(*    subfield k is the average over the embeddings of k. From               *)
(*    TR_ARITH_SUM_COMPLEX_EMBEDDINGS_EXTENSIONS                             *)
(*    (Tensor/tr_arith_place_product.ml),                                    *)
(*    RING_HOMOMORPHISM_EXTENSIONS_COMPLEX_EMBEDDINGS,                       *)
(*    COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE, CARD_COMPLEX_EMBEDDINGS_EXTENSION   *)
(*    (ANT). The restriction of an embedding ta of l along j is              *)
(*    RESTRICTION (ring_carrier k) (\x. ta (j x)), the element of            *)
(*    complex_embeddings k (COMPLEX_EMBEDDINGS_COMPOSE).                     *)
(*                                                                           *)
(* Encoding: fields are rings with field / number_field; characteristic 0 is *)
(* ring_char = 0; algebraic over the prime field is                          *)
(* !x. x IN ring_carrier f ==> algebraic_over (subfield_generated f {},f)    *)
(* I x; the average over the embeddings is the sum over complex_embeddings   *)
(* divided by the cardinal.                                                  *)
(* Inputs: Tensor/rh_price_descent.ml (not in the prelude;                   *)
(* Beal/beal_gauss_descent.ml takes RH_PRICE_DESCENT_WEIGHT_ABOVE,           *)
(* _FINITE_GEN, _ARGMAX, _MONO from it through this file); the price and     *)
(* place files of the prelude; ANT/complex_embeddings.ml,                    *)
(* ANT/infinite_places.ml, Library/fieldtheory.ml.                           *)
(* Used in Beal/beal_gauss_descent.ml (BEAL_GAUSS_ARCH_LE: 2 and 3;          *)
(* BEAL_GAUSS_DESCEND: 1).                                                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Tensor/rh_price_descent.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* 1. The product formula at a number field of any type *)
let BEAL_GAUSS_SUPPORT_PRODUCT_FORMULA_AT = prove
 (`!(ka:A ring) (H:plane_price) (e:E ring) i.
        rh_cold_price ka H /\ rh_cold_price_product_formula ka H /\
        number_field e /\ ring_homomorphism (e,ka) i
        ==> rh_cold_price_product_formula_at ka H e i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (e:E ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPEC `e:E ring` COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; complex_embeddings; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `sg:E->complex` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `l = subfield_generated complex_ring
          (IMAGE (sg:E->complex) (ring_carrier e))` THEN
  SUBGOAL_THEN `ring_isomorphism (e:E ring,l:complex ring) sg` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISM; RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ;
     ring_monomorphism; SUBFIELD_GENERATED_BY_MONOMORPHIC_IMAGE;
       SUBFIELD_GENERATED_RING_CARRIER; FIELD_HOMOMORPHISM_IMP_MONOMORPHISM;
         RING_HOMOMORPHISM_1; RING_1; COMPLEX_RING_CLAUSES; CX_INJ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`e:E ring`; `l:complex ring`; `sg:E->complex`]
         NUMBER_FIELD_ISOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  REWRITE_TAC[ring_isomorphisms] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:complex->E` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!y. y IN ring_carrier (e:E ring) ==> (i:E->A) y IN ring_carrier ka`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (e:E ring,ka:A ring) i` THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[rh_cold_price_product_formula_at] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ka:A ring`; `H:plane_price`;
    `l:complex ring`; `(i:E->A) o (g:complex->E)`; `e:E ring`;
    `sg:E->complex`; `L:(real^2)layout`; `TT:idx->E`;
    `s:(E->bool)->bool`; `t:real`] RH_PRICE_DESCENT_FROM_SUBFIELD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_cold_price_product_formula;
      RING_HOMOMORPHISM_COMPOSE]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(E->bool)->complex->bool`
   (X_CHOOSE_THEN `av:(E->bool)->A->real`
   (X_CHOOSE_THEN `price:(E->bool)->plane_price`
     (CONJUNCTS_THEN2 (LABEL_TAC "smp") (LABEL_TAC "ineq"))))) THEN
  MAP_EVERY EXISTS_TAC
   [`av:(E->bool)->A->real`; `price:(E->bool)->plane_price`] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[rh_cold_price_sample];
    ALL_TAC] THEN
  USE_THEN "ineq" (MATCH_MP_TAC o MATCH_MP
   (REAL_ARITH `&0 <= a + c ==> a = b ==> &0 <= b + c`)) THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_CONGR;
    rh_cold_price_sample; rh_plane_price; RH_PRICE_FLEX_PRICE;
    RH_COLD_PRICE_PRICE; RING_OF_INTEGERS_SUBSET]);;

(* 2. An embedding into an algebraically closed field extends *)
let BEAL_GAUSS_SUPPORT_EXISTS_COMP_EQ = prove
 (`!(e:E ring) (f:F ring) (a:A ring) i sg.
        field e /\ ring_char e = 0 /\ field f /\ ring_char f = 0 /\
        (!x. x IN ring_carrier f
             ==> algebraic_over (subfield_generated f {},f) I x) /\
        algebraically_closed_field a /\
        ring_homomorphism (e,f) i /\ ring_homomorphism (e,a) sg
        ==> ?ta. ring_homomorphism (f,a) ta /\
                 !x. x IN ring_carrier e ==> ta (i x) = sg x`,
  (* the proof of BEAL_CYCLIC_SUPPORT_EXTEND_EXISTS_COMP_EQ, which is the    *)
  (* same statement; it uses Library/fieldtheory.ml only                     *)
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC ALGEBRAIC_CLOSURE_EXTEND_HOMOMORPHISM THEN
  ASM_REWRITE_TAC[algebraic_extension] THEN
  MP_TAC(ISPECL [`e:E ring`; `f:F ring`; `i:E->F`]
    FIELD_HOMOMORPHISM_IMP_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
  X_GEN_TAC `x:F` THEN DISCH_TAC THEN
  (* the prime field of e, with its inclusion, and its image in f *)
  MP_TAC(ISPECL [`e:E ring`; `{}:E->bool`]
    FIELD_EXTENSION_SUBFIELD_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP FIELD_EXTENSION_IMP_MONOMORPHISM) THEN
  MATCH_MP_TAC(ISPECL
   [`I:E->E`; `i:E->F`; `subfield_generated (e:E ring) {}`; `e:E ring`;
    `f:F ring`; `x:F`] ALGEBRAIC_OVER_FROM_MONOMORPHIC_IMAGE) THEN
  ASM_SMT_TAC[I_O_ID; RING_MONOMORPHISM_COMPOSE; ALGEBRAIC_OVER_RANGE;
    PRIME_SUBFIELD_MONOMORPHIC_IMAGE; SUBRING_GENERATED_BY_SUBFIELD_GENERATED]);;

(* 3. Averages over the embeddings of a number field and of a subfield, at   *)
(* the target C                                                              *)
let BEAL_GAUSS_SUPPORT_EXPECT_COMP = prove
 (`!(k:K ring) (l:E ring) j (f:(K->complex)->real).
        number_field k /\ number_field l /\ ring_homomorphism (k,l) j
        ==> sum (complex_embeddings l)
                (\ta. f (RESTRICTION (ring_carrier k) (\x. ta (j x)))) /
            &(CARD (complex_embeddings l)) =
            sum (complex_embeddings k) f / &(CARD (complex_embeddings k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field (k:K ring)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `l:E ring`; `j:K->E`;
    `\ta:E->complex. (f:(K->complex)->real)
                       (RESTRICTION (ring_carrier k) (\x. ta (j x)))`]
   TR_ARITH_SUM_COMPLEX_EMBEDDINGS_EXTENSIONS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `sum (complex_embeddings k)
        (\g. sum (ring_homomorphism_extensions (k,l,complex_ring) (j,g))
                 (\ta:E->complex. (f:(K->complex)->real)
                    (RESTRICTION (ring_carrier k) (\x. ta (j x))))) =
    &(extension_degree (k,l) (j:K->E)) * sum (complex_embeddings k) f`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `g:K->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_EXTENSIONS_COMPLEX_EMBEDDINGS] THEN
    ASM_SMT_TAC[COMPLEX_EMBEDDINGS_ABOVE_HAS_SIZE; HAS_SIZE; SUM_EQ; o_DEF;
      SUM_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:K ring`; `l:E ring`; `j:K->E`]
         CARD_COMPLEX_EMBEDDINGS_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(extension_degree (k,l) (j:K->E) = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_EMBEDDINGS_NONEMPTY; FINITE_COMPLEX_EMBEDDINGS; CARD_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC(REAL_FIELD
   `~(d = &0) ==> (d * s) / (d * c) = s / c`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ]);;

type_invention_error := false;;
