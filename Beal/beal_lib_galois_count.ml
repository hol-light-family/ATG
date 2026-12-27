(* ========================================================================= *)
(* THE GALOIS COUNTS FOR ABSTRACT GALOIS NUMBER FIELDS: the finite place     *)
(* induced by an embedding and an absolute value above p, the order of the   *)
(* inertia group, the dictionary between the Galois group and the complex    *)
(* embeddings, and uniformizers.                                             *)
(*                                                                           *)
(* A number field is k:K ring with number_field k (any type K); "Galois      *)
(* over Q" is galois_extension (subfield_generated k {},k) I and Gal(K/Q)    *)
(* is galois_group (subfield_generated k {},k) I, as in                      *)
(* Beal/beal_spectral.ml and Beal/beal_spectral_support_field.ml; a branch   *)
(* is g IN complex_embeddings k with an absolute value f on the algebraic    *)
(* numbers, beal_pabs p f (Beal/beal_cyclic_jets.ml); finite places are the  *)
(* nonzero primes P IN tr_arith_fin_place k of                               *)
(* Tensor/tr_arith_place_defs.ml.                                            *)
(*                                                                           *)
(* Definition.                                                               *)
(*   beal_galois_count_place k f g     the place of k induced by the branch  *)
(*       g and f: the prime {x in O_k | f (g x) < 1}.                        *)
(* Statements.                                                               *)
(*   BEAL_GALOIS_COUNT_PLACE           it is a finite place above p          *)
(*   BEAL_GALOIS_COUNT_PLACE_ABV       its absolute value is f o g           *)
(*   BEAL_GALOIS_COUNT_INERTIA         the inertia group of a finite place   *)
(*                                     of a Galois number field has e        *)
(*                                     elements                              *)
(*   BEAL_GALOIS_COUNT_INERTIA_MEM     membership in the inertia group of    *)
(*                                     the place of a branch, through the    *)
(*                                     branch                                *)
(*   BEAL_GALOIS_COUNT_EMBEDDINGS      for a Galois number field and one     *)
(*                                     embedding g, ta |-> g o ta is a       *)
(*                                     bijection of the group onto the       *)
(*                                     embeddings                            *)
(*   BEAL_GALOIS_COUNT_UNIFORMIZER     an integer of absolute value 1/step   *)
(* Lemmas of the proofs.                                                     *)
(*   BEAL_GALOIS_COUNT_BRANCH_ALGEBRAIC   the values of a branch on k are    *)
(*                                     algebraic numbers                     *)
(*   BEAL_GALOIS_COUNT_BRANCH_ABV      x |-> f (g x) is a nonarchimedean     *)
(*                                     absolute value of k with the value    *)
(*                                     1/p at p                              *)
(*   BEAL_GALOIS_COUNT_NF_PRIME        a nonarchimedean                      *)
(*                                     absolute value w of a number field    *)
(*                                     with w(p) = 1/p is the normalized     *)
(*                                     absolute value of the place of the    *)
(*                                     integers with w < 1                   *)
(* Not stated here because the tree has them: the step of a place            *)
(* (tr_arith_fin_place_step, Tensor/tr_arith_place_value.ml) with            *)
(* TR_ARITH_FIN_PLACE_ONE_LT_STEP, _STEP_POS, _STEP_POW_E (step ^ e is the   *)
(* residue prime); the number of the embeddings                              *)
(* (COMPLEX_EMBEDDINGS_HAS_SIZE).                                            *)
(* Inputs: Beal/beal_cyclic_jets.ml (beal_pabs); ANT/decomposition.ml,       *)
(* ANT/nf_decomposition.ml, ANT/relative_split.ml, Library/galois.ml,        *)
(* ANT/complex_embeddings.ml, ANT/algebraic_numbers.ml,                      *)
(* Tensor/tr_arith_place_defs.ml, Tensor/tr_arith_place_value.ml.            *)
(* Used in Beal/beal_jets_prism_separation.ml.                               *)
(* Proofs. BEAL_GALOIS_COUNT_PLACE, _PLACE_ABV: f o g is a nonarchimedean    *)
(* absolute value of k (the values of g are algebraic:                       *)
(* ALGEBRAIC_OVER_MONOMORPHIC_IMAGE and the isomorphism of the prime         *)
(* subfields), then _NF_PRIME (TR_ARITH_P_PLACE_EXISTS_ABV_EQ,               *)
(* TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF). _INERTIA:                             *)
(* NUMBER_FIELD_DECOMPOSITION_GROUP for k over its prime subfield with the   *)
(* prime below from RING_OF_INTEGERS_PRIME_IDEAL_BELOW, and                  *)
(* RAMIFICATION_INDEX_PRIME_SUBFIELD. _INERTIA_MEM: INERTIA_GROUP; the       *)
(* condition IMAGE ta P = P follows from ta x - x IN P for the integers x    *)
(* because P is an ideal and ta maps the integers onto themselves.           *)
(* _EMBEDDINGS: composition is injective because g is; it is onto by         *)
(* counting (GALOIS_EXTENSION_EQ_CARD, COMPLEX_EMBEDDINGS_HAS_SIZE,          *)
(* CARD_SUBSET_EQ), not by normality. _UNIFORMIZER:                          *)
(* DEDEKIND_VALUATION_UNIFORMIZER and TR_ARITH_FIN_PLACE_ABV_EQ_STEP.        *)
(* Arithmetic priority: real. Every natural-number binder is annotated.      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cyclic_jets.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The place of k induced by the branch g and the absolute value f *)
let beal_galois_count_place = new_definition
 `beal_galois_count_place (k:K ring) (f:complex->real) (g:K->complex) =
    {x | x IN ring_carrier (ring_of_integers k) /\ f (g x) < &1}`;;

(* The values of a branch are algebraic numbers *)
let BEAL_GALOIS_COUNT_BRANCH_ALGEBRAIC = prove
 (`!(k:K ring) (g:K->complex) x.
        number_field k /\ g IN complex_embeddings k /\ x IN ring_carrier k
        ==> g x IN ring_carrier algebraic_numbers`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `ring_isomorphism (subfield_generated (k:K ring) {},
                      subfield_generated complex_ring {}) g`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g:K->complex`; `subfield_generated (k:K ring) {}`;
                   `complex_ring`] RING_ISOMORPHISM_ONTO_IMAGE) THEN
    ASM_SMT_TAC[PRIME_SUBFIELD_MONOMORPHIC_IMAGE; ring_image;
      SUBRING_GENERATED_BY_SUBFIELD_GENERATED;
      RING_MONOMORPHISM_FROM_SUBRING_GENERATED;
        FIELD_RING_HOMOMORPHISM_MONOMORPHISM; FIELD_IMP_NONTRIVIAL_RING;
        FIELD_COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ALGEBRAIC_NUMBERS] THEN
  MP_TAC(ISPECL
   [`g:K->complex`; `I:complex->complex`; `subfield_generated (k:K ring) {}`;
    `subfield_generated complex_ring {}`; `complex_ring`;
    `(g:K->complex) x`] ALGEBRAIC_OVER_ISOMORPHIC_IMAGE) THEN
  ASM_SMT_TAC[ALGEBRAIC_OVER_MONOMORPHIC_IMAGE; I_O_ID;
    RING_HOMOMORPHISM_SUBFIELD_INCLUSION; NUMBER_FIELD_ALGEBRAIC;
      FIELD_RING_HOMOMORPHISM_MONOMORPHISM; FIELD_IMP_NONTRIVIAL_RING;
      FIELD_COMPLEX_RING]);;

(* A branch composed with an absolute value above p is a nonarchimedean      *)
(* absolute value of k with the value 1/p at p                               *)
let BEAL_GALOIS_COUNT_BRANCH_ABV = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> nonarchimedean_absolute_value k (\x. f (g x)) /\
            f (g (ring_of_num k p)) = inv (&p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN
   `!x:K. x IN ring_carrier k ==> g x IN ring_carrier algebraic_numbers`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_GALOIS_COUNT_BRANCH_ALGEBRAIC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_pabs]) THEN
  UNDISCH_TAC `(g:K->complex) IN complex_embeddings k` THEN
  REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FIELD_RING_HOMOMORPHISM_MONOMORPHISM; FIELD_IMP_NONTRIVIAL_RING;
    FIELD_COMPLEX_RING; RING_HOMOMORPHISM_RING_OF_NUM; COMPLEX_RING_OF_NUM;
    ALGEBRAIC_NUMBERS; NONARCHIMEDEAN_ABSOLUTE_VALUE; COMPLEX_RING_CLAUSES;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_MONOMORPHISM_EQ_0]);;

(* A nonarchimedean absolute value with the value 1/p at p on a number field *)
(* is the normalized absolute value of the place formed by the integers of   *)
(* value less than 1                                                         *)
let BEAL_GALOIS_COUNT_NF_PRIME = prove
 (`!(k:A ring) (p:num) (w:A->real).
        number_field k /\ prime p /\ nonarchimedean_absolute_value k w /\
        w(ring_of_num k p) = inv(&p)
        ==> {z | z IN ring_carrier(ring_of_integers k) /\ w z < &1} IN
            tr_arith_p_place k p /\
            (!x. x IN ring_carrier k
                 ==> tr_arith_fin_place_abv k
                       {z | z IN ring_carrier(ring_of_integers k) /\ w z < &1}
                       x = w x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_ARITH_P_PLACE_EXISTS_ABV_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `{z | z IN ring_carrier(ring_of_integers k) /\ (w:A->real) z < &1} = P`
  SUBST1_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(P:A->bool) IN tr_arith_fin_place k` ASSUME_TAC THENL
   [UNDISCH_TAC `(P:A->bool) IN tr_arith_p_place k p` THEN
    SIMP_TAC[tr_arith_p_place; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:A` THEN
  ASM_CASES_TAC `(z:A) IN ring_carrier(ring_of_integers k)` THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SMT_TAC[TR_ARITH_FIN_PLACE_ABV_LT_ONE_IFF; RING_OF_INTEGERS_SUBSET];
    UNDISCH_TAC `(P:A->bool) IN tr_arith_fin_place k` THEN
    REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o MATCH_MP PRIME_IDEAL_IMP_SUBSET o CONJUNCT1) THEN
    ASM SET_TAC[]]);;

(* The place of a branch is a finite place above p *)
let BEAL_GALOIS_COUNT_PLACE = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex).
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k
        ==> beal_galois_count_place k f g IN tr_arith_fin_place k /\
            tr_arith_fin_place_res_prime k (beal_galois_count_place k f g) =
            p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `\x:K. (f:complex->real) (g x)`]
    BEAL_GALOIS_COUNT_NF_PRIME) THEN
  MP_TAC(SPEC_ALL BEAL_GALOIS_COUNT_BRANCH_ABV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[beal_pabs]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_galois_count_place; tr_arith_p_place; IN_ELIM_THM]);;

(* The absolute value of the place of a branch is f o g *)
let BEAL_GALOIS_COUNT_PLACE_ABV = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex) x.
        number_field k /\ beal_pabs p f /\ g IN complex_embeddings k /\
        x IN ring_carrier k
        ==> tr_arith_fin_place_abv k (beal_galois_count_place k f g) x =
            f (g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:K ring`; `p:num`; `\x:K. (f:complex->real) (g x)`]
    BEAL_GALOIS_COUNT_NF_PRIME) THEN
  ASM_SMT_TAC[BEAL_GALOIS_COUNT_BRANCH_ABV; beal_pabs;
    beal_galois_count_place]);;

(* The order of the inertia group of a finite place of a Galois number field *)
let BEAL_GALOIS_COUNT_INERTIA = prove
 (`!(k:K ring) (P:K->bool).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        P IN tr_arith_fin_place k
        ==> group_carrier
              (inertia_group (subfield_generated k {},k) I
                             (ring_of_integers k) P)
            HAS_SIZE tr_arith_fin_place_e k P`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_GALOIS_GROUP; inertia_group;
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subfield_generated (k:K ring) {}`; `k:K ring`; `I:K->K`; `P:K->bool`]
   RING_OF_INTEGERS_PRIME_IDEAL_BELOW) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
               RING_HOMOMORPHISM_SUBFIELD_INCLUSION] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:K->bool` STRIP_ASSUME_TAC o
    CONJUNCT1 o GEN_REWRITE_RULE I [EXISTS_UNIQUE_THM]) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_DECOMPOSITION_GROUP; tr_arith_fin_place_e;
    RAMIFICATION_INDEX_PRIME_SUBFIELD; PRIME_IMP_RING_IDEAL]);;

(* The inertia group of the place of a branch, read through the branch *)
let BEAL_GALOIS_COUNT_INERTIA_MEM = prove
 (`!(k:K ring) (p:num) (f:complex->real) (g:K->complex) (ta:K->K).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        beal_pabs p f /\ g IN complex_embeddings k /\
        ta IN group_carrier (galois_group (subfield_generated k {},k) I)
        ==> (ta IN group_carrier
                     (inertia_group (subfield_generated k {},k) I
                        (ring_of_integers k)
                        (beal_galois_count_place k f g)) <=>
             !x. x IN ring_carrier (ring_of_integers k)
                 ==> f (g (ta x) - g x) < &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_GALOIS_COUNT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x:K. x IN beal_galois_count_place k f g <=>
          x IN ring_carrier (ring_of_integers k) /\ f (g x) < &1`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_galois_count_place; IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `P = beal_galois_count_place (k:K ring) f g` THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers (k:K ring)) P` ASSUME_TAC THENL
   [UNDISCH_TAC `(P:K->bool) IN tr_arith_fin_place k` THEN
    ASM_SIMP_TAC[tr_arith_fin_place; IN_ELIM_THM; PRIME_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`I:K->K`; `subfield_generated (k:K ring) {}`; `k:K ring`;
    `ring_of_integers (k:K ring)`; `P:K->bool`]
   (CONJUNCT1 INERTIA_GROUP)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[RING_OF_INTEGERS_SUBRING; DECOMPOSITION_GROUP;
      IN_ELIM_THM] THEN
    MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS_AUTOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC `ok = ring_of_integers (k:K ring)` THEN
  SUBGOAL_THEN `!x:K. x IN ring_carrier ok ==> x IN ring_carrier k`
  ASSUME_TAC THENL
   [EXPAND_TAC "ok" THEN REWRITE_TAC[GSYM SUBSET; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:K. x IN ring_carrier ok ==> (ta:K->K) x IN ring_carrier ok`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (SET_RULE
     `IMAGE (f:K->K) s = s ==> !x. x IN s ==> f x IN s`)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x y:K. ring_sub ok x y = ring_sub k x y) /\
    (!x y:K. ring_add ok x y = ring_add k x y)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ok" THEN REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:K. x IN ring_carrier ok
          ==> ring_sub k (ta x) x IN ring_carrier ok /\
              (g:K->complex) (ring_sub k (ta x) x) = g (ta x) - g x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUB];
      UNDISCH_TAC `(g:K->complex) IN complex_embeddings k` THEN
      REWRITE_TAC[complex_embeddings; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_SUB; COMPLEX_RING_SUB]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> (p /\ q <=> q)`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:K. x IN P ==> x IN ring_carrier ok` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(ta:K->K) x = ring_add ok (ring_sub k (ta x) x) x`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      W(MATCH_MP_TAC o RING_RULE o snd) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `y:K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(y:K) IN IMAGE (ta:K->K) (ring_carrier ok)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:K`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
    EXISTS_TAC `z:K` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `z:K = ring_sub ok (ta z) (ring_sub k (ta z) z)`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      W(MATCH_MP_TAC o RING_RULE o snd) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM_SIMP_TAC[]]]);;

(* The dictionary between the Galois group and the embeddings: composition   *)
(* with one embedding is a bijection                                         *)
let BEAL_GALOIS_COUNT_EMBEDDINGS = prove
 (`!(k:K ring) (g:K->complex).
        number_field k /\
        galois_extension (subfield_generated k {},k) I /\
        g IN complex_embeddings k
        ==> (!ta. ta IN group_carrier
                          (galois_group (subfield_generated k {},k) I)
                  ==> (\x. g (ta x)) IN complex_embeddings k) /\
            (!h. h IN complex_embeddings k
                 ==> ?ta. ta IN group_carrier
                                  (galois_group (subfield_generated k {},k) I) /\
                          h = (\x. g (ta x))) /\
            (!ta tb. ta IN group_carrier
                             (galois_group (subfield_generated k {},k) I) /\
                     tb IN group_carrier
                             (galois_group (subfield_generated k {},k) I) /\
                     (\x. g (ta x)) = (\x. g (tb x))
                     ==> ta = tb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [number_field]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_ELIM_THM; IN_EXTENSIONAL] o
    GEN_REWRITE_RULE RAND_CONV [complex_embeddings]) THEN
  SUBGOAL_THEN `ring_monomorphism (k:K ring,complex_ring) g` MP_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING; FIELD_COMPLEX_RING];
    REWRITE_TAC[ring_monomorphism] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  ABBREV_TAC
   `G = group_carrier (galois_group (subfield_generated (k:K ring) {},k) I)` THEN
  SUBGOAL_THEN
   `!ta:K->K. ta IN G
              ==> ta permutes ring_carrier k /\
                  ring_homomorphism (k,k) ta`
  ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism;
      RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `p /\ r /\ (p /\ r ==> q) ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `ta:K->K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ta:K->K`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    REWRITE_TAC[complex_embeddings; IN_ELIM_THM; IN_EXTENSIONAL] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; o_DEF];
      ASM_SMT_TAC[permutes]];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN STRIP_TAC THEN X_GEN_TAC `x:K` THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `ta:K->K` th) THEN MP_TAC(SPEC `tb:K->K` th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `(x:K) IN ring_carrier k` THENL
     [ASM_SMT_TAC[PERMUTES_IN_IMAGE];
      ASM_SMT_TAC[permutes]];
    STRIP_TAC THEN
    SUBGOAL_THEN
     `IMAGE (\ta:K->K. (\x. (g:K->complex) (ta x))) G = complex_embeddings k`
    MP_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[EXTENSION; IN_IMAGE] THEN MESON_TAC[]] THEN
    MATCH_MP_TAC CARD_SUBSET_EQ THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HAS_SIZE] o
      MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
    ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD; CARD_IMAGE_INJ;
      FINITE_GALOIS_GROUP]]);;

(* An integer whose absolute value is the inverse of the step *)
let BEAL_GALOIS_COUNT_UNIFORMIZER = prove
 (`!(k:K ring) (P:K->bool).
        number_field k /\ P IN tr_arith_fin_place k
        ==> ?x. x IN ring_carrier (ring_of_integers k) /\
                tr_arith_fin_place_abv k P x =
                inv (tr_arith_fin_place_step k P)`,
  ASM_SMT_TAC[TR_ARITH_FIN_PLACE_DEDEKIND; DEDEKIND_VALUATION_UNIFORMIZER;
    RING_OF_INTEGERS; I_THM; TR_ARITH_FIN_PLACE_ABV_EQ_STEP;
    RING_OF_INTEGERS_SUBSET; REAL_ZPOW_NEG; REAL_ZPOW_1]);;

type_invention_error := false;;
