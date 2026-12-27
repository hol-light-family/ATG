(* ========================================================================= *)
(* The adelic box: a fundamental domain for k in its adele ring              *)
(* (coordinates, Borel, unique translates, measure-free domains).            *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 23 theorems of this file are kept.  *)

needs "FLT/measurespace.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/infinite_adele_mixed.ml";;

let infinite_adele_box = new_definition
 `infinite_adele_box (k:A ring) (w:num->A) =
        {z | z IN ring_carrier(infinite_adele_ring k) /\
             ?t. (!i. i < extension_degree
                            (subfield_generated k {},k) I
                      ==> &0 <= t i /\ t i < &1) /\
                 !e. e IN complex_embeddings k
                     ==> z e =
                         vsum {i | i < extension_degree
                                         (subfield_generated k {},k) I}
                              (\i. Cx(t i) * e(w i))}`;;

let adelic_box = new_definition
 `adelic_box (k:A ring) (w:num->A) =
        {x | x IN ring_carrier(adele_ring k) /\
             FST x IN infinite_adele_box k w /\
             SND x IN integral_finite_adeles(ring_of_integers k)}`;;

let BOREL_IN_INFINITE_ADELE_BOX_UNIF_LEMMA = prove
 (`!n (t:num->real).
        (!i. i < n ==> t i < &1)
        ==> ?m. !i. i < n ==> t i <= &1 - inv(&m + &1)`,
  INDUCT_TAC THEN REWRITE_TAC[LT] THEN X_GEN_TAC `t:num->real` THEN
  REWRITE_TAC[TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`; FORALL_AND_THM;
    FORALL_UNWIND_THM2] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th))) THEN
  DISCH_THEN(X_CHOOSE_TAC `m1:num`) THEN
  MP_TAC(SPEC `&1 - (t:num->real) n` REAL_ARCH_INV) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `m2:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m1 + m2:num` THEN
  SUBGOAL_THEN
   `inv(&(m1 + m2) + &1) <= inv(&m1 + &1) /\
    inv(&(m1 + m2) + &1) <= inv(&m2)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_INV2];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let BOREL_IN_INFINITE_ADELE_BOX_BOXEQ_LEMMA = prove
 (`!(k:A ring) (w:num->A) n.
        n = extension_degree (subfield_generated k {},k) I
        ==> infinite_adele_box k w =
            ring_carrier(infinite_adele_ring k) INTER
            UNIONS {IMAGE (\t. RESTRICTION (complex_embeddings k)
                                 (\e. vsum {i | i < n}
                                           (\i. Cx(t i) * e(w i))))
                          (cartesian_product {i | i < n}
                            (\i. real_interval[&0,&1 - inv(&m + &1)])) |
                    m IN (:num)}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[infinite_adele_box] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `z:(A->complex)->complex` THEN
  REWRITE_TAC[SIMPLE_IMAGE; UNIONS_IMAGE; IN_ELIM_THM; IN_INTER; IN_UNIV;
              IN_IMAGE] THEN
  ASM_CASES_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(z:(A->complex)->complex) IN
    cartesian_product (complex_embeddings (k:A ring)) (\emb. (:complex))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
    SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `t:num->real` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL BOREL_IN_INFINITE_ADELE_BOX_UNIF_LEMMA) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
    MAP_EVERY EXISTS_TAC
     [`m:num`; `RESTRICTION {i:num | i < n} (t:num->real)`] THEN
    ASM_SIMP_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM;
      IN_REAL_INTERVAL] THEN
    MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
    MAP_EVERY EXISTS_TAC
     [`complex_embeddings (k:A ring)`;
      `(\emb. (:complex)):(A->complex)->complex->bool`] THEN
    ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION; VSUM_EQ];
    DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `x:num->real`
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `x:num->real` THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_CARTESIAN_PRODUCT]) THEN
    REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN ASM_SMT_TAC[REAL_LT_INV;
      RESTRICTION]]);;

let BOREL_IN_INFINITE_ADELE_BOX_CONT_LEMMA = prove
 (`!(k:A ring) (w:num->A) n.
        continuous_map
         (product_topology {i | i < n} (\i. euclideanreal),
          product_topology (complex_embeddings k) (\emb. euclidean))
         (\t. RESTRICTION (complex_embeddings k)
                (\e. vsum {i | i < n} (\i. Cx(t i) * e(w i))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL];
    ALL_TAC] THEN
  X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VSUM THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_VECTOR_MUL THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN;
    CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

let BOREL_IN_INFINITE_ADELE_BOX =
  prove
   (`!(k:A ring) (w:num->A).
          borel_in (infinite_adele_topology k) (infinite_adele_box k w)`,
    REPEAT GEN_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`; `w:num->A`;
      `extension_degree (subfield_generated k {},k:A ring) I`]
     BOREL_IN_INFINITE_ADELE_BOX_BOXEQ_LEMMA) THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SPEC_TAC(`extension_degree (subfield_generated k {},k:A ring) I`,
             `n:num`) THEN
    GEN_TAC THEN REWRITE_TAC[infinite_adele_topology] THEN
    GEN_REWRITE_TAC RAND_CONV [INTER_COMM] THEN
    MATCH_MP_TAC BOREL_IN_INTER_SUBTOPOLOGY THEN
    MATCH_MP_TAC FSIGMA_IMP_BOREL_IN THEN
    MATCH_MP_TAC FSIGMA_IN_UNIONS_IMAGE_COMPACT_IN THEN
    ASM_SMT_TAC[BOREL_IN_INFINITE_ADELE_BOX_CONT_LEMMA;
      HAUSDORFF_SPACE_PRODUCT_TOPOLOGY; HAUSDORFF_SPACE_EUCLIDEAN;
      COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL]);;

let BOREL_IN_ADELIC_BOX = prove
 (`!(k:A ring) w.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) w
        ==> borel_in (adele_topology k) (adelic_box k w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `adelic_box (k:A ring) w =
    {x | x IN topspace(adele_topology k) /\
         FST x IN infinite_adele_box k w} INTER
    {x | x IN topspace(adele_topology k) /\
         SND x IN integral_finite_adeles(ring_of_integers k)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[adelic_box] THEN ASM_SMT_TAC[TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  ASM_SMT_TAC[BOREL_IN_INTER; BOREL_IN_CONTINUOUS_MAP_PREIMAGE;
    BOREL_IN_INFINITE_ADELE_BOX; adele_topology; CONTINUOUS_MAP_FST;
    CONTINUOUS_MAP_SND; OPEN_IMP_BOREL_IN; OPEN_IN_INTEGRAL_FINITE_ADELES;
    DEDEKIND_RING_OF_INTEGERS]);;

let INFINITE_ADELE_BOX_INTEGER_TRANSLATE =
  prove
   (`!(k:A ring) (w:num->A) a.
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w
                       /\
          a IN ring_carrier(infinite_adele_ring k)
          ==> ?s. s IN ring_carrier(ring_of_integers k) /\
                  ring_sub (infinite_adele_ring k) a (infinite_adele_map k s) IN
                  infinite_adele_box k w`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[free_basis; RING_OF_INTEGERS_SUBSET];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`;
                   `a:(A->complex)->complex`] INFINITE_ADELE_REAL_COORDINATES)
                     THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num->real` STRIP_ASSUME_TAC o EXISTENCE) THEN
    EXISTS_TAC
     `ring_sum k {j | j < n}
       (\j. ring_mul k (ring_of_int k (int_of_real(floor((t:num->real) j))))
                       ((w:num->A) j))` THEN
    SUBGOAL_THEN
     `ring_sum k {j | j < n}
       (\j. ring_mul k (ring_of_int k (int_of_real(floor((t:num->real) j))))
                       ((w:num->A) j)) IN
      ring_carrier(ring_of_integers k)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC INFINITE_ADELE_BOX_INTEGER_TRANSLATE_SUMOK_LEMMA THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUB; RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
       RING_HOMOMORPHISM_IN_CARRIER; RING_OF_INTEGERS_SUBSET];
      ALL_TAC] THEN
    EXISTS_TAC `\j. (t:num->real) j - floor(t j)` THEN BETA_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FLOOR];
      ALL_TAC] THEN
    X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING_SUB; infinite_adele_map; RESTRICTION;
      COMPLEX_EMBEDDINGS_INTEGER_COMBINATION; REAL_OF_INT_OF_REAL; FLOOR;
      GSYM VSUM_SUB; FINITE_NUMSEG_LT] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[CX_SUB] THEN CONV_TAC COMPLEX_RING);;

let ADELIC_BOX_UNIQUE_TRANSLATE_COORDEQ_LEMMA = prove
 (`!(k:A ring) n (w:num->A) z (s:num->real) (t:num->real).
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        z IN ring_carrier(infinite_adele_ring k) /\
        (!e. e IN complex_embeddings k
             ==> z e = vsum {i | i < n} (\i. Cx(s i) * e(w i))) /\
        (!e. e IN complex_embeddings k
             ==> z e = vsum {i | i < n} (\i. Cx(t i) * e(w i)))
        ==> !i. i < n ==> s i = t i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL INFINITE_ADELE_REAL_COORDINATES)
                   THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\i. if i < n then (s:num->real) i else &0`;
    `\i. if i < n then (t:num->real) i else &0`] o CONJUNCT2) THEN
  ASM_SMT_TAC[VSUM_EQ]);;

let ADELIC_BOX_UNIQUE_TRANSLATE_OKZERO_LEMMA = prove
 (`!(k:A ring) n (w:num->A) d (t:num->real).
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w /\
        d IN ring_carrier(ring_of_integers k) /\
        (!i. i < n ==> abs(t i) < &1) /\
        (!e. e IN complex_embeddings k
             ==> e d = vsum {i | i < n} (\i. Cx(t i) * e(w i)))
        ==> d = ring_0 k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. j < n ==> (w:num->A) j IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `d:A` o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [free_basis]) THEN
  ASM_REWRITE_TAC[INTEGER_RING; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` MP_TAC) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC
   [RING_OF_INTEGERS; MATCH_MP RING_OF_INTEGERS_FREE_BASIS_SUM th]) THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings k
        ==> e(d:A) = vsum {i | i < n}
             (\i. Cx(real_of_int((c:num->int) i)) * e((w:num->A) i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_EMBEDDINGS_INTEGER_COMBINATION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `n:num`; `w:num->A`;
                 `infinite_adele_map k (d:A)`; `t:num->real`;
                 `\i. real_of_int((c:num->int) i)`]
                   ADELIC_BOX_UNIQUE_TRANSLATE_COORDEQ_LEMMA) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(SIMP_TAC[infinite_adele_map; RESTRICTION] THEN
        FIRST_ASSUM ACCEPT_TAC THEN NO_TAC) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
      RING_HOMOMORPHISM_IN_CARRIER; RING_OF_INTEGERS_SUBSET];
    DISCH_TAC] THEN
  ASM_SMT_TAC[RING_SUM_EQ_0; RING_OF_INT_0; RING_MUL_LZERO]);;

let ADELIC_BOX_UNIQUE_TRANSLATE_NEGADD_LEMMA = prove
 (`!(r:A ring) (r':B ring) (f:A->B) p q a.
        ring_homomorphism(r,r') f /\
        p IN ring_carrier r /\ q IN ring_carrier r /\ a IN ring_carrier r'
        ==> ring_add r' (f(ring_neg r (ring_add r p q))) a =
            ring_sub r' (ring_sub r' a (f p)) (f q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_NEG) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_ADD) THEN
  ASM_SIMP_TAC[RING_ADD] THEN
  RING_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let ADELIC_BOX_UNIQUE_TRANSLATE_SUBADD_LEMMA = prove
 (`!(r:A ring) (r':B ring) (f:A->B) y1 y2 a.
        ring_homomorphism(r,r') f /\
        y1 IN ring_carrier r /\ y2 IN ring_carrier r /\ a IN ring_carrier r'
        ==> ring_sub r' (ring_add r' (f y1) a) (ring_add r' (f y2) a) =
            f(ring_sub r y1 y2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_SIMP_TAC[] THEN
  RING_TAC THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]);;

let ADELIC_BOX_UNIQUE_TRANSLATE_EXIST_LEMMA = prove
 (`!(k:A ring) (w:num->A) x.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) w
                     /\
        x IN ring_carrier(adele_ring k)
        ==> ?y. y IN ring_carrier k /\
                ring_add (adele_ring k) (adele_map k y) x IN adelic_box k w`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `w:num->A`; `a1:(A->complex)->complex`; `a2:finite_adele`] THEN
  REWRITE_TAC[adele_ring; adelic_box; adele_map; PROD_RING; IN_CROSS;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `a2:finite_adele`] FINITE_ADELE_APPROXIMATION) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `w:num->A`;
    `ring_sub (infinite_adele_ring k) a1 (infinite_adele_map k (x0:A))`]
   INFINITE_ADELE_BOX_INTEGER_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ring_neg k (ring_add k x0 s):A` THEN
  ASM_SMT_TAC[ADELIC_BOX_UNIQUE_TRANSLATE_NEGADD_LEMMA; RING_NEG; RING_ADD;
    IN_SUBRING_SUB; INTEGRAL_FINITE_ADELES_SUBRING;
      RING_HOMOMORPHISM_IN_CARRIER; FINITE_ADELE_MAP_INTEGRAL; IMAGE_I;
        RING_OF_INTEGERS_SUBSET; RING_HOMOMORPHISM_FINITE_ADELE_MAP;
          RING_OF_INTEGERS_FRACTION_FIELD]);;

let ADELIC_BOX_UNIQUE_TRANSLATE_UNIQUE_LEMMA = prove
 (`!(k:A ring) (w:num->A) x y1 y2.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                   (extension_degree (subfield_generated k {},k) I) w
                     /\
        x IN ring_carrier(adele_ring k) /\
        y1 IN ring_carrier k /\ y2 IN ring_carrier k /\
        ring_add (adele_ring k) (adele_map k y1) x IN adelic_box k w /\
        ring_add (adele_ring k) (adele_map k y2) x IN adelic_box k w
        ==> y1 = y2`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`k:A ring`; `w:num->A`; `a1:(A->complex)->complex`; `a2:finite_adele`;
    `y1:A`; `y2:A`] THEN
  REWRITE_TAC[adele_ring; adelic_box; adele_map; PROD_RING; IN_CROSS;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `finite_adele_map (ring_of_integers k,k) I (ring_sub k y1 y2:A) IN
    integral_finite_adeles (ring_of_integers k)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `finite_adele_ring(ring_of_integers(k:A
     ring))`;
                   `finite_adele_map(ring_of_integers k,k) (I:A->A)`;
                   `y1:A`; `y2:A`; `a2:finite_adele`]
                  ADELIC_BOX_UNIQUE_TRANSLATE_SUBADD_LEMMA) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[IN_SUBRING_SUB; INTEGRAL_FINITE_ADELES_SUBRING];
    ASM_SIMP_TAC[FINITE_ADELE_MAP_INTEGRAL; RING_SUB; IMAGE_I] THEN
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `!e. e IN complex_embeddings k
        ==> e(ring_sub k y1 y2:A) =
            ring_add (infinite_adele_ring k) (infinite_adele_map k y1) a1 e -
            ring_add (infinite_adele_ring k) (infinite_adele_map k y2) a1 e`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `infinite_adele_ring(k:A ring)`;
                   `infinite_adele_map(k:A ring)`; `y1:A`; `y2:A`;
                   `a1:(A->complex)->complex`]
                     ADELIC_BOX_UNIQUE_TRANSLATE_SUBADD_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o C AP_THM `e:A->complex`) THEN
    ASM_SIMP_TAC[INFINITE_ADELE_RING_SUB; RESTRICTION; infinite_adele_map];
    ALL_TAC] THEN
  UNDISCH_TAC
   `ring_add (infinite_adele_ring k) (infinite_adele_map k y2) a1 IN
    infinite_adele_box k (w:num->A)` THEN
  UNDISCH_TAC
   `ring_add (infinite_adele_ring k) (infinite_adele_map k y1) a1 IN
    infinite_adele_box k (w:num->A)` THEN
  REWRITE_TAC[infinite_adele_box; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t1:num->real` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `t2:num->real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `extension_degree (subfield_generated k {},k) (I:A->A)`;
    `w:num->A`; `ring_sub k y1 y2:A`; `\i. (t1:num->real) i - t2 i`]
   ADELIC_BOX_UNIQUE_TRANSLATE_OKZERO_LEMMA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      X_GEN_TAC `e:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[CX_SUB; COMPLEX_SUB_RDISTRIB; VSUM_SUB; FINITE_NUMSEG_LT]];
    ASM_SIMP_TAC[RING_SUB_EQ_0]]);;

let ADELIC_BOX_UNIQUE_TRANSLATE =
  prove
   (`!(k:A ring) w x.
          number_field k /\
          free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                     (extension_degree (subfield_generated k {},k) I) w
                       /\
          x IN ring_carrier(adele_ring k)
          ==> ?!y. y IN ring_carrier k /\
                   ring_add (adele_ring k) (adele_map k y) x IN adelic_box k w`,
    ASM_SMT_TAC[ADELIC_BOX_UNIQUE_TRANSLATE_EXIST_LEMMA;
      ADELIC_BOX_UNIQUE_TRANSLATE_UNIQUE_LEMMA]);;

let FUNDAMENTAL_DOMAIN_RING_ADD_UNIQUE_TRANSLATE_SHIFT_LEMMA = prove
 (`!(R:B ring) z w s1 s2.
        z IN ring_carrier R /\ w IN ring_carrier R /\
        s1 IN ring_carrier R /\ s2 IN ring_carrier R /\
        ring_add R z s1 = ring_add R w s2
        ==> ring_add R (ring_sub R w z) s2 = s1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`R:B ring`; `z:B`; `ring_add R (ring_sub R w z) (s2:B)`;
                 `s1:B`] RING_ADD_LCANCEL) THEN
  ASM_SIMP_TAC[RING_ADD; RING_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[RING_RULE
   `!(R:B ring) z w s2.
        z IN ring_carrier R /\ w IN ring_carrier R /\ s2 IN ring_carrier R
        ==> ring_add R z (ring_add R (ring_sub R w z) s2) =
            ring_add R w s2`]);;

let FUNDAMENTAL_DOMAIN_RING_ADD_UNIQUE_TRANSLATE =
  prove
   (`!(R:B ring) (h:B->bool) (m:B measure_space) (s:B->bool).
          measure_carrier m = ring_carrier R /\ s IN measure_sets m /\
          s SUBSET ring_carrier R /\ h SUBSET ring_carrier R /\
          (!z w. z IN h /\ w IN h ==> ring_sub R w z IN h) /\
          (!x. x IN ring_carrier R ==> ?z. z IN h /\ ring_add R z x IN s) /\
          (!x y1 y2. x IN ring_carrier R /\ y1 IN h /\ y2 IN h /\
                     ring_add R y1 x IN s /\ ring_add R y2 x IN s
                     ==> y1 = y2)
          ==> fundamental_domain h (ring_add R) m s`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[fundamental_domain] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[measure_ae; MEASURE_NULL_EMPTY];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[MEASURE_NULL_EMPTY]
     `!(m:B measure_space) t. t = {} ==> measure_null m t`) THEN
    ASM_SMT_TAC[IN_IMAGE;
      FUNDAMENTAL_DOMAIN_RING_ADD_UNIQUE_TRANSLATE_SHIFT_LEMMA;
        RING_SUB_EQ_0]);;
