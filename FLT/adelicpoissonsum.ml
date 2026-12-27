(* ========================================================================= *)
(* Poisson summation for adelic pure tensors on a number field k.            *)
(* ADELIC_PURE_TENSOR_POISSON_SUMMATION: for a Haar measure m on the adeles  *)
(* of k normalized by m(adelic box of a Z-basis w) = 1, an adelic additive   *)
(* character psi whose infinite part is x |-> e(trace of the mixed embedding *)
(* of x), e(t) = cexp(2 pi i t), and an adelic pure tensor f (a mixed        *)
(* Schwartz function times a Schwartz-Bruhat function of the finite adeles), *)
(* the sums over k of f and of its Fourier transform (integrand              *)
(* psi(-(v * x)) * f v) are both summable and equal.                         *)
(* Proof: the finite factor is a finite sum of indicators of cosets q + dO^; *)
(* for each coset the lattice Poisson summation of FLT/latticepoisson.ml     *)
(* and the codifferent of FLT/adelicdual.ml give the identity, which is      *)
(* then summed. The helper lemmas stand before the theorem; a lemma that     *)
(* restates a local lemma of another file says so in a comment.              *)
(* ========================================================================= *)
(* Pruned for this repository: 50 of the 84 theorems of this file are kept.  *)

needs "Multivariate/cauchy.ml";;
needs "FLT/latticepoisson.ml";;
needs "FLT/adelicdual.ml";;

(* Copy of ADELIC_FOURIER_PURE_TENSOR_AFP_VSCALE of *)
(* FLT/adelicinversion.ml. *)
let MEASURE_INTEGRAL_SCALED = prove
 (`!(m:B measure_space) m' a (f:B->real^N).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m f /\ measure_measurable m' f
     ==> (measure_integrable m' f <=> measure_integrable m f) /\
         measure_integral m' f = a % measure_integral m f`,
  MATCH_ACCEPT_TAC ADELIC_FOURIER_PURE_TENSOR_AFP_VSCALE);;

let MEASURE_INTEGRABLE_NORM_REAL_INTEGRABLE = prove
 (`!m (f:A->real^N).
     measure_integrable m f ==> measure_real_integrable m (\x. norm(f x))`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRABLE_NORM);;

let RADON_MEASURE_CONTINUOUS_MAP_MEASURABLE = prove
 (`!(top:A topology) m (q:A->real^N).
     radon_measure top m /\ continuous_map (top,euclidean) q
     ==> measure_measurable m q`,
  ASM_SIMP_TAC[radon_measure; measure_measurable; OPEN_IMP_BOREL_IN;
    OPEN_IN_CONTINUOUS_MAP_PREIMAGE; OPEN_IN]);;

(* Copy of ADELIC_FOURIER_PURE_TENSOR_AFP_CCOMP of *)
(* FLT/adelicinversion.ml. *)
let CONTINUOUS_MAP_COMPOSE_LAMBDA = prove
 (`!(top:A topology) (top':B topology) (f:A->B) (p:B->complex).
     continuous_map (top,top') f /\ continuous_map (top',euclidean) p
     ==> continuous_map (top,euclidean) (\x. p(f x))`,
  ASM_SMT_TAC[o_DEF; CONTINUOUS_MAP_COMPOSE]);;

(* Copy of ADELIC_BOX_HAAR_MEASURE_NORMALIZED_ADB_BOUND of *)
(* FLT/adelicpoisson.ml. *)
let INFINITE_ADELE_BOX_EMBEDDING_BOUND = prove
 (`!(k:A ring) (w:num->A) (z:(A->complex)->complex) (g:A->complex).
     z IN infinite_adele_box k w /\ g IN complex_embeddings k
     ==> norm(z g) <=
         sum {i | i < extension_degree (subfield_generated k {},k) I}
             (\i. norm(g(w i)))`,
  MATCH_ACCEPT_TAC ADELIC_BOX_HAAR_MEASURE_NORMALIZED_ADB_BOUND);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_INF_BOX_FINITE = prove
 (`!(k:A ring) (w:num->A) mi.
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi
     ==> infinite_adele_box k w IN measure_finite mi`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
  EXISTS_TAC
   `{z | z IN ring_carrier(infinite_adele_ring (k:A ring)) /\ !g. g IN
     complex_embeddings k ==> norm(z g) <= sum (complex_embeddings k) (\g. sum
     {i | i < extension_degree (subfield_generated k {},k) I} (\i. norm(g (w
     i))))}` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BOREL_IN_INFINITE_ADELE_BOX];
    ASM_SIMP_TAC[COMPACT_IN_INFINITE_ADELE_BOX];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `(z:(A->complex)->complex) IN infinite_adele_box k w` THEN
    SIMP_TAC[infinite_adele_box; IN_ELIM_THM];
    ALL_TAC] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum {i | i < extension_degree (subfield_generated
    (k:A ring) {},k) I} (\i. norm((g:A->complex)(w i)))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[INFINITE_ADELE_BOX_EMBEDDING_BOUND];
    MP_TAC(ISPECL
     [`{g:A->complex}`; `complex_embeddings (k:A ring)`;
      `\g:A->complex. sum {i | i < extension_degree (subfield_generated (k:A
        ring) {},k) I} (\i. norm(g(w i)))`] SUM_SUBSET_SIMPLE) THEN
    ASM_SIMP_TAC[SUM_SING; FINITE_COMPLEX_EMBEDDINGS; SING_SUBSET;
                 SUM_POS_LE; NORM_POS_LE]]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_BOX_CONSTANT = prove
 (`!(k:A ring) (w:num->A) m mi nu c.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     (!s. s IN measure_sets (prod_measure mi nu) /\ s IN measure_sets m
          ==> measure_value m s = c * measure_value (prod_measure mi nu) s) /\
     measure_value m (adelic_box k w) = &1
     ==> c * measure_value mi (infinite_adele_box k w) *
         measure_value nu (integral_finite_adeles(ring_of_integers k)) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `adelic_box (k:A ring) w =
                infinite_adele_box k w CROSS
                integral_finite_adeles(ring_of_integers k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; adelic_box; IN_ELIM_THM;
                IN_CROSS; adele_ring; PROD_RING; infinite_adele_box] THEN
    ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of];
    ALL_TAC] THEN
  ASM_SMT_TAC[BOREL_IN_ADELIC_BOX; PROD_MEASURE_RECTANGLE;
    ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_INF_BOX_FINITE; haar_measure;
    radon_measure; COMPACT_IN_INTEGRAL_FINITE_ADELES; DEDEKIND_RING_OF_INTEGERS;
    RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; MEASURE_FINITE_IMP_SETS]);;

let HAAR_MEASURE_MIXED_SPACE_PUSHFORWARD = prove
 (`!(k:A ring) mi.
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi
     ==> haar_measure (ring_additive_group(mixed_space_ring k))
                      (mixed_space_topology k)
           (pushforward_measure (mixed_space_map k)
                                (ring_carrier(mixed_space_ring k)) mi)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM) THEN
  ASM_SMT_TAC[RING_ADDITIVE_GROUP; HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM;
    ring_isomorphism; group_isomorphism; ring_isomorphisms; group_isomorphisms;
    GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_NFU = prove
 (`!(m:A measure_space) (a:B->A->bool) (k:B->bool).
     FINITE k /\ (!i. i IN k ==> measure_null m (a i))
     ==> measure_null m (UNIONS (IMAGE a k))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT; MEASURE_NULL_EMPTY] THEN
  ASM_SMT_TAC[MEASURE_NULL_UNION]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_NULL_INTER_UNIONS =
  prove
   (`!(m:A measure_space) (a:B->A->bool) (k:B->bool).
       FINITE k /\ (!i. i IN k ==> a i IN measure_finite m) /\
       (!i j. i IN k /\ j IN k /\ ~(i = j) ==> measure_null m (a i INTER a j))
       ==> UNIONS (IMAGE a k) IN measure_finite m /\
           measure_value m (UNIONS (IMAGE a k)) =
           sum k (\i. measure_value m (a i))`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT; MEASURE_FINITE_EMPTY;
                MEASURE_VALUE_EMPTY; SUM_CLAUSES] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `s:B->bool`] THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN ASSUME_TAC(CONJUNCT1 th))
        THEN
    REWRITE_TAC[FORALL_IN_INSERT; IN_INSERT] THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `measure_null m ((a:B->A->bool) x INTER UNIONS (IMAGE a s))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `(a:B->A->bool) x INTER UNIONS (IMAGE a s) =
        UNIONS (IMAGE (\j. a x INTER a j) s)`
      SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[ADELIC_PURE_TENSOR_POISSON_SUMMATION_NFU];
      ALL_TAC] THEN
    ASM_SMT_TAC[MEASURE_FINITE_UNION; MEASURE_VALUE_UNION; measure_null;
      SUM_CLAUSES]);;

let MIXED_SPACE_FIELD_EMBEDDING = prove
 (`!(k:A ring).
     number_field k
     ==> ring_homomorphism(k,mixed_space_ring k)
           (\a. mixed_space_map k (infinite_adele_map k a)) /\
         (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
                mixed_space_map k (infinite_adele_map k x) =
                mixed_space_map k (infinite_adele_map k y)
                ==> x = y)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\a. mixed_space_map (k:A ring) (infinite_adele_map k a)) =
      mixed_space_map k o infinite_adele_map k`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
      RING_HOMOMORPHISM_MIXED_SPACE_MAP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_INFINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `k:A ring` MIXED_SPACE_MAP_INVERSE) THEN
  DISCH_THEN(X_CHOOSE_THEN `G:mixed_space_point->(A->complex)->complex`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `infinite_adele_map (k:A ring) x IN ring_carrier(infinite_adele_ring k) /\
    infinite_adele_map k y IN ring_carrier(infinite_adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SIMP_TAC[];
    ASM_MESON_TAC[]]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_COSET_INDEX = prove
 (`!(k:A ring) (d:A) (e:num->A->bool) (rep:num->A) (N:num).
     number_field k /\
     (!i j. i IN 1..N /\ j IN 1..N /\ e i = e j ==> i = j) /\
     ring_carrier(quotient_ring (ring_of_integers k)
                   (ideal_generated (ring_of_integers k) {d})) =
     IMAGE e (1..N) /\
     (!i. i IN 1..N
          ==> rep i IN ring_carrier(ring_of_integers k) /\
              ring_coset (ring_of_integers k)
                (ideal_generated (ring_of_integers k) {d}) (rep i) = e i)
     ==> !z. z IN IMAGE (\a. mixed_space_map k (infinite_adele_map k a))
                        (ring_carrier(ring_of_integers k))
             ==> ?!i. i IN 1..N /\
                      ring_add (mixed_space_ring k)
                       (ring_neg (mixed_space_ring k)
                         (mixed_space_map k (infinite_adele_map k (rep i)))) z
                      IN IMAGE (\a. mixed_space_map k (infinite_adele_map k
                          a))
                               (ideal_generated (ring_of_integers k) {d})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `J = ideal_generated (ring_of_integers k) {d:A}` THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(J:A->bool) SUBSET ring_carrier k` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. i IN 1..N ==> (ring_add (mixed_space_ring k) (ring_neg (mixed_space_ring
     k) (mixed_space_map k (infinite_adele_map k ((rep:num->A) i))))
     (mixed_space_map k (infinite_adele_map k b)) IN IMAGE (\a. mixed_space_map
     k (infinite_adele_map k a)) J <=> ring_coset (ring_of_integers k) J b = e
     i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_SIMP_TAC[RING_COSET_EQ; RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[ring_sub; RING_ADD_SYM; RING_NEG; ring_homomorphism; IN_IMAGE;
      RING_SUB; RING_OF_INTEGERS_SUBSET; MIXED_SPACE_FIELD_EMBEDDING];
    ALL_TAC] THEN
  REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_coset (ring_of_integers k) J (b:A) IN IMAGE e (1..N)`
    MP_TAC THENL
     [UNDISCH_TAC `ring_carrier (quotient_ring (ring_of_integers k) J) =
                   IMAGE (e:num->A->bool) (1..N)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
      EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
      ASM_SMT_TAC[IN_IMAGE]];
    ASM_SMT_TAC[]]);;

(* Copy of LATTICE_POISSON_MIXED_HAAR_FACTS of FLT/latticepoisson.ml. *)
let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_MIXED_HAAR_FACTS = prove
 (`!(k:A ring) (mu:mixed_space_point measure_space).
     haar_measure (ring_additive_group (mixed_space_ring (k:A ring)))
         (mixed_space_topology k) mu
     ==> measure_carrier mu = ring_carrier (mixed_space_ring (k:A ring)) /\
         (!s. borel_in (mixed_space_topology k) s ==> s IN measure_sets mu) /\
         group_action (ring_additive_group (mixed_space_ring (k:A ring)))
             (measure_carrier mu) (ring_add (mixed_space_ring (k:A ring))) /\
         (!z. z IN group_carrier(ring_additive_group (mixed_space_ring (k:A
             ring)))
              ==> pushforward_measure (ring_add (mixed_space_ring (k:A ring))
                  z) (measure_carrier mu) mu =
                  mu) /\
         left_invariant_measure (ring_additive_group (mixed_space_ring (k:A
             ring))) mu`,
  ASM_SMT_TAC[haar_measure; radon_measure; left_invariant_measure;
    RING_ADDITIVE_GROUP; GROUP_ACTION_GROUP_TRANSLATION]);;

(* Copy of FINITE_ADELE_PRINCIPAL_COSET_MEASURE_PCM_REP of *)
(* FLT/adelicpoisson.ml. *)
let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_REP = prove
 (`!(r:A ring) (j:A->bool) (X:A->bool).
     ring_ideal r j /\ X IN ring_carrier(quotient_ring r j)
     ==> (@x. x IN ring_carrier r /\ ring_coset r j x = X) IN ring_carrier r
         /\
         ring_coset r j (@x. x IN ring_carrier r /\ ring_coset r j x = X) =
             X`,
  REPEAT GEN_TAC THEN SIMP_TAC[QUOTIENT_RING_CARRIER; IMP_CONJ] THEN
  ASM_SMT_TAC[]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_LATTICE_INDEX_DOMAIN = prove
 (`!(k:A ring) (mu:mixed_space_point measure_space)
     (D:mixed_space_point->bool) (d:A).
     number_field k /\
     haar_measure (ring_additive_group(mixed_space_ring k))
                  (mixed_space_topology k) mu /\
     fundamental_domain
       (IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))
              (ring_carrier(ring_of_integers k)))
       (ring_add(mixed_space_ring k)) mu D /\
     D IN measure_finite mu /\
     d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k)
     ==> ?D'. fundamental_domain
                (IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k
                    a))
                       (ideal_generated (ring_of_integers k) {d}))
                (ring_add(mixed_space_ring k)) mu D' /\
              D' IN measure_finite mu /\
              measure_value mu D' =
              &(ideal_norm (ring_of_integers k)
                 (ideal_generated (ring_of_integers k) {d})) *
              measure_value mu D`,
REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[RING_ADDITIVE_GROUP] o
    MATCH_MP ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_MIXED_HAAR_FACTS) THEN
  MP_TAC(SPEC `k:A ring` MIXED_SPACE_FIELD_EMBEDDING)
    THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `J = ideal_generated (ring_of_integers k) {d:A}` THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (J:A->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN `(J:A->bool) SUBSET ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_IDEAL_IMP_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (ring_of_integers k) (J:A->bool)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_FINITE_QUOTIENT; IDEAL_GENERATED_INC];
    ALL_TAC] THEN
  ABBREV_TAC
   `N = CARD(ring_carrier(quotient_ring (ring_of_integers k) (J:A->bool)))`
       THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FINITE_INDEX_NUMSEG]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `rep = \i. @x. x IN ring_carrier(ring_of_integers k) /\
                  ring_coset (ring_of_integers k) J x = (e:num->A->bool) i`
                      THEN
  SUBGOAL_THEN
   `!i. i IN 1..N ==> (rep:num->A) i IN ring_carrier(ring_of_integers k) /\
     ring_coset (ring_of_integers k) J (rep i) = e i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "rep" THEN
    MATCH_MP_TAC ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_REP THEN
      ASM_SMT_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_COSET_INDEX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_THEN
   `!i j. i IN 1..N /\ j IN 1..N /\ (e:num->A->bool) i = e j ==> i = j`
   (fun einj -> UNDISCH_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
          mixed_space_map (k:A ring) (infinite_adele_map k x) =
          mixed_space_map k (infinite_adele_map k y)
          ==> x = y`
   (fun sinj ->
SUBGOAL_THEN
   `!S. ring_ideal (ring_of_integers k) S
        ==> IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a)) S
            subgroup_of ring_additive_group(mixed_space_ring k)`
  ASSUME_TAC THENL
   [X_GEN_TAC `S:A->bool` THEN REWRITE_TAC[ring_ideal; RING_OF_INTEGERS] THEN
    STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_additive_group(k:A ring)` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP] THEN
    REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`ring_additive_group(mixed_space_ring(k:A ring))`;
    `ring_add(mixed_space_ring(k:A ring))`;
    `mu:mixed_space_point measure_space`;
    `IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))
           (ring_carrier(ring_of_integers k))`;
    `IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a)) J`;
    `D:mixed_space_point->bool`; `1..N`;
    `\i. mixed_space_map k (infinite_adele_map k ((rep:num->A) i))`]
   FUNDAMENTAL_DOMAIN_IUNION_INV_SMUL)) THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_CARRIER; COUNTABLE_IMAGE;
      COUNTABLE_RING_OF_INTEGERS; IN_IMAGE];
    ALL_TAC] THEN
DISCH_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier(mixed_space_ring k)
        ==> IMAGE (ring_add (mixed_space_ring k) a)
              (D:mixed_space_point->bool)
            IN measure_finite mu /\
            measure_value mu (IMAGE (ring_add (mixed_space_ring k) a) D) =
            measure_value mu D`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE; LEFT_COSET_AS_IMAGE;
     RING_ADDITIVE_GROUP; fundamental_domain; MEASURE_SETS_SUBSET_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier k
        ==> mixed_space_map (k:A ring) (infinite_adele_map k x) IN
            ring_carrier(mixed_space_ring k)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (k,mixed_space_ring k)
                  (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))`
                      THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN 1..N ==> (rep:num->A) i IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC] THEN
SUBGOAL_THEN
   `!x. x IN IMAGE (\a. mixed_space_map (k:A ring) (infinite_adele_map k a))
     (ring_carrier(ring_of_integers k)) ==> ring_neg (mixed_space_ring k) x IN
     IMAGE (\a. mixed_space_map k (infinite_adele_map k a))
     (ring_carrier(ring_of_integers k))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_CARRIER; subgroup_of; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN 1..N /\ j IN 1..N /\ ~(i = j) ==> measure_null mu (IMAGE
     (ring_add (mixed_space_ring k) (ring_neg (mixed_space_ring k)
     (mixed_space_map (k:A ring) (infinite_adele_map k (rep i))))) D INTER IMAGE
     (ring_add (mixed_space_ring k) (ring_neg (mixed_space_ring k)
     (mixed_space_map k (infinite_adele_map k (rep j))))) D)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC
     `fundamental_domain (IMAGE (\a. mixed_space_map (k:A ring)
       (infinite_adele_map k a)) (ring_carrier(ring_of_integers k)))
       (ring_add(mixed_space_ring k)) mu D` THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [fundamental_domain]) THEN
    SUBGOAL_THEN
     `!i. i IN 1..N ==> mixed_space_map (k:A ring) (infinite_adele_map k (rep
       i)) IN IMAGE (\a. mixed_space_map k (infinite_adele_map k a))
       (ring_carrier(ring_of_integers k))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(rep:num->A) i = rep j` ASSUME_TAC THENL
     [MATCH_MP_TAC sinj THEN
      ASM_SMT_TAC[RING_NEG_NEG];
      ALL_TAC] THEN
    UNDISCH_TAC `~(i:num = j)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC einj THEN
    ASM_SMT_TAC[];
    ALL_TAC])) THEN
EXISTS_TAC
   `UNIONS {IMAGE (ring_add (mixed_space_ring k) (ring_neg (mixed_space_ring k)
     (mixed_space_map (k:A ring) (infinite_adele_map k (rep i))))) D | i IN
     1..N}` THEN
  ASM_REWRITE_TAC[SIMPLE_IMAGE] THEN
  MP_TAC(ISPECL [`mu:mixed_space_point measure_space`;
    `\i. IMAGE (ring_add (mixed_space_ring k) (ring_neg (mixed_space_ring k)
      (mixed_space_map k (infinite_adele_map k ((rep:num->A) i))))) D`;
    `1..N`] ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_NULL_INTER_UNIONS) THEN
  REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[RING_NEG];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `sum (1..N) (\i. measure_value mu (D:mixed_space_point->bool))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; RING_NEG];
    ASM_SMT_TAC[SUM_CONST_NUMSEG; ideal_norm]]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_IBOX_UNIQUE = prove
 (`!(k:A ring) (w:num->A) u a1 a2.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                (extension_degree (subfield_generated k {},k) I) w /\
     u IN ring_carrier(infinite_adele_ring k) /\
     a1 IN ring_carrier(ring_of_integers k) /\
     a2 IN ring_carrier(ring_of_integers k) /\
     ring_add (infinite_adele_ring k) (infinite_adele_map k a1) u IN
     infinite_adele_box k w /\
     ring_add (infinite_adele_ring k) (infinite_adele_map k a2) u IN
     infinite_adele_box k w
     ==> a1 = a2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
    `(u:(A->complex)->complex),
     ring_0(finite_adele_ring(ring_of_integers (k:A ring)))`]
    ADELIC_BOX_UNIQUE_TRANSLATE) THEN
  ASM_REWRITE_TAC[EXISTS_UNIQUE_THM] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!a:A. a IN ring_carrier(ring_of_integers k) /\ ring_add (infinite_adele_ring
     k) (infinite_adele_map k a) u IN infinite_adele_box k w ==> a IN
     ring_carrier k /\ ring_add (adele_ring k) (adele_map k a) (u ,
     ring_0(finite_adele_ring(ring_of_integers k))) IN adelic_box k w`
   (fun th -> ASM_MESON_TAC[th]) THEN
  X_GEN_TAC `a:A` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPEC_ALL RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
                  FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `a:A` o CONJUNCT1 o CONJUNCT1) THEN
  ASM_SIMP_TAC[adele_ring; adelic_box; adele_map; PROD_RING; IN_CROSS;
    IN_ELIM_THM; RING_ADD_RZERO; RING_ADD; FINITE_ADELE_MAP_INTEGRAL;
    RING_OF_INTEGERS_FRACTION_FIELD; IMAGE_I]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_DO_DOMAIN = prove
 (`!(k:A ring) (w:num->A) mi.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
                (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi
     ==> fundamental_domain
          (IMAGE (\a. mixed_space_map k (infinite_adele_map k a))
                 (ring_carrier(ring_of_integers k)))
          (ring_add(mixed_space_ring k))
          (pushforward_measure (mixed_space_map k)
                               (ring_carrier(mixed_space_ring k)) mi)
          (IMAGE (mixed_space_map k) (infinite_adele_box k w)) /\
         IMAGE (mixed_space_map k) (infinite_adele_box k w) IN
         measure_finite (pushforward_measure (mixed_space_map k)
                               (ring_carrier(mixed_space_ring k)) mi) /\
         measure_value (pushforward_measure (mixed_space_map k)
                               (ring_carrier(mixed_space_ring k)) mi)
           (IMAGE (mixed_space_map k) (infinite_adele_box k w)) =
         measure_value mi (infinite_adele_box k w)`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier mi = ring_carrier(infinite_adele_ring (k:A
      ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure;
     TOPSPACE_INFINITE_ADELE_MIXED_SPACE];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ring_carrier(infinite_adele_ring (k:A ring))
                    ==> mixed_space_map k x IN ring_carrier(mixed_space_ring
                        k)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL MIXED_SPACE_MAP_INVERSE) THEN
  DISCH_THEN(X_CHOOSE_THEN `G:mixed_space_point->(A->complex)->complex`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `infinite_adele_box (k:A ring) w SUBSET
      ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [SIMP_TAC[infinite_adele_box; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN ring_carrier(infinite_adele_ring (k:A ring)) /\
    mixed_space_map k x IN IMAGE (mixed_space_map k) (infinite_adele_box k w)} =
    infinite_adele_box k w`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mixed_space_map (k:A ring)`;
                 `ring_carrier(mixed_space_ring (k:A ring))`;
                 `mi:((A->complex)->complex)measure_space`]
                     PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `IMAGE (mixed_space_map (k:A ring)) (infinite_adele_box k w)
      SUBSET
                ring_carrier(mixed_space_ring k)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM SET_TAC[]; ALL_TAC]) THEN
  (REPEAT CONJ_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_SMT_TAC[ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_INF_BOX_FINITE];
    ASM_REWRITE_TAC[]]) THEN
  (MATCH_MP_TAC FUNDAMENTAL_DOMAIN_RING_ADD_UNIQUE_TRANSLATE THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  ASM_SIMP_TAC[BOREL_IN_INFINITE_ADELE_BOX] THEN
  MP_TAC(SPEC_ALL MIXED_SPACE_FIELD_EMBEDDING)
    THEN ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    STRIP_TAC) THEN
  (CONJ_TAC THENL [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET]; ALL_TAC]
      THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE;
      RING_HOMOMORPHISM_SUB; MIXED_SPACE_FIELD_EMBEDDING;
      RING_OF_INTEGERS_SUBSET; RING_SUB; RING_OF_INTEGERS];
    ALL_TAC]) THEN
  (CONJ_TAC THENL
   [X_GEN_TAC `x:mixed_space_point` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(G:mixed_space_point->(A->complex)->complex) x IN
       ring_carrier(infinite_adele_ring k) /\ mixed_space_map k (G x) = x`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
      `(G:mixed_space_point->(A->complex)->complex) x`]
      INFINITE_ADELE_BOX_INTEGER_TRANSLATE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `s:A` STRIP_ASSUME_TAC)
        THEN
    EXISTS_TAC `mixed_space_map k (infinite_adele_map k (ring_neg k (s:A)))`
        THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE; RING_NEG; RING_OF_INTEGERS];
      ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `ring_sub (infinite_adele_ring k)
      ((G:mixed_space_point->(A->complex)->complex) x)
      (infinite_adele_map k s)` THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[ring_sub; RING_NEG; RING_ADD_SYM; RING_OF_INTEGERS_SUBSET];
    ALL_TAC]) THEN
  (REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:mixed_space_point` THEN DISCH_TAC THEN
  X_GEN_TAC `a1:A` THEN DISCH_TAC THEN X_GEN_TAC `a2:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(G:mixed_space_point->(A->complex)->complex) x IN
     ring_carrier(infinite_adele_ring k) /\ mixed_space_map k (G x) = x`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier(ring_of_integers k) /\ b IN infinite_adele_box k w
     /\ ring_add (mixed_space_ring k) (mixed_space_map k (infinite_adele_map k
     a)) x = mixed_space_map k b ==> ring_add (infinite_adele_ring k)
     (infinite_adele_map k a)
     ((G:mixed_space_point->(A->complex) ->complex) x) IN
     infinite_adele_box k w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[RING_ADD; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `b2:(A->complex)->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `a1:A = a2` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_IBOX_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `w:num->A`;
    `(G:mixed_space_point->(A->complex)->complex) x`]
        THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SMT_TAC[]));;

let INFINITE_ADELE_TRACE_SUM_MIXED_SPACE = prove
 (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> sum (complex_embeddings k) (\g. Re(z g)) =
         sum (real_infinite_places k) (\v. FST(mixed_space_map k z) v) +
         sum (complex_infinite_places k)
             (\v. &2 * Re(SND(mixed_space_map k z) v))`,
  MATCH_ACCEPT_TAC ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_TR_SUM);;

let ADELIC_CHARACTER_INFINITE_MIXED_PAIRING = prove
 (`!(k:A ring) psi u w.
     number_field k /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              = cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     u IN ring_carrier(infinite_adele_ring k) /\
     w IN ring_carrier(infinite_adele_ring k)
     ==> psi(ring_neg (infinite_adele_ring k)
               (ring_mul (infinite_adele_ring k) u w),
             ring_0 (finite_adele_ring (ring_of_integers k))) =
         cexp(--(Cx(&2 * pi) * ii *
           Cx(sum (real_infinite_places k)
                (\v. FST (mixed_space_map k u) v *
                     FST (mixed_space_map k w) v) +
              sum (complex_infinite_places k)
                (\v. &2 * Re(SND (mixed_space_map k u) v *
                             SND (mixed_space_map k w) v)))))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_neg (infinite_adele_ring k)
     (ring_mul (infinite_adele_ring k) u w):(A->complex)->complex`]
     INFINITE_ADELE_TRACE_SUM_MIXED_SPACE) THEN
  ASM_SIMP_TAC[RING_NEG; RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_RNEG; GSYM CX_NEG] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_NEG_ADD; GSYM SUM_NEG] THEN
  BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  (SUBGOAL_THEN `infinite_place_embedding (k:A ring) v IN complex_embeddings
    k`
   ASSUME_TAC THENL
    [ASM_SMT_TAC[INFINITE_PLACE_EMBEDDING;
                   REAL_COMPLEX_INFINITE_PLACES_SUBSET];
     ALL_TAC] THEN
   ASM_SIMP_TAC[mixed_space_map; INFINITE_ADELE_RING; RESTRICTION])
  THENL
   [SUBGOAL_THEN `infinite_place_embedding (k:A ring) v IN real_embeddings k`
    MP_TAC THENL [ASM_SMT_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cnj((u:(A->complex)->complex) (infinite_place_embedding k v)) =
       u(infinite_place_embedding k v) /\ cnj(w (infinite_place_embedding k v))
       = w(infinite_place_embedding k v)`
    MP_TAC THENL
     [UNDISCH_TAC `u IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      UNDISCH_TAC `w IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_EQ; cnj; complex_mul; complex_neg; RE; IM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `Im((u:(A->complex)->complex) (infinite_place_embedding k v)) = &0`
    SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    REWRITE_TAC[complex_neg; RE] THEN REAL_ARITH_TAC]);;

let INFINITE_ADELE_FOURIER_MIXED_PUSHFORWARD = prove
 (`!(k:A ring) psi mi g u.
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              = cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     u IN ring_carrier(infinite_adele_ring k)
     ==> measure_integral mi
          (\v. psi(ring_neg (infinite_adele_ring k)
                     (ring_mul (infinite_adele_ring k) v u),
                   ring_0 (finite_adele_ring (ring_of_integers k))) *
               g(mixed_space_map k v)) =
         measure_integral
          (pushforward_measure (mixed_space_map k)
                               (ring_carrier(mixed_space_ring k)) mi)
          (\z. cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum (real_infinite_places k)
                      (\v. FST z v * FST (mixed_space_map k u) v) +
                    sum (complex_infinite_places k)
                      (\v. &2 * Re(SND z v * SND (mixed_space_map k u) v)))))
               * g z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier mi = ring_carrier(infinite_adele_ring (k:A
    ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure;
     TOPSPACE_INFINITE_ADELE_MIXED_SPACE];
    ALL_TAC] THEN
  W(fun (_,w) -> MP_TAC(ISPECL [`mixed_space_map (k:A ring)`;
                 `ring_carrier(mixed_space_ring (k:A ring))`;
                 `mi:((A->complex)->complex)measure_space`; rand(rhs w)]
         MEASURE_INTEGRAL_PUSHFORWARD)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_INTEGRAL_EQ_ON; o_THM;
    ADELIC_CHARACTER_INFINITE_MIXED_PAIRING]);;

let MIXED_SPACE_SUP_NORM_BOUNDS = prove
 (`!(k:A ring) (y:mixed_space_point).
     number_field k
     ==> &0 <= sup({abs(FST y v) | v IN real_infinite_places k} UNION
                   {norm(SND y w) | w IN complex_infinite_places k}) /\
         (!v. v IN real_infinite_places k
              ==> abs(FST y v) <= sup({abs(FST y v) | v IN
                real_infinite_places k} UNION
                                      {norm(SND y w) | w IN
                                        complex_infinite_places k})) /\
         (!w. w IN complex_infinite_places k
              ==> norm(SND y w) <= sup({abs(FST y v) | v IN
                real_infinite_places k} UNION
                                       {norm(SND y w) | w IN
                                         complex_infinite_places k}))`,
  MATCH_ACCEPT_TAC
   ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_SUPF);;

let MIXED_SCHWARTZ_CONTINUOUS = prove
 (`!(k:A ring) (g:mixed_space_point->complex).
     number_field k /\ mixed_schwartz k g
     ==> continuous_map (mixed_space_topology k,euclidean) g`,
  MATCH_ACCEPT_TAC ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_MIXED_CONTINUOUS);;

let MIXED_SCHWARTZ_SUP_DECAY = prove
 (`!(k:A ring) (g:mixed_space_point->complex) n.
     number_field k /\ mixed_schwartz k g
     ==> ?C. !y. y IN topspace(mixed_space_topology k)
                 ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k}
                   UNION
                               {norm(SND y w) | w IN complex_infinite_places
                                 k}))
                     pow n * norm(g y) <= C`,
  MATCH_ACCEPT_TAC ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE_AP_MIXED_SUP_DECAY);;

let MIXED_SCHWARTZ_CONTINUOUS_MAP_INTEGRABLE =
  prove
 (`!(k:A ring) mu g.
   number_field k /\
   haar_measure (ring_additive_group(mixed_space_ring k))
                (mixed_space_topology k) mu /\
   mixed_schwartz k g
   ==> continuous_map (mixed_space_topology k,euclidean) g /\
       measure_integrable mu g`,
  ASM_SMT_TAC[MIXED_SPACE_RING_SHAPE; MIXED_SPACE_TOPOLOGY_SHAPE;
    MIXED_SCHWARTZ_SHAPE; NUMBER_FIELD_MIXED_SHAPE;
    MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE]);;

let MIXED_SCHWARTZ_INFINITE_ADELE_INTEGRABLE = prove
 (`!(k:A ring) mi (g:mixed_space_point->complex).
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     mixed_schwartz k g
     ==> continuous_map (infinite_adele_topology k,euclidean)
                        (\u. g(mixed_space_map k u)) /\
         measure_integrable mi (\u. g(mixed_space_map k u))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\u. (g:mixed_space_point->complex)
                       (mixed_space_map k u)) = g o mixed_space_map k`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
                 `pushforward_measure (mixed_space_map (k:A ring))
                    (ring_carrier(mixed_space_ring k)) mi`;
                 `g:mixed_space_point->complex`]
         MIXED_SCHWARTZ_CONTINUOUS_MAP_INTEGRABLE)
           THEN
  ASM_SIMP_TAC[HAAR_MEASURE_MIXED_SPACE_PUSHFORWARD] THEN STRIP_TAC
    THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_MIXED_SPACE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier mi = ring_carrier(infinite_adele_ring (k:A
    ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure;
     TOPSPACE_INFINITE_ADELE_MIXED_SPACE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mixed_space_map (k:A ring)`;
                 `ring_carrier(mixed_space_ring (k:A ring))`;
                 `mi:((A->complex)->complex)measure_space`;
                 `g:mixed_space_point->complex`]
         MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_FT_PUSH = prove
 (`!(k:A ring) psi mi g u.
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              = cexp(Cx(&2 * pi) * ii *
                     Cx(algebra_trace(real_ring,mixed_space_ring k)
                        (\a. RESTRICTION (real_infinite_places k) (\v. a),
                             RESTRICTION (complex_infinite_places k)
                                         (\v. Cx a))
                        (mixed_space_map k z)))) /\
     u IN ring_carrier(infinite_adele_ring k)
     ==> measure_integral mi
          (\v. psi(ring_neg (infinite_adele_ring k)
                     (ring_mul (infinite_adele_ring k) v u),
                   ring_0 (finite_adele_ring (ring_of_integers k))) *
               g(mixed_space_map k v)) =
         measure_integral
          (pushforward_measure (mixed_space_map k)
                               (ring_carrier(mixed_space_ring k)) mi)
          (\z. cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum (real_infinite_places k)
                      (\v. FST z v * FST (mixed_space_map k u) v) +
                    sum (complex_infinite_places k)
                      (\v. &2 * Re(SND z v * SND (mixed_space_map k u) v)))))
               * g z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC
    INFINITE_ADELE_FOURIER_MIXED_PUSHFORWARD THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `z:(A->complex)->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:(A->complex)->complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INFINITE_ADELE_TRACE_SUM_MIXED_SPACE] THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
    MIXED_SPACE_ALGEBRA_TRACE]);;

let FAMILY_SUM_COMPLEX_INDICATOR = prove
 (`!(s:A->bool) P (f:A->complex).
     (family_summable s (\x. f x * (if P x then Cx(&1) else Cx(&0))) <=>
      family_summable {x | x IN s /\ P x} f) /\
     family_sum s (\x. f x * (if P x then Cx(&1) else Cx(&0))) =
     family_sum {x | x IN s /\ P x} f`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(BETA_RULE(ISPECL
   [`s:A->bool`; `{x:A | x IN s /\ P x}`;
    `\x:A. f x * (if P x then Cx(&1) else Cx(&0))`] th)))
   [FAMILY_SUM_SUPERSET; FAMILY_SUMMABLE_SUPERSET] THEN
  ASM_SMT_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO;
    FAMILY_SUMMABLE_IFF; FAMILY_SUM_EQ; COMPLEX_MUL_RID]);;

let FAMILY_SUM_INDICATOR_REINDEX =
  prove
 (`!(s:A->bool) (t:B->bool) (e:B->A) (G:A->complex) (H:B->complex)
    (P:A->bool).
     (!x. x IN s ==> (P x <=> ?a. a IN t /\ x = e a)) /\
     (!a. a IN t ==> e a IN s /\ G(e a) = H a) /\
     (!a b. a IN t /\ b IN t /\ e a = e b ==> a = b)
     ==> (family_summable s (\x. G x * (if P x then Cx(&1) else Cx(&0))) <=>
          family_summable t H) /\
         family_sum s (\x. G x * (if P x then Cx(&1) else Cx(&0))) =
             family_sum t H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `FF = \x:A. G x * (if P x then Cx(&1) else Cx(&0))` THEN
  MP_TAC(ISPECL [`s:A->bool`; `IMAGE (e:B->A) t`; `FF:A->complex`]
    FAMILY_SUM_SUPERSET) THEN
  MP_TAC(ISPECL [`s:A->bool`; `IMAGE (e:B->A) t`; `FF:A->complex`]
    FAMILY_SUMMABLE_SUPERSET) THEN
  ASM_SMT_TAC[FAMILY_SUM_REINDEX; FAMILY_SUMMABLE_REINDEX; FAMILY_SUMMABLE_EQ;
    FAMILY_SUM_EQ; IN_IMAGE; COMPLEX_VEC_0; COMPLEX_MUL_RZERO; o_THM;
      COMPLEX_MUL_RID]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_COSET_LHS = prove
 (`!(k:A ring) (g:mixed_space_point->complex) (d:A)
    (q:A).
     number_field k /\ d IN ring_carrier(ring_of_integers k) /\
     ~(d = ring_0(ring_of_integers k)) /\ q IN ring_carrier k
     ==> (family_summable (ring_carrier k)
           (\a. g(mixed_space_map k (infinite_adele_map k a)) *
                (if finite_adele_map (ring_of_integers k,k) I a IN
                    IMAGE (\z. ring_add (finite_adele_ring (ring_of_integers
                        k))
                                (finite_adele_map (ring_of_integers k,k) I q)
                                (ring_mul (finite_adele_ring
                                            (ring_of_integers k))
                                  (finite_adele_map (ring_of_integers k,k) I
                                      d)
                                  z))
                          (integral_finite_adeles (ring_of_integers k))
                 then Cx(&1) else Cx(&0))) <=>
          family_summable (ideal_generated (ring_of_integers k) {d})
           (\a. g(ring_add (mixed_space_ring k)
                   (mixed_space_map k (infinite_adele_map k q))
                   (mixed_space_map k (infinite_adele_map k a))))) /\
         family_sum (ring_carrier k)
           (\a. g(mixed_space_map k (infinite_adele_map k a)) *
                (if finite_adele_map (ring_of_integers k,k) I a IN
                    IMAGE (\z. ring_add (finite_adele_ring (ring_of_integers
                        k))
                                (finite_adele_map (ring_of_integers k,k) I q)
                                (ring_mul (finite_adele_ring
                                            (ring_of_integers k))
                                  (finite_adele_map (ring_of_integers k,k) I
                                      d)
                                  z))
                          (integral_finite_adeles (ring_of_integers k))
                 then Cx(&1) else Cx(&0))) =
         family_sum (ideal_generated (ring_of_integers k) {d})
           (\a. g(ring_add (mixed_space_ring k)
                   (mixed_space_map k (infinite_adele_map k q))
                   (mixed_space_map k (infinite_adele_map k a))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                 `q:A`; `d:A`] FINITE_ADELE_MAP_IN_INTEGRAL_COSET) THEN
  ASM_SIMP_TAC[I_THM; RING_OF_INTEGERS_FRACTION_FIELD] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:A. x IN ideal_generated (ring_of_integers k) {d} <=>
          ?a. a IN ring_carrier(ring_of_integers k) /\ x = ring_mul k d a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING; IN_ELIM_THM; ring_divides;
                 RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[RING_MUL; RING_OF_INTEGERS];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP MIXED_SPACE_FIELD_EMBEDDING)
  THEN
  MATCH_MP_TAC FAMILY_SUM_INDICATOR_REINDEX
    THEN
  EXISTS_TAC `\a:A. ring_add k q a` THEN ASM_SMT_TAC[RING_ADD;
    RING_HOMOMORPHISM_ADD; RING_ADD_LCANCEL; RING_MUL;
      RING_OF_INTEGERS_SUBSET]);;

let ADELE_MAP_IN_CARRIERS = prove
 (`!(k:A ring) (x:A).
     number_field k /\ x IN ring_carrier k
     ==> infinite_adele_map k x IN ring_carrier(infinite_adele_ring k) /\
         finite_adele_map (ring_of_integers k,k) I x IN
         ring_carrier(finite_adele_ring(ring_of_integers k)) /\
         adele_map k x IN ring_carrier(adele_ring k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
    RING_OF_INTEGERS_FRACTION_FIELD] THEN
  ASM_SMT_TAC[adele_map; adele_ring; PROD_RING; IN_CROSS]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_COSET_FINITE_FT = prove
 (`!(k:A ring)
    (psi:adele->complex)
    (nu:(finite_adele)measure_space)
    (d:A) (q:A) (xi:A).
     number_field k /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     adelic_additive_character k psi /\
     (!x. x IN ring_carrier(infinite_adele_ring k)
          ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(algebra_trace(real_ring,mixed_space_ring k)
                       (\a. RESTRICTION (real_infinite_places k) (\v. a),
                            RESTRICTION (complex_infinite_places k)
                                        (\v. Cx a))
                       (mixed_space_map k x)))) /\
     d IN ring_carrier(ring_of_integers k) /\ q IN ring_carrier k /\
     xi IN ring_carrier k
     ==> measure_integral nu
          (\v. psi(ring_0 (infinite_adele_ring k),
                   ring_neg (finite_adele_ring(ring_of_integers k))
                     (ring_mul (finite_adele_ring(ring_of_integers k)) v
                        (finite_adele_map (ring_of_integers k,k) I xi))) *
               (if v IN IMAGE (\z. ring_add
                         (finite_adele_ring(ring_of_integers k))
                         (finite_adele_map (ring_of_integers k,k) I q)
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                            (finite_adele_map (ring_of_integers k,k) I d) z))
                        (integral_finite_adeles(ring_of_integers k))
                then Cx(&1) else Cx(&0))) =
         psi(ring_0 (infinite_adele_ring k),
             ring_neg (finite_adele_ring(ring_of_integers k))
               (ring_mul (finite_adele_ring(ring_of_integers k))
                  (finite_adele_map (ring_of_integers k,k) I q)
                  (finite_adele_map (ring_of_integers k,k) I xi))) *
         Cx(measure_value nu
             (IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                          (finite_adele_map (ring_of_integers k,k) I q)
                          (ring_mul (finite_adele_ring(ring_of_integers k))
                             (finite_adele_map (ring_of_integers k,k) I d) z))
                    (integral_finite_adeles(ring_of_integers k)))) *
         (if ring_mul k d xi IN
             number_field_codifferent (subfield_generated k {},k) I
          then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o GSYM o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  MP_TAC(ISPECL
   [`k:A ring`; `nu:(finite_adele)measure_space`;
    `\v:finite_adele. (psi:adele->complex) (ring_0(infinite_adele_ring k),v)`;
    `q:A`; `d:A`; `finite_adele_map (ring_of_integers k,k) I (xi:A)`]
   FINITE_ADELE_FOURIER_INDICATOR_PRINCIPAL_COSET) THEN
  ASM_SIMP_TAC[ADELE_MAP_IN_CARRIERS; RING_MUL;
               ADELIC_CHARACTER_FINITE_PART_CODIFFERENT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [adelic_additive_character]) THEN
  REWRITE_TAC[adele_ring; PROD_RING; FORALL_PAIR_THM; IN_CROSS] THEN
  ASM_SMT_TAC[RING_0; RING_ADD_LZERO; RING_OF_INTEGERS_SUBSET]);;

(* Copy of LATTICE_POISSON_TRACE_MUL of FLT/latticepoisson.ml. *)
let ADELIC_PURE_TENSOR_POISSON_SUMMATION_IAM_L50_TRACE_MUL = prove
 (`!(k:A ring) p q.
     number_field k /\
     p IN ring_carrier(mixed_space_ring k) /\
     q IN ring_carrier(mixed_space_ring k)
     ==> algebra_trace(real_ring,mixed_space_ring k)
          (\a. RESTRICTION (real_infinite_places k) (\v. a),
               RESTRICTION (complex_infinite_places k) (\v. Cx a))
          (ring_mul (mixed_space_ring k) p q) =
         sum (real_infinite_places k) (\v. FST p v * FST q v) +
         sum (complex_infinite_places k)
             (\v. &2 * Re(SND p v * SND q v))`,
  ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE; RING_MUL; FORALL_PAIR_THM;
    mixed_space_ring; PROD_RING; PRODUCT_RING; RESTRICTION;
    REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES]);;

let ADELIC_CHARACTER_FINITE_NEG_PRINCIPAL = prove
 (`!(k:A ring) psi y.
     number_field k /\ adelic_additive_character k psi /\ y IN ring_carrier k
     ==> psi(ring_0 (infinite_adele_ring k),
             ring_neg (finite_adele_ring(ring_of_integers k))
               (finite_adele_map (ring_of_integers k,k) I y)) =
         psi(infinite_adele_map k y,
             ring_0 (finite_adele_ring(ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [adelic_additive_character]) THEN
  REWRITE_TAC[adele_ring; adele_map; PROD_RING; FORALL_PAIR_THM; IN_CROSS] THEN
  ASM_SMT_TAC[RING_0; RING_NEG; RING_ADD_RZERO; RING_ADD_LZERO;
    RING_ADD_LNEG; ADELE_MAP_IN_CARRIERS]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_COSET_CHAR = prove
 (`!(k:A ring)
    (psi:adele->complex)
    (q:A) (xi:A).
     number_field k /\ adelic_additive_character k psi /\
     (!x. x IN ring_carrier(infinite_adele_ring k)
          ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(algebra_trace(real_ring,mixed_space_ring k)
                       (\a. RESTRICTION (real_infinite_places k) (\v. a),
                            RESTRICTION (complex_infinite_places k)
                                        (\v. Cx a))
                       (mixed_space_map k x)))) /\
     q IN ring_carrier k /\ xi IN ring_carrier k
     ==> psi(ring_0 (infinite_adele_ring k),
             ring_neg (finite_adele_ring(ring_of_integers k))
               (ring_mul (finite_adele_ring(ring_of_integers k))
                  (finite_adele_map (ring_of_integers k,k) I q)
                  (finite_adele_map (ring_of_integers k,k) I xi))) =
         cexp(Cx(&2 * pi) * ii *
              Cx(sum (real_infinite_places k)
                   (\v. FST (mixed_space_map k (infinite_adele_map k q)) v *
                        FST (mixed_space_map k (infinite_adele_map k xi)) v) +
                 sum (complex_infinite_places k)
                   (\v. &2 *
                        Re(SND (mixed_space_map k (infinite_adele_map k q)) v
                            *
                           SND (mixed_space_map k (infinite_adele_map k xi))
                               v))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD] THEN
  DISCH_THEN(ASSUME_TAC o GSYM o MATCH_MP RING_HOMOMORPHISM_MUL) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP MIXED_SPACE_FIELD_EMBEDDING) THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_MUL th)) THEN
    ASSUME_TAC(CONJUNCT1(REWRITE_RULE
     [ring_homomorphism; SUBSET; FORALL_IN_IMAGE] th))) THEN
  ASM_SIMP_TAC[ADELIC_CHARACTER_FINITE_NEG_PRINCIPAL; ADELE_MAP_IN_CARRIERS;
               RING_MUL;
               ADELIC_PURE_TENSOR_POISSON_SUMMATION_IAM_L50_TRACE_MUL]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_DUAL_CODIFF = prove
 (`!(k:A ring) (d:A).
     number_field k /\ d IN ring_carrier(ring_of_integers k)
     ==> {x | x IN ring_carrier k /\
              !y. y IN ideal_generated (ring_of_integers k) {d}
                  ==> ?n. algebra_trace (subfield_generated k {},k) I
                            (ring_mul k x y) = ring_of_int k n} =
         {x | x IN ring_carrier k /\
              ring_mul k d x IN
              number_field_codifferent (subfield_generated k {},k) I}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `k:A ring` RING_OF_INTEGERS_SUBSET) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[IDEAL_GENERATED_SING; number_field_codifferent; IN_ELIM_THM;
               RING_OF_INTEGERS_PRIME_SUBFIELD_CARRIER; IN_UNIV; ring_divides;
               RING_OF_INTEGERS] THEN
  ASM_SMT_TAC[RING_MUL_ASSOC; RING_MUL_SYM; RING_MUL; RING_OF_INTEGERS]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_PRINCIPAL_FRACTIONAL = prove
 (`!(k:A ring) (d:A).
     number_field k /\ d IN ring_carrier(ring_of_integers k) /\
     ~(d = ring_0 k)
     ==> fractional_ideal (ring_of_integers k,k) I
           (ideal_generated (ring_of_integers k) {d})`,
  ASM_SMT_TAC[RING_IDEAL_IMP_FRACTIONAL_IDEAL; IMAGE_I;
    RING_IDEAL_IDEAL_GENERATED; RING_OF_INTEGERS_FRACTION_FIELD;
    IDEAL_GENERATED_INC; IN_SING; NOT_IN_EMPTY; SING_SUBSET; EMPTY_SUBSET;
    RING_OF_INTEGERS]);;

let SCHWARTZ_BRUHAT_CLOPEN_INDICATOR = prove
 (`!(top:A topology) s.
     open_in top s /\ closed_in top s /\ compact_in top s
     ==> schwartz_bruhat top (\v. if v IN s then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
  REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:complex->bool` THEN
    SUBGOAL_THEN
     `{x:A | x IN topspace top /\ (if x IN s then Cx(&1) else Cx(&0)) IN u} =
      (if Cx(&1) IN u then s else {}) UNION
      (if Cx(&0) IN u then topspace top DIFF s else {})`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      MATCH_MP_TAC OPEN_IN_UNION THEN CONJ_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[OPEN_IN_EMPTY; OPEN_IN_DIFF; OPEN_IN_TOPSPACE]];
    SUBGOAL_THEN
     `{x:A | x IN topspace top /\
             ~((if x IN s then Cx(&1) else Cx(&0)) = Cx(&0))} = s`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[CX_INJ];
      ASM_SIMP_TAC[CLOSURE_OF_CLOSED_IN]]]);;

let SCHWARTZ_BRUHAT_COSET_INDICATOR = prove
 (`!(k:A ring) (q:A) (d:A).
     number_field k /\ q IN ring_carrier k /\
     d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k)
     ==> schwartz_bruhat (finite_adele_topology(ring_of_integers k))
          (\v. if v IN IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers
              k))
                     (finite_adele_map (ring_of_integers k,k) I q)
                     (ring_mul (finite_adele_ring(ring_of_integers k))
                        (finite_adele_map (ring_of_integers k,k) I d) z))
                     (integral_finite_adeles(ring_of_integers k))
               then Cx(&1) else Cx(&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SCHWARTZ_BRUHAT_CLOPEN_INDICATOR THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`; `q:A`;
                 `d:A`] OPEN_CLOSED_COMPACT_IN_INTEGRAL_COSET) THEN
  ASM_SIMP_TAC[I_THM; RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
               RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_COSET_POISSON = prove
 (`!(k:A ring) (w:num->A) m mi nu psi
    (g:mixed_space_point->complex) (d:A) (q:A).
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     measure_value m (adelic_box k w) = &1 /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     haar_measure
         (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     adelic_additive_character k psi /\
     (!x. x IN ring_carrier(infinite_adele_ring k)
          ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(algebra_trace(real_ring,mixed_space_ring k)
                       (\a. RESTRICTION (real_infinite_places k) (\v. a),
                            RESTRICTION (complex_infinite_places k)
                                        (\v. Cx a))
                       (mixed_space_map k x)))) /\
     mixed_schwartz k g /\ d IN ring_carrier(ring_of_integers k) /\
     ~(d = ring_0 k) /\
     q IN ring_carrier k
     ==> family_summable (ring_carrier k)
           (\a. g(mixed_space_map k (infinite_adele_map k a)) *
              (if finite_adele_map (ring_of_integers k,k) I a IN
                  IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                 (finite_adele_map (ring_of_integers k,k) I q)
                 (ring_mul (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I d) z))
                (integral_finite_adeles(ring_of_integers k))
               then Cx(&1) else Cx(&0))) /\
         family_summable (ring_carrier k)
           (\xi. measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k xi))) *
                    (g(mixed_space_map k (FST v)) *
                     (if SND v IN
                         IMAGE (\z. ring_add
                             (finite_adele_ring(ring_of_integers k))
                 (finite_adele_map (ring_of_integers k,k) I q)
                 (ring_mul (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I d) z))
                (integral_finite_adeles(ring_of_integers k))
                      then Cx(&1) else Cx(&0))))) /\
         family_sum (ring_carrier k)
           (\a. g(mixed_space_map k (infinite_adele_map k a)) *
              (if finite_adele_map (ring_of_integers k,k) I a IN
                  IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                 (finite_adele_map (ring_of_integers k,k) I q)
                 (ring_mul (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I d) z))
                (integral_finite_adeles(ring_of_integers k))
               then Cx(&1) else Cx(&0))) =
         family_sum (ring_carrier k)
           (\xi. measure_integral m
               (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k xi))) *
                    (g(mixed_space_map k (FST v)) *
                     (if SND v IN
                         IMAGE (\z. ring_add
                             (finite_adele_ring(ring_of_integers k))
                 (finite_adele_map (ring_of_integers k,k) I q)
                 (ring_mul (finite_adele_ring(ring_of_integers k))
                   (finite_adele_map (ring_of_integers k,k) I d) z))
                (integral_finite_adeles(ring_of_integers k))
                      then Cx(&1) else Cx(&0)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADELIC_FOURIER_PURE_TENSOR_SCALED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ft")))) THEN
  SUBGOAL_THEN
   `!xi. xi IN ring_carrier k
         ==> measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v (adele_map k xi))) *
                   (g(mixed_space_map k (FST v)) *
                    (if SND v IN
                        IMAGE (\z. ring_add
                           (finite_adele_ring(ring_of_integers k))
                           (finite_adele_map (ring_of_integers k,k) I q)
                           (ring_mul (finite_adele_ring(ring_of_integers k))
                             (finite_adele_map (ring_of_integers k,k) I d) z))
                         (integral_finite_adeles(ring_of_integers k))
                     then Cx(&1) else Cx(&0)))) =
             (Cx(c * measure_value nu
                   (IMAGE (\z. ring_add
                      (finite_adele_ring(ring_of_integers k))
                      (finite_adele_map (ring_of_integers k,k) I q)
                      (ring_mul (finite_adele_ring(ring_of_integers k))
                        (finite_adele_map (ring_of_integers k,k) I d) z))
                    (integral_finite_adeles(ring_of_integers k)))) *
              measure_integral
               (pushforward_measure (mixed_space_map k)
                  (ring_carrier(mixed_space_ring k)) mi)
               (\z. cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum (real_infinite_places k)
                           (\v. FST z v *
                                FST(mixed_space_map k
                                    (infinite_adele_map k xi)) v) +
                         sum (complex_infinite_places k)
                           (\v. &2 * Re(SND z v *
                                SND(mixed_space_map k
                                    (infinite_adele_map k xi)) v))))) *
                    g z) *
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (real_infinite_places k)
                        (\v. FST(mixed_space_map k (infinite_adele_map k
                            q)) v *
                             FST(mixed_space_map k (infinite_adele_map k
                                 xi)) v) +
                      sum (complex_infinite_places k)
                        (\v. &2 * Re(SND(mixed_space_map k
                            (infinite_adele_map (k:A ring) q)) v *
                             SND(mixed_space_map k (infinite_adele_map k
                                 xi)) v))))) *
             (if ring_mul k d xi IN
                 number_field_codifferent (subfield_generated k {},k) I
              then Cx(&1) else Cx(&0))`
  (LABEL_TAC "ftq") THENL
   [X_GEN_TAC `xi:A` THEN DISCH_TAC THEN
    REMOVE_THEN "ft" (MP_TAC o SPECL [`psi:adele->complex`;
      `\u. (g:mixed_space_point->complex) (mixed_space_map k u)`;
      `\v. if v IN IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k))
                       (finite_adele_map (ring_of_integers k,k) I q)
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                          (finite_adele_map (ring_of_integers k,k) I d) z))
                       (integral_finite_adeles(ring_of_integers (k:A ring)))
           then Cx(&1) else Cx(&0)`;
      `adele_map k (xi:A)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MIXED_SCHWARTZ_INFINITE_ADELE_INTEGRABLE;
        SCHWARTZ_BRUHAT_COSET_INDICATOR; ADELE_MAP_IN_CARRIERS]; ALL_TAC] THEN
    BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[adele_map] THEN
    ASM_SIMP_TAC[ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_FT_PUSH;
      ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_COSET_FINITE_FT;
                 ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_COSET_CHAR;
                   ADELE_MAP_IN_CARRIERS] THEN
    SUBGOAL_THEN
     `!(a:complex) b e n i. a * b * e * n * i = ((a * n) * b * e) * i`
     (fun th -> REWRITE_TAC[th; CX_MUL]) THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_BOX_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "bc") THEN
  MP_TAC(SPEC_ALL HAAR_MEASURE_MIXED_SPACE_PUSHFORWARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `pushforward_measure (mixed_space_map k)
      (ring_carrier(mixed_space_ring k))
      (mi:((A->real^2)->real^2)measure_space)`;
     `IMAGE (mixed_space_map k) (infinite_adele_box k (w:num->A))`; `d:A`]
     ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_LATTICE_INDEX_DOMAIN) THEN
  ASM_SIMP_TAC[ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_DO_DOMAIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:mixed_space_point->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `mixed_space_map k (infinite_adele_map k (q:A)) IN
                ring_carrier(mixed_space_ring k)` ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[ADELE_MAP_IN_CARRIERS]; ALL_TAC] THEN
  MP_TAC(SPECL [`k:A ring`; `pushforward_measure (mixed_space_map k)
      (ring_carrier(mixed_space_ring k))
      (mi:((A->real^2)->real^2)measure_space)`; `g:mixed_space_point->complex`;
     `ideal_generated (ring_of_integers k) {d:A}`; `D:mixed_space_point->bool`;
     `mixed_space_map k (infinite_adele_map k (q:A))`]
     MIXED_SPACE_LATTICE_POISSON) THEN
  ASM_SIMP_TAC[ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_PRINCIPAL_FRACTIONAL;
               ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_DUAL_CODIFF] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `nu:finite_adele measure_space`; `d:A`; `q:A`]
     FINITE_ADELE_PRINCIPAL_COSET_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "pc") THEN
  ASM_SIMP_TAC[ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_COSET_LHS;
    RING_OF_INTEGERS] THEN
  USE_THEN "ftq" (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUM_EQ th;
                                       MATCH_MP FAMILY_SUMMABLE_IFF th]) THEN
  ASM_SIMP_TAC[FAMILY_SUM_COMPLEX_INDICATOR; FAMILY_SUM_COMPLEX_LMUL;
               FAMILY_SUMMABLE_COMPLEX_LMUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC(REAL_FIELD `!x m. &0 < m /\ x * m = &1 ==> inv m = x`) THEN
  ASM_SMT_TAC[]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_MIEQ = prove
 (`!m (f:B->complex) g.
     (!x. x IN measure_carrier m ==> f x = g x)
     ==> measure_integral m f = measure_integral m g`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let MEASURE_INTEGRAL_COMPLEX_MUL_VSUM = prove
 (`!(m:A measure_space) (s:B->bool) (c:B->complex) p hh h.
     FINITE s /\
     (!q. q IN s ==> measure_integrable m (\v. p v * hh q v)) /\
     (!x. x IN measure_carrier m ==> h x = vsum s (\q. c q * hh q x))
     ==> measure_integral m (\v. p v * h v) =
         vsum s (\q. c q * measure_integral m (\v. p v * hh q v))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum s (\q. measure_integral (m:A measure_space)
                 (\v. (c:B->complex) q * p v * hh q v))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`m:A measure_space`; `\q (v:A). (c:B->complex) q * p v * hh q v`;
    `s:B->bool`] MEASURE_INTEGRAL_VSUM)) THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC ADELIC_PURE_TENSOR_POISSON_SUMMATION_MIEQ THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  CONV_TAC COMPLEX_RING);;

let FAMILY_SUM_VSUM_COMPLEX_LMUL = prove
 (`!(t:A->bool) (s:B->bool) (c:B->complex) ff f.
     FINITE s /\ (!q. q IN s ==> family_summable t (ff q)) /\
     (!a. a IN t ==> f a = vsum s (\q. c q * ff q a))
     ==> family_summable t f /\
         family_sum t f = vsum s (\q. c q * family_sum t (ff q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUM_EQ th;
                          MATCH_MP FAMILY_SUMMABLE_IFF th]))) THEN
  ASM_SIMP_TAC[FAMILY_SUMMABLE_COMPLEX_LMUL; ETA_AX; FAMILY_SUM_VSUM;
    FAMILY_SUMMABLE_VSUM; FAMILY_SUM_COMPLEX_LMUL]);;

let FAMILY_SUM_EQ_VSUM_TERMWISE = prove
 (`!(t:A->bool) (u:B->bool) ff gg.
     (!q. q IN u
          ==> family_summable t (ff q) /\ family_summable t (gg q) /\
              family_sum t (ff q) = family_sum t (gg q))
     ==> !s (c:B->complex) f g.
           FINITE s /\ s SUBSET u /\
           (!a. a IN t ==> f a = vsum s (\q. c q * ff q a)) /\
           (!a. a IN t ==> g a = vsum s (\q. c q * gg q a))
           ==> family_summable t f /\ family_summable t g /\
               family_sum t f = family_sum t g`,
  ASM_SMT_TAC[FAMILY_SUM_VSUM_COMPLEX_LMUL; VSUM_EQ]);;

let MEASURE_INTEGRABLE_MEASURABLE = prove
 (`!m (f:A->real^N). measure_integrable m f ==> measure_measurable m f`,
  MATCH_ACCEPT_TAC MEASURE_MEASURABLE_OF_INTEGRABLE);;

let MEASURE_MEASURABLE_COMPLEX_PRODUCT = prove
 (`!(m:X measure_space) (a:X->complex) (b:X->complex).
     measure_measurable m a /\ measure_measurable m b
     ==> measure_measurable m (\z. a z * b z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:X. a z * b z) = (\w:real^(2,2)finite_sum. fstcart w * sndcart w) o (\z.
     pastecart (a z) (b z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
  ASM_SMT_TAC[MEASURE_MEASURABLE_PASTECART; CONTINUOUS_COMPLEX_MUL;
    LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART]);;

let MEASURE_INTEGRABLE_DOMINATED_COMPLEX = prove
 (`!(m:A measure_space) (q:A->complex) (f:A->complex).
     measure_measurable m q /\ measure_integrable m f /\
     (!x. x IN measure_carrier m ==> norm(q x) <= norm(f x))
     ==> measure_integrable m q`,
  ASM_SMT_TAC[MEASURE_INTEGRABLE_REAL_DOMINATED;
    MEASURE_INTEGRABLE_NORM_REAL_INTEGRABLE]);;

let ADELIC_SCHWARTZ_BRUHAT_CHARACTER_INTEGRABLE = prove
 (`!(k:A ring) m psi f w.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\ f IN adelic_schwartz_bruhat k /\
     w IN ring_carrier(adele_ring k)
     ==> measure_integrable m
           (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                f v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = ring_carrier(adele_ring(k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_integrable m (f:adele->complex)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_INTEGRABLE]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_DOMINATED_COMPLEX THEN
  EXISTS_TAC `f:adele->complex` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_MEASURABLE_COMPLEX_PRODUCT THEN
    ASM_SIMP_TAC[MEASURE_INTEGRABLE_MEASURABLE] THEN
    MATCH_MP_TAC RADON_MEASURE_CONTINUOUS_MAP_MEASURABLE THEN
    EXISTS_TAC `adele_topology(k:A ring)` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE_LAMBDA THEN
    EXISTS_TAC `adele_topology(k:A ring)` THEN CONJ_TAC THENL
     [ALL_TAC; ASM_SMT_TAC[adelic_additive_character]] THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_RING_NEG; TOPOLOGICAL_RING_ADELE_RING;
      CONTINUOUS_MAP_RING_MUL; CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
      TOPSPACE_ADELE_TOPOLOGY];
    ASM_SMT_TAC[COMPLEX_NORM_MUL; ADELIC_ADDITIVE_CHARACTER_NORM; RING_NEG;
      RING_MUL]]);;

let ADELIC_SCHWARTZ_BRUHAT_TENSOR = prove
 (`!(k:A ring) g h.
     mixed_schwartz k g /\
     schwartz_bruhat (finite_adele_topology(ring_of_integers k)) h
     ==> (\x. g(mixed_space_map k (FST x)) * h(SND x))
         IN adelic_schwartz_bruhat k`,
  ASM_SMT_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES; adelic_pure_tensor]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_FT_EXPAND = prove
 (`!(k:A ring) m psi f (s:B->bool) (c:B->complex) ff w.
     (!x. x IN ring_carrier(adele_ring k)
          ==> f x = vsum s (\q. c q * ff q x))
     ==> number_field k /\
         haar_measure (ring_additive_group(adele_ring k))
                      (adele_topology k) m /\
         adelic_additive_character k psi /\ FINITE s /\
         (!q. q IN s ==> ff q IN adelic_schwartz_bruhat k) /\
         w IN ring_carrier(adele_ring k)
         ==> measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v w)) * f v) =
             vsum s (\q. c q * measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v w)) * ff q v))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_INTEGRAL_COMPLEX_MUL_VSUM THEN
  ASM_SMT_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY;
    ADELIC_SCHWARTZ_BRUHAT_CHARACTER_INTEGRABLE]);;

(* ------------------------------------------------------------------------- *)
(* Poisson summation for adelic pure tensors.                                *)
(* ------------------------------------------------------------------------- *)

let ADELIC_PURE_TENSOR_POISSON_SUMMATION =
  prove
   (`!(k:A ring) (w:num->A)
       (m:adele measure_space)
      (psi:adele->complex)
      (f:adele
          ->complex).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
         (extension_degree (subfield_generated k {},k) I) w /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       measure_value m (adelic_box k w) = &1 /\
       adelic_additive_character k psi /\
       (!x. x IN ring_carrier(infinite_adele_ring k)
            ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
                cexp(Cx(&2 * pi) * ii *
                     Cx(algebra_trace(real_ring,mixed_space_ring k)
                         (\a. RESTRICTION (real_infinite_places k) (\v. a),
                              RESTRICTION (complex_infinite_places k)
                                          (\v. Cx a))
                         (mixed_space_map k x)))) /\
       adelic_pure_tensor k f
       ==> family_summable (ring_carrier k) (\a. f(adele_map k a)) /\
           family_summable (ring_carrier k)
            (\a. measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k a))) * f v))
                             /\
           family_sum (ring_carrier k) (\a. f(adele_map k a)) =
           family_sum (ring_carrier k)
            (\a. measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k a))) * f v))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [adelic_pure_tensor]) THEN
    DISCH_THEN(X_CHOOSE_THEN `g:mixed_space_point->complex` (X_CHOOSE_THEN
          `h:finite_adele->complex` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPEC_ALL FINITE_ADELE_SCHWARTZ_BRUHAT_COSET_SUM) THEN
    ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` (X_CHOOSE_THEN `s:A->bool`
      (X_CHOOSE_THEN `c:A->complex` STRIP_ASSUME_TAC))) THEN
    MP_TAC(SPEC_ALL INFINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `mi:((A->real^2)->real^2)measure_space`) THEN
    MP_TAC(SPEC_ALL FINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `nu:finite_adele measure_space`) THEN
    SUBGOAL_THEN
     `!x. x IN ring_carrier(adele_ring(k:A ring)) ==> f x = vsum s (\q. c q *
       g(mixed_space_map k (FST x)) * (if SND x IN IMAGE (\z. ring_add
       (finite_adele_ring(ring_of_integers k)) (finite_adele_map
       (ring_of_integers k,k) I q) (ring_mul (finite_adele_ring(ring_of_integers
       k)) (finite_adele_map (ring_of_integers k,k) I d) z))
       (integral_finite_adeles(ring_of_integers k)) then Cx(&1) else Cx(&0)))`
    (LABEL_TAC "fa") THENL
     [REWRITE_TAC[adele_ring; PROD_RING; FORALL_PAIR_THM; IN_CROSS] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS;
                   GSYM VSUM_COMPLEX_LMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `!q:A. q IN s ==> q IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    MP_TAC(GEN `q:A` (SPEC_ALL
      ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_COSET_POISSON)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP FAMILY_SUM_EQ_VSUM_TERMWISE) THEN
    MAP_EVERY EXISTS_TAC [`s:A->bool`; `c:A->complex`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`k:A ring`; `a:A`] ADELE_MAP_IN_CARRIERS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [USE_THEN "fa" (fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
      REWRITE_TAC[adele_map];
      ALL_TAC] THEN
    USE_THEN "fa" (MATCH_MP_TAC o MATCH_MP
      ADELIC_PURE_TENSOR_POISSON_SUMMATION_U2C_FT_EXPAND) THEN
    ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_TENSOR;
      SCHWARTZ_BRUHAT_COSET_INDICATOR]);;
