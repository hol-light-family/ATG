(* ========================================================================= *)
(* Haar measure constructions: Haar measures and moduli. Theorems:           *)
(* LEBESGUE_MEASURE_HAAR, HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM,              *)
(* HAAR_MODULUS_TRANSPORT, HAAR_MODULUS_LINEAR_DET, HAAR_MODULUS_REAL_MUL,   *)
(* HAAR_MODULUS_COMPLEX_MUL, RADON_MEASURE_POSITIVE_COMPACT,                 *)
(* RADON_MEASURE_PROD, HAAR_MEASURE_PROD_GROUP, HAAR_MODULUS_PROD,           *)
(* HAAR_MEASURE_PRODUCT_GROUP, HAAR_MODULUS_PRODUCT.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 65 of the 133 theorems of this file are kept. *)

needs "FLT/haarmeasure.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/localfieldhaar.ml";;
needs "FLT/adeles_topology.ml";;

(* ------------------------------------------------------------------------- *)
(* The additive group of real^N.                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_REAL_VECTOR_ADD = prove
 (`group_carrier(group((:real^N),vec 0,(\x:real^N. --x),
                       (\x y:real^N. x + y))) = (:real^N) /\
   group_id(group((:real^N),vec 0,(\x:real^N. --x),
                  (\x y:real^N. x + y))) = vec 0 /\
   group_inv(group((:real^N),vec 0,(\x:real^N. --x),
                   (\x y:real^N. x + y))) = (\x. --x) /\
   group_mul(group((:real^N),vec 0,(\x:real^N. --x),
                   (\x y:real^N. x + y))) = (\x y. x + y)`,
  MP_TAC(fst(EQ_IMP_RULE(ISPEC
   `((:real^N),(vec 0:real^N),(\x:real^N. --x),(\x y:real^N. x + y))`
   (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[group_carrier; group_id; group_inv; group_mul]);;

let LEBESGUE_MEASURE_HAAR_RADON_LEMMA = prove
 (`radon_measure (euclidean:(real^N)topology)
                 (lebesgue_measure:(real^N)measure_space)`,
  MATCH_MP_TAC RADON_MEASURE_OUTER_REGULAR THEN
  REWRITE_TAC[LOCALLY_COMPACT_SPACE_EUCLIDEAN; HAUSDORFF_SPACE_EUCLIDEAN;
              SECOND_COUNTABLE_EUCLIDEAN; LEBESGUE_MEASURE_CARRIER;
              TOPSPACE_EUCLIDEAN; LEBESGUE_MEASURE_SETS;
              LEBESGUE_MEASURE_FINITE; COMPACT_IN_EUCLIDEAN;
              OPEN_IN_EUCLIDEAN; LEBESGUE_MEASURABLE_OPEN;
              MEASURABLE_COMPACT] THEN
  ASM_SMT_TAC[MEASURABLE_OUTER_OPEN; LEBESGUE_MEASURE_VALUE]);;

(* ------------------------------------------------------------------------- *)
(* Lebesgue measure is a Haar measure on real^N.                             *)
(* ------------------------------------------------------------------------- *)

let LEBESGUE_MEASURE_HAAR =
  prove
   (`haar_measure (group((:real^N),vec 0,(\x:real^N. --x),
                        (\x y:real^N. x + y)))
                 (euclidean:(real^N)topology)
                 (lebesgue_measure:(real^N)measure_space)`,
    REWRITE_TAC[haar_measure; topological_group; left_invariant_measure;
                GROUP_REAL_VECTOR_ADD; TOPSPACE_EUCLIDEAN;
                LOCALLY_COMPACT_SPACE_EUCLIDEAN; HAUSDORFF_SPACE_EUCLIDEAN;
                LEBESGUE_MEASURE_HAAR_RADON_LEMMA; LEBESGUE_MEASURE_CARRIER;
                LEBESGUE_MEASURE_TRANSLATION; LEBESGUE_MEASURE_NULL;
                NEGLIGIBLE_EQ_MEASURE_0; NOT_MEASURABLE_UNIV] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[CONTINUOUS_MAP_VECTOR_ADD; CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
      ASM_SIMP_TAC[VECTOR_ARITH `!x:real^N. --x = vec 0 - x`;
        CONTINUOUS_MAP_VECTOR_SUB; CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID;
        TOPSPACE_EUCLIDEAN; IN_UNIV]]);;

(* RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC: the transport of a Radon measure
   by a homeomorphism (pushforward onto the topological space). *)
let RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC = prove
 (`!(top:A topology) (top':B topology) (f:A->B) (g:B->A)
    (m:A measure_space).
        radon_measure top m /\ homeomorphic_maps (top,top') (f,g)
        ==> radon_measure top' (pushforward_measure f (topspace top') m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[radon_measure; measure_null] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)
    ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [homeomorphic_maps]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HOMEOMORPHIC_MAPS_IMP_MAP o
    GEN_REWRITE_RULE I [HOMEOMORPHIC_MAPS_SYM]) THEN
  SUBGOAL_THEN
   `(!x:A. x IN measure_carrier m ==> (f:A->B) x IN topspace top') /\
    (!t. t SUBSET topspace top'
         ==> {x:A | x IN measure_carrier m /\ (f:A->B) x IN t} =
             IMAGE g t) /\
    (!t. t SUBSET topspace top'
         ==> {x:A | x IN topspace top /\ (f:A->B) x IN t} =
             IMAGE g t) /\
    (!s. s SUBSET topspace top ==> IMAGE (g:B->A) (IMAGE f s) = s) /\
    (!s. s SUBSET topspace top ==> IMAGE (f:A->B) s SUBSET topspace top') /\
    (!s u. s SUBSET topspace top' /\ IMAGE (g:B->A) s SUBSET u
           ==> s SUBSET IMAGE (f:A->B) u) /\
    (!k u. u SUBSET topspace top' /\ k SUBSET IMAGE (g:B->A) u
           ==> IMAGE (f:A->B) k SUBSET u) /\
    (!s t. s SUBSET topspace top' /\ t SUBSET topspace top
           ==> (s DIFF IMAGE (f:A->B) t) UNION (IMAGE f t DIFF s) SUBSET
               topspace top' /\
               IMAGE (g:B->A) ((s DIFF IMAGE f t) UNION (IMAGE f t DIFF s)) =
               (IMAGE g s DIFF t) UNION (t DIFF IMAGE g s))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`top:A topology`; `top':B topology`; `f:A->B`]
      CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    MP_TAC(ISPECL [`top':B topology`; `top:A topology`; `g:B->A`]
      CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "bor") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "app") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cpt") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "out") (LABEL_TAC "inn")) THEN
  REWRITE_TAC[MATCH_MP PUSHFORWARD_MEASURE (ASSUME
   `!x:A. x IN measure_carrier m ==> (f:A->B) x IN topspace top'`)] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[] THEN REMOVE_THEN "bor" MATCH_MP_TAC THEN
    MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
    EXISTS_TAC `top':B topology` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
    UNDISCH_TAC
     `{x:A | x IN measure_carrier m /\ (f:A->B) x IN s} IN measure_sets m` THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "app" (MP_TAC o SPEC `IMAGE (g:B->A) s`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BOREL_IN_SUBSET_TOPSPACE) THEN
    EXISTS_TAC `IMAGE (f:A->B) t` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC BOREL_IN_HOMEOMORPHIC_MAP_IMAGE THEN
    EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `k:B->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    ASM_SIMP_TAC[] THEN REMOVE_THEN "cpt" MATCH_MP_TAC THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top':B topology` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`s:B->bool`; `e:real`] THEN STRIP_TAC THEN
    UNDISCH_TAC
     `{x:A | x IN measure_carrier m /\ (f:A->B) x IN s} IN measure_finite m`
    THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "out" (MP_TAC o SPECL [`IMAGE (g:B->A) s`; `e:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    EXISTS_TAC `IMAGE (f:A->B) u` THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_MAP_OPENNESS];
    MAP_EVERY X_GEN_TAC [`u:B->bool`; `b:real`] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP OPEN_IN_SUBSET) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "inn" (MP_TAC o SPECL [`IMAGE (g:B->A) u`; `b:real`]) THEN
    MP_TAC(ISPECL [`g:B->A`; `top':B topology`; `top:A topology`;
      `u:B->bool`] HOMEOMORPHIC_MAP_OPENNESS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A->bool` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP COMPACT_IN_SUBSET_TOPSPACE) THEN
    EXISTS_TAC `IMAGE (f:A->B) k` THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_MAP_COMPACTNESS]]);;

(* ------------------------------------------------------------------------- *)
(* Pushforward of a Haar measure along an isomorphism that is a              *)
(* homeomorphism.                                                            *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM =
  prove
   (`!(G:A group) (H:B group) (top:A topology) (top':B topology) (f:A->B)
   (m:A measure_space).
        haar_measure G top m /\ group_isomorphism (G,H) f /\
        homeomorphic_map (top,top') f
        ==> haar_measure H top' (pushforward_measure f (group_carrier H) m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:B->A` o
    GEN_REWRITE_RULE I [group_isomorphism]) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `h:B->A` o
    GEN_REWRITE_RULE I [HOMEOMORPHIC_MAP_MAPS]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `topspace (top':B topology) = group_carrier H` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
  MP_TAC(ISPECL [`top':B topology`; `top:A topology`; `h:B->A`]
    CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_isomorphisms; group_homomorphism;
    homeomorphic_maps; homeomorphic_map]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `homeomorphic_maps (top,top') ((f:A->B),(g:B->A))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC HOMEOMORPHIC_MAPS_EQ THEN
  MAP_EVERY EXISTS_TAC [`f:A->B`; `h:B->A`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`top':B topology`; `top:A topology`; `h:B->A`]
    CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[group_isomorphisms; group_homomorphism;
    homeomorphic_maps]) THEN
  ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_isomorphism (H,G) (g:B->A) /\
    homeomorphic_map (top',top) (g:B->A)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISMS_SYM; group_isomorphism;
      HOMEOMORPHIC_MAPS_IMP_MAP; HOMEOMORPHIC_MAPS_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `(top:A topology) homeomorphic_space (top':B topology)`
    ASSUME_TAC THENL [ASM_SMT_TAC[homeomorphic_space]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TOPOLOGICAL_GROUP_HOMEOMORPHIC_ISOMORPHISM];
    ASM_MESON_TAC[HOMEOMORPHIC_LOCALLY_COMPACT_SPACE];
    ASM_MESON_TAC[HOMEOMORPHIC_HAUSDORFF_SPACE];
    ASM_SMT_TAC[RADON_MEASURE_PUSHFORWARD_HOMEOMORPHIC];
    SUBGOAL_THEN
   `measure_carrier (m:A measure_space) = group_carrier G /\
    (!x:A. x IN group_carrier G ==> (f:A->B) x IN group_carrier H) /\
    (!x:A. x IN measure_carrier m ==> (f:A->B) x IN group_carrier H) /\
    (!y:B. y IN group_carrier H ==> (g:B->A) y IN group_carrier G) /\
    (!y:B. y IN group_carrier H ==> (f:A->B) ((g:B->A) y) = y) /\
    (!x y:A. x IN group_carrier G /\ y IN group_carrier G
             ==> (f:A->B) (group_mul G x y) = group_mul H (f x) (f y))`
   STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[left_invariant_measure; group_isomorphisms;
      group_homomorphism]) THEN REPEAT CONJ_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
    REWRITE_TAC[LEFT_INVARIANT_MEASURE_PREIMAGE] THEN
  MP_TAC(ISPECL [`f:A->B`; `group_carrier H:B->bool`; `m:A measure_space`]
    PUSHFORWARD_MEASURE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MAP_EVERY X_GEN_TAC [`b:B`; `t:B->bool`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL
   [`(g:B->A) b`; `{x:A | x IN measure_carrier m /\ (f:A->B) x IN t}`] o
   CONJUNCT2 o GEN_REWRITE_RULE I [LEFT_INVARIANT_MEASURE_PREIMAGE]) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
   `{y:B | y IN group_carrier H /\ group_mul H b y IN t} SUBSET
    group_carrier H /\
    {x:A | x IN measure_carrier m /\ (f:A->B) x IN group_carrier H /\
           group_mul H b (f x) IN t} =
    {x:A | x IN group_carrier G /\
           group_mul G ((g:B->A) b) x IN measure_carrier m /\
           f (group_mul G (g b) x) IN t}`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[GROUP_MUL];
    ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN
   `(!x:A. x IN measure_carrier m ==> (f:A->B) x IN group_carrier H) /\
    {x:A | x IN measure_carrier m /\ (f:A->B) x IN group_carrier H} =
    group_carrier G` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[left_invariant_measure; group_isomorphisms;
      group_homomorphism]) THEN CONJ_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
    UNDISCH_TAC `~measure_null (m:A measure_space) (group_carrier G)` THEN
  ASM_SIMP_TAC[measure_null; PUSHFORWARD_MEASURE; SUBSET_REFL; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The Haar modulus is preserved by such a transport.                        *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_TRANSPORT =
  prove
   (`!(G:A group) (H:B group) (top:A topology) (top':B topology) (f:A->B)
   (g:B->A) (a:A->A) (m:A measure_space).
        haar_measure G top m /\ second_countable top /\
        group_isomorphisms (G,H) (f,g) /\
        homeomorphic_maps (top,top') (f,g) /\
        group_automorphism G a /\ homeomorphic_map (top,top) a
        ==> haar_modulus H top' (f o a o g) = haar_modulus G top a`,
   REPEAT STRIP_TAC THEN
   SUBGOAL_THEN
   `group_isomorphism (G,H) (f:A->B) /\ homeomorphic_map (top,top') f /\
    group_isomorphism (H,G) (g:B->A) /\ homeomorphic_map (top',top) g`
   STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISMS_SYM; group_isomorphism;
      HOMEOMORPHIC_MAPS_IMP_MAP; HOMEOMORPHIC_MAPS_SYM]; ALL_TAC] THEN
   SUBGOAL_THEN
   `haar_measure H top'
      (pushforward_measure (f:A->B) (group_carrier H) (m:A measure_space)) /\
    second_countable (top':B topology) /\
    group_automorphism H ((f:A->B) o (a:A->A) o (g:B->A)) /\
    homeomorphic_map (top',top') ((f:A->B) o (a:A->A) o (g:B->A))`
   STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM];
      ASM_SMT_TAC[SECOND_COUNTABLE_OPEN_MAP_IMAGE;
        HOMEOMORPHIC_IMP_CONTINUOUS_MAP; HOMEOMORPHIC_IMP_OPEN_MAP;
        HOMEOMORPHIC_IMP_SURJECTIVE_MAP];
      ASM_SMT_TAC[group_automorphism; GROUP_ISOMORPHISM_COMPOSE];
      ASM_SMT_TAC[HOMEOMORPHIC_MAP_COMPOSE]];
    ALL_TAC] THEN
   SUBGOAL_THEN
   `topspace (top:A topology) = group_carrier G /\
    measure_carrier (m:A measure_space) = group_carrier G /\
    (!x:A. x IN group_carrier G ==> (f:A->B) x IN group_carrier H) /\
    (!x:A. x IN group_carrier G ==> (g:B->A) ((f:A->B) x) = x) /\
    (!x y:A. x IN group_carrier G /\ y IN group_carrier G /\
             (f:A->B) x = f y ==> x = y) /\
    (!x:A. x IN group_carrier G ==> (a:A->A) x IN group_carrier G)`
   STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`group_automorphism G (a:A->A)`;
      `group_isomorphisms (G,H) ((f:A->B),(g:B->A))`;
      `haar_measure G top (m:A measure_space)`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[haar_measure; topological_group; left_invariant_measure;
      group_isomorphisms; group_homomorphism; group_automorphism;
      GROUP_ISOMORPHISM] THEN
    REPEAT STRIP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
   MP_TAC(SPEC_ALL HAAR_MEASURE_OPEN_FINITE_POS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(u:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
   SUBGOAL_THEN
   `IMAGE ((f:A->B) o (a:A->A) o (g:B->A)) (IMAGE f u) =
    IMAGE f (IMAGE a u) /\
    IMAGE f u SUBSET group_carrier H /\
    IMAGE f (IMAGE a u) SUBSET group_carrier H /\
    {x:A | x IN group_carrier G /\ f x IN IMAGE f u} = u /\
    {x:A | x IN group_carrier G /\ f x IN IMAGE f (IMAGE a u)} = IMAGE a u`
   STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IMAGE_o] THEN REPEAT CONJ_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
   MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`pushforward_measure (f:A->B) (group_carrier H) m`;
    `IMAGE (f:A->B) u`] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; PUSHFORWARD_MEASURE] THEN
   ASM_SMT_TAC[HAAR_MODULUS; MEASURE_FINITE_IMP_SETS]);;

(* ------------------------------------------------------------------------- *)
(* Haar modulus of an invertible linear map of real^N: abs of its            *)
(* determinant.                                                              *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_LINEAR_DET = prove
 (`!f:real^N->real^N.
     linear f /\ ~(det(matrix f) = &0)
     ==> haar_modulus (group((:real^N),vec 0,(\x:real^N. --x),
                             (\x y:real^N. x + y)))
                      (euclidean:(real^N)topology) f =
         abs(det(matrix f))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?g:real^N->real^N. linear g /\ (!x. f(g x) = x) /\ (!x. g(f x) = x)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `f:real^N->real^N` MATRIX_INVERTIBLE) THEN
    ASM_SIMP_TAC[INVERTIBLE_DET_NZ; FUN_EQ_THM; o_THM; I_THM];
    ALL_TAC] THEN
  MP_TAC GROUP_REAL_VECTOR_ADD THEN
  ABBREV_TAC `G = group((:real^N),vec 0,(\x:real^N. --x),
                        (\x y:real^N. x + y))` THEN
  STRIP_TAC THEN
  MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN MAP_EVERY EXISTS_TAC
    [`lebesgue_measure:(real^N)measure_space`;
    `interval[vec 0:real^N,vec 1]`] THEN
  REPEAT CONJ_TAC THENL
  [EXPAND_TAC "G" THEN REWRITE_TAC[LEBESGUE_MEASURE_HAAR];
   REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN];
   ASM_SIMP_TAC[group_automorphism; GROUP_ISOMORPHISM; group_homomorphism;
     SUBSET_UNIV; IN_UNIV; LINEAR_NEG; LINEAR_ADD] THEN
   REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LINEAR_0];
    REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
    ASM_SMT_TAC[];
    ASM_SMT_TAC[]];
   ASM_SMT_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps; CONTINUOUS_MAP_EUCLIDEAN; SUBTOPOLOGY_UNIV;
     LINEAR_CONTINUOUS_ON];
   REWRITE_TAC[LEBESGUE_MEASURE_COMPONENTS; IN_ELIM_THM;
              MEASURABLE_INTERVAL];
   ASM_SMT_TAC[LEBESGUE_MEASURE_COMPONENTS; MEASURABLE_INTERVAL;
     MEASURE_INTERVAL; CONTENT_UNIT];
   ASM_SIMP_TAC[LEBESGUE_MEASURE_COMPONENTS; MEASURABLE_INTERVAL;
               MEASURABLE_LINEAR_IMAGE; MEASURE_LINEAR_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* Haar modulus of multiplication by a nonzero real.                         *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_REAL_MUL = prove
 (`!c:real. ~(c = &0)
           ==> haar_modulus (ring_additive_group real_ring) euclideanreal
                            (\x. c * x) = abs c`,
  X_GEN_TAC `c:real` THEN DISCH_TAC THEN
  MP_TAC (INST_TYPE [`:1`,`:N`] GROUP_REAL_VECTOR_ADD) THEN
  ABBREV_TAC `G = group((:real^1),vec 0,(\x:real^1. --x),
                        (\x y:real^1. x + y))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!h:real^1->real^1. linear h ==> continuous_map (euclidean,euclidean) h`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_EUCLIDEAN; SUBTOPOLOGY_UNIV;
     LINEAR_CONTINUOUS_ON];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real. (c:real) * x) = drop o (\x:real^1. (c:real) % x) o lift`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `det(matrix(\x:real^1. (c:real) % x)) = (c:real)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MATRIX_CMUL; LINEAR_ID; MATRIX_ID; DET_CMUL; DET_I; DIMINDEX_1;
     REAL_POW_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(real^1)group`; `ring_additive_group real_ring`;
                 `euclidean:(real^1)topology`; `euclideanreal`;
                 `drop`; `lift`; `\x:real^1. (c:real) % x`;
                 `lebesgue_measure:(real^1)measure_space`]
                   HAAR_MODULUS_TRANSPORT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[LEBESGUE_MEASURE_HAAR];
      REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN];
      ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism;
                      RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; SUBSET_UNIV;
                      LIFT_DROP; DROP_VEC; DROP_NEG; DROP_ADD;
                      LIFT_NUM; LIFT_NEG; LIFT_ADD];
      REWRITE_TAC[homeomorphic_maps; CONTINUOUS_MAP_LIFT;
                  CONTINUOUS_MAP_DROP; LIFT_DROP];
      ASM_REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM; group_homomorphism;
        SUBSET_UNIV; IN_UNIV; VECTOR_MUL_RZERO; VECTOR_MUL_RNEG;
        VECTOR_ADD_LDISTRIB; VECTOR_MUL_LCANCEL; EXTENSION; IN_IMAGE] THEN
      X_GEN_TAC `y:real^1` THEN EXISTS_TAC `inv(c:real) % (y:real^1)` THEN
      ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; VECTOR_MUL_LID];
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
      EXISTS_TAC `\x:real^1. inv(c:real) % x` THEN
      ASM_SIMP_TAC[LINEAR_SCALING; VECTOR_MUL_ASSOC; REAL_MUL_RINV;
                   REAL_MUL_LINV; VECTOR_MUL_LID]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPEC `\x:real^1. (c:real) % x` HAAR_MODULUS_LINEAR_DET) THEN
  ASM_REWRITE_TAC[LINEAR_SCALING]);;

(* ------------------------------------------------------------------------- *)
(* Haar modulus of multiplication by a nonzero complex number.               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_COMPLEX_MUL = prove
 (`!c:complex. ~(c = Cx(&0))
              ==> haar_modulus (group((:complex),vec 0,(\x:complex. --x),
                                      (\x y:complex. x + y)))
                               (euclidean:complex topology) (\z. c * z) =
                  norm c pow 2`,
  X_GEN_TAC `c:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `det(matrix(\z:complex. (c:complex) * z)) = norm(c:complex) pow 2`
  ASSUME_TAC THENL
   [SIMP_TAC[DET_2; MATRIX_COMPONENT; DIMINDEX_2; ARITH; COMPLEX_BASIS] THEN
    ASM_SMT_TAC[RE_DEF; IM_DEF; COMPLEX_MUL_RID; RE_MUL_II; IM_MUL_II;
      COMPLEX_SQNORM];
    ALL_TAC] THEN
  ASM_SMT_TAC[HAAR_MODULUS_LINEAR_DET; LINEAR_COMPLEX_MUL; REAL_ABS_POW;
    REAL_ABS_NORM; REAL_POW_EQ_0; NORM_EQ_0; COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* A Radon measure that is not null has a compact set of positive finite     *)
(* measure.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_POSITIVE_COMPACT = prove
 (`!(top:A topology) (m:A measure_space).
     radon_measure top m /\ ~measure_null m (topspace top)
     ==> ?k. compact_in top k /\ k IN measure_finite m /\
             &0 < measure_value m k`,
  ASM_SMT_TAC[radon_measure; measure_null; OPEN_IN_TOPSPACE;
    MEASURE_VALUE_POS]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for RADON_MEASURE_PROD: carrier, Borel sets, compact sets, and     *)
(* outer regularity, for which the product measure is generated by the open  *)
(* rectangles of finite measure (CARATHEODORY_MEASURE_REFINE).               *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_PROD_RA_LEMMA = prove
 (`!(top:A topology) (top':B topology) (m1:A measure_space)
    (m2:B measure_space).
     radon_measure top m1 /\ radon_measure top' m2
     ==> measure_carrier (prod_measure m1 m2) =
         topspace (prod_topology top top')`,
  ASM_SMT_TAC[radon_measure; PROD_MEASURE_CARRIER; TOPSPACE_PROD_TOPOLOGY]);;

let RADON_MEASURE_PROD_RB_LEMMA = prove
 (`!(top:A topology) (top':B topology) (m1:A measure_space)
    (m2:B measure_space) s.
     radon_measure top m1 /\ radon_measure top' m2 /\
     locally_compact_space top /\ hausdorff_space top /\
     second_countable top /\
     locally_compact_space top' /\ hausdorff_space top' /\
     second_countable top' /\
     borel_in (prod_topology top top') s
     ==> s IN measure_sets (prod_measure m1 m2)`,
  ASM_SMT_TAC[radon_measure; SIGMA_FINITE_COMPACTS_FINITE;
    BOREL_IN_PROD_MEASURE_SETS; OPEN_IMP_BOREL_IN]);;

let RADON_MEASURE_PROD_RK_LEMMA = prove
 (`!(top:A topology) (m:A measure_space) k.
     radon_measure top m /\ compact_in top k ==> k IN measure_finite m`,
  REWRITE_TAC[radon_measure] THEN MESON_TAC[]);;

let RADON_MEASURE_PROD_RC_LEMMA = prove
 (`!(top:A topology) (top':B topology) (m1:A measure_space)
    (m2:B measure_space) k.
     radon_measure top m1 /\ radon_measure top' m2 /\
     locally_compact_space top /\ hausdorff_space top /\
     second_countable top /\
     locally_compact_space top' /\ hausdorff_space top' /\
     second_countable top' /\
     compact_in (prod_topology top top') k
     ==> k IN measure_finite (prod_measure m1 m2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `compact_in top (IMAGE FST (k:A#B->bool)) /\
                compact_in top' (IMAGE SND (k:A#B->bool))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IMAGE_COMPACT_IN; CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE FST (k:A#B->bool) CROSS IMAGE SND k` THEN
  ASM_SIMP_TAC[PROD_MEASURE_RECTANGLE; RADON_MEASURE_PROD_RK_LEMMA] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RADON_MEASURE_PROD_RB_LEMMA; CLOSED_IMP_BOREL_IN; COMPACT_IN_IMP_CLOSED_IN;
     HAUSDORFF_SPACE_PROD_TOPOLOGY];
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_IMAGE] THEN
    MESON_TAC[FST; SND]]);;

let RADON_MEASURE_PROD_GL_LEMMA = prove
 (`!x y a b d:real.
     &0 <= x /\ &0 <= y /\ &0 <= a /\ &0 <= b /\ &0 <= d /\ d <= &1 /\
     x <= a + d /\ y <= b + d
     ==> x * y <= a * b + d * (a + b + &1)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(a + d) * (b + d):real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `&0 <= (d:real) * (&1 - d)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

let RADON_MEASURE_PROD_DM_LEMMA = prove
 (`!g w:real. &0 < g /\ &0 < w
     ==> &0 < min (&1) (g / w) /\ min (&1) (g / w) <= &1 /\
         min (&1) (g / w) * w <= g`,
  ASM_SMT_TAC[REAL_LT_DIV; REAL_DIV_RMUL; REAL_LE_RMUL]);;

let RADON_MEASURE_PROD_RD3_LEMMA = prove
 (`!(top:A topology) (top':B topology) (m1:A measure_space)
    (m2:B measure_space) (a:A->bool) (b:B->bool) (g:real).
     radon_measure top m1 /\ radon_measure top' m2 /\
     a IN measure_finite m1 /\ b IN measure_finite m2 /\ &0 < g
     ==> ?(U:A->bool) (V:B->bool).
           open_in top U /\ a SUBSET U /\ U IN measure_finite m1 /\
           open_in top' V /\ b SUBSET V /\ V IN measure_finite m2 /\
           measure_value m1 U * measure_value m2 V <=
           measure_value m1 a * measure_value m2 b + g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real`; `measure_value (m1:A measure_space) a +
     measure_value (m2:B measure_space) b + &1`] RADON_MEASURE_PROD_DM_LEMMA)
       THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MEASURE_VALUE_POS];
    ALL_TAC] THEN
  ABBREV_TAC `d = min (&1) (g / (measure_value (m1:A measure_space) a +
     measure_value (m2:B measure_space) b + &1))` THEN
  STRIP_TAC THEN
  MP_TAC(ASSUME `radon_measure (top:A topology) (m1:A measure_space)`) THEN
  MP_TAC(ASSUME `radon_measure (top':B topology) (m2:B measure_space)`) THEN
  REWRITE_TAC[radon_measure] THEN
  DISCH_THEN(MP_TAC o SPECL [`b:B->bool`; `d:real`] o CONJUNCT1 o
    funpow 4 CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:B->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`a:A->bool`; `d:real`] o CONJUNCT1 o
    funpow 4 CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:A->bool` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`U:A->bool`; `V:B->bool`] THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `measure_value (m1:A measure_space) a *
    measure_value (m2:B measure_space) b +
    d * (measure_value m1 a + measure_value m2 b + &1)` THEN
  ASM_SMT_TAC[RADON_MEASURE_PROD_GL_LEMMA; MEASURE_VALUE_POS]);;

let RADON_MEASURE_PROD_RD_LEMMA = prove
 (`!(top:A topology) (top':B topology) (m1:A measure_space)
    (m2:B measure_space) (s:A#B->bool) (e:real).
     radon_measure top m1 /\ radon_measure top' m2 /\
     locally_compact_space top /\ hausdorff_space top /\
     second_countable top /\
     locally_compact_space top' /\ hausdorff_space top' /\
     second_countable top' /\
     s IN measure_finite (prod_measure m1 m2) /\ &0 < e
     ==> ?u. open_in (prod_topology top top') u /\ s SUBSET u /\
             u IN measure_finite (prod_measure m1 m2) /\
             measure_value (prod_measure m1 m2) u <
             measure_value (prod_measure m1 m2) s + e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `p = {z | ?(U:A->bool) (V:B->bool).
               open_in top U /\ U IN measure_finite m1 /\
               open_in top' V /\ V IN measure_finite m2 /\
               z = (U CROSS V,measure_value m1 U * measure_value m2 V)}` THEN
  SUBGOAL_THEN
   `!z:(A#B->bool)#real.
        z IN p ==> &0 <= SND z /\ open_in (prod_topology top top') (FST z)`
  (LABEL_TAC "p") THENL
   [EXPAND_TAC "p" THEN ASM_SMT_TAC[REAL_LE_MUL; MEASURE_VALUE_POS; OPEN_IN_CROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `caratheodory_measure (measure_carrier m1 CROSS measure_carrier m2) p =
    prod_measure (m1:A measure_space) (m2:B measure_space)`
  ASSUME_TAC THENL
   [REWRITE_TAC[prod_measure] THEN
    MATCH_MP_TAC CARATHEODORY_MEASURE_REFINE THEN
    USE_THEN "p" (fun th -> SIMP_TAC[th]) THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; MEASURE_VALUE_POS];
      EXPAND_TAC "p" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(A#B->bool)#real` THEN
      DISCH_THEN(X_CHOOSE_THEN `a:A->bool` (X_CHOOSE_THEN `b:B->bool`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `!g. &0 < g
            ==> ?r. r IN covering_sums p ((a:A->bool) CROSS (b:B->bool)) /\
                    r <= measure_value m1 a * measure_value m2 b + g`
      (LABEL_TAC "cl") THENL
       [X_GEN_TAC `g:real` THEN DISCH_TAC THEN
        MP_TAC(SPEC_ALL RADON_MEASURE_PROD_RD3_LEMMA) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `U:A->bool` (X_CHOOSE_THEN `V:B->bool`
          STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC `measure_value m1 (U:A->bool) *
                    measure_value m2 (V:B->bool)` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`p:(A#B->bool)#real->bool`;
          `((U:A->bool) CROSS (V:B->bool),
            measure_value m1 U * measure_value m2 V)`]
          COVERING_SUMS_COST) THEN
        REWRITE_TAC[] THEN ANTS_TAC THENL
         [EXPAND_TAC "p" THEN ASM_SMT_TAC[];
          MATCH_MP_TAC(SET_RULE
           `s SUBSET t ==> (x:real) IN s ==> x IN t`) THEN
          ASM_SIMP_TAC[COVERING_SUMS_SUBSET; SUBSET_CROSS]];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[];
        REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
        REMOVE_THEN "cl" (MP_TAC o SPEC
         `(inf(covering_sums p ((a:A->bool) CROSS (b:B->bool))) -
           measure_value m1 a * measure_value m2 b) / &2`) THEN
        ASM_SMT_TAC[COVERING_INF_LE]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[RADON_MEASURE_PROD_RB_LEMMA; OPEN_IMP_BOREL_IN; CARATHEODORY_MEASURE_OUTER_REGULAR]);;

(* ------------------------------------------------------------------------- *)
(* Product of two Radon measures on second countable locally compact         *)
(* Hausdorff spaces.                                                         *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_PROD =
  prove
   (`!(top:A topology) (top':B topology) (m1:A measure_space)
     (m2:B measure_space).
       radon_measure top m1 /\ radon_measure top' m2 /\
       locally_compact_space top /\ hausdorff_space top /\
       second_countable top /\
       locally_compact_space top' /\ hausdorff_space top' /\
       second_countable top'
       ==> radon_measure (prod_topology top top') (prod_measure m1 m2)`,
    ASM_SMT_TAC[RADON_MEASURE_OUTER_REGULAR; LOCALLY_COMPACT_SPACE_PROD_TOPOLOGY;
      HAUSDORFF_SPACE_PROD_TOPOLOGY; SECOND_COUNTABLE_PROD_TOPOLOGY; RADON_MEASURE_PROD_RA_LEMMA;
      RADON_MEASURE_PROD_RB_LEMMA; OPEN_IMP_BOREL_IN; RADON_MEASURE_PROD_RC_LEMMA;
      RADON_MEASURE_PROD_RD_LEMMA]);;

(* ------------------------------------------------------------------------- *)
(* Product of two Haar measures (second countable factors).                  *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_PROD_GROUP = prove
 (`!(G:A group) (H:B group) (top:A topology) (top':B topology)
   (m1:A measure_space) (m2:B measure_space).
        haar_measure G top m1 /\ haar_measure H top' m2 /\
        second_countable top /\ second_countable top'
        ==> haar_measure (prod_group G H) (prod_topology top top')
                         (prod_measure m1 m2)`,
  ASSUME_TAC RADON_MEASURE_PROD THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[haar_measure] THEN
  STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[left_invariant_measure]) THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_PROD_GROUP;
     LOCALLY_COMPACT_SPACE_PROD_TOPOLOGY; HAUSDORFF_SPACE_PROD_TOPOLOGY;
     left_invariant_measure; PROD_MEASURE_CARRIER; CONJUNCT1 PROD_GROUP] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`a1:A`; `a2:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_mul (prod_group G H) (a1:A,a2:B) =
      (\z:A#B. group_mul G a1 (FST z),group_mul H a2 (SND z))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PROD_GROUP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
       `group_mul G (a1:A)`; `group_mul G (group_inv G (a1:A))`;
       `group_mul H (a2:B)`; `group_mul H (group_inv H (a2:B))`]
       PROD_PUSHFORWARD_INVARIANT) THEN
    ASM_SIMP_TAC[GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
                 GROUP_MUL_RINV; GROUP_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (m1:A measure_space) = topspace top /\
                measure_carrier (m2:B measure_space) = topspace top'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(fun th ->
      MATCH_ACCEPT_TAC(CONJUNCT1(GEN_REWRITE_RULE I [radon_measure] th)));
    ALL_TAC] THEN
  SUBGOAL_THEN `topspace(top:A topology) = group_carrier G /\
                topspace(top':B topology) = group_carrier H`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m1:A measure_space`]
    RADON_MEASURE_POSITIVE_COMPACT) THEN
  MP_TAC(ISPECL [`top':B topology`; `m2:B measure_space`]
    RADON_MEASURE_POSITIVE_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k2:B->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `k1:A->bool` STRIP_ASSUME_TAC) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
                 `(k1:A->bool) CROSS (k2:B->bool)`;
                 `group_carrier (G:A group) CROSS group_carrier (H:B group)`]
     MEASURE_NULL_SUBSET) THEN
  ASM_SMT_TAC[SUBSET_CROSS; measure_null; PROD_MEASURE_RECTANGLE; REAL_ENTIRE;
    COMPACT_IN_SUBSET_TOPSPACE]);;

let HAAR_MODULUS_PROD_PM_LEMMA = prove
 (`!(f:A->A) (h:B->B). (\z:A#B. (f(FST z),h(SND z))) = (\(x,y). f x,h y)`,
  ASM_SIMP_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let HAAR_MODULUS_PROD_HP_LEMMA = prove
 (`!(G:A group) (top:A topology) (m:A measure_space).
        haar_measure G top m
        ==> ?k. compact_in top k /\ k IN measure_finite m /\
                &0 < measure_value m k`,
  ASM_SMT_TAC[haar_measure; topological_group;
    RADON_MEASURE_POSITIVE_COMPACT]);;

(* ------------------------------------------------------------------------- *)
(* Haar modulus of a pair of automorphisms of two factors.                   *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_PROD =
  prove
   (`!(G:A group) (H:B group) (top:A topology) (top':B topology)
     (m1:A measure_space) (m2:B measure_space) (f:A->A) (h:B->B).
          haar_measure G top m1 /\ haar_measure H top' m2 /\
          second_countable top /\ second_countable top' /\
          group_automorphism G f /\ homeomorphic_map (top,top) f /\
          group_automorphism H h /\ homeomorphic_map (top',top') h
          ==> haar_modulus (prod_group G H) (prod_topology top top')
                           (\z:A#B. (f(FST z),h(SND z))) =
              haar_modulus G top f * haar_modulus H top' h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[HAAR_MODULUS_PROD_PM_LEMMA]
      THEN
    SUBGOAL_THEN
     `haar_measure (prod_group (G:A group) (H:B group))
        (prod_topology (top:A topology) (top':B topology))
        (prod_measure (m1:A measure_space) (m2:B measure_space))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_automorphism (prod_group (G:A group) (H:B group))
        (\(x,y). (f:A->A) x,(h:B->B) y)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[group_automorphism; GROUP_ISOMORPHISM_PAIRED2;
        GSYM group_automorphism]; ALL_TAC] THEN
    SUBGOAL_THEN
     `homeomorphic_map (prod_topology (top:A topology) (top':B topology),
                        prod_topology top top')
        (\(x,y). (f:A->A) x,(h:B->B) y)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `homeomorphic_map (top:A topology,top) (f:A->A)` THEN
      UNDISCH_TAC `homeomorphic_map (top':B topology,top') (h:B->B)` THEN
      REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
      DISCH_THEN(X_CHOOSE_TAC `h':B->B`) THEN
      DISCH_THEN(X_CHOOSE_TAC `f':A->A`) THEN
      EXISTS_TAC `\(x,y). (f':A->A) x,(h':B->B) y` THEN
      ASM_REWRITE_TAC[HOMEOMORPHIC_MAPS_PROD]; ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m1:A measure_space`]
      HAAR_MODULUS_PROD_HP_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k1:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`H:B group`; `top':B topology`; `m2:B measure_space`]
      HAAR_MODULUS_PROD_HP_LEMMA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k2:B->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m1:A measure_space`;
                   `f:A->A`] HAAR_MODULUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `k1:A->bool` o CONJUNCT2) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`H:B group`; `top':B topology`; `m2:B measure_space`;
                   `h:B->B`] HAAR_MODULUS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `k2:B->bool` o CONJUNCT2) THEN
    ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`prod_measure (m1:A measure_space) (m2:B measure_space)`;
      `(k1:A->bool) CROSS (k2:B->bool)`] THEN
    ASM_SIMP_TAC[SECOND_COUNTABLE_PROD_TOPOLOGY; PROD_MEASURE_RECTANGLE;
                 IMAGE_PAIRED_CROSS; REAL_ENTIRE; REAL_LT_IMP_NZ] THEN
    REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Finite products: splitting off one factor (shared by the next two         *)
(* theorems).                                                                *)
(* ------------------------------------------------------------------------- *)

let extensional_arb_lemma = prove
 (`!(s:K->bool) (f:K->A). EXTENSIONAL s f <=> !x. ~(x IN s) ==> f x = ARB`,
  ASM_SMT_TAC[IN; IN_EXTENSIONAL]);;

let product_group_insert_lemma = prove
 (`!(G:K->A group) (top:K->A topology) (c:K) (k:K->bool).
     ~(c IN k)
     ==> group_isomorphisms
          (prod_group (G c) (product_group k G),product_group (c INSERT k) G)
          ((\p:A#(K->A). RESTRICTION (c INSERT k)
                           (\i. if i = c then FST p else SND p i)),
           (\x:K->A. (x c,RESTRICTION k x))) /\
         homeomorphic_maps
          (prod_topology (top c) (product_topology k top),
           product_topology (c INSERT k) top)
          ((\p:A#(K->A). RESTRICTION (c INSERT k)
                           (\i. if i = c then FST p else SND p i)),
           (\x:K->A. (x c,RESTRICTION k x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology ((top:K->A topology) c)
                                  (product_topology k top),
                    product_topology (c INSERT k) top)
      (\p:A#(K->A). RESTRICTION (c INSERT k)
                      (\i. if i = c then FST p else SND p i)) /\
    continuous_map (product_topology (c INSERT k) top,
                    prod_topology (top c) (product_topology k top))
      (\x:K->A. (x c,RESTRICTION k x))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; CONTINUOUS_MAP_COMPONENTWISE; SUBSET;
      FORALL_IN_IMAGE; o_DEF; RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
      IN_INSERT] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:K` THEN ASM_CASES_TAC `i:K = c` THEN
      ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\x:A#(K->A). SND x (i:K)) = (\y:K->A. y i) o SND`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_SND;
        CONTINUOUS_MAP_PRODUCT_PROJECTION];
      ASM_SIMP_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION; IN_INSERT];
      ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_isomorphisms; homeomorphic_maps; GROUP_HOMOMORPHISM;
    PRODUCT_GROUP; PROD_GROUP; TOPSPACE_PROD_TOPOLOGY;
    TOPSPACE_PRODUCT_TOPOLOGY; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
    IN_CROSS; IN_CARTESIAN_PRODUCT; extensional_arb_lemma; o_THM; RESTRICTION;
    IN_INSERT; PAIR_EQ; FUN_EQ_THM] THEN
  ASM_SMT_TAC[]);;

let insert_glue_tm = `\p:A#(K->A). RESTRICTION ((c:K) INSERT k)
                (\i:K. if i = c then FST p else SND p i)`;;

let insert_split_tm = `\x:K->A. (x (c:K),RESTRICTION k x)`;;

let insert_prod_tm = `prod_group ((G:K->A group) c) (product_group k G)`;;

let insert_product_tm = `product_group ((c:K) INSERT k) (G:K->A group)`;;

let insert_measure_tm = `prod_measure ((m:K->A measure_space) c)
  (mm:(K->A)measure_space)`;;

let RESTRICTION_EMPTY = prove
 (`!h:K->A. RESTRICTION {} h = (\i. ARB)`,
  REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY]);;

let HAAR_MEASURE_PRODUCT_GROUP_EMPTY = prove
 (`!(G:K->A group) (top:K->A topology).
     haar_measure (product_group {} G) (product_topology {} top)
                  (counting_measure {(\i:K. ARB:A)}) /\
     !s:K->A->bool.
       cartesian_product {} s IN
       measure_finite (counting_measure {(\i:K. ARB:A)}) /\
       measure_value (counting_measure {(\i:K. ARB:A)})
                     (cartesian_product {} s) = &1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[haar_measure; PRODUCT_TOPOLOGY_EMPTY_DISCRETE;
    CARTESIAN_PRODUCT_EMPTY; COUNTING_MEASURE; IN_ELIM_THM; SUBSET_REFL;
    FINITE_SING; CARD_SING; LOCALLY_COMPACT_SPACE_DISCRETE_TOPOLOGY;
    HAUSDORFF_SPACE_DISCRETE_TOPOLOGY; topological_group;
    left_invariant_measure; measure_null; PRODUCT_GROUP;
    TOPSPACE_DISCRETE_TOPOLOGY; RESTRICTION_EMPTY; CONTINUOUS_MAP_CONST;
    IN_SING; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RADON_MEASURE_OUTER_REGULAR THEN
    REWRITE_TAC[COUNTING_MEASURE; TOPSPACE_DISCRETE_TOPOLOGY; IN_ELIM_THM;
                OPEN_IN_DISCRETE_TOPOLOGY; COUNTABLE_SING;
                LOCALLY_COMPACT_SPACE_DISCRETE_TOPOLOGY;
                HAUSDORFF_SPACE_DISCRETE_TOPOLOGY;
                SECOND_COUNTABLE_DISCRETE_TOPOLOGY] THEN
    ASM_SMT_TAC[COMPACT_IN_SUBSET_TOPSPACE; TOPSPACE_DISCRETE_TOPOLOGY;
      FINITE_SUBSET; FINITE_SING];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`counting_measure {(\i:K. ARB:A)}`;
                   `(\y:K->A. (\i:K. ARB:A))`; `{(\i:K. ARB:A)}`]
           PUSHFORWARD_MEASURE_EQ_SELF) THEN
    REWRITE_TAC[COUNTING_MEASURE; IN_SING] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    X_GEN_TAC `t:(K->A)->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[SET_RULE `!(a:K->A) t. t SUBSET {a}
                             ==> {x | x = a /\ a IN t} = t`]]);;

let IMAGE_SPLIT_CARTESIAN_PRODUCT_INSERT = prove
 (`!(c:K) (k:K->bool) (s:K->A->bool).
     ~(c IN k)
     ==> IMAGE (\x:K->A. (x c,RESTRICTION k x))
               (cartesian_product (c INSERT k) s) =
         s c CROSS cartesian_product k s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_IMAGE; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`y:A`; `z:K->A`] THEN EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM; PAIR_EQ] THEN X_GEN_TAC `x:K->A` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)
      MP_TAC) THEN
    ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; extensional_arb_lemma; RESTRICTION];
    REWRITE_TAC[IN_CARTESIAN_PRODUCT; extensional_arb_lemma] THEN STRIP_TAC
      THEN
    EXISTS_TAC
     `RESTRICTION (c INSERT k) (\i:K. if i = c then y else z i):K->A` THEN
    ASM_SMT_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION]]);;

let GROUP_ISOMORPHISMS_PREIMAGE = prove
 (`!(P:B group) (Q:C group) (g:B->C) (f:C->B) (t:C->bool).
     group_isomorphisms (P,Q) (g,f) /\ t SUBSET group_carrier Q
     ==> (!x. x IN group_carrier P ==> g x IN group_carrier Q) /\
         {x | x IN group_carrier P /\ g x IN t} = IMAGE f t`,
  ASM_SMT_TAC[group_isomorphisms; group_homomorphism; IN_IMAGE]);;

let HAAR_MEASURE_FINITE_SUBSET_CARRIER = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) (s:A->bool).
     haar_measure G top m /\ s IN measure_finite m
     ==> s SUBSET group_carrier G`,
  ASM_SMT_TAC[haar_measure; left_invariant_measure;
    MEASURE_FINITE_SUBSET_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Haar measure on a finite product of groups (induction on the index set):  *)
(* the measure of a box is the product of the measures of its sides, and the *)
(* integral of a product of functions of the coordinates is the product of   *)
(* their integrals.                                                          *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_MEASURABLE_REAL_MUL = prove
 (`!(m:A measure_space) (f:A->real) (g:A->real).
      measure_measurable m (lift o f) /\ measure_measurable m (lift o g)
      ==> measure_measurable m (lift o (\x. f x * g x))`,
  MATCH_ACCEPT_TAC HAAR_QUOTIENT_INTEGRAL_ITERATED_MEASURABLE_REAL_MUL);;

let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_MEASURABLE_FST = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A->real).
      sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
      measure_measurable m1 (lift o f)
      ==> measure_measurable (prod_measure m1 m2)
           (lift o (\w. f(FST w)))`,
  MATCH_ACCEPT_TAC HAAR_QUOTIENT_INTEGRAL_ITERATED_MEASURABLE_FST);;

let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_MEASURABLE_SND = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:B->real).
      sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
      measure_measurable m2 (lift o f)
      ==> measure_measurable (prod_measure m1 m2)
           (lift o (\w. f(SND w)))`,
  MATCH_ACCEPT_TAC HAAR_QUOTIENT_INTEGRAL_ITERATED_MEASURABLE_SND);;

let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_RMUL = prove
 (`!m (f:Z->real) c.
     measure_real_integrable m f
     ==> measure_real_integrable m (\x. f x * c) /\
         measure_real_integral m (\x. f x * c) =
         measure_real_integral m f * c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL]);;

let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_HR_TENSOR2 =
  prove
   (`!(m1:A measure_space) (m2:B measure_space) (f:A->real) (h:B->real).
       sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
       (!x. x IN measure_carrier m1 ==> &0 <= f x) /\
       measure_real_integrable m1 f /\
       (!y. y IN measure_carrier m2 ==> &0 <= h y) /\
       measure_real_integrable m2 h
       ==> measure_real_integrable (prod_measure m1 m2)
             (\z. f(FST z) * h(SND z)) /\
           measure_real_integral (prod_measure m1 m2)
             (\z. f(FST z) * h(SND z)) =
           measure_real_integral m1 f * measure_real_integral m2 h`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`m1:A measure_space`; `m2:B measure_space`;
                   `\z:A#B. (f:A->real)(FST z) * (h:B->real)(SND z)`]
      PROD_TONELLI_IFF) THEN
    ASM_SIMP_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS;
      HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_MEASURABLE_REAL_MUL;
      HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_MEASURABLE_FST;
      HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_MEASURABLE_SND;
      MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE; REAL_LE_MUL; MEASURE_REAL_INTEGRAL_LMUL;
      HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_RMUL; MEASURE_AE_TRIVIAL]);;

let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_HR_TSTEP = prove
 (`!(G:K->A group) (top:K->A topology) (m:K->A measure_space)
    (mm:(K->A)measure_space) (c:K) (k:K->bool) (f:K->A->real).
     FINITE k /\ ~(c IN k) /\
     haar_measure (G c) (top c) (m c) /\ second_countable (top c) /\
     haar_measure (product_group k G) (product_topology k top) mm /\
     second_countable (product_topology k top) /\
     (!i. i IN c INSERT k
          ==> (!x. x IN group_carrier (G i) ==> &0 <= f i x) /\
              measure_real_integrable (m i) (f i)) /\
     measure_real_integrable mm (\z. product k (\i. f i (z i))) /\
     measure_real_integral mm (\z. product k (\i. f i (z i))) =
     product k (\i. measure_real_integral (m i) (f i))
     ==> measure_real_integrable
          (pushforward_measure
            (\p:A#(K->A). RESTRICTION (c INSERT k)
               (\i:K. if i = c then FST p else SND p i))
            (group_carrier (product_group (c INSERT k) G))
            (prod_measure (m c) mm))
          (\z. product (c INSERT k) (\i. f i (z i))) /\
         measure_real_integral
          (pushforward_measure
            (\p:A#(K->A). RESTRICTION (c INSERT k)
               (\i:K. if i = c then FST p else SND p i))
            (group_carrier (product_group (c INSERT k) G))
            (prod_measure (m c) mm))
          (\z. product (c INSERT k) (\i. f i (z i))) =
         product (c INSERT k) (\i. measure_real_integral (m i) (f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier ((m:K->A measure_space) c) = group_carrier (G c) /\
    measure_carrier (mm:(K->A)measure_space) =
    group_carrier (product_group k (G:K->A group))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure]; ALL_TAC] THEN
  MP_TAC(ISPECL [insert_glue_tm;
    `group_carrier (product_group ((c:K) INSERT k) (G:K->A group))`;
    `prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space)`;
    `\z:K->A. product (c INSERT k) (\i. (f:K->A->real) i (z i))`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
   [MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
      product_group_insert_lemma) THEN
    ASM_REWRITE_TAC[group_isomorphisms; group_homomorphism; SUBSET;
      FORALL_IN_IMAGE; CONJUNCT1 PROD_GROUP; PROD_MEASURE_CARRIER] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL
   [`prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space)`;
    `(\z:K->A. product (c INSERT k) (\i. (f:K->A->real) i (z i))) o
     (\p:A#(K->A). RESTRICTION ((c:K) INSERT k)
                (\i:K. if i = c then FST p else SND p i))`;
    `\p:A#(K->A). (f:K->A->real) c (FST p) * product k (\i. f i (SND p i))`]
    MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[PROD_MEASURE_CARRIER; FORALL_PAIR_THM; IN_CROSS; o_THM; PRODUCT_CLAUSES] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `z:K->A`] THEN STRIP_TAC THEN
    REWRITE_TAC[RESTRICTION; IN_INSERT] THEN ASM_SMT_TAC[PRODUCT_EQ];
    DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  ASM_SMT_TAC[HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_HR_TENSOR2; PRODUCT_GROUP;
    IN_CARTESIAN_PRODUCT; HAAR_MEASURE_SIGMA_FINITE; PRODUCT_POS_LE; PRODUCT_CLAUSES]);;

let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_HR_TENSOR =
  prove
   (`!(k:K->bool) (G:K->A group) (top:K->A topology) (m:K->A measure_space).
          FINITE k /\
          (!i. i IN k
               ==> haar_measure (G i) (top i) (m i)
                 /\ second_countable (top i))
          ==> ?mm. haar_measure (product_group k G) (product_topology k top)
            mm
            /\
                   (!s:K->A->bool.
                       (!i. i IN k ==> s i IN measure_finite (m i))
                       ==> cartesian_product k s IN measure_finite mm /\
                           measure_value mm (cartesian_product k s) =
                           product k (\i. measure_value (m i) (s i))) /\
                   (!f:K->A->real.
                       (!i. i IN k
                            ==> (!x. x IN group_carrier (G i) ==> &0 <= f i x)
                              /\
                                measure_real_integrable (m i) (f i))
                       ==> measure_real_integrable mm
                            (\z. product k (\i. f i (z i))) /\
                           measure_real_integral mm
                            (\z. product k (\i. f i (z i))) =
                           product k (\i. measure_real_integral (m i) (f
                             i)))`,
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      EXISTS_TAC `counting_measure {(\i:K. ARB:A)}` THEN
      REWRITE_TAC[HAAR_MEASURE_PRODUCT_GROUP_EMPTY;
                  NOT_IN_EMPTY; CONJUNCT1 PRODUCT_CLAUSES] THEN
      ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_CONST; HAAR_MEASURE_PRODUCT_GROUP_EMPTY;
        CARTESIAN_PRODUCT_EMPTY; COUNTING_MEASURE];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:K`; `k:K->bool`] THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:(K->A)measure_space` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `second_countable (product_topology k (top:K->A topology))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[SECOND_COUNTABLE_PRODUCT_TOPOLOGY; FINITE_IMP_COUNTABLE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(G:K->A group) c`; `product_group k (G:K->A group)`;
      `(top:K->A topology) c`; `product_topology k (top:K->A topology)`;
      `(m:K->A measure_space) c`; `mm:(K->A)measure_space`]
      HAAR_MEASURE_PROD_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(CONJUNCT1(REWRITE_RULE[left_invariant_measure]
       (CONJUNCT1(funpow 4 CONJUNCT2 (REWRITE_RULE[haar_measure] th)))))) THEN
    MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
      product_group_insert_lemma) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXISTS_TAC
     `pushforward_measure
       (\p:A#(K->A). RESTRICTION (c INSERT k)
          (\i:K. if i = c then FST p else SND p i))
       (group_carrier (product_group (c INSERT k) (G:K->A group)))
       (prod_measure ((m:K->A measure_space) c) (mm:(K->A)measure_space))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM; GROUP_ISOMORPHISMS_IMP_ISOMORPHISM;
        HOMEOMORPHIC_MAPS_IMP_MAP];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC;
      ASM_SIMP_TAC[HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_HR_TSTEP; FORALL_IN_INSERT]] THEN
    X_GEN_TAC `s:K->A->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:K->A->bool`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `cartesian_product ((c:K) INSERT k) (s:K->A->bool) SUBSET
      group_carrier (product_group (c INSERT k) (G:K->A group))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[PRODUCT_GROUP; SUBSET_CARTESIAN_PRODUCT; HAAR_MEASURE_FINITE_SUBSET_CARRIER];
      ALL_TAC] THEN
    MP_TAC(ISPECL [insert_prod_tm; insert_product_tm; insert_glue_tm;
      insert_split_tm;
      `cartesian_product ((c:K) INSERT k) (s:K->A->bool)`]
        GROUP_ISOMORPHISMS_PREIMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[]; DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE)] THEN
    MP_TAC(ISPECL [insert_glue_tm; `group_carrier (product_group ((c:K) INSERT
      k)
      (G:K->A group))`; insert_measure_tm] PUSHFORWARD_MEASURE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    ASM_SMT_TAC[IMAGE_SPLIT_CARTESIAN_PRODUCT_INSERT; PROD_MEASURE_RECTANGLE;
      PRODUCT_CLAUSES]);;

(* The Haar measure of the finite product and the measures of its boxes.     *)

let HAAR_MEASURE_PRODUCT_GROUP =
  prove
   (`!(k:K->bool) (G:K->A group) (top:K->A topology) (m:K->A measure_space).
          FINITE k /\
          (!i. i IN k
               ==> haar_measure (G i) (top i) (m i) /\ second_countable (top i))
          ==> ?mm. haar_measure (product_group k G) (product_topology k top) mm
            /\
                   !s:K->A->bool.
                       (!i. i IN k ==> s i IN measure_finite (m i))
                       ==> cartesian_product k s IN measure_finite mm /\
                           measure_value mm (cartesian_product k s) =
                           product k (\i. measure_value (m i) (s i))`,
    ASM_SMT_TAC[HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_HR_TENSOR]);;

let HAAR_MEASURE_RESTRICTED_PRODUCT_BOX_INTEGRAL_HR_HAARSCALE = prove
 (`!(G:A group) (top:A topology) (m:A measure_space) c.
     haar_measure G top m /\ &0 < c
     ==> haar_measure G top (measure_scale c m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((c:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "O") (LABEL_TAC "I")))))) THEN
  SUBGOAL_THEN
   `!s. measure_null (measure_scale c m) s <=>
        measure_null (m:A measure_space) s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[measure_null; MEASURE_SCALE_COMPONENTS; REAL_ENTIRE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:A->A) u.
      (!x. x IN measure_carrier m ==> f x IN u)
      ==> pushforward_measure f u (measure_scale c m) =
          measure_scale c (pushforward_measure f u m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
    ASM_SIMP_TAC[MEASURE_SCALE_COMPONENTS; PUSHFORWARD_MEASURE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[haar_measure] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[radon_measure; MEASURE_SCALE_COMPONENTS] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      USE_THEN "O" (MP_TAC o SPECL [`s:A->bool`; `(e:real) / c`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN
      X_GEN_TAC `u:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LTE_TRANS `c * (measure_value (m:A measure_space) s + e / c)` THEN
      ASM_SIMP_TAC[REAL_LT_LMUL; REAL_LE_REFL;
                   REAL_FIELD `~((c:real) = &0) ==> c * (a + e / c) = c * a +
                     e`];
      ASM_SMT_TAC[REAL_LT_LDIV_EQ]];
    ASM_SIMP_TAC[left_invariant_measure; MEASURE_SCALE_COMPONENTS; GROUP_MUL]]);;

let HAAR_MODULUS_PRODUCT_AUT_LEMMA = prove
 (`!(k:K->bool) (G:K->A group) (f:K->A->A).
     (!i. i IN k ==> group_automorphism (G i) (f i))
     ==> group_automorphism (product_group k G)
           (\x. RESTRICTION k (\i. f i (x i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_automorphism; group_isomorphism] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:K->A->A`) THEN
  EXISTS_TAC `\x:K->A. RESTRICTION k (\i. (g:K->A->A) i (x i))` THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[group_isomorphisms; GROUP_HOMOMORPHISM; PRODUCT_GROUP; SUBSET;
    FORALL_IN_IMAGE; IN_CARTESIAN_PRODUCT; extensional_arb_lemma; RESTRICTION;
    FUN_EQ_THM] THEN
  ASM_SMT_TAC[]);;

let HAAR_MODULUS_PRODUCT_HOM_LEMMA = prove
 (`!(k:K->bool) (top:K->A topology) (f:K->A->A).
     (!i. i IN k ==> homeomorphic_map (top i,top i) (f i))
     ==> homeomorphic_map (product_topology k top,product_topology k top)
           (\x. RESTRICTION k (\i. f i (x i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:K->A->A`) THEN
  EXISTS_TAC `\x:K->A. RESTRICTION k (\i. (g:K->A->A) i (x i))` THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[homeomorphic_maps] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!h:K->A->A. (!i. i IN k ==> continuous_map (top i,top i) (h i))
      ==> continuous_map (product_topology k top,product_topology k top)
            (\x:K->A. RESTRICTION k (\i. h i (x i)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `j:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[RESTRICTION] THEN
    SUBGOAL_THEN `(\x:K->A. (h:K->A->A) j (x j)) = h j o (\x. x j)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  ASM_SMT_TAC[TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_THM;
    extensional_arb_lemma; RESTRICTION; FUN_EQ_THM]);;

let HAAR_MODULUS_PRODUCT_PAUT_LEMMA = prove
 (`!(G:A group) (H:B group) (f:A->A) (h:B->B).
     group_automorphism G f /\ group_automorphism H h
     ==> group_automorphism (prod_group G H) (\z. f (FST z),h (SND z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[group_automorphism; group_isomorphism] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_TAC `f':A->A`) (X_CHOOSE_TAC `h':B->B`)) THEN
  EXISTS_TAC `\z:A#B. (f':A->A) (FST z),(h':B->B) (SND z)` THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  ASM_SIMP_TAC[group_isomorphisms; GROUP_HOMOMORPHISM; PROD_GROUP; SUBSET;
    FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS]);;

let HAAR_MODULUS_PRODUCT_PHOM_LEMMA = prove
 (`!(top:A topology) (top':B topology) (f:A->A) (h:B->B).
     homeomorphic_map (top,top) f /\ homeomorphic_map (top',top') h
     ==> homeomorphic_map (prod_topology top top',prod_topology top top')
           (\z. f (FST z),h (SND z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_TAC `f':A->A`) (X_CHOOSE_TAC `h':B->B`)) THEN
  EXISTS_TAC `\z:A#B. (f':A->A) (FST z),(h':B->B) (SND z)` THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  ASM_SIMP_TAC[homeomorphic_maps; CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_OF_FST;
    CONTINUOUS_MAP_OF_SND; TOPSPACE_PROD_TOPOLOGY; FORALL_PAIR_THM; IN_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* Haar modulus of a finite product of automorphisms.                        *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_PRODUCT =
  let ht_tm = `\x:K->A. RESTRICTION k (\i:K. (f:K->A->A) i (x i))` in
  let at_tm =
    `\z:A#(K->A). (f:K->A->A) c (FST z),RESTRICTION k (\i:K. f i (SND z i))` in
  prove
   (`!(k:K->bool) (G:K->A group) (top:K->A topology) (m:K->A measure_space)
     (f:K->A->A).
          FINITE k /\
          (!i. i IN k
               ==> haar_measure (G i) (top i) (m i) /\ second_countable (top i)
                 /\
                   group_automorphism (G i) (f i) /\
                   homeomorphic_map (top i,top i) (f i))
          ==> haar_modulus (product_group k G) (product_topology k top)
                           (\x. RESTRICTION k (\i. f i (x i))) =
              product k (\i. haar_modulus (G i) (top i) (f i))`,
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
      REWRITE_TAC[CONJUNCT1 PRODUCT_CLAUSES] THEN
      MP_TAC(ISPECL [`{}:K->bool`; `G:K->A group`; `top:K->A topology`;
        `m:K->A measure_space`] HAAR_MEASURE_PRODUCT_GROUP) THEN
      REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; CONJUNCT1 PRODUCT_CLAUSES] THEN
      DISCH_THEN(X_CHOOSE_THEN `mm:(K->A)measure_space` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `IMAGE (\x:K->A. RESTRICTION {} (\i:K. (f:K->A->A) i (x i)))
              (cartesian_product {} (\i:K. {}:A->bool)) =
        cartesian_product {} (\i:K. {}:A->bool)`
      ASSUME_TAC THENL
       [REWRITE_TAC[CARTESIAN_PRODUCT_EMPTY; IMAGE_CLAUSES] THEN
        AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[FUN_EQ_THM; RESTRICTION; NOT_IN_EMPTY];
        ALL_TAC] THEN
      MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN MAP_EVERY EXISTS_TAC
       [`mm:(K->A)measure_space`; `cartesian_product {} (\i:K. {}:A->bool)`]
         THEN
      ASM_SIMP_TAC[HAAR_MODULUS_PRODUCT_AUT_LEMMA;
        HAAR_MODULUS_PRODUCT_HOM_LEMMA; SECOND_COUNTABLE_PRODUCT_TOPOLOGY;
                   NOT_IN_EMPTY; COUNTABLE_EMPTY; REAL_MUL_LID] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`c:K`; `k:K->bool`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`;
      `f:K->A->A`] THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`;
      `f:K->A->A`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `second_countable (product_topology k (top:K->A topology))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
      ASM_SIMP_TAC[FINITE_IMP_COUNTABLE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`k:K->bool`; `G:K->A group`; `top:K->A topology`;
      `m:K->A measure_space`] HAAR_MEASURE_PRODUCT_GROUP) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `mm:(K->A)measure_space` (ASSUME_TAC o CONJUNCT1))
      THEN
    SUBGOAL_THEN
     `(\x. RESTRICTION ((c:K) INSERT k) (\i. (f:K->A->A) i (x i))) =
      (\p:A#(K->A). RESTRICTION (c INSERT k)
          (\i:K. if i = c then FST p else SND p i)) o
      (\z:A#(K->A). f c (FST z),RESTRICTION k (\i:K. f i (SND z i))) o
      (\x:K->A. (x c,RESTRICTION k x))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; RESTRICTION; IN_INSERT; FST; SND] THEN
      REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [insert_prod_tm; insert_product_tm;
      `prod_topology ((top:K->A topology) c) (product_topology k top)`;
      `product_topology ((c:K) INSERT k) (top:K->A topology)`;
      insert_glue_tm; insert_split_tm; at_tm; insert_measure_tm]
        HAAR_MODULUS_TRANSPORT) THEN
    ANTS_TAC THENL
     [MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
        product_group_insert_lemma) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC SECOND_COUNTABLE_PROD_TOPOLOGY THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC(BETA_RULE(ISPECL [`(G:K->A group) c`;
          `product_group k (G:K->A group)`; `(f:K->A->A) c`; ht_tm]
          HAAR_MODULUS_PRODUCT_PAUT_LEMMA)) THEN
            ASM_SIMP_TAC[HAAR_MODULUS_PRODUCT_AUT_LEMMA];
        MATCH_MP_TAC(BETA_RULE(ISPECL [`(top:K->A topology) c`;
          `product_topology k (top:K->A topology)`; `(f:K->A->A) c`; ht_tm]
          HAAR_MODULUS_PRODUCT_PHOM_LEMMA)) THEN
            ASM_SIMP_TAC[HAAR_MODULUS_PRODUCT_HOM_LEMMA]];
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    MP_TAC(BETA_RULE(ISPECL [`(G:K->A group) c`; `product_group k (G:K->A
      group)`;
      `(top:K->A topology) c`; `product_topology k (top:K->A topology)`;
      `(m:K->A measure_space) c`; `mm:(K->A)measure_space`; `(f:K->A->A) c`;
      ht_tm] HAAR_MODULUS_PROD)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[HAAR_MODULUS_PRODUCT_AUT_LEMMA;
                                 HAAR_MODULUS_PRODUCT_HOM_LEMMA]; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* Lemmas for HAAR_MEASURE_INDEX_CONTENT (below): cosets and their indices,  *)
(* the value of a coset, measurability of a coset (the measure is generated  *)
(* by the cosets of the levels from k on), open sets, left invariance,       *)
(* Radon measure.                                                            *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_INDEX_CONTENT_L10B_NEST = prove
 (`!G (h:A->bool) k x y.
        h subgroup_of G /\ k SUBSET h /\
        x IN group_carrier G /\ y IN group_carrier G
        ==> left_coset G y k SUBSET left_coset G x h \/
            DISJOINT (left_coset G y k) (left_coset G x h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `left_coset G (y:A) k SUBSET left_coset G y h` MP_TAC THENL
   [REWRITE_TAC[left_coset; group_setmul] THEN ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `h:A->bool`; `y:A`; `x:A`] LEFT_COSETS_EQ) THEN
  ASM_REWRITE_TAC[] THEN SET_TAC[]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_FIN = prove
 (`!G (top:A topology) h k.
        topological_group G top /\ compact_in top h /\ h subgroup_of G /\
        k subgroup_of G /\ open_in top k /\ k SUBSET h
        ==> FINITE {left_coset G x k |x| x IN h}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (h:A->bool)`;
                 `subtopology top (h:A->bool)`; `k:A->bool`]
    COMPACT_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS) THEN
  ASM_SIMP_TAC[TOPOLOGICAL_GROUP_SUBGROUP; COMPACT_SPACE_SUBTOPOLOGY;
    SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ; LEFT_COSET_SUBGROUP_GENERATED;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  ASM_SMT_TAC[OPEN_IN_SUBTOPOLOGY]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_CNT = prove
 (`!G (h:A->bool) k x.
        h SUBSET group_carrier G /\ k subgroup_of G /\ x IN group_carrier G
        ==> {left_coset G y k |y| y IN left_coset G x h} =
            IMAGE (left_coset G x) {left_coset G y k |y| y IN h} /\
            (!c d. c SUBSET group_carrier G /\ d SUBSET group_carrier G /\
                   left_coset G x c = left_coset G x d ==> c = d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `!y:A. y IN h ==> left_coset G x (left_coset G y k) =
                       left_coset G (group_mul G x y) k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[LEFT_COSET_LEFT_COSET];
      ALL_TAC] THEN
    REWRITE_TAC[SIMPLE_IMAGE] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [LEFT_COSET_AS_IMAGE] THEN
    ASM_SMT_TAC[IMAGE_o; IN_IMAGE; o_THM];
    ASM_SMT_TAC[LEFT_COSET_LEFT_COSET; GROUP_INV; GROUP_MUL_LINV;
      LEFT_COSET_ID]]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_PROD = prove
 (`!G (g:A->bool) h k.
        g subgroup_of G /\ h subgroup_of G /\ k subgroup_of G /\
        k SUBSET h /\ h SUBSET g /\
        FINITE {left_coset G x k |x| x IN g}
        ==> CARD {left_coset G x k |x| x IN g} =
            CARD {left_coset G x h |x| x IN g} *
            CARD {left_coset G x k |x| x IN h}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s t:A->bool.
        s subgroup_of G /\ t subgroup_of G /\ t SUBSET s
        ==> (FINITE(group_cosets (subgroup_generated G s) t) <=>
             FINITE {left_coset G x t |x| x IN s}) /\
            (FINITE(group_cosets (subgroup_generated G s) t)
             ==> CARD(group_cosets (subgroup_generated G s) t) =
                 CARD {left_coset G x t |x| x IN s})`
  (LABEL_TAC "lc") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MAP_EVERY (fun th -> MP_TAC(ISPECL
     [`subgroup_generated G (s:A->bool)`; `t:A->bool`] th))
     [FINITE_LEFT_COSETS_GROUP_COSETS; CARD_LEFT_COSETS_GROUP_COSETS] THEN
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ;
      LEFT_COSET_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARD_GROUP_COSETS_TOWER;
    SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ; SUBGROUP_GENERATED_IDEMPOT]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_CHAIN = prove
 (`!u:num->A->bool.
        (!n. u(SUC n) SUBSET u n) ==> !i j. i <= j ==> u j SUBSET u i`,
  GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[LE_EXISTS; LEFT_IMP_EXISTS_THM] THEN
  ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN REWRITE_TAC[FORALL_UNWIND_THM2] THEN
  INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; SUBSET_REFL] THEN
  ASM_MESON_TAC[SUBSET_TRANS]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_IDX = prove
 (`!G (top:A topology) (u:num->A->bool) n.
        topological_group G top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n)
        ==> FINITE {left_coset G y (u n) |y| y IN u 0} /\
            ~(CARD {left_coset G y (u n) |y| y IN u 0} = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {left_coset G y ((u:num->A->bool) n) |y| y IN u 0}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HAAR_MEASURE_INDEX_CONTENT_L10B_FIN; HAAR_MEASURE_INDEX_CONTENT_L10B_CHAIN];
    ASM_SMT_TAC[CARD_EQ_0; MEMBER_NOT_EMPTY;
      subgroup_of]]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_LEV = prove
 (`!G (top:A topology) (u:num->A->bool) i j.
        topological_group G top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\ i <= j
        ==> CARD {left_coset G y (u j) |y| y IN u 0} =
            CARD {left_coset G y (u i) |y| y IN u 0} *
            CARD {left_coset G y (u j) |y| y IN u i}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAAR_MEASURE_INDEX_CONTENT_L10B_PROD THEN
  ASM_SMT_TAC[HAAR_MEASURE_INDEX_CONTENT_L10B_CHAIN;
    HAAR_MEASURE_INDEX_CONTENT_L10B_IDX]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_COST = prove
 (`!G (top:A topology) (u:num->A->bool) i j x.
        topological_group G top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\ i <= j /\ x IN group_carrier G
        ==> FINITE {left_coset G y (u j) |y| y IN left_coset G x (u i)} /\
            &(CARD {left_coset G y (u j) |y| y IN left_coset G x (u i)}) *
            inv(&(CARD {left_coset G y (u j) |y| y IN u 0})) =
            inv(&(CARD {left_coset G y (u i) |y| y IN u 0}))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. (u:num->A->bool) n SUBSET group_carrier G` (LABEL_TAC
      "us")
  THENL [ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `j:num`]
    HAAR_MEASURE_INDEX_CONTENT_L10B_IDX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  MP_TAC(SPEC_ALL HAAR_MEASURE_INDEX_CONTENT_L10B_LEV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; MULT_EQ_0;
      DE_MORGAN_THM]) THEN REWRITE_TAC[th])] THEN
  MP_TAC(ISPECL [`G:A group`; `(u:num->A->bool) i`; `(u:num->A->bool) j`;
                 `x:A`] HAAR_MEASURE_INDEX_CONTENT_L10B_CNT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (LABEL_TAC "inj"))] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `(u:num->A->bool) i`;
                 `(u:num->A->bool) j`] HAAR_MEASURE_INDEX_CONTENT_L10B_FIN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[HAAR_MEASURE_INDEX_CONTENT_L10B_CHAIN]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `!a:A. a IN group_carrier G
          ==> left_coset G a ((u:num->A->bool) j) SUBSET group_carrier G`
  (LABEL_TAC "lc") THENL
   [X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[GROUP_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(IMAGE (left_coset G x) {left_coset G y ((u:num->A->bool) j) |y|
                                 y IN u i}) =
    CARD {left_coset G (y:A) (u j) |y| y IN u i}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_INJ];
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM ACCEPT_TAC;
                  ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC(REAL_FIELD `~(m = &0) ==> m * inv(n * m) = inv n`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_FCOV = prove
 (`!G (top:A topology) (u:num->A->bool) n a (c:num->(A->bool)#real) ks.
        topological_group G top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\ a IN group_carrier G /\ FINITE ks /\
        (!k. k IN ks
             ==> (?b m. b IN group_carrier G /\
                        c k = (left_coset G b (u m),
                               inv(&(CARD {left_coset G y (u m) |y|
                                           y IN u 0})))) \/
                 c k = ({},&0)) /\
        left_coset G a (u n) SUBSET UNIONS {FST(c k) | k IN ks}
        ==> inv(&(CARD {left_coset G y (u n) |y| y IN u 0})) <=
            sum ks (\k. SND(c k))`,
  SUBGOAL_THEN
   `!s. FINITE s
        ==> !B:num->(A->bool)->bool.
              (!k. k IN s ==> FINITE(B k))
              ==> CARD(UNIONS(IMAGE B s)) <= nsum s (\k. CARD(B k))`
  (LABEL_TAC "cu") THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[IMAGE_CLAUSES; UNIONS_0; UNIONS_INSERT; CARD_CLAUSES; LE_0]
        THEN
    REPEAT GEN_TAC THEN ASM_SMT_TAC[NSUM_CLAUSES; CARD_UNION_LE; FINITE_UNIONS; FORALL_IN_IMAGE;
      FINITE_IMAGE];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN INTRO_TAC "tg uh ch a fin cp cov" THEN
  SUBGOAL_THEN
   `?bf mf. !k. k IN ks /\ ~((c:num->(A->bool)#real) k = ({},&0))
                ==> (bf:num->A) k IN group_carrier G /\
                    c k = (left_coset G (bf k) ((u:num->A->bool)(mf k)),
                           inv(&(CARD {left_coset G y (u(mf k)) |y|
                                       y IN u 0})))`
  (X_CHOOSE_THEN `bf:num->A` (X_CHOOSE_THEN `mf:num->num` (LABEL_TAC "sk")))
  THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?N. n <= N /\ !k. k IN ks ==> (mf:num->num) k <= N`
  (X_CHOOSE_THEN `N:num` (CONJUNCTS_THEN2 (LABEL_TAC "nN") (LABEL_TAC "mN")))
  THENL
   [MP_TAC(ISPEC `IMAGE (mf:num->num) ks` num_FINITE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?B. !k. (B:num->(A->bool)->bool) k =
            {left_coset G y ((u:num->A->bool) N) |y|
             y IN FST((c:num->(A->bool)#real) k)}`
  (X_CHOOSE_THEN `B:num->(A->bool)->bool` (LABEL_TAC "Bdef")) THENL
   [EXISTS_TAC `\k. {left_coset G y ((u:num->A->bool) N) |y|
                     y IN FST((c:num->(A->bool)#real) k)}` THEN
    GEN_TAC THEN BETA_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k IN ks
        ==> FINITE((B:num->(A->bool)->bool) k) /\
            SND((c:num->(A->bool)#real) k) = &(CARD(B k)) *
                       inv(&(CARD {left_coset G y ((u:num->A->bool) N) |y|
                                   y IN u 0}))`
  (LABEL_TAC "per") THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "Bdef" (fun th -> REWRITE_TAC[th]) THEN
    ASM_CASES_TAC `(c:num->(A->bool)#real) k = ({},&0)` THENL
     [ASM_REWRITE_TAC[SIMPLE_IMAGE; IMAGE_CLAUSES; FINITE_EMPTY; CARD_CLAUSES;
                      REAL_MUL_LZERO];
      ALL_TAC] THEN
    SUBGOAL_THEN `(k:num) IN ks /\ ~((c:num->(A->bool)#real) k = ({},&0))`
     (fun kk -> USE_THEN "sk" (fun th -> MP_TAC(MATCH_MP th kk))) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`;
                   `(mf:num->num) k`; `N:num`; `(bf:num->A) k`]
                     HAAR_MEASURE_INDEX_CONTENT_L10B_COST) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `n:num`;
                 `N:num`; `a:A`] HAAR_MEASURE_INDEX_CONTENT_L10B_COST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "fA") (SUBST1_TAC o SYM)) THEN
  SUBGOAL_THEN
   `sum ks (\k. SND((c:num->(A->bool)#real) k)) =
    &(nsum ks (\k. CARD((B:num->(A->bool)->bool) k))) *
    inv(&(CARD {left_coset G y ((u:num->A->bool) N) |y| y IN u 0}))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_OF_NUM_SUM; SUM_RMUL; SUM_EQ];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS; REAL_OF_NUM_LE] THEN
  TRANS_TAC LE_TRANS `CARD(UNIONS(IMAGE (B:num->(A->bool)->bool) ks))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_GSPEC; IN_UNIONS; EXISTS_IN_IMAGE] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      USE_THEN "cov" (MP_TAC o SPEC `y:A` o REWRITE_RULE[SUBSET]) THEN
      ASM_REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[FINITE_UNIONS; FORALL_IN_IMAGE; FINITE_IMAGE]];
    ASM_SMT_TAC[]]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_CLE = prove
 (`!G (top:A topology) (u:num->A->bool) n a r.
        topological_group G top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\ a IN group_carrier G /\
        r IN covering_sums
          {z | ?b m. b IN group_carrier G /\
                     z = (left_coset G b (u m),
                          inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}
          (left_coset G a (u n))
        ==> inv(&(CARD {left_coset G y (u n) |y| y IN u 0})) <= r`,
  REPEAT GEN_TAC THEN INTRO_TAC "tg u ch a r" THEN
  USE_THEN "r" (MP_TAC o GEN_REWRITE_RULE I [IN_ELIM_THM] o
                REWRITE_RULE[covering_sums]) THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:num->(A->bool)#real`
   (CONJUNCTS_THEN2 (LABEL_TAC "cp")
     (CONJUNCTS_THEN2 (LABEL_TAC "cc") (LABEL_TAC "cs")))) THEN
  SUBGOAL_THEN
   `!i. (?b m. b IN group_carrier G /\
               (cv:num->(A->bool)#real) i =
               (left_coset G b ((u:num->A->bool) m),
                inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))) \/
        cv i = ({},&0)`
  (LABEL_TAC "cp2") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. &0 <= SND((cv:num->(A->bool)#real) i) /\
        open_in (top:A topology) (FST(cv i))`
  (LABEL_TAC "po") THENL
   [ASM_SMT_TAC[REAL_LE_INV; OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES;
     OPEN_IN_EMPTY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `compact_in (top:A topology) (left_coset G (a:A) ((u:num->A->bool) n))`
  MP_TAC THENL
   [ASM_SMT_TAC[LEFT_COSET_AS_IMAGE; IMAGE_COMPACT_IN;
      HOMEOMORPHIC_IMP_CONTINUOUS_MAP; TOPOLOGICAL_GROUP_HOMEOMORPHIC_MAPS];
    ALL_TAC] THEN
  REWRITE_TAC[compact_in] THEN
  DISCH_THEN(MP_TAC o
    SPEC `IMAGE (\i. FST((cv:num->(A->bool)#real) i)) (:num)` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; IN_UNIV] THEN ASM_SMT_TAC[SIMPLE_IMAGE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\i. FST((cv:num->(A->bool)#real) i)`; `(:num)`;
                 `V:(A->bool)->bool`] FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `I0:num->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `I0:num->bool` num_FINITE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  TRANS_TAC REAL_LE_TRANS `sum I0 (\k. SND((cv:num->(A->bool)#real) k))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAAR_MEASURE_INDEX_CONTENT_L10B_FCOV THEN
    MAP_EVERY EXISTS_TAC [`top:A topology`; `a:A`] THEN
    ASM_SMT_TAC[SIMPLE_IMAGE];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum (0..N) (\k. SND((cv:num->(A->bool)#real) k))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[SUM_SUBSET_SIMPLE; FINITE_NUMSEG; SUBSET; IN_NUMSEG; LE_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\k. SND((cv:num->(A->bool)#real) k)`; `from 0`; `N:num`]
    REAL_PARTIAL_SUMS_LE_INFSUM) THEN
  ASM_SMT_TAC[FROM_0; INTER_UNIV; real_summable; REAL_INFSUM_UNIQUE]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_VAL = prove
 (`!G (top:A topology) (u:num->A->bool) n a.
        topological_group G top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\ a IN group_carrier G
        ==> ~(covering_sums
               {z | ?b m. b IN group_carrier G /\
                          z = (left_coset G b (u m),
                               inv(&(CARD {left_coset G y (u m) |y|
                                           y IN u 0})))}
               (left_coset G a (u n)) = {}) /\
            inf(covering_sums
               {z | ?b m. b IN group_carrier G /\
                          z = (left_coset G b (u m),
                               inv(&(CARD {left_coset G y (u m) |y|
                                           y IN u 0})))}
               (left_coset G a (u n))) =
            inv(&(CARD {left_coset G y (u n) |y| y IN u 0}))`,
  REPEAT GEN_TAC THEN INTRO_TAC "tg u ch a" THEN
  MP_TAC(ISPECL
   [`{z | ?b m. b IN group_carrier G /\
                z = (left_coset G b ((u:num->A->bool) m),
                     inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}`;
    `(left_coset G (a:A) ((u:num->A->bool) n),
      inv(&(CARD {left_coset G y (u n) |y| y IN u 0})))`]
   COVERING_SUMS_COST) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC] THEN
  CONJ_TAC THENL
   [ASM_MESON_TAC[MEMBER_NOT_EMPTY];
    MATCH_MP_TAC REAL_INF_UNIQUE THEN ASM_SMT_TAC[HAAR_MEASURE_INDEX_CONTENT_L10B_CLE]]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_POS = prove
 (`!G (u:num->A->bool) z.
        z IN {z | ?b m. b IN group_carrier G /\
                        z = (left_coset G b (u m),
                             inv(&(CARD {left_coset G y (u m) |y| y IN u
                                 0})))}
        ==> &0 <= SND z`,
  ASM_SMT_TAC[REAL_LE_INV_EQ]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_CMEAS = prove
 (`!G (top:A topology) (u:num->A->bool) k (x:A).
        topological_group G top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\ x IN group_carrier G
        ==> left_coset G x (u k) IN
            measure_sets(caratheodory_measure (group_carrier G) {z | ?b m. b
                IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool)
                    m), inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})`,
  REPEAT GEN_TAC THEN INTRO_TAC "tg u ch x" THEN
  SUBGOAL_THEN
   `!b m. b IN group_carrier G
          ==> left_coset G (b:A) ((u:num->A->bool) m) SUBSET group_carrier G`
  (LABEL_TAC "cs") THENL
   [ASM_SIMP_TAC[LEFT_COSET; SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `q = {z | ?b m. b IN group_carrier G /\ k <= m /\
                   z = (left_coset G b ((u:num->A->bool) m),
                        inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}` THEN
  SUBGOAL_THEN
   `!z. z IN q <=>
        ?b m. b IN group_carrier G /\ k <= m /\
              z = (left_coset G b ((u:num->A->bool) m),
                   inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))`
  (LABEL_TAC "q") THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:(A->bool)#real. z IN q ==> &0 <= SND z` (LABEL_TAC "pos")
  THENL
   [ASM_SMT_TAC[REAL_LE_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b m. b IN group_carrier G /\ k <= m
          ==> ~(covering_sums q (left_coset G b ((u:num->A->bool) m)) = {}) /\
              inf(covering_sums q (left_coset G b (u m))) <=
              inv(&(CARD {left_coset G y (u m) |y| y IN u 0}))`
  (LABEL_TAC "le") THENL
   [ASM_SMT_TAC[COVERING_SUMS_COST; COVERING_INF_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `caratheodory_measure (group_carrier G) q =
    caratheodory_measure (group_carrier G)
     {z | ?b m. b IN group_carrier G /\
                z = (left_coset G b ((u:num->A->bool) m),
                     inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}`
  (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC CARATHEODORY_MEASURE_REFINE THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_ACCEPT_TAC HAAR_MEASURE_INDEX_CONTENT_L10B_POS;
      ASM_SMT_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `z:(A->bool)#real` THEN
      DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `m:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`;
        `m:num`; `m + k:num`; `b:A`] HAAR_MEASURE_INDEX_CONTENT_L10B_COST) THEN
      ASM_REWRITE_TAC[LE_ADD] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      ABBREV_TAC `D = {left_coset G y ((u:num->A->bool) (m + k)) |y|
                       y IN left_coset G (b:A) (u m)}` THEN
      SUBGOAL_THEN
       `!d:A->bool.
          d IN D
          ==> ~(covering_sums q d = {}) /\
              inf(covering_sums q d) <=
              inv(&(CARD {left_coset G y ((u:num->A->bool) (m + k)) |y|
                          y IN u 0}))`
      (LABEL_TAC "dv") THENL
       [EXPAND_TAC "D" THEN ASM_SMT_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `left_coset G (b:A) ((u:num->A->bool) m) SUBSET UNIONS D`
      ASSUME_TAC THENL
       [EXPAND_TAC "D" THEN REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
        ASM_SMT_TAC[IN_LEFT_COSET_SELF];
        ALL_TAC] THEN
      USE_THEN "pos" (MP_TAC o SPEC `D:(A->bool)->bool` o MATCH_MP
       (ISPECL [`q:(A->bool)#real->bool`; `\d:A->bool. d`]
         COVERING_INF_FINITE_UNIONS)) THEN
      ASM_SIMP_TAC[IMAGE_ID] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fu")) THEN
      MP_TAC(ISPECL [`q:(A->bool)#real->bool`;
        `left_coset G (b:A) ((u:num->A->bool) m)`;
        `UNIONS (D:(A->bool)->bool)`] COVERING_INF_MONO) THEN
      ASM_SMT_TAC[REAL_LE_TRANS; SUM_CONST; SUM_LE]];
    ALL_TAC] THEN
  MATCH_MP_TAC CARA_FROM_COSTS THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `z:(A->bool)#real` THEN
  DISCH_THEN(X_CHOOSE_THEN `b:A` (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "le" (MP_TAC o SPECL [`b:A`; `m:num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `(u:num->A->bool) k`; `(u:num->A->bool) m`;
                 `x:A`; `b:A`] HAAR_MEASURE_INDEX_CONTENT_L10B_NEST) THEN
  ASM_SIMP_TAC[HAAR_MEASURE_INDEX_CONTENT_L10B_CHAIN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[COVERING_INF_EMPTY; REAL_ADD_RID; REAL_ADD_LID; SET_RULE
   `((c:A->bool) SUBSET x ==> c INTER x = c /\ c DIFF x = {}) /\
    (DISJOINT c x ==> c INTER x = {} /\ c DIFF x = c)`]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_OMEAS = prove
 (`!G (top:A topology) (u:num->A->bool) s.
        topological_group G top /\ second_countable top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\
        (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v) /\
        open_in top s
        ==> s IN measure_sets(caratheodory_measure (group_carrier G) {z | ?b
            m. b IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool)
                m), inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})`,
  REPEAT GEN_TAC THEN INTRO_TAC "tg sc u ch nb s" THEN
  USE_THEN "tg" (ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [topological_group]) THEN
  SUBGOAL_THEN `(s:A->bool) SUBSET group_carrier G` (LABEL_TAC "ss") THENL
   [USE_THEN "s" (MP_TAC o MATCH_MP OPEN_IN_SUBSET) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `U = {w | (?n x. x IN group_carrier G /\
                    w = left_coset G x ((u:num->A->bool) n)) /\
             w SUBSET (s:A->bool)}` THEN
  MP_TAC(SPEC_ALL LINDELOF_SPACE_SUBTOPOLOGY_SUBSET) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_IMP_LINDELOF_SPACE;
               SECOND_COUNTABLE_SUBTOPOLOGY] THEN
  DISCH_THEN(MP_TAC o SPEC `U:(A->bool)->bool`) THEN ANTS_TAC THENL
   [EXPAND_TAC "U" THEN CONJ_TAC THENL
     [ASM_SMT_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
     (GEN_REWRITE_TAC I [SUBSET] THEN REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
         X_GEN_TAC `z:A` THEN DISCH_TAC) THEN
      (SUBGOAL_THEN `(z:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC]) THEN
      (SUBGOAL_THEN `group_id G IN left_coset G (group_inv G (z:A)) s`
          ASSUME_TAC THENL
   [REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING] THEN
    MAP_EVERY EXISTS_TAC [`group_inv G (z:A)`; `z:A`] THEN
        ASM_SIMP_TAC[GROUP_MUL_LINV]; ALL_TAC]) THEN
      (MP_TAC(ISPECL [`G:A group`; `top:A topology`; `group_inv G (z:A)`;
          `s:A->bool`]
    OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
  ASM_SIMP_TAC[GROUP_INV] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1)) THEN
      (USE_THEN "nb" (MP_TAC o SPEC `left_coset G (group_inv G (z:A)) s`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `n:num`)]) THEN
      (EXISTS_TAC `left_coset G (z:A) ((u:num->A->bool) n)`) THEN
      (REPEAT CONJ_TAC) THENL
      [(MAP_EVERY EXISTS_TAC [`n:num`; `z:A`] THEN ASM_REWRITE_TAC[]);
       (TRANS_TAC SUBSET_TRANS `left_coset G (z:A) (left_coset G (group_inv G z) s)`) THEN
        ASM_SMT_TAC[GROUP_SETMUL_MONO; left_coset;
          LEFT_COSET_LEFT_COSET; GROUP_INV; GROUP_MUL_RINV; LEFT_COSET_ID];
       (MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[])]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!w:A->bool. w IN V
        ==> w SUBSET s /\
            ?n x. x IN group_carrier G /\
                  w = left_coset G x ((u:num->A->bool) n)`
  (LABEL_TAC "V") THENL
   [UNDISCH_TAC `(V:(A->bool)->bool) SUBSET U` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s = UNIONS (V:(A->bool)->bool)` SUBST1_TAC THENL
   [ASM_SMT_TAC[UNIONS_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_SETS_UNIONS; HAAR_MEASURE_INDEX_CONTENT_L10B_CMEAS]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_CVAL = prove
 (`!G (top:A topology) (u:num->A->bool) n (x:A).
        topological_group G top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\ x IN group_carrier G
        ==> left_coset G x (u n) IN measure_finite(caratheodory_measure
            (group_carrier G) {z | ?b m. b IN group_carrier G /\ z =
                (left_coset G b ((u:num->A->bool) m), inv(&(CARD {left_coset G
                    y (u m) |y| y IN u 0})))}) /\
            measure_value(caratheodory_measure (group_carrier G) {z | ?b m. b
                IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool)
                    m), inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})
                        (left_coset G x (u n)) =
            inv(&(CARD {left_coset G y (u n) |y| y IN u 0}))`,
  REPEAT GEN_TAC THEN INTRO_TAC "tg u ch x" THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
   [`G:A group`; `top:A topology`; `u:num->A->bool`; `n:num`; `x:A`] th))
   [HAAR_MEASURE_INDEX_CONTENT_L10B_VAL;
    HAAR_MEASURE_INDEX_CONTENT_L10B_CMEAS] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP (ISPEC `group_carrier G:A->bool` CARATHEODORY_MEASURE)
   (ISPECL [`G:A group`; `u:num->A->bool`]
     HAAR_MEASURE_INDEX_CONTENT_L10B_POS)) THEN
  DISCH_THEN(fun th -> ASM_SIMP_TAC[CONJUNCT2 th; IN_ELIM_THM]));;

let HAAR_MEASURE_INDEX_CONTENT_L10B_ONE = prove
 (`!G (top:A topology) (u:num->A->bool).
        topological_group G top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n)
        ==> measure_value(caratheodory_measure (group_carrier G) {z | ?b m. b
            IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}) (u 0) =
                    &1`,
  REPEAT GEN_TAC THEN INTRO_TAC "tg u ch" THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `0`;
                 `group_id G:A`] HAAR_MEASURE_INDEX_CONTENT_L10B_CVAL) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `0`; `0`]
    HAAR_MEASURE_INDEX_CONTENT_L10B_LEV) THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `u:num->A->bool`; `0`]
    HAAR_MEASURE_INDEX_CONTENT_L10B_IDX) THEN
  ASM_SIMP_TAC[GROUP_ID; LE_REFL; LEFT_COSET_ID; SUBGROUP_OF_IMP_SUBSET] THEN
  DISCH_THEN(fun idx -> DISCH_THEN(fun lev ->
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    MP_TAC lev THEN MP_TAC(CONJUNCT2 idx))) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_MUL] THEN
  CONV_TAC REAL_FIELD);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_LINV = prove
 (`!G (top:A topology) (u:num->A->bool).
        topological_group G top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n)
        ==> left_invariant_measure G (caratheodory_measure (group_carrier G)
            {z | ?b m. b IN group_carrier G /\ z = (left_coset G b
                ((u:num->A->bool) m), inv(&(CARD {left_coset G y (u m) |y| y
                    IN u 0})))})`,
  REPEAT GEN_TAC THEN INTRO_TAC "tg u ch" THEN
  SUBGOAL_THEN
   `!c z. c IN group_carrier G /\
          z IN {z | ?b m. b IN group_carrier G /\
                          z = (left_coset G b ((u:num->A->bool) m),
                               inv(&(CARD {left_coset G y (u m) |y|
                                           y IN u 0})))}
          ==> ({x | x IN group_carrier G /\ group_mul G c x IN FST z},SND z) IN
              {z | ?b m. b IN group_carrier G /\
                         z = (left_coset G b (u m),
                              inv(&(CARD {left_coset G y (u m) |y|
                                          y IN u 0})))}`
  (LABEL_TAC "pre") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:A`
     (X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`group_mul G (group_inv G c) b:A`; `k:num`] THEN
    ASM_SIMP_TAC[PAIR_EQ; GROUP_MUL; GROUP_INV] THEN
    SUBGOAL_THEN `!y:A. y IN (u:num->A->bool) k ==> y IN group_carrier G`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN
    ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID;
      GROUP_MUL];
    ALL_TAC] THEN
  SIMP_TAC[left_invariant_measure; CARA_MEASURE_CARRIER;
    HAAR_MEASURE_INDEX_CONTENT_L10B_POS] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  MATCH_MP_TAC CARA_PUSHFORWARD_INVARIANT THEN
  EXISTS_TAC `group_mul G (group_inv G a):A->A` THEN
  ASM_SIMP_TAC[HAAR_MEASURE_INDEX_CONTENT_L10B_POS; GROUP_INV; GROUP_MUL;
               GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RINV;
               GROUP_MUL_LID]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_NNULL = prove
 (`!G (top:A topology) (u:num->A->bool).
        topological_group G top /\ second_countable top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\
        (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
        ==> ~measure_null (caratheodory_measure (group_carrier G) {z | ?b m. b
            IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool) m),
                inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})
                    (group_carrier G)`,
  ASM_SMT_TAC[HAAR_MEASURE_INDEX_CONTENT_L10B_OMEAS; HAAR_MEASURE_INDEX_CONTENT_L10B_ONE;
    measure_null; MEASURE_VALUE_MONO; SUBGROUP_OF_IMP_SUBSET]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_LCS = prove
 (`!G (top:A topology) (u:num->A->bool).
        topological_group G top /\ hausdorff_space top /\ second_countable top
            /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\
        (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
        ==> locally_compact_space top`,
  (REPEAT GEN_TAC THEN INTRO_TAC "tg hd sc u ch nb" THEN
      REWRITE_TAC[locally_compact_space] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC) THEN
  (SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [USE_THEN "tg" (fun th ->
       REWRITE_TAC[CONJUNCT1(REWRITE_RULE[topological_group] th)]); ALL_TAC])
           THEN
  (SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:A) IN topspace top` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (EXISTS_TAC `left_coset G (x:A) ((u:num->A->bool) 0)` THEN
  EXISTS_TAC `left_coset G (x:A) ((u:num->A->bool) 0)` THEN
      REWRITE_TAC[SUBSET_REFL]) THEN
  (REPEAT CONJ_TAC) THENL
  [(MP_TAC(ISPECL [`G:A group`; `top:A topology`; `x:A`; `(u:num->A->bool) 0`]
    OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)]);
   (REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN MATCH_MP_TAC IMAGE_COMPACT_IN THEN
  EXISTS_TAC `top:A topology` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `top:A topology`; `\y:A.
      (x:A)`; `\y:A. y`]
    CONTINUOUS_MAP_GROUP_MUL) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; CONTINUOUS_MAP_ID; ETA_AX]);
   (MATCH_MP_TAC IN_LEFT_COSET_SELF THEN ASM_REWRITE_TAC[])]);;

let HAAR_MEASURE_INDEX_CONTENT_L10B_RADON = prove
 (`!G (top:A topology) (u:num->A->bool).
        topological_group G top /\ hausdorff_space top /\ second_countable top
            /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\ compact_in top (u n))
            /\
        (!n. u(SUC n) SUBSET u n) /\
        (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
        ==> radon_measure top (caratheodory_measure (group_carrier G) {z | ?b
            m. b IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool)
                m), inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))})`,
  REPEAT GEN_TAC THEN INTRO_TAC "tg hd sc u ch nb" THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [USE_THEN "tg" (fun th ->
      REWRITE_TAC[CONJUNCT1(REWRITE_RULE[topological_group] th)]);
    ALL_TAC] THEN
  MP_TAC(GEN `n:num` (GEN `x:A` (SPEC_ALL
    HAAR_MEASURE_INDEX_CONTENT_L10B_CVAL))) THEN
  MP_TAC(GEN `s:A->bool` (SPEC_ALL HAAR_MEASURE_INDEX_CONTENT_L10B_OMEAS)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `mu = caratheodory_measure (group_carrier G) {z | ?b
            m. b IN group_carrier G /\ z = (left_coset G b ((u:num->A->bool)
                m), inv(&(CARD {left_coset G y (u m) |y| y IN u 0})))}` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `measure_carrier (mu:A measure_space) = group_carrier G`
  ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN
    SIMP_TAC[CARA_MEASURE_CARRIER; HAAR_MEASURE_INDEX_CONTENT_L10B_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC RADON_MEASURE_OUTER_REGULAR THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[HAAR_MEASURE_INDEX_CONTENT_L10B_LCS];
    ASM_SMT_TAC[MEASURE_FINITE_COMPACT_IN; OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES;
      IN_LEFT_COSET_SELF];
    EXPAND_TAC "mu" THEN MATCH_MP_TAC CARATHEODORY_MEASURE_OUTER_REGULAR THEN
    ASM_SMT_TAC[REAL_LE_INV_EQ; OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES]]);;

(* ========================================================================= *)
(* The generic Haar measure of a totally disconnected group. For a second    *)
(* countable Hausdorff topological group G with a decreasing sequence u 0, u *)
(* 1, ... of open compact subgroups forming a neighbourhood base at the      *)
(* identity, the Caratheodory measure of the index content (left_coset G x   *)
(* (u n) gets inv(&(CARD of the cosets of u n in                             *)
(* u 0))) is a Haar measure on which every such coset has that value, and u 0 *)
(* has measure 1. The lemmas HAAR_MEASURE_INDEX_CONTENT_L10B_x above belong  *)
(* to this proof.                                                            *)
(* ========================================================================= *)

let HAAR_MEASURE_INDEX_CONTENT =
  prove
 (`
  !(G:A group) (top:A topology) (u:num->A->bool).
        topological_group G top /\ hausdorff_space top /\
        second_countable top /\
        (!n. u n subgroup_of G /\ open_in top (u n) /\
             compact_in top (u n)) /\
        (!n. u(SUC n) SUBSET u n) /\
        (!v. open_in top v /\ group_id G IN v ==> ?n. u n SUBSET v)
        ==> ?m. haar_measure G top m /\
                measure_value m (u 0) = &1 /\
                !n x. x IN group_carrier G
                      ==> measure_value m (left_coset G x (u n)) =
                          inv(&(CARD {left_coset G y (u n) |y| y IN u 0}))`,
  ASM_SMT_TAC[haar_measure; HAAR_MEASURE_INDEX_CONTENT_L10B_LCS;
    HAAR_MEASURE_INDEX_CONTENT_L10B_RADON; HAAR_MEASURE_INDEX_CONTENT_L10B_LINV;
    HAAR_MEASURE_INDEX_CONTENT_L10B_NNULL; HAAR_MEASURE_INDEX_CONTENT_L10B_ONE;
    HAAR_MEASURE_INDEX_CONTENT_L10B_CVAL]);;
