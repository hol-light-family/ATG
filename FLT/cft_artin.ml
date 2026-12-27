(* ========================================================================= *)
(* Idelic Artin reciprocity for abelian extensions of number fields.         *)
(*                                                                           *)
(* A1 (NUMBER_FIELD_NORM_INDEX_ABELIAN), A2 (IDELIC_ARTIN_MAP_ABELIAN) and   *)
(* A3 (IDELIC_ARTIN_RECIPROCITY_ABELIAN) pass from cyclic to abelian Galois  *)
(* groups through the cyclic quotients of a finite abelian group             *)
(* (FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_EXISTS and _INTERS) and the fixed   *)
(* fields of their kernels (GALOIS_EXTENSION_ABELIAN_FIXED_FIELD,            *)
(* FIXED_FIELD_INTER_COMPOSITUM).                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 47 theorems of this file are kept.  *)

needs "FLT/heckechar.ml";;
needs "FLT/idelic_compositum.ml";;
needs "FLT/artin_symbol.ml";;
needs "FLT/second_inequality.ml";;
needs "ANT/decomposition_field.ml";;

(* ------------------------------------------------------------------------- *)
(* Section 1. Fixed fields in abelian Galois extensions.                     *)
(* ------------------------------------------------------------------------- *)

let FIXED_FIELD_INTER_COMPOSITUM = prove
 (`!k:A ring l:B ring h H1 H2.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    H1 subgroup_of galois_group(k,l) h /\ H2 subgroup_of galois_group(k,l) h
    ==> subfield_generated
         (subfield_generated l (fixed_field l (H1 INTER H2)))
         (fixed_field l H1 UNION fixed_field l H2) =
        subfield_generated l (fixed_field l (H1 INTER H2))`,
  ASM_SMT_TAC[NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD; FIXED_FIELD_INTER;
    SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; SUBFIELD_GENERATED_IDEMPOT]);;

let GALOIS_EXTENSION_ABELIAN_FIXED_FIELD = prove
 (`!k:A ring l:B ring h H.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
    H subgroup_of galois_group(k,l) h
    ==> number_field(subfield_generated l (fixed_field l H)) /\
        ring_homomorphism(k,subfield_generated l (fixed_field l H)) h /\
        ring_homomorphism(subfield_generated l (fixed_field l H),l) I /\
        galois_extension(k,subfield_generated l (fixed_field l H)) h /\
        abelian_group
         (galois_group(k,subfield_generated l (fixed_field l H)) h) /\
        galois_extension(subfield_generated l (fixed_field l H),l) I /\
        galois_group(subfield_generated l (fixed_field l H),l) I =
        subgroup_generated (galois_group(k,l) h) H /\
        extension_degree(k,subfield_generated l (fixed_field l H)) h *
        CARD H =
        CARD(group_carrier(galois_group(k,l) h)) /\
        group_epimorphism
         (galois_group(k,l) h,
          galois_group(k,subfield_generated l (fixed_field l H)) h)
         (\s x. if x IN fixed_field l H then s x else x) /\
        {s | s IN group_carrier(galois_group(k,l) h) /\
             (\x. if x IN fixed_field l H then s x else x) = I} = H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(k:A ring) /\ field(l:B ring) /\
                finite_extension(k,l) (h:A->B) /\ normal_extension(k,l) h`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[NUMBER_FIELD_IMP_FIELD; NUMBER_FIELD_TOWER_LAW;
    galois_extension];
   ALL_TAC] THEN
  SUBGOAL_THEN `normal_extension(k:A ring,
                  subfield_generated l (fixed_field l (H:(B->B)->bool)))
                 (h:A->B) /\
                extension_degree(k,subfield_generated l (fixed_field l H)) h *
                CARD H = CARD(group_carrier(galois_group(k,l) h))`
  STRIP_ASSUME_TAC THENL
  [ASM_SMT_TAC[FUNDAMENTAL_THEOREM_OF_GALOIS_THEORY;
     ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`;
                 `fixed_field (l:B ring) (H:(B->B)->bool)`]
    GALOIS_GROUP_RESTRICTION) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_GALOIS_SUBGROUP_FIXED_FIELD;
    NUMBER_FIELD_GALOIS_INTERMEDIATE; FUNDAMENTAL_THEOREM_OF_GALOIS_THEORY] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(galois_group(k:A ring,
                  subfield_generated l (fixed_field l (H:(B->B)->bool)))
                 (h:A->B))` ASSUME_TAC THENL
  [ASM_SMT_TAC[ABELIAN_GROUP_EPIMORPHIC_IMAGE]; ALL_TAC] THEN
  ASM_SIMP_TAC[GALOIS_GROUP; FUNDAMENTAL_THEOREM_OF_GALOIS_THEORY;
    RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(rator(rator(lhand(concl th))))) = "group_kernel"
    with Failure _ -> false)) THEN
  ASM_SIMP_TAC[group_kernel; GALOIS_GROUP]);;

let NUMBER_FIELD_NORM_INDEX_ABELIAN_L2 = prove
 (`!k:A ring l:B ring h.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
     ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
           (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
             (IMAGE (idelic_norm (k,l) h)
                    (group_carrier(unit_group(adele_ring l))))))) /\
         CARD(group_carrier(quotient_group (unit_group(adele_ring k))
           (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
             (IMAGE (idelic_norm (k,l) h)
                    (group_carrier(unit_group(adele_ring l))))))) =
         CARD(group_carrier(galois_group(k,l) h))`,
  ASM_SMT_TAC[IDELIC_ARTIN_MAP_CYCLIC; group_kernel;
    FIRST_GROUP_EPIMORPHISM_THEOREM; FINITE_GALOIS_GROUP;
    NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD; ISOMORPHIC_GROUP_CARD_EQ;
    ISOMORPHIC_GROUP_FINITENESS; CARD_EQ_CARD]);;

let NONCYCLIC_GROUP_NONTRIVIAL_CYCLIC_SUBGROUP = prove
 (`!G:A group.
        FINITE(group_carrier G) /\ ~cyclic_group G
        ==> ?g. g IN group_carrier G /\ ~(g = group_id G) /\
                1 < CARD(group_carrier(subgroup_generated G {g}))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?g:A. g IN group_carrier G /\ ~(g = group_id G)` MP_TAC THENL
   [ASM_MESON_TAC[TRIVIAL_IMP_CYCLIC_GROUP; TRIVIAL_GROUP_SUBSET; SUBSET;
                  IN_SING];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[CARD_SUBSET;
    FINITE_SUBGROUP_GENERATED; INSERT_SUBSET; SUBGROUP_GENERATED_INC;
    SING_SUBSET; CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
    NOT_IN_EMPTY; GROUP_ID; SUBGROUP_GENERATED]);;

let NUMBER_FIELD_NORM_INDEX_ABELIAN_A1N = prove
 (`!d c n. (d:num) * c = n /\ 1 < c /\ ~(n = 0) ==> d < n`,
  ASM_SMT_TAC[MULT_EQ_0; DE_MORGAN_THM; LT_MULT_LCANCEL]);;

(* ------------------------------------------------------------------------- *)
(* Section 2. The idelic Artin map of an abelian extension (A1-A3).          *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_NORM_INDEX_ABELIAN =
  prove
   (`!k:A ring l:B ring h.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
    ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
          (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
            (IMAGE (idelic_norm (k,l) h)
                   (group_carrier(unit_group(adele_ring l))))))) /\
        CARD(group_carrier(quotient_group (unit_group(adele_ring k))
          (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
            (IMAGE (idelic_norm (k,l) h)
                   (group_carrier(unit_group(adele_ring l))))))) divides
        CARD(group_carrier(galois_group(k,l) h))`,
    SUBGOAL_THEN
    `!n k:A ring l:B ring h.
       CARD(group_carrier(galois_group(k,l) h)) = n /\
       number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
       galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
       ==> FINITE(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) /\
           CARD(group_carrier(quotient_group (unit_group(adele_ring k))
             (group_setmul (unit_group(adele_ring k)) (principal_ideles k)
               (IMAGE (idelic_norm (k,l) h)
                      (group_carrier(unit_group(adele_ring l))))))) divides n`
    (fun th -> REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC th THEN
               ASM_REWRITE_TAC[]) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "ih") THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `cyclic_group(galois_group(k:A ring,l:B ring) h)` THENL
    [ASM_SIMP_TAC[NUMBER_FIELD_NORM_INDEX_ABELIAN_L2; DIVIDES_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
    ASSUME_TAC THENL
    [ASM_SMT_TAC[FINITE_GALOIS_GROUP; NUMBER_FIELD_TOWER_LAW;
      NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    MP_TAC(ISPEC `galois_group(k:A ring,l:B ring) h`
           NONCYCLIC_GROUP_NONTRIVIAL_CYCLIC_SUBGROUP) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:B->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~((n:num) = 0)` ASSUME_TAC THENL
    [ASM_MESON_TAC[CARD_EQ_0; MEMBER_NOT_EMPTY]; ALL_TAC] THEN
    ABBREV_TAC `hsub = group_carrier(subgroup_generated
    (galois_group(k:A ring,l:B ring) h) {sg:B->B})` THEN
    SUBGOAL_THEN
    `(hsub:(B->B)->bool) subgroup_of galois_group(k:A ring,l:B ring) h`
    ASSUME_TAC THENL
    [EXPAND_TAC "hsub" THEN REWRITE_TAC[SUBGROUP_SUBGROUP_GENERATED];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `hsub:(B->B)->bool`]
      GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC
    `mf = subfield_generated l (fixed_field l (hsub:(B->B)->bool))` THEN
    SUBGOAL_THEN `CARD(group_carrier(galois_group(k:A ring,mf:B ring) h)) =
                 extension_degree(k,mf) h` ASSUME_TAC THENL
    [ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD; NUMBER_FIELD_TOWER_LAW;
       NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    REMOVE_THEN "ih" (MP_TAC o SPEC
      `CARD(group_carrier(galois_group(k:A ring,mf:B ring) h))`) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_NORM_INDEX_ABELIAN_A1N] THEN
    DISCH_THEN(MP_TAC o SPECL [`k:A ring`; `mf:B ring`; `h:A->B`]) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `mf:B ring`; `l:B ring`; `h:A->B`; `I:B->B`]
      NUMBER_FIELD_NORM_INDEX_TOWER) THEN
    ASM_SMT_TAC[I_O_ID; DIVIDES_TRANS; DIVIDES_MUL_R;
      SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED; CYCLIC_GROUP_GENERATED;
        NUMBER_FIELD_NORM_INDEX_ABELIAN_L2]);;

let FIXED_FIELD_GALOIS_GROUP_SUBFIELD = prove
 (`!k:A ring l:B ring h H.
     number_field l /\ H SUBSET group_carrier(galois_group(k,l) h)
     ==> fixed_field l H subfield_of l /\
         ring_carrier(subfield_generated l (fixed_field l H)) =
         fixed_field l H`,
  ASM_SMT_TAC[SUBFIELD_OF_FIXED_FIELD; NUMBER_FIELD_IMP_FIELD;
    GALOIS_GROUP_RING_HOMOMORPHISM; ring_endomorphism;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD]);;

let GALOIS_EXTENSION_ABELIAN_FIXED_FIELD_CYCLIC = prove
 (`!k:A ring l:B ring h H.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
    H subgroup_of galois_group(k,l) h /\
    cyclic_group(quotient_group (galois_group(k,l) h) H)
    ==> cyclic_group
         (galois_group(k,subfield_generated l (fixed_field l H)) h) /\
        fixed_field l H subfield_of l /\
        ring_carrier(subfield_generated l (fixed_field l H)) =
        fixed_field l H /\
        (!s y. s IN group_carrier(galois_group(k,l) h) /\
               y IN ring_carrier(subfield_generated l (fixed_field l H))
               ==> s(I y) =
                   I((\s x. if x IN fixed_field l H then s x else x) s y)) /\
        {s | s IN group_carrier(galois_group(k,l) h) /\
             (\s x. if x IN fixed_field l H then s x else x) s = I} = H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FIXED_FIELD_GALOIS_GROUP_SUBFIELD) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN STRIP_TAC THEN
  REWRITE_TAC[I_THM] THEN
  MP_TAC(SPEC_ALL GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FIRST_GROUP_EPIMORPHISM_THEOREM) THEN
  REWRITE_TAC[group_kernel; CONJUNCT1(CONJUNCT2 GALOIS_GROUP)] THEN
  ASM_SMT_TAC[ISOMORPHIC_GROUP_CYCLICITY]);;

let IDELIC_ARTIN_MAP_ABELIAN_A2C = prove
 (`!k:A ring m:B ring h.
     number_field k /\ number_field m /\ ring_homomorphism(k,m) h /\
     galois_extension(k,m) h /\ cyclic_group(galois_group(k,m) h)
     ==> ?art. group_homomorphism(unit_group(adele_ring k),
                                  galois_group(k,m) h) art /\
               (!x. x IN principal_ideles k
                    ==> art x = group_id(galois_group(k,m) h)) /\
               ?S m0. FINITE S /\
                      (!P. P IN S
                           ==> prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})) /\
                      (!P Q. prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\ ~(P IN S) /\
                             prime_ideal (ring_of_integers m) Q /\
                             IMAGE h P SUBSET Q
                             ==> group_carrier(inertia_group(k,m) h
                                   (ring_of_integers m) Q) = {I}) /\
                      ring_ideal (ring_of_integers k) m0 /\
                      ~(m0 = {ring_0 k}) /\
                      (!P. prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k}) /\ m0 SUBSET P
                           ==> P IN S) /\
                      !x. idele_adjuster k m0 x (ring_1 k)
                          ==> art x = idele_frobenius_outside (k,m) h S x`,
  ASM_SMT_TAC[IDELIC_ARTIN_MAP_CYCLIC; group_epimorphism;
    IDELIC_ARTIN_MAP_KILLS_PRINCIPAL]);;

let IDELIC_ARTIN_MAP_ABELIAN_A2Q = prove
 (`!k:A ring l:B ring h N.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
     N subgroup_of galois_group(k,l) h /\
     cyclic_group(quotient_group (galois_group(k,l) h) N)
     ==> !m. m = subfield_generated l (fixed_field l N)
             ==> ?art. group_homomorphism(unit_group(adele_ring k),
                                  galois_group(k,m) h) art /\
               (!x. x IN principal_ideles k
                    ==> art x = group_id(galois_group(k,m) h)) /\
               ?S m0. FINITE S /\
                      (!P. P IN S
                           ==> prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k})) /\
                      (!P Q. prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\ ~(P IN S) /\
                             prime_ideal (ring_of_integers m) Q /\
                             IMAGE h P SUBSET Q
                             ==> group_carrier(inertia_group(k,m) h
                                   (ring_of_integers m) Q) = {I}) /\
                      ring_ideal (ring_of_integers k) m0 /\
                      ~(m0 = {ring_0 k}) /\
                      (!P. prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k}) /\ m0 SUBSET P
                           ==> P IN S) /\
                      !x. idele_adjuster k m0 x (ring_1 k)
                          ==> art x = idele_frobenius_outside (k,m) h S x`,
  ASM_SMT_TAC[IDELIC_ARTIN_MAP_ABELIAN_A2C;
    GALOIS_EXTENSION_ABELIAN_FIXED_FIELD;
    GALOIS_EXTENSION_ABELIAN_FIXED_FIELD_CYCLIC]);;

let IDELIC_ARTIN_MAP_ABELIAN =
  prove
   (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?art. group_homomorphism(unit_group(adele_ring k),
                                 galois_group(k,l) h) art /\
                  (!x. x IN principal_ideles k
                       ==> art x = group_id(galois_group(k,l) h)) /\
                  ?S m0. FINITE S /\
                         (!P. P IN S
                              ==> prime_ideal (ring_of_integers k) P /\
                                  ~(P = {ring_0 k})) /\
                         (!P Q. prime_ideal (ring_of_integers k) P /\
                                ~(P = {ring_0 k}) /\ ~(P IN S) /\
                                prime_ideal (ring_of_integers l) Q /\
                                IMAGE h P SUBSET Q
                                ==> group_carrier(inertia_group(k,l) h
                                      (ring_of_integers l) Q) = {I}) /\
                         ring_ideal (ring_of_integers k) m0 /\
                         ~(m0 = {ring_0 k}) /\
                         (!P. prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\ m0 SUBSET P
                              ==> P IN S) /\
                         !x. idele_adjuster k m0 x (ring_1 k)
                             ==> art x = idele_frobenius_outside (k,l) h S x`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FINITE_GALOIS_GROUP; NUMBER_FIELD_TOWER_LAW;
       NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    ABBREV_TAC
    `fam = {N | N subgroup_of galois_group(k:A ring,l:B ring) h /\
                {I:B->B} SUBSET N /\
                cyclic_group(quotient_group (galois_group(k,l) h) N)}` THEN
    SUBGOAL_THEN
    `!fs. FINITE fs
          ==> fs SUBSET fam
              ==> !m. m = subfield_generated l (fixed_field l
                      (group_carrier(galois_group(k:A ring,l:B ring) h) INTER
                       INTERS fs))
                      ==> ?art. group_homomorphism(unit_group(adele_ring k),
                                    galois_group(k,m) h) art /\
                 (!x. x IN principal_ideles k
                      ==> art x = group_id(galois_group(k,m) h)) /\
                 ?S m0. FINITE S /\
                        (!P. P IN S
                             ==> prime_ideal (ring_of_integers k) P /\
                                 ~(P = {ring_0 k})) /\
                        (!P Q. prime_ideal (ring_of_integers k) P /\
                               ~(P = {ring_0 k}) /\ ~(P IN S) /\
                               prime_ideal (ring_of_integers m) Q /\
                               IMAGE h P SUBSET Q
                               ==> group_carrier(inertia_group(k,m) h
                                     (ring_of_integers m) Q) = {I}) /\
                        ring_ideal (ring_of_integers k) m0 /\
                        ~(m0 = {ring_0 k}) /\
                        (!P. prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k}) /\ m0 SUBSET P
                             ==> P IN S) /\
                        !x. idele_adjuster k m0 x (ring_1 k)
                            ==> art x = idele_frobenius_outside (k,m) h S x`
    MP_TAC THENL
    [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_SMT_TAC[INTERS_0; INTER_UNIV;
       IDELIC_ARTIN_MAP_ABELIAN_A2Q; CARRIER_SUBGROUP_OF;
       TRIVIAL_IMP_CYCLIC_GROUP; TRIVIAL_QUOTIENT_GROUP_SELF];
      ALL_TAC] THEN
     MAP_EVERY X_GEN_TAC [`n0:(B->B)->bool`; `fs:((B->B)->bool)->bool`] THEN
     REWRITE_TAC[INSERT_SUBSET] THEN
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
     STRIP_TAC THEN REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC[] THEN
     DISCH_THEN(LABEL_TAC "ih2") THEN
     X_GEN_TAC `m:B ring` THEN DISCH_THEN SUBST1_TAC THEN
     UNDISCH_TAC `(n0:(B->B)->bool) IN fam` THEN EXPAND_TAC "fam" THEN
     REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
     REWRITE_TAC[INTERS_INSERT] THEN
     ONCE_REWRITE_TAC[SET_RULE
      `(a:(B->B)->bool) INTER (b INTER c) = b INTER (a INTER c)`] THEN
     ABBREV_TAC `h2 = group_carrier(galois_group(k:A ring,l:B ring) h) INTER
                      INTERS(fs:((B->B)->bool)->bool)` THEN
     SUBGOAL_THEN
     `(h2:(B->B)->bool) subgroup_of galois_group(k:A ring,l:B ring) h`
     ASSUME_TAC THENL
     [EXPAND_TAC "h2" THEN REWRITE_TAC[GSYM INTERS_INSERT] THEN
      MATCH_MP_TAC SUBGROUP_OF_INTERS THEN
      REWRITE_TAC[NOT_INSERT_EMPTY; FORALL_IN_INSERT; CARRIER_SUBGROUP_OF] THEN
      X_GEN_TAC `n1:(B->B)->bool` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(n1:(B->B)->bool) IN fam` MP_TAC THENL
       [ASM_SMT_TAC[];
        EXPAND_TAC "fam" THEN SIMP_TAC[IN_ELIM_THM]];
      ALL_TAC] THEN
     MAP_EVERY (fun t ->
       MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t]
         GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
       ASM_SIMP_TAC[SUBGROUP_OF_INTER] THEN STRIP_TAC THEN
       MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; t]
         FIXED_FIELD_GALOIS_GROUP_SUBFIELD) THEN
       ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET; SUBGROUP_OF_INTER] THEN STRIP_TAC)
      [`n0:(B->B)->bool`; `h2:(B->B)->bool`; `n0 INTER h2:(B->B)->bool`] THEN
     MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `n0:(B->B)->bool`]
       IDELIC_ARTIN_MAP_ABELIAN_A2Q) THEN
     ASM_SIMP_TAC[] THEN
     DISCH_THEN(MP_TAC o SPEC
       `subfield_generated l (fixed_field l (n0:(B->B)->bool))`) THEN
     REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `art1:adele->B->B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))
         THEN
     REMOVE_THEN "ih2" (MP_TAC o SPEC
       `subfield_generated l (fixed_field l (h2:(B->B)->bool))`) THEN
     REWRITE_TAC[] THEN
     DISCH_THEN(X_CHOOSE_THEN `art2:adele->B->B`
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))
         THEN
     SUBGOAL_THEN
     `ring_homomorphism(subfield_generated l (fixed_field l (n0:(B->B)->bool)),
                        subfield_generated l (fixed_field l (n0 INTER h2))) I /\
      ring_homomorphism(subfield_generated l (fixed_field l (h2:(B->B)->bool)),
                        subfield_generated l (fixed_field l (n0 INTER h2))) I`
     STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ; IMAGE_I]
       THEN
      CONJ_TAC THEN MATCH_MP_TAC FIXED_FIELD_ANTIMONO THEN SET_TAC[];
      ALL_TAC] THEN
     MP_TAC(ISPECL
      [`k:A ring`; `subfield_generated l (fixed_field l (n0:(B->B)->bool))`;
       `subfield_generated l (fixed_field l (h2:(B->B)->bool))`;
       `subfield_generated l (fixed_field l (n0 INTER h2:(B->B)->bool))`;
       `h:A->B`; `h:A->B`; `I:B->B`; `I:B->B`; `art1:adele->B->B`;
       `art2:adele->B->B`] IDELIC_ARTIN_MAP_COMPOSITUM) THEN
     ASM_SMT_TAC[I_O_ID; IMAGE_I; FIXED_FIELD_INTER_COMPOSITUM];
     DISCH_THEN(MP_TAC o SPEC `fam:((B->B)->bool)->bool`) THEN ANTS_TAC THENL
      [MATCH_MP_TAC FINITE_SUBSET THEN
       ASM_SMT_TAC[FINITE_POWERSET; subgroup_of];
       ALL_TAC] THEN
     REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(MP_TAC o SPEC `l:B ring`) THEN
     ANTS_TAC THENL
      [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`; `{I:B->B}`]
         FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_INTERS) THEN
       ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
        [ASM_SMT_TAC[TRIVIAL_SUBGROUP_OF; GALOIS_GROUP]; ALL_TAC] THEN
       DISCH_THEN SUBST1_TAC THEN
       SUBGOAL_THEN `fixed_field l {I:B->B} = ring_carrier l` SUBST1_TAC THENL
        [REWRITE_TAC[fixed_field; IN_SING; FORALL_UNWIND_THM2; I_THM] THEN
         SET_TAC[];
         REWRITE_TAC[SUBFIELD_GENERATED_RING_CARRIER]];
       DISCH_THEN ACCEPT_TAC]]);;

let IDELIC_ARTIN_RECIPROCITY_ABELIAN_A3O = prove
 (`!k:A ring l:B ring h
   (art:adele->B->B).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
     group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h) art /\
     (!x. x IN principal_ideles k
          ==> art x = group_id(galois_group(k,l) h)) /\
     (?S m0. FINITE S /\
             (!P. P IN S
                  ==> prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})) /\
             (!P Q. prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\ ~(P IN S) /\
                    prime_ideal (ring_of_integers l) Q /\
                    IMAGE h P SUBSET Q
                    ==> group_carrier(inertia_group(k,l) h
                          (ring_of_integers l) Q) = {I}) /\
             ring_ideal (ring_of_integers k) m0 /\
             ~(m0 = {ring_0 k}) /\
             (!P. prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k}) /\ m0 SUBSET P
                  ==> P IN S) /\
             !x. idele_adjuster k m0 x (ring_1 k)
                 ==> art x = idele_frobenius_outside (k,l) h S x)
     ==> IMAGE art (group_carrier(unit_group(adele_ring k))) =
         group_carrier(galois_group(k,l) h)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_GALOIS_GROUP; NUMBER_FIELD_TOWER_LAW;
                  NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`group_carrier(unit_group(adele_ring(k:A ring)))`;
                 `unit_group(adele_ring(k:A ring))`;
                 `galois_group(k:A ring,l:B ring) h`; `art:adele->B->B`]
    (GEN_ALL SUBGROUP_OF_HOMOMORPHIC_IMAGE)) THEN
  ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF] THEN DISCH_TAC THEN
  ASM_CASES_TAC
   `IMAGE (art:adele->B->B)
     (group_carrier(unit_group(adele_ring k))) =
    group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) h`;
   `IMAGE (art:adele->B->B) (group_carrier(unit_group(adele_ring k)))`]
       FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:(B->B)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `N:(B->B)->bool`]
    GALOIS_EXTENSION_ABELIAN_FIXED_FIELD) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `N:(B->B)->bool`]
    GALOIS_EXTENSION_ABELIAN_FIXED_FIELD_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
     `subfield_generated l (fixed_field l (N:(B->B)->bool))`; `h:A->B`]
    IDELIC_ARTIN_MAP_CYCLIC) THEN
  ASM_REWRITE_TAC[group_epimorphism] THEN
  DISCH_THEN(X_CHOOSE_THEN `artc:adele->B->B` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`;
     `subfield_generated l (fixed_field l (N:(B->B)->bool))`; `h:A->B`;
     `artc:adele->B->B`] IDELIC_ARTIN_MAP_KILLS_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`;
     `subfield_generated l (fixed_field l (N:(B->B)->bool))`;
     `h:A->B`; `h:A->B`; `I:B->B`; `art:adele->B->B`;
     `(\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                    else x)`] IDELIC_ARTIN_MAP_RESTRICT) THEN
  ASM_REWRITE_TAC[I_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`k:A ring`;
     `subfield_generated l (fixed_field l (N:(B->B)->bool))`; `h:A->B`;
     `(\s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                    else x) o
      (art:adele->B->B)`; `artc:adele->B->B`] IDELIC_ARTIN_MAP_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "uq") THEN
  ABBREV_TAC
   `rr = \s:B->B x:B. if x IN fixed_field l (N:(B->B)->bool) then s x
                      else x` THEN
  SUBGOAL_THEN
   `!s. (\x:B. if x IN fixed_field l (N:(B->B)->bool) then s x else x) =
        (rr:(B->B)->B->B) s`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
  THENL [EXPAND_TAC "rr" THEN REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `~(N = group_carrier(galois_group(k:A ring,l:B ring) h))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[SUBGROUP_OF_IMP_SUBSET] THEN
  REMOVE_THEN "uq" MP_TAC THEN REWRITE_TAC[o_THM] THEN ASM SET_TAC[]);;

let IDELIC_ARTIN_RECIPROCITY_ABELIAN_A3K = prove
 (`!k:A ring l:B ring h
   (art:adele->B->B).
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h) /\
     group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h) art /\
     (!x. x IN principal_ideles k
          ==> art x = group_id(galois_group(k,l) h)) /\
     (?S m0. FINITE S /\
             (!P. P IN S
                  ==> prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k})) /\
             (!P Q. prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\ ~(P IN S) /\
                    prime_ideal (ring_of_integers l) Q /\
                    IMAGE h P SUBSET Q
                    ==> group_carrier(inertia_group(k,l) h
                          (ring_of_integers l) Q) = {I}) /\
             ring_ideal (ring_of_integers k) m0 /\
             ~(m0 = {ring_0 k}) /\
             (!P. prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k}) /\ m0 SUBSET P
                  ==> P IN S) /\
             !x. idele_adjuster k m0 x (ring_1 k)
                 ==> art x = idele_frobenius_outside (k,l) h S x)
     ==> {x | x IN group_carrier(unit_group(adele_ring k)) /\
              art x = group_id(galois_group(k,l) h)} =
         group_setmul (unit_group(adele_ring k)) (principal_ideles k)
          (IMAGE (idelic_norm (k,l) h)
                 (group_carrier(unit_group(adele_ring l))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
                       ASSUME_TAC(MATCH_MP IDELIC_ARTIN_RECIPROCITY_ABELIAN_A3O
                                  th) THEN
                       MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(unit_group(adele_ring(l:B ring)))
        ==> (art:adele->B->B)
            (idelic_norm (k:A ring,l) h y) =
            group_id(galois_group(k,l) h)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IDELIC_ARTIN_MAP_KILLS_NORMS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p z. p IN principal_ideles k /\
          z IN group_carrier(unit_group(adele_ring(l:B ring)))
          ==> group_mul (unit_group(adele_ring k)) p
                (idelic_norm (k:A ring,l) h z) IN
              group_carrier(unit_group(adele_ring k)) /\
              (art:adele->B->B)
              (group_mul (unit_group(adele_ring k)) p
                (idelic_norm (k,l) h z)) =
              group_id(galois_group(k,l) h)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `p IN group_carrier(unit_group(adele_ring(k:A ring))) /\
      idelic_norm (k,l:B ring) h z IN group_carrier(unit_group(adele_ring k))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[PRINCIPAL_IDELES_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
        MP_TAC(SPEC_ALL GROUP_HOMOMORPHISM_IDELIC_NORM) THEN
        ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]];
      ASM_SIMP_TAC[GROUP_MUL; GROUP_MUL_LID; GROUP_ID]];
    ALL_TAC] THEN
  ABBREV_TAC
   `nn = group_setmul (unit_group(adele_ring(k:A ring))) (principal_ideles k)
          (IMAGE (idelic_norm (k,l:B ring) h)
                 (group_carrier(unit_group(adele_ring l))))` THEN
  SUBGOAL_THEN
   `nn SUBSET
    {x | x IN group_carrier(unit_group(adele_ring k)) /\
         (art:adele->B->B) x =
         group_id(galois_group(k:A ring,l:B ring) h)}`
  ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN
    REWRITE_TAC[SUBSET; IN_GROUP_SETMUL; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nn subgroup_of unit_group(adele_ring(k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_SETMUL; ABELIAN_UNIT_GROUP; PRINCIPAL_IDELES_SUBGROUP;
     SUBGROUP_GROUP_IMAGE; GROUP_HOMOMORPHISM_IDELIC_NORM; group_image];
    ALL_TAC] THEN
  SUBGOAL_THEN `nn normal_subgroup_of unit_group(adele_ring(k:A ring))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_NORM_INDEX_ABELIAN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring(k:A ring))`; `galois_group(k:A ring,l:B ring) h`;
    `nn:adele->bool`; `art:adele->B->B`]
   QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM) THEN
  ASM_REWRITE_TAC[group_epimorphism; group_kernel] THEN
  DISCH_THEN(X_CHOOSE_THEN `artq:(adele->bool)->B->B`
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "qim"))
                    (LABEL_TAC "univ"))) THEN
  SUBGOAL_THEN
   `CARD(group_carrier(galois_group(k:A ring,l:B ring) h)) =
    CARD(group_carrier(quotient_group (unit_group(adele_ring k)) nn))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CARD_IMAGE_LE; DIVIDES_LE; CARD_EQ_0;
     GROUP_CARRIER_NONEMPTY; FINITE_IMAGE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`artq:(adele->bool)->B->B`;
    `group_carrier(quotient_group (unit_group(adele_ring(k:A ring))) nn)`]
   CARD_IMAGE_EQ_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "inj") THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:adele` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `right_coset (unit_group(adele_ring(k:A ring))) nn x =
    right_coset (unit_group(adele_ring k)) nn
                (group_id(unit_group(adele_ring k)))`
  MP_TAC THENL
   [REMOVE_THEN "inj" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_ID; CONJUNCT1 QUOTIENT_GROUP; SIMPLE_IMAGE; ETA_AX;
                 FUN_IN_IMAGE];
    ASM_SIMP_TAC[RIGHT_COSET_ID; RIGHT_COSET_EQ_SUBGROUP]]);;

let IDELIC_ARTIN_RECIPROCITY_ABELIAN =
  prove
   (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ abelian_group(galois_group(k,l) h)
        ==> ?art. group_epimorphism(unit_group(adele_ring k),galois_group(k,l)
            h)
                   art /\
                  {x | x IN group_carrier(unit_group(adele_ring k)) /\
                       art x = group_id(galois_group(k,l) h)} =
                  group_setmul (unit_group(adele_ring k)) (principal_ideles k)
                   (IMAGE (idelic_norm (k,l) h)
                          (group_carrier(unit_group(adele_ring l)))) /\
                  ?S m0. FINITE S /\
                         (!P. P IN S
                              ==> prime_ideal (ring_of_integers k) P /\
                                  ~(P = {ring_0 k})) /\
                         (!P Q. prime_ideal (ring_of_integers k) P /\
                                ~(P = {ring_0 k}) /\ ~(P IN S) /\
                                prime_ideal (ring_of_integers l) Q /\
                                IMAGE h P SUBSET Q
                                ==> group_carrier(inertia_group(k,l) h
                                      (ring_of_integers l) Q) = {I}) /\
                         ring_ideal (ring_of_integers k) m0 /\
                         ~(m0 = {ring_0 k}) /\
                         (!P. prime_ideal (ring_of_integers k) P /\
                              ~(P = {ring_0 k}) /\ m0 SUBSET P
                              ==> P IN S) /\
                         !x. idele_adjuster k m0 x (ring_1 k)
                             ==> art x = idele_frobenius_outside (k,l) h S x`,
    ASM_SMT_TAC[IDELIC_ARTIN_MAP_ABELIAN; IDELIC_ARTIN_RECIPROCITY_ABELIAN_A3O;
      IDELIC_ARTIN_RECIPROCITY_ABELIAN_A3K; group_epimorphism]);;
