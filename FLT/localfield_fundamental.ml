(* ========================================================================= *)
(* Local fundamental classes at the completions of a Galois extension of     *)
(* number fields.                                                            *)
(*                                                                           *)
(* For a Galois extension l/k of number fields, a prime W of l over a        *)
(* nonzero prime P of k, the completions K_P and L_W, an embedding ph of L_W *)
(* into an algebraically closed field c over which K_P is algebraic, and a   *)
(* class u in H^2(D_W,L_W^x), the data of the texts below say that the image *)
(* of u under the restriction map G_{K_P} -> D_W and ph is the inflated      *)
(* carry class of a Frobenius coset s of the unramified extension of degree  *)
(* |D_W| and of a uniformizer t: u is the local fundamental class.           *)
(*                                                                           *)
(* The first part defines the restriction map, pointwise by ph(g_W(y)) =     *)
(* g(ph y), as a continuous homomorphism G_{K_P} -> D_W, and shows that the  *)
(* compatible map along it and ph is a homomorphism into the Brauer group.   *)
(* The second part proves the texts from the class field theory of local     *)
(* fields (ANT/local_cohomology.ml, ANT/local_extension_class.ml): K_P is a  *)
(* local field and L_W a finite Galois extension of it with group D_W        *)
(* (FLT/localfield_completion_local.ml), and the class with the data is      *)
(* the class that corresponds to the fundamental class of L_W over K_P.      *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 32 theorems of this file are kept.  *)

needs "FLT/adele_galois.ml";;
needs "FLT/localfield_brauerunr.ml";;
needs "FLT/localfield_brauerinv.ml";;

let localfield_fundamental_saved_interface = !the_interface;;
prioritize_num();;

needs "FLT/localfield_completion_local.ml";;
needs "ANT/local_extension_class.ml";;

(* ------------------------------------------------------------------------- *)
(* The local extension K_P -> L_W is finite Galois of degree |D_W|, c is     *)
(* Galois over K_P, and the image of L_W in c is a finite Galois level.      *)
(* ------------------------------------------------------------------------- *)

let LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\
    prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
      (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
      algebraically_closed_field c /\ ring_monomorphism(
            (fraction_ring(adic_completion_ring (ring_of_integers l) W)),c)
      ph /\ algebraic_extension(
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)),c)
      (ph o (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h P W))
    ==> finite_extension((fraction_ring(adic_completion_ring
                        (ring_of_integers k) P)),(fraction_ring(
                        adic_completion_ring (ring_of_integers l) W)))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h
       P W) /\
        galois_extension((fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)),(fraction_ring(
                            adic_completion_ring (ring_of_integers l) W)))
          (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W) /\
        CARD(group_carrier (decomposition_group(k,l) h W)) =
            extension_degree((fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)),(fraction_ring(
                            adic_completion_ring (ring_of_integers l) W)))
          (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W) /\
        ring_char
          (fraction_ring(adic_completion_ring (ring_of_integers k) P)) = 0
          /\
        galois_extension((fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)),c) (ph o (
                      adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h P W)) /\
        (IMAGE (ph:adic_number_b->C) (ring_carrier
               (fraction_ring(adic_completion_ring (ring_of_integers l) W))))
          IN finite_galois_subfields((fraction_ring(adic_completion_ring
                            (ring_of_integers k) P)),c) (ph o (
                      adic_completion_field_hom
                      (ring_of_integers k,ring_of_integers l) h P W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
     NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
     NUMBER_FIELD_DECOMPOSITION_LOCAL_AUTOMORPHISM) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
    MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_extension]) THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISM_IMP_ISOMORPHIC; ISOMORPHIC_GROUP_CARD_EQ;
                ISOMORPHIC_GROUP_FINITENESS; EXTENSION_DEGREE_EQ_0;
                GALOIS_EXTENSION_EQ_CARD; CARD_EQ_CARD; FINITE_DECOMPOSITION_INERTIA_GROUPS;
                  NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD; CARD_EQ_0];
    STRIP_TAC] THEN
  ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; number_field; galois_extension;
    ALGEBRAICALLY_CLOSED_IMP_NORMAL_EXTENSION; PERFECT_FIELD_IMP_SEPARABLE_EXTENSION;
    PERFECT_FIELD_CHAR_0; EMBEDDED_FINITE_GALOIS_SUBFIELD; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* A finite Galois extension lw of kp, embedded by ph in a field c that is   *)
(* Galois over kp, and a group D with an isomorphism i onto the Galois group *)
(* of lw over kp. An element g of the Galois group of c over kp restricts to *)
(* the image of lw; transported back to lw the restriction is i f for a      *)
(* unique f in D, and g |-> f is a homomorphism, continuous for the Krull    *)
(* topology and the discrete topology on D.                                  *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_EMBEDDED_RESTRICTION = prove
 (`!(kp:K ring) (lw:L ring) hw (c:C ring) ph (D:X group) i.
        group_isomorphism(D,galois_group(kp,lw) hw) i /\
        finite_extension(kp,lw) hw /\ galois_extension(kp,lw) hw /\
        galois_extension(kp,c) (ph o hw) /\ ring_monomorphism(lw,c) ph
        ==> (!g. g IN group_carrier(galois_group(kp,c) (ph o hw))
                 ==> ?!f. f IN group_carrier D /\
                          !y. y IN ring_carrier lw ==> ph(i f y) = g(ph y)) /\
            group_homomorphism(galois_group(kp,c) (ph o hw),D)
              (\g. @f. f IN group_carrier D /\
                       !y. y IN ring_carrier lw ==> ph(i f y) = g(ph y)) /\
            continuous_map
              (krull_topology(kp,c) (ph o hw),
               discrete_topology(group_carrier D))
              (\g. @f. f IN group_carrier D /\
                       !y. y IN ring_carrier lw ==> ph(i f y) = g(ph y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iso") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `field(lw:L ring) /\ field(c:C ring) /\
    ring_homomorphism(kp:K ring,lw) hw /\ ring_homomorphism(lw,c) (ph:L->C)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f y. f IN group_carrier D /\ y IN ring_carrier lw
           ==> (i:X->L->L) f y IN ring_carrier (lw:L ring)) /\
    (!f y. f IN group_carrier D /\ ~(y IN ring_carrier lw) ==> i f y = y) /\
    (!f g. f IN group_carrier D /\ g IN group_carrier D
           ==> i (group_mul D f g) = i f o i g)`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "iso" (MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; IN_GALOIS_GROUP; GALOIS_GROUP;
      PERMUTES_IN_IMAGE; permutes];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kp:K ring`; `lw:L ring`; `c:C ring`; `hw:K->L`; `ph:L->C`]
    EMBEDDED_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 MP_TAC (K ALL_TAC)))) THEN
  GEN_REWRITE_TAC LAND_CONV [ring_isomorphism] THEN
  DISCH_THEN(X_CHOOSE_THEN `ph':C->L` (fun th -> ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [ring_isomorphisms] th))) THEN
  MP_TAC(ISPECL
   [`(ph:L->C) o (hw:K->L)`; `kp:K ring`; `c:C ring`;
    `IMAGE (ph:L->C) (ring_carrier lw)`]
   GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "epi")
   (CONJUNCTS_THEN2 (LABEL_TAC "cont") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `!t. t IN group_carrier
              (galois_group
                (kp:K ring,
                 subfield_generated (c:C ring)
                  (IMAGE (ph:L->C) (ring_carrier (lw:L ring)))) (ph o hw))
        ==> ?f. f IN group_carrier (D:X group) /\
                !y. y IN ring_carrier lw ==> ph(i f y) = t(ph y)`
  (LABEL_TAC "lift") THENL
   [X_GEN_TAC `t:C->C` THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
      ASSUME_TAC(MATCH_MP PERMUTES_IN_IMAGE
       (CONJUNCT1(GEN_REWRITE_RULE I [IN_GALOIS_GROUP] th)))) THEN
    MP_TAC(ISPECL
     [`(ph:L->C) o (hw:K->L)`; `hw:K->L`; `ph':C->L`; `ph:L->C`; `kp:K ring`;
      `subfield_generated (c:C ring)
        (IMAGE (ph:L->C) (ring_carrier (lw:L ring)))`;
      `lw:L ring`; `t:C->C`] GALOIS_GROUP_TRANSPORT) THEN
    ASM_SMT_TAC[RING_ISOMORPHISMS_SYM; o_THM; RING_HOMOMORPHISM_IN_CARRIER; GROUP_ISOMORPHISM;
      IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f1 f2. f1 IN group_carrier (D:X group) /\ f2 IN group_carrier D /\
            (!y. y IN ring_carrier (lw:L ring)
                 ==> (ph:L->C) (i f1 y) = ph(i f2 y))
            ==> f1 = f2`
  (LABEL_TAC "inj") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "iso" (MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(kp:K ring,c:C ring) (ph o hw))
        ==> ?!f. f IN group_carrier (D:X group) /\
                 !y. y IN ring_carrier (lw:L ring) ==> ph(i f y) = g(ph y)`
  (LABEL_TAC "uniq") THENL
   [X_GEN_TAC `g:C->C` THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
     [USE_THEN "lift" (MP_TAC o SPEC
       `\x. if x IN IMAGE (ph:L->C) (ring_carrier (lw:L ring))
            then (g:C->C) x else x`) THEN
      ANTS_TAC THENL
       [USE_THEN "epi" (MP_TAC o CONJUNCT1 o
          GEN_REWRITE_RULE I [group_epimorphism]) THEN
        REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
        DISCH_THEN(MP_TAC o SPEC `g:C->C` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      ASM_SMT_TAC[FUN_IN_IMAGE];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `rho = \g. @f. f IN group_carrier (D:X group) /\
                  !y. y IN ring_carrier (lw:L ring)
                      ==> (ph:L->C) (i f y) = (g:C->C) (ph y)` THEN
  SUBGOAL_THEN
   `!g. g IN group_carrier(galois_group(kp:K ring,c:C ring) (ph o hw))
        ==> (rho:(C->C)->X) g IN group_carrier D /\
            !y. y IN ring_carrier (lw:L ring) ==> ph(i (rho g) y) = g(ph y)`
  (LABEL_TAC "sel") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE;
                CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
    CONJ_TAC THENL [USE_THEN "sel" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g1:C->C`; `g2:C->C`] THEN STRIP_TAC THEN
    USE_THEN "uniq" (MP_TAC o SPEC `(g1:C->C) o (g2:C->C)`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE]; REWRITE_TAC[EXISTS_UNIQUE_THM]] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_SIMP_TAC[GALOIS_GROUP_COMPOSE; GROUP_MUL; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC
   `(rho:(C->C)->X) o
    (\f x. if x IN IMAGE (ph:L->C) (ring_carrier (lw:L ring))
           then (f:C->C) x else x)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[topological_group; TOPOLOGICAL_GROUP_KRULL_TOPOLOGY; o_THM; FUN_IN_IMAGE];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC
     `discrete_topology
       (group_carrier
         (galois_group
           (kp:K ring,
            subfield_generated (c:C ring)
             (IMAGE (ph:L->C) (ring_carrier (lw:L ring)))) (ph o hw)))` THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_FROM_DISCRETE_TOPOLOGY;
                    TOPSPACE_DISCRETE_TOPOLOGY; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The restriction map of the absolute Galois group of K_P to the            *)
(* decomposition group: for g in G_{K_P} the restriction of g to the image   *)
(* of L_W, transported back to L_W, is the completion of a unique f in D_W,  *)
(* and g |-> f is a homomorphism, continuous for the Krull topology and the  *)
(* discrete topology on D_W. This is the lemma above for the isomorphism of  *)
(* D_W with the Galois group of L_W over K_P.                                *)
(* ------------------------------------------------------------------------- *)

let LOCAL_GALOIS_DECOMPOSITION_RESTRICTION = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        algebraically_closed_field c /\
        ring_monomorphism(fraction_ring(adic_completion_ring
                                        (ring_of_integers l) W),c) ph /\
        algebraic_extension(fraction_ring(adic_completion_ring
                                          (ring_of_integers k) P),c)
          (ph o adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W)
        ==>
          (!g. g IN
           group_carrier(galois_group(fraction_ring(adic_completion_ring
                                                    (ring_of_integers k) P),c)
                         (ph o adic_completion_field_hom
                          (ring_of_integers k,ring_of_integers l) h P W))
                 ==> ?!f. f IN group_carrier(decomposition_group(k,l) h W) /\
                          !y. y IN
                            ring_carrier(fraction_ring(adic_completion_ring
                                                       (ring_of_integers l) W))
                              ==> ph(adic_completion_field_hom
                                       (ring_of_integers l,ring_of_integers l)
                                       f W W y) = g(ph y)) /\
            group_homomorphism(galois_group(fraction_ring(adic_completion_ring
                                                          (ring_of_integers k)
                                                          P),c)
                               (ph o adic_completion_field_hom
                                (ring_of_integers k,ring_of_integers l) h P W),
                               decomposition_group(k,l) h W)
              (\g. @f. f IN group_carrier(decomposition_group(k,l) h W) /\
               !y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) W)) ==>
               ph(adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers l) f W W y) = g(ph y)) /\
            continuous_map(krull_topology(fraction_ring(adic_completion_ring
                                                        (ring_of_integers k) P),
                                          c) (ph o adic_completion_field_hom
                                              (ring_of_integers k,
                                               ring_of_integers l) h P W),
                           discrete_topology
                             (group_carrier (decomposition_group (k,l) h W)))
              (\g. @f. f IN group_carrier(decomposition_group(k,l) h W) /\
               !y. y IN ring_carrier(fraction_ring(adic_completion_ring
                                                   (ring_of_integers l) W)) ==>
               ph(adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers l) f W W y) = g(ph y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
     NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  DISCH_THEN(MP_TAC o SPEC_ALL o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] GALOIS_GROUP_EMBEDDED_RESTRICTION) o CONJUNCT1) THEN
  ASM_SIMP_TAC[LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL]);;

(* ------------------------------------------------------------------------- *)
(* The units of L_W as a discrete module over D_W; the map that the          *)
(* restriction map and ph induce on H^2(D_W,L_W^x) is a homomorphism into    *)
(* the Brauer group of K_P.                                                  *)
(* ------------------------------------------------------------------------- *)

let DISCRETE_GROUP_MODULE_ADIC_COMPLETION_UNITS = prove
 (`!k:A ring l:B ring h W.
        number_field l /\ prime_ideal (ring_of_integers l) W /\
        ~(W = {ring_0 l})
        ==> discrete_group_module integer_ring (decomposition_group(k,l) h W)
             (discrete_topology(group_carrier(decomposition_group(k,l) h W)))
             (unit_group(fraction_ring(adic_completion_ring
                                       (ring_of_integers l) W)),
              \n x. group_zpow
                (unit_group(fraction_ring(adic_completion_ring
                                          (ring_of_integers l) W))) x n)
             (\f y. adic_completion_field_hom
                      (ring_of_integers l,ring_of_integers l) f W W y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier(decomposition_group((k:A ring),(l:B ring)) (h:A->B)
                           (W:B->bool))
        ==> ring_isomorphism(ring_of_integers l,ring_of_integers l) f /\
            IMAGE f W = W`
  ASSUME_TAC THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN
    MESON_TAC[GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM;
              ring_automorphism];
    ALL_TAC] THEN
  REWRITE_TAC[discrete_group_module; OPEN_IN_DISCRETE_TOPOLOGY;
              GROUP_STABILIZER_SUBSET_CARRIER] THEN
  MATCH_MP_TAC (REWRITE_RULE[module_on; zmodule; group_div] GROUP_MODULE_UNIT_GROUP_ACTION) THEN
  REWRITE_TAC[group_action; CONJUNCT1(CONJUNCT2 DECOMPOSITION_GROUP);
              CONJUNCT2(CONJUNCT2(CONJUNCT2 DECOMPOSITION_GROUP))] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ring_of_integers(l:B ring)`; `ring_of_integers(l:B ring)`;
                   `g:B->B`; `W:B->bool`; `W:B->bool`]
      ADIC_COMPLETION_FIELD_ISOMORPHISM) THEN
    ASM_SMT_TAC[RING_OF_INTEGERS; RING_ISOMORPHISM_IMP_HOMOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[ADIC_COMPLETION_FIELD_HOM_I; RING_OF_INTEGERS];
    ASM_SMT_TAC[ADIC_COMPLETION_FIELD_HOM_COMPOSE; RING_OF_INTEGERS];
    ASM_SIMP_TAC[ADIC_COMPLETION_FIELD_ISOMORPHISM; ETA_AX; RING_OF_INTEGERS;
      RING_ISOMORPHISM_IMP_HOMOMORPHISM]]);;

let LOCAL_GALOIS_DECOMPOSITION_COMPATIBLE_HOMOMORPHISM = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
      galois_extension(k,l) h /\
    prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
      (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
      algebraically_closed_field c /\ ring_monomorphism(
            (fraction_ring(adic_completion_ring (ring_of_integers l) W)),c)
      ph /\ algebraic_extension(
            (fraction_ring(adic_completion_ring (ring_of_integers k) P)),c)
      (ph o (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h P W))
    ==> module_homomorphism integer_ring ((group_cohomology
                  (decomposition_group(k,l) h W) (unit_group (
                                fraction_ring(adic_completion_ring
                                    (ring_of_integers l) W)),\n x.
                        group_zpow (unit_group (fraction_ring(
                                          adic_completion_ring
                                          (ring_of_integers l) W))) x n)
                  (\f y. adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers l) f W W y) 2),
            group_continuous_cohomology (galois_group((fraction_ring(
                                    adic_completion_ring
                                    (ring_of_integers k) P)),c)
                  (ph o (adic_completion_field_hom
                         (ring_of_integers k,ring_of_integers l) h P W)))
            (krull_topology((fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)),c) (ph o
                   (adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers l) h P W)))
            (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
            2) (group_continuous_compatible_cohomology_map (galois_group(
                        (fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)),c) (ph o
                        (adic_completion_field_hom
                         (ring_of_integers k,ring_of_integers l) h P W)))
            (krull_topology((fraction_ring(adic_completion_ring
                               (ring_of_integers k) P)),c) (ph o
                   (adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers l) h P W)))
            (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
            2 (\g. @f. f IN group_carrier (decomposition_group(k,l) h W)
               /\ !y. y IN ring_carrier (fraction_ring(
                           adic_completion_ring (ring_of_integers l) W))
               ==> ph(adic_completion_field_hom
                     (ring_of_integers l,ring_of_integers l) f W W y) =
               g(ph y)) ph)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_GALOIS_DECOMPOSITION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "rho") STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(decomposition_group(k:A ring,l:B ring) h W))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_DECOMPOSITION_INERTIA_GROUPS; NUMBER_FIELD_TOWER_LAW;
                  NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL DISCRETE_GROUP_MODULE_ADIC_COMPLETION_UNITS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN REWRITE_TAC
   [GSYM(MATCH_MP GROUP_CONTINUOUS_COHOMOLOGY_DISCRETE_TOPOLOGY
     (CONJUNCT1(REWRITE_RULE[discrete_group_module] th)))]) THEN
  MATCH_MP_TAC(MATCH_MP (TAUT `(p ==> q /\ r) ==> p ==> q`)
   (SPEC_ALL GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP)) THEN
  ASM_SIMP_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; PROFINITE_GROUP_FINITE_DISCRETE;
    PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION; RING_HOMOMORPHISM_UNIT_GROUP_MODULE;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; UNIT_GROUP; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Right cosets of elements that need not lie in the group: two equal cosets *)
(* of a set that contains the identity have related representatives.         *)
(* ------------------------------------------------------------------------- *)

let RIGHT_COSET_EQ_IMP_GROUP_MUL = prove
 (`!G N (x:A) y.
        right_coset G N x = right_coset G N y
        ==> group_id G IN N
            ==> ?h. h IN N /\ group_mul G (group_id G) x = group_mul G h y`,
  REWRITE_TAC[right_coset; group_setmul; EXTENSION; IN_ELIM_THM; IN_SING] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A profinite group G acting on the units of a field c, an open normal      *)
(* subgroup U with cyclic quotient of order n > 1 generated by s, and any    *)
(* module structure of G/U on a subgroup of the units: the inflation of the  *)
(* carry coset of (s,0) is no class of H^2(G,c^x). A representative of the   *)
(* coset is b * carry with a coboundary b, so the inflated cochain vanishes  *)
(* at a lift of the pair (s,s^(n-1)), while a cochain h * ccy with a         *)
(* coboundary h and a cocycle ccy has values in the units.                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_INFLATION_CARRY_ZERO_NOT_CLASS = prove
 (`!(G:X group) top U (c:B ring) zp act V zq qact s.
        field c /\ profinite_group G top /\
        discrete_group_module integer_ring G top (unit_group c,zp) act /\
        U normal_subgroup_of G /\ open_in top U /\
        group_module integer_ring (quotient_group G U)
          (subgroup_generated (unit_group c) V,zq) qact /\
        s IN group_carrier(quotient_group G U) /\
        subgroup_generated (quotient_group G U) {s} = quotient_group G U /\
        ~(CARD(group_carrier(quotient_group G U)) = 1)
        ==> ~(group_continuous_inflation G top U (unit_group c,zp) act 2
               (right_coset
                 (subgroup_generated
                   (FST(group_cochains (quotient_group G U)
                         (subgroup_generated (unit_group c) V,zq) 2))
                   (group_cocycles (quotient_group G U)
                     (subgroup_generated (unit_group c) V,zq) qact 2))
                 (group_coboundaries (quotient_group G U)
                   (subgroup_generated (unit_group c) V,zq) qact 2)
                 (group_carry_cocycle (quotient_group G U)
                   (subgroup_generated (unit_group c) V,zq) s (ring_0 c))) IN
              group_carrier
               (FST(group_continuous_cohomology G top (unit_group c,zp) act
                     2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_carrier (quotient_group (G:X group) U))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[PROFINITE_GROUP_FINITE_QUOTIENT]; ALL_TAC] THEN
  ABBREV_TAC `n = CARD(group_carrier (quotient_group (G:X group) U))` THEN
  SUBGOAL_THEN `1 < n` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `~(n = 0) /\ ~(n = 1) ==> 1 < n`) THEN
    ASM_MESON_TAC[CARD_EQ_0; MEMBER_NOT_EMPTY];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_group (G:X group) U`; `s:X->bool`]
    GROUP_DISCRETE_LOG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `n - 1` th)) THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `1 < n ==> n - 1 < n`] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?z1 z2:X. z1 IN group_carrier G /\ z2 IN group_carrier G /\
              right_coset G U z1 = group_pow (quotient_group G U) s 1 /\
              right_coset G U z2 = group_pow (quotient_group G U) s (n - 1)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`quotient_group (G:X group) U`; `s:X->bool`]
      GROUP_POW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `n - 1` th)) THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\i. if i = 0 then (z1:X) else z2) IN group_tuples G 2 /\
    right_coset G U o (\i. if i = 0 then (z1:X) else z2) IN
    group_tuples (quotient_group G U) 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GROUP_TUPLES; o_THM; GROUP_POW];
    ALL_TAC] THEN
  REWRITE_TAC[group_continuous_inflation;
              group_continuous_compatible_cohomology_map;
              group_compatible_cochain_map] THEN
  ABBREV_TAC
   `rp = @ccy. ccy IN
               right_coset
                (subgroup_generated
                  (FST(group_cochains (quotient_group (G:X group) U)
                        (subgroup_generated (unit_group (c:B ring)) V,
                         (zq:int->B->B)) 2))
                  (group_cocycles (quotient_group G U)
                    (subgroup_generated (unit_group c) V,zq) qact 2))
                (group_coboundaries (quotient_group G U)
                  (subgroup_generated (unit_group c) V,zq) qact 2)
                (group_carry_cocycle (quotient_group G U)
                  (subgroup_generated (unit_group c) V,zq) (s:X->bool)
                  (ring_0 c))` THEN
  FIRST_X_ASSUM(MP_TAC o
    REWRITE_RULE[right_coset; group_setmul; IN_ELIM_THM; IN_SING;
                 GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM2] o
    MATCH_MP (MESON[] `(@y:A. P y) = x ==> (?y. P y) ==> P x`)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_GROUP_COBOUNDARIES_COCYCLES; normal_subgroup_of;
                  IN_SUBGROUP_ID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:(num->X->bool)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  ASM_SIMP_TAC[CARRIER_GROUP_CONTINUOUS_COHOMOLOGY; IN_ELIM_THM; NOT_EXISTS_THM] THEN
  X_GEN_TAC `ccy:(num->X)->B` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o MATCH_MP RIGHT_COSET_EQ_IMP_GROUP_MUL)) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES;
                  normal_subgroup_of; IN_SUBGROUP_ID];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `hb:(num->X)->B` (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o C AP_THM `\i. if i = 0 then (z1:X) else z2`))) THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED; GROUP_COCHAINS; UNIT_GROUP; RESTRICTION; group_carry_cocycle;
    o_THM; ARITH_EQ; ARITH_RULE `1 < n ==> n <= 1 + (n - 1)`] THEN
  SUBGOAL_THEN
   `b IN group_carrier(FST(group_cochains (quotient_group (G:X group) U)
          (subgroup_generated (unit_group (c:B ring)) V,(zq:int->B->B)) 2)) /\
    hb IN
    group_carrier(FST(group_cochains G (unit_group c,(zp:int->B->B)) 2)) /\
    ccy IN group_carrier(FST(group_cochains G (unit_group c,zp) 2))`
  MP_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_GROUP_COBOUNDARIES;
                  SUBGROUP_GROUP_CONTINUOUS_COCYCLES;
                  GROUP_CONTINUOUS_COBOUNDARIES_SUBSET_COCYCLES;
                  SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_COCHAINS; IN_ELIM_THM; UNIT_GROUP] THEN
  ASM_SMT_TAC[RING_MUL_RZERO; RING_1; RING_UNIT_IN_CARRIER; RING_UNIT_MUL;
              RING_UNIT_0; FIELD_IMP_NONTRIVIAL_RING;
              REWRITE_RULE[SUBSET; UNIT_GROUP; IN_ELIM_THM]
               (ISPEC `unit_group (c:B ring)`
                 GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET)]);;

(* ------------------------------------------------------------------------- *)
(* For a finite Galois level with a cyclic quotient of order n > 1 generated *)
(* by s, the inflation of the carry coset of (s,0) is no class of the Brauer *)
(* group: the case G = Gal(c/k), U = Gal(c/k(e)) of the lemma above, with    *)
(* the invariants of U in the units as the module of the quotient.           *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_LEVEL_CARRY_ZERO_NOT_CLASS = prove
 (`!(j:A->B) k c e s.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
        s IN group_carrier (quotient_group
                (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                            galois_group(subfield_generated (c:B ring)
                                  (e:B->bool),c) I))) /\
          subgroup_generated (quotient_group
                (galois_group(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                            galois_group(subfield_generated (c:B ring)
                                  (e:B->bool),c) I))) {s} = (
                quotient_group (galois_group(k:A ring,c:B ring) (j:A->B))
                (group_carrier(galois_group(subfield_generated (c:B ring)
                             (e:B->bool),c) I))) /\
        ~(CARD(group_carrier (quotient_group
                     (galois_group(k:A ring,c:B ring) (j:A->B))
                     (group_carrier(galois_group(subfield_generated
                                  (c:B ring) (e:B->bool),c) I)))) = 1)
        ==> ~((group_continuous_inflation
               (galois_group(k:A ring,c:B ring) (j:A->B))
               (krull_topology(k:A ring,c:B ring) (j:A->B)) (group_carrier(
                           galois_group(subfield_generated (c:B ring)
                                 (e:B->bool),c) I))
               (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
               (\f x. (f:B->B) x) 2) (right_coset (subgroup_generated
                          (FST(group_cochains (quotient_group (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                               (subgroup_generated (unit_group (c:B ring))
                                (group_invariants (subgroup_generated
                                       (galois_group(k:A ring,c:B ring)
                                        (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                 (unit_group (c:B ring),\n x. group_zpow
                                  (unit_group c) x n) (\f x. (f:B->B) x)),
                                \n x. group_zpow (unit_group c) x n) 2))
                          (group_cocycles (quotient_group (
                                       galois_group(k:A ring,c:B ring)
                                       (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                           (subgroup_generated (unit_group (c:B ring))
                            (group_invariants (subgroup_generated
                                   (galois_group(k:A ring,c:B ring)
                                    (j:A->B)) (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                                   (c:B ring),\n x. group_zpow
                                   (unit_group c) x n) (\f x. (f:B->B) x))
                              , \n x. group_zpow (unit_group c) x n)
                           (group_quotient_action (\f x. (f:B->B) x)) 2))
                    (group_coboundaries (quotient_group
                           (galois_group(k:A ring,c:B ring) (j:A->B))
                           (group_carrier(galois_group(subfield_generated
                                        (c:B ring) (e:B->bool),c) I)))
                     (subgroup_generated (unit_group (c:B ring))
                      (group_invariants (subgroup_generated
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                             (c:B ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:B->B) x)), \n x. group_zpow
                      (unit_group c) x n)
                     (group_quotient_action (\f x. (f:B->B) x)) 2)
                    (group_carry_cocycle (quotient_group
                           (galois_group(k:A ring,c:B ring) (j:A->B))
                           (group_carrier(galois_group(subfield_generated
                                        (c:B ring) (e:B->bool),c) I)))
                     (subgroup_generated (unit_group (c:B ring))
                      (group_invariants (subgroup_generated
                             (galois_group(k:A ring,c:B ring) (j:A->B))
                             (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I))) (unit_group
                             (c:B ring),\n x. group_zpow (unit_group c) x
                             n) (\f x. (f:B->B) x)), \n x. group_zpow
                      (unit_group c) x n) (s:(B->B)->bool) (ring_0 c))) IN
              (group_carrier(FST(group_continuous_cohomology
                           (galois_group(k:A ring,c:B ring) (j:A->B))
                           (krull_topology(k:A ring,c:B ring) (j:A->B))
                           (unit_group (c:B ring),\n x. group_zpow
                            (unit_group c) x n) (\f x. (f:B->B) x) 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_CONTINUOUS_INFLATION_CARRY_ZERO_NOT_CLASS THEN
  ASM_SMT_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP;
    GALOIS_IMP_FIELD_EXTENSION; field_extension; PROFINITE_GALOIS_GROUP; galois_extension;
    module_on; GROUP_MODULE_QUOTIENT_GROUP; GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL]);;

(* ------------------------------------------------------------------------- *)
(* Completions in a tower. For number fields k -> l -> l' and primes P under *)
(* W under W', the prime W is nonzero and is the contraction of W', and the  *)
(* completion L_W -> L'_W' is a field monomorphism that carries the          *)
(* completion K_P -> L_W to the completion K_P -> L'_W'.                     *)
(* ------------------------------------------------------------------------- *)

let LOCAL_TOWER_COMPLETION = prove
 (`!k:A ring l:B ring h P W (l':D ring) j W'.
        number_field k /\ number_field l /\ number_field l' /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,l') j /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        prime_ideal (ring_of_integers l') W' /\ IMAGE j W SUBSET W'
        ==> ~(W = {ring_0 l}) /\ ~(W' = {ring_0 l'}) /\
            {y | y IN ring_carrier(ring_of_integers l) /\ j y IN W'} = W /\
            IMAGE ((j:B->D) o h) P SUBSET W' /\
            ring_monomorphism((fraction_ring(adic_completion_ring
                                (ring_of_integers (l:B ring)) (W:B->bool)))
                      ,(fraction_ring(adic_completion_ring
                              (ring_of_integers (l':D ring)) (W':D->bool))))
              (adic_completion_field_hom
               (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
               (j:B->D) (W:B->bool) (W':D->bool)) /\
            (!x. x IN ring_carrier (fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool))) ==>
             (adic_completion_field_hom
              (ring_of_integers (l:B ring),ring_of_integers (l':D ring))
              (j:B->D) (W:B->bool) (W':D->bool))((
                         adic_completion_field_hom (ring_of_integers
                               (k:A ring),ring_of_integers (l:B ring))
                         (h:A->B) (P:A->bool) (W:B->bool)) x) =
             (adic_completion_field_hom
              (ring_of_integers (k:A ring),ring_of_integers (l':D ring))
              ((j:B->D) o (h:A->B)) (P:A->bool) (W':D->bool)) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
         NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
         [`l:B ring`; `l':D ring`; `j:B->D`; `W:B->bool`; `W':D->bool`]
         NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[IMAGE_o] THEN ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:adic_number` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(
          (ring_of_integers (k:A ring)),(ring_of_integers (l:B ring)))
    (h:A->B) /\ ring_monomorphism(
          (ring_of_integers (l:B ring)),(ring_of_integers (l':D ring)))
    (j:B->D)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_MONOMORPHISM_RING_OF_INTEGERS THEN
    MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(ring_of_integers (k:A ring))`;
               `(ring_of_integers (l:B ring))`;
               `(ring_of_integers (l':D ring))`; `h:A->B`; `j:B->D`;
               `P:A->bool`; `W:B->bool`; `W':D->bool`;
                 `(fraction_ring(adic_completion_ring
                         (ring_of_integers (k:A ring)) (P:A->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l':D ring)) (W':D->bool)))`;
                   `(ring_fractionate (adic_completion_ring
                           (ring_of_integers (k:A ring)) (P:A->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (k:A ring)) (P:A->bool)) a})
                     `; `(ring_fractionate (adic_completion_ring
                               (ring_of_integers (l:B ring)) (W:B->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l:B ring)) (W:B->bool))
                          a})`; `(ring_fractionate (adic_completion_ring
                               (ring_of_integers (l':D ring)) (W':D->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l':D ring))
                                (W':D->bool)) a})`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    DISCH_THEN(MP_TAC o SPEC `x:adic_number`) THEN
      ASM_REWRITE_TAC[GSYM adic_completion_field_hom] THEN
    DISCH_THEN(ACCEPT_TAC o SYM)]);;

(* ------------------------------------------------------------------------- *)
(* The texts from the local class field theory of ANT/. The block of a text  *)
(* that says: the image of u along the restriction map and ph is the         *)
(* inflated carry class of a Frobenius coset s at the unramified level of    *)
(* degree |D_W| and of a uniformizer t, is folded into locu_carry            *)
(* (locu_data for given s and t, locu_class_eq for its equation), the group  *)
(* H^2(D_W,L_W^x) into locu_h2 and the map along the restriction and ph      *)
(* into locu_map; every text is the unfolding of a theorem stated with       *)
(* them. locu_class is the class of H^2(D_W,L_W^x) that corresponds to the   *)
(* fundamental class of the extension L_W of K_P, and a class has the data   *)
(* of a text exactly if it is locu_class (LOCU_BRIDGE).                      *)
(* ------------------------------------------------------------------------- *)

let locu_class_eq = new_definition
 `locu_class_eq (k:A ring,l:B ring) (h:A->B) (P:A->bool) (W:B->bool)
             (c:C ring,ph:adic_number_b->C)
             (u:((num->B->B)->adic_number_b)->bool)
             (s:(C->C)->bool) (t:A) <=>
    group_continuous_compatible_cohomology_map (galois_group((fraction_ring(
    adic_completion_ring (ring_of_integers k) P)),c) (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W))) (krull_topology((fraction_ring( adic_completion_ring
    (ring_of_integers k) P)),c) (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W))) (unit_group c,\n x.
    group_zpow (unit_group c) x n) (\f x. f x) 2 (\g. @f. f IN group_carrier
    (decomposition_group(k,l) h W) /\ !y. y IN ring_carrier (fraction_ring(
    adic_completion_ring (ring_of_integers l) W)) ==>
    ph(adic_completion_field_hom (ring_of_integers l,ring_of_integers l) f W
    W y) = g(ph y)) ph u = group_continuous_inflation (galois_group(
    (fraction_ring(adic_completion_ring (ring_of_integers k) P)),c) (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W))) (krull_topology((fraction_ring( adic_completion_ring
    (ring_of_integers k) P)),c) (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W)))
    (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I)) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x) 2
    (right_coset (subgroup_generated (FST(group_cochains (quotient_group
    (galois_group( (fraction_ring( adic_completion_ring (ring_of_integers k)
    P)),c) (ph o (adic_completion_field_hom (ring_of_integers
    k,ring_of_integers l) h P W))) (group_carrier(galois_group(
    (subfield_generated c (IMAGE (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W)) (ring_carrier
    (fraction_ring( adic_completion_ring (ring_of_integers k) P))) UNION {x |
    x IN ring_carrier c /\ ring_pow c x ((CARD(ring_carrier(quotient_ring
    (ring_of_integers k) P))) EXP CARD(group_carrier
    (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c) I)))
    (subgroup_generated (unit_group c) (group_invariants (subgroup_generated
    (galois_group((fraction_ring( adic_completion_ring (ring_of_integers k)
    P)),c) (ph o (adic_completion_field_hom (ring_of_integers
    k,ring_of_integers l) h P W)))
    (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)), \n
    x. group_zpow (unit_group c) x n) 2)) (group_cocycles (quotient_group (
    galois_group((fraction_ring( adic_completion_ring (ring_of_integers k)
    P)),c) (ph o (adic_completion_field_hom (ring_of_integers
    k,ring_of_integers l) h P W))) (group_carrier(galois_group(
    (subfield_generated c (IMAGE (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W)) (ring_carrier
    (fraction_ring( adic_completion_ring (ring_of_integers k) P))) UNION {x |
    x IN ring_carrier c /\ ring_pow c x ((CARD(ring_carrier(quotient_ring
    (ring_of_integers k) P))) EXP CARD(group_carrier
    (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c) I)))
    (subgroup_generated (unit_group c) (group_invariants (subgroup_generated
    (galois_group((fraction_ring( adic_completion_ring (ring_of_integers k)
    P)),c) (ph o (adic_completion_field_hom (ring_of_integers
    k,ring_of_integers l) h P W)))
    (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)), \n
    x. group_zpow (unit_group c) x n) (group_quotient_action (\f x. f x)) 2))
    (group_coboundaries (quotient_group (galois_group((fraction_ring(
    adic_completion_ring (ring_of_integers k) P)),c) (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W))) (group_carrier(galois_group( (subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (subgroup_generated (unit_group c) (group_invariants
    (subgroup_generated (galois_group((fraction_ring( adic_completion_ring
    (ring_of_integers k) P)),c) (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W)))
    (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)), \n
    x. group_zpow (unit_group c) x n) (group_quotient_action (\f x. f x)) 2)
    (group_carry_cocycle (quotient_group (galois_group((fraction_ring(
    adic_completion_ring (ring_of_integers k) P)),c) (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W))) (group_carrier(galois_group( (subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (subgroup_generated (unit_group c) (group_invariants
    (subgroup_generated (galois_group((fraction_ring( adic_completion_ring
    (ring_of_integers k) P)),c) (ph o (adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W)))
    (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)), \n
    x. group_zpow (unit_group c) x n) s (ph(( adic_completion_field_hom
    (ring_of_integers k,ring_of_integers l) h P W) (ring_fractionate (
    adic_completion_ring (ring_of_integers k) P) {a | ring_regular
    (adic_completion_ring (ring_of_integers k) P) a}
    (adic_completion_ring_map (ring_of_integers k) P t))))))
`;;

let locu_data = new_definition
 `locu_data (k:A ring,l:B ring) (h:A->B) (P:A->bool) (W:B->bool)
            (c:C ring,ph:adic_number_b->C)
              (u:((num->B->B)->adic_number_b)->bool) (s:(C->C)->bool) (t:A) <=>
    s IN group_carrier (quotient_group (galois_group(
    (fraction_ring(adic_completion_ring (ring_of_integers k) P)),c) (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W))) (group_carrier(galois_group((subfield_generated c (IMAGE (ph o
    (adic_completion_field_hom (ring_of_integers k,ring_of_integers l) h P
    W)) (ring_carrier (fraction_ring( adic_completion_ring (ring_of_integers
    k) P))) UNION {x | x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier(quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c})),c)
    I))) /\ (!g x. g IN s /\ x IN ring_carrier c /\ ring_pow c x
    ((CARD(ring_carrier( quotient_ring (ring_of_integers k) P))) EXP
    CARD(group_carrier (decomposition_group(k,l) h W)) - 1) = ring_1 c ==> g
    x = ring_pow c x (CARD(ring_carrier( quotient_ring (ring_of_integers k)
    P)))) /\ t IN P /\ ideal_valuation (ring_of_integers k) P
    (ideal_generated (ring_of_integers k) {t}) = 1 /\
    locu_class_eq (k,l) h P W (c,ph) u s t`;;

let locu_carry = new_definition
 `locu_carry (k:A ring,l:B ring) (h:A->B) (P:A->bool) (W:B->bool)
             (c:C ring,ph:adic_number_b->C)
               (u:((num->B->B)->adic_number_b)->bool) <=>
    ?s t. locu_data (k,l) h P W (c,ph) u s t`;;

let locu_h2 = new_definition
 `locu_h2 (k:A ring,l:B ring) (h:A->B) (W:B->bool) =
    FST(group_cohomology (decomposition_group(k,l) h W)
          (unit_group
            (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
           \n x. group_zpow
                  (unit_group
                    (fraction_ring(adic_completion_ring
                      (ring_of_integers l) W))) x n)
          (\f y. adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers l) f W W y) 2)`;;

let locu_map = new_definition
 `locu_map (k:A ring,l:B ring) (h:A->B) (P:A->bool) (W:B->bool)
           (c:C ring,ph:adic_number_b->C) =
    group_continuous_compatible_cohomology_map
      (galois_group
        (fraction_ring(adic_completion_ring (ring_of_integers k) P),c)
        (ph o adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h P W))
      (krull_topology
        (fraction_ring(adic_completion_ring (ring_of_integers k) P),c)
        (ph o adic_completion_field_hom
               (ring_of_integers k,ring_of_integers l) h P W))
      (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x) 2
      (\g. @f. f IN group_carrier(decomposition_group(k,l) h W) /\
               !y. y IN ring_carrier
                         (fraction_ring(adic_completion_ring
                           (ring_of_integers l) W))
                   ==> ph(adic_completion_field_hom
                           (ring_of_integers l,ring_of_integers l)
                           f W W y) =
                       g(ph y))
      ph`;;

let locu_class = new_definition
 `locu_class (k:A ring,l:B ring) (h:A->B) (P:A->bool) (W:B->bool) =
    group_compatible_cohomology_map
      (decomposition_group(k,l) h W)
      (unit_group
        (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
       \n x. group_zpow
              (unit_group
                (fraction_ring(adic_completion_ring
                  (ring_of_integers l) W))) x n)
      (\f y. adic_completion_field_hom
              (ring_of_integers l,ring_of_integers l) f W W y)
      2
      (\f x. if x IN ring_carrier
                      (fraction_ring(adic_completion_ring
                        (ring_of_integers l) W))
             then adic_completion_field_hom
                   (ring_of_integers l,ring_of_integers l) f W W x
             else x)
      (\x. x)
      (local_extension_fundamental_class
        (fraction_ring(adic_completion_ring (ring_of_integers k) P),
         fraction_ring(adic_completion_ring (ring_of_integers l) W))
        (adic_completion_field_hom
          (ring_of_integers k,ring_of_integers l) h P W))`;;

let LOCU_SETUP = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph.
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\
    prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
    algebraically_closed_field c /\
    ring_monomorphism
     (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
    algebraic_extension
     (fraction_ring(adic_completion_ring (ring_of_integers k) P),c)
     (ph o adic_completion_field_hom
            (ring_of_integers k,ring_of_integers l) h P W)
    ==> local_field
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) /\
        ring_char
         (fraction_ring(adic_completion_ring (ring_of_integers k) P)) = 0 /\
        finite_extension
         (fraction_ring(adic_completion_ring (ring_of_integers k) P),
          fraction_ring(adic_completion_ring (ring_of_integers l) W))
         (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W) /\
        galois_extension
         (fraction_ring(adic_completion_ring (ring_of_integers k) P),
          fraction_ring(adic_completion_ring (ring_of_integers l) W))
         (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W) /\
        extension_degree
         (fraction_ring(adic_completion_ring (ring_of_integers k) P),
          fraction_ring(adic_completion_ring (ring_of_integers l) W))
         (adic_completion_field_hom
           (ring_of_integers k,ring_of_integers l) h P W) =
        CARD(group_carrier(decomposition_group(k,l) h W)) /\
        algebraic_closure
         (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
        group_isomorphism
         (decomposition_group(k,l) h W,
          galois_group
           (fraction_ring(adic_completion_ring (ring_of_integers k) P),
            fraction_ring(adic_completion_ring (ring_of_integers l) W))
           (adic_completion_field_hom
             (ring_of_integers k,ring_of_integers l) h P W))
         (\f x. if x IN ring_carrier
                         (fraction_ring(adic_completion_ring
                           (ring_of_integers l) W))
                then adic_completion_field_hom
                      (ring_of_integers l,ring_of_integers l) f W W x
                else x) /\
        group_module integer_ring (decomposition_group(k,l) h W)
         (unit_group
           (fraction_ring(adic_completion_ring (ring_of_integers l) W)),
          \n x. group_zpow
                 (unit_group
                   (fraction_ring(adic_completion_ring
                     (ring_of_integers l) W))) x n)
         (\f y. adic_completion_field_hom
                 (ring_of_integers l,ring_of_integers l) f W W y) /\
        FINITE(group_carrier(decomposition_group(k,l) h W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_DECOMPOSITION_FINITE_GALOIS_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                 `W:B->bool`] NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[algebraic_closure] THEN
    MP_TAC(ISPECL
     [`adic_completion_field_hom
        (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
        (h:A->B) P W`; `ph:adic_number_b->C`;
      `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`;
      `c:C ring`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
    ASM_SMT_TAC[FINITE_IMP_FIELD_EXTENSION; field_extension; ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD];
    MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                  `W:B->bool`] NUMBER_FIELD_DECOMPOSITION_LOCAL_GALOIS_GROUP)
                    THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN SIMP_TAC[];
    ASM_SMT_TAC[DISCRETE_GROUP_MODULE_ADIC_COMPLETION_UNITS; discrete_group_module];
    ASM_SMT_TAC[FINITE_GALOIS_GROUP; NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD; FINITE_SUBSET;
      decomposition_group; SUBGROUP_OF_IMP_SUBSET; SUBGROUP_SUBGROUP_GENERATED]]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition group acts on the units of L_W through its isomorphism  *)
(* with the Galois group of L_W over K_P, and the restriction map of the     *)
(* absolute Galois group of K_P induces the automorphisms on L_W: so the     *)
(* class formation of the local field and the embedding of H^2(D_W,L_W^x)    *)
(* into the Brauer group of K_P are those of the extension L_W of K_P.       *)
(* ------------------------------------------------------------------------- *)

let LOCU_MAIN = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph. number_field k /\ number_field l
   /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\ prime_ideal
   (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) ==> locu_class (k,l) h P W IN
   group_carrier(locu_h2 (k,l) h W) /\ group_carrier(locu_h2 (k,l) h W)
   HAS_SIZE CARD(group_carrier(decomposition_group(k,l) h W)) /\
   subgroup_generated (locu_h2 (k,l) h W) {locu_class (k,l) h P W} = locu_h2
   (k,l) h W /\ (!S. S subgroup_of decomposition_group(k,l) h W ==>
   trivial_group(FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 1)) /\
   group_carrier(FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2)) HAS_SIZE CARD S /\
   subgroup_generated (FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2))
   {group_cohomology_restriction (decomposition_group(k,l) h W) S
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2 (locu_class (k,l) h P
   W)} = FST(group_cohomology (subgroup_generated (decomposition_group(k,l)
   h W) S) (unit_group(fraction_ring(adic_completion_ring (ring_of_integers
   l) W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2)) /\ (!u. u IN
   group_carrier(locu_h2 (k,l) h W) ==> (locu_map (k,l) h P W (c,ph) u =
   local_brauer_class (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) (CARD(group_carrier(decomposition_group(k,l)
   h W))) <=> u = locu_class (k,l) h P W)) /\ IMAGE (locu_map (k,l) h P W
   (c,ph)) (group_carrier(locu_h2 (k,l) h W)) = IMAGE
   (group_continuous_inflation
   (galois_group(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (krull_topology(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I)) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f
   x) 2) (group_carrier(FST(group_cohomology (quotient_group
   (galois_group(fraction_ring(adic_completion_ring (ring_of_integers k)
   P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I))) (subgroup_generated (unit_group c) (group_invariants
   (subgroup_generated (galois_group(fraction_ring(adic_completion_ring
   (ring_of_integers k) P),c) (ph o adic_completion_field_hom
   (ring_of_integers k,ring_of_integers l) h P W))
   (group_carrier(galois_group(subfield_generated c (IMAGE ph
   (ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)))),c) I))) (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f
   x)),\n x. group_zpow (unit_group c) x n) (group_quotient_action (\f x. f
   x)) 2))) /\ (!u u'. u IN group_carrier(locu_h2 (k,l) h W) /\ u' IN
   group_carrier(locu_h2 (k,l) h W) /\ locu_map (k,l) h P W (c,ph) u =
   locu_map (k,l) h P W (c,ph) u' ==> u = u')`,
  let act =
    `\(f:B->B) (y:adic_number_b).
        adic_completion_field_hom
         (ring_of_integers (l:B ring),ring_of_integers l) f W W y`
  and dmap =
    `\(f:B->B) (x:adic_number_b).
        if x IN ring_carrier L
        then adic_completion_field_hom
              (ring_of_integers (l:B ring),ring_of_integers l) f W W x
        else x`
  and rho =
    `\(g:C->C). @f. f IN group_carrier (D:(B->B)group) /\
                  !y. y IN ring_carrier L
                      ==> (ph:adic_number_b->C)
                          (adic_completion_field_hom
                            (ring_of_integers (l:B ring),ring_of_integers l)
                            f W W y) =
                          g(ph y)` in
  REWRITE_TAC[locu_h2; locu_map] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCU_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCAL_GALOIS_DECOMPOSITION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
     THEN
  ABBREV_TAC
   `L = fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`
     THEN
  ABBREV_TAC
   `i = adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
         (h:A->B) P W` THEN
  ABBREV_TAC `D = decomposition_group(k:A ring,l:B ring) (h:A->B) W` THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `d_inv:(adic_number_b->adic_number_b)->B->B` o
    GEN_REWRITE_RULE I [group_isomorphism]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [algebraic_closure]) THEN
  SUBGOAL_THEN
   `field(c:C ring) /\ ring_homomorphism (L:adic_number_b ring,c)
     (ph:adic_number_b->C)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `galois_extension (K:adic_number ring,c:C ring) ((ph:adic_number_b->C) o
     (i:adic_number->adic_number_b))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION; algebraic_closure];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K:adic_number ring`; `L:adic_number_b ring`; `c:C ring`;
     `i:adic_number->adic_number_b`; `ph:adic_number_b->C`]
   EMBEDDED_FINITE_GALOIS_SUBFIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `ph':C->adic_number_b` o
    GEN_REWRITE_RULE I [ring_isomorphism]) THEN
  MP_TAC(ISPECL
   [`K:adic_number ring`; `L:adic_number_b ring`;
     `i:adic_number->adic_number_b`; `D:(B->B)group`; act; dmap;
    `d_inv:(adic_number_b->adic_number_b)->B->B`]
   LOCAL_EXTENSION_CLASS_FORMATION_ACTION) THEN
  ASM_REWRITE_TAC[zmodule] THEN
  ANTS_TAC THENL [SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`K:adic_number ring`; `L:adic_number_b ring`; `c:C ring`;
     `i:adic_number->adic_number_b`; `ph:adic_number_b->C`;
    `ph':C->adic_number_b`; `D:(B->B)group`; act; dmap;
      `d_inv:(adic_number_b->adic_number_b)->B->B`; rho]
   BRAUER_INFLATION_EMBEDDED_ACTION_IMAGE) THEN
  ASM_REWRITE_TAC[zmodule] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K:adic_number ring`; `c:C ring`; `(ph:adic_number_b->C) o
     (i:adic_number->adic_number_b)`;
    `IMAGE (ph:adic_number_b->C) (ring_carrier L)`] BRAUER_INFLATION_LEVEL)
      THEN
  ASM_REWRITE_TAC[zmodule] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[locu_class] THEN
  X_GEN_TAC `u:((num->B->B)->adic_number_b)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`K:adic_number ring`; `L:adic_number_b ring`; `c:C ring`;
     `i:adic_number->adic_number_b`; `ph:adic_number_b->C`;
    `ph':C->adic_number_b`; `D:(B->B)group`; act; dmap;
      `d_inv:(adic_number_b->adic_number_b)->B->B`; rho;
    `u:((num->B->B)->adic_number_b)->bool`]
   BRAUER_INFLATION_EMBEDDED_ACTION) THEN
  ASM_REWRITE_TAC[zmodule] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`D:(B->B)group`; `galois_group (K:adic_number ring,L:adic_number_b ring)
     (i:adic_number->adic_number_b)`;
    `zmodule(unit_group(L:adic_number_b ring))`; act;
      `\(f:adic_number_b->adic_number_b) (x:adic_number_b). f x`;
    dmap; `d_inv:(adic_number_b->adic_number_b)->B->B`; `2`]
   GROUP_COHOMOLOGY_TRANSPORT_ISOMORPHISMS) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_ZMODULE_UNIT_GROUP; ZMODULE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[zmodule; UNIT_GROUP; IN_ELIM_THM; ring_unit];
    REWRITE_TAC[zmodule] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`K:adic_number ring`; `L:adic_number_b ring`;
    `i:adic_number->adic_number_b`] LOCAL_EXTENSION_FUNDAMENTAL_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ABBREV_TAC
   `du = group_compatible_cohomology_map
          (galois_group (K:adic_number ring,L:adic_number_b ring)
            (i:adic_number->adic_number_b))
          (unit_group L,(\n x. group_zpow (unit_group L) x n))
          (\f x. f x) 2 (d_inv:(adic_number_b->adic_number_b)->B->B) (\x. x)
          (u:((num->B->B)->adic_number_b)->bool)` THEN
  SUBGOAL_THEN
   `du IN group_carrier
           (relative_brauer_group (K:adic_number ring,L:adic_number_b ring)
             (i:adic_number->adic_number_b))` ASSUME_TAC THENL
   [EXPAND_TAC "du" THEN
    REWRITE_TAC[relative_brauer_group; galois_unit_cohomology; zmodule] THEN
    FIRST_X_ASSUM(MP_TAC o
      MATCH_MP MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM o
      check (fun th ->
        try fst(dest_const(fst(strip_comb(concl th)))) =
            "module_isomorphism" &&
            can (find_term (fun t -> is_var t && fst(dest_var t) = "d_inv"))
                (concl th)
        with Failure _ -> false)) THEN
    DISCH_THEN(MP_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`K:adic_number ring`; `L:adic_number_b ring`; `c:C ring`;
     `i:adic_number->adic_number_b`; `ph:adic_number_b->C`;
    `ph':C->adic_number_b`;
      `du:((num->adic_number_b->adic_number_b)->adic_number_b)->bool`]
   LOCAL_EXTENSION_FUNDAMENTAL_CLASS_BRAUER) THEN
  ASM_SMT_TAC[relative_brauer_group; galois_unit_cohomology; zmodule]);;

(* ------------------------------------------------------------------------- *)
(* A class has the data of the texts exactly if it is locu_class; and then   *)
(* it has them with the same Frobenius coset and every nonzero uniformizer.  *)
(* A carry class of zero is the class of no cocycle of units, so the data    *)
(* with t = 0 exist only for the trivial decomposition group.                *)
(* ------------------------------------------------------------------------- *)

let LOCU_BRIDGE = prove
 (`!k:A ring l:B ring h P W (c:C ring) ph u. number_field k /\ number_field
   l /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\ prime_ideal
   (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u IN group_carrier(locu_h2 (k,l) h W) ==>
   (locu_carry (k,l) h P W (c,ph) u <=> u = locu_class (k,l) h P W) /\ (!s t
   t0. locu_data (k,l) h P W (c,ph) u s t /\ t0 IN P /\ ideal_valuation
   (ring_of_integers k) P (ideal_generated (ring_of_integers k) {t0}) = 1 /\
   ~(t0 = ring_0 k) ==> locu_class_eq (k,l) h P W (c,ph) u s t0)`,
  REWRITE_TAC[locu_h2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCU_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_COMPLETION_LOCAL_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[locu_carry; locu_data; locu_class_eq] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    can (find_term (fun t -> is_const t &&
           fst(dest_const t) = "local_residue_field")) (concl th))) THEN
  REWRITE_TAC[GSYM local_unramified_extension; GSYM GROUP_COHOMOLOGY_CLASS_ALT;
              GSYM zmodule] THEN
  MP_TAC(SPEC_ALL LOCAL_GALOIS_DECOMPOSITION_COMPATIBLE_HOMOMORPHISM) THEN
  ASM_REWRITE_TAC[module_homomorphism; group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `u:((num->B->B)->adic_number_b)->bool` o
    CONJUNCT1 o CONJUNCT1) THEN
  ASM_REWRITE_TAC[GSYM zmodule] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL LOCU_MAIN) THEN
  ASM_REWRITE_TAC[locu_h2; locu_map] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    MP_TAC(SPEC `u:((num->B->B)->adic_number_b)->bool` (el 4 (CONJUNCTS th))))
      THEN
  ASM_REWRITE_TAC[GSYM zmodule] THEN DISCH_THEN(LABEL_TAC "eqv") THEN
  ABBREV_TAC
   `K = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`
     THEN
  ABBREV_TAC
   `i = adic_completion_field_hom
         (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
         (h:A->B) P W` THEN
  ABBREV_TAC
   `n = CARD(group_carrier(decomposition_group(k:A ring,l:B ring)
                             (h:A->B) W))` THEN
  SUBGOAL_THEN
   `algebraic_closure (K:adic_number ring,c:C ring) ((ph:adic_number_b->C) o
     (i:adic_number->adic_number_b)) /\ 0 < n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[algebraic_closure; EXTENSION_DEGREE_EQ_0; FINITE_IMP_FIELD_EXTENSION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`K:adic_number ring`; `c:C ring`; `(ph:adic_number_b->C) o
    (i:adic_number->adic_number_b)`] LOCAL_FROBENIUS_LIFT_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `z:C->C`) THEN
  MP_TAC(ISPECL [`K:adic_number ring`; `c:C ring`; `(ph:adic_number_b->C) o
    (i:adic_number->adic_number_b)`;
                 `n:num`; `z:C->C`] LOCAL_UNRAMIFIED_LEVEL_FROBENIUS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `s:(C->C)->bool` (X_CHOOSE_THEN `t:A`
        STRIP_ASSUME_TAC)) THEN
      ASM_CASES_TAC `t = ring_0 (k:A ring)` THENL
       [ASM_CASES_TAC `n = 1` THENL
         [ASM_SMT_TAC[GROUP_COHOMOLOGY_POW_CARD; GROUP_POW_1];
          ALL_TAC] THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
          concl th = `t = ring_0 (k:A ring)`)) THEN
        SUBGOAL_THEN
         `(ph:adic_number_b->C)
           ((i:adic_number->adic_number_b)
            (ring_fractionate
              (adic_completion_ring (ring_of_integers (k:A ring)) P)
              {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
              (adic_completion_ring_map (ring_of_integers k) P (ring_0 k)))) =
          ring_0 c`
        SUBST_ALL_TAC THENL
         [ASM_SMT_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP; PRIME_IMP_RING_IDEAL;
           RING_OF_INTEGERS; RING_HOMOMORPHISM_0; LOCAL_INTEGERS_OPERATIONS;
           RING_ISOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_IMP_HOMOMORPHISM; field_extension;
           FINITE_IMP_FIELD_EXTENSION];
          ALL_TAC] THEN
        MP_TAC(ISPECL
         [`K:adic_number ring`; `c:C ring`; `(ph:adic_number_b->C) o
           (i:adic_number->adic_number_b)`;
          `n:num`; `s:(C->C)->bool`; `z:C->C`] LOCAL_FROBENIUS_COSET) THEN
        ASM_SMT_TAC[LOCAL_UNRAMIFIED_EXTENSION; GALOIS_GROUP_LEVEL_CARRY_ZERO_NOT_CLASS;
          local_unramified_extension; SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED;
          GROUP_COHOMOLOGY_CLASS_ALT; zmodule; ALGEBRAIC_CLOSURE_IMP_GALOIS_EXTENSION];
        MP_TAC(ISPECL
         [`K:adic_number ring`; `c:C ring`; `(ph:adic_number_b->C) o
           (i:adic_number->adic_number_b)`; `n:num`; `s:(C->C)->bool`;
          `ring_fractionate
            (adic_completion_ring (ring_of_integers (k:A ring)) P)
            {a | ring_regular
                  (adic_completion_ring (ring_of_integers k) P) a}
            (adic_completion_ring_map (ring_of_integers k) P t)`]
         LOCAL_BRAUER_CLASS_COSET) THEN
        ASM_SMT_TAC[o_THM]];
      DISCH_TAC THEN
      REMOVE_THEN "eqv" (fun th ->
        FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [GSYM th])) THEN
      MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_UNIFORMIZER_EXISTS) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `right_coset (galois_group(K:adic_number ring,c:C ring)
         ((ph:adic_number_b->C) o (i:adic_number->adic_number_b)))
          (group_carrier
            (galois_group(local_unramified_extension (K,c) (ph o i) n,c) I))
          (z:C->C)` THEN
      EXISTS_TAC `t:A` THEN
      SUBGOAL_THEN
       `!g x. g IN right_coset
                    (galois_group(K:adic_number ring,c:C ring)
                      ((ph:adic_number_b->C) o (i:adic_number->adic_number_b)))
                    (group_carrier
                      (galois_group(local_unramified_extension (K,c) (ph o i)
                        n,
                                    c) I))
                    (z:C->C) /\
              x IN ring_carrier c /\
              ring_pow c x
                (CARD(ring_carrier(local_residue_field K)) EXP n - 1) =
              ring_1 c
              ==> g x = ring_pow c x (CARD(ring_carrier(local_residue_field
                K)))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[LOCAL_FROBENIUS_COSET_ACTION];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
      MP_TAC(ISPECL
       [`K:adic_number ring`; `c:C ring`; `(ph:adic_number_b->C) o
         (i:adic_number->adic_number_b)`; `n:num`;
        `right_coset (galois_group(K:adic_number ring,c:C ring)
          ((ph:adic_number_b->C) o (i:adic_number->adic_number_b)))
          (group_carrier
            (galois_group(local_unramified_extension (K,c) (ph o i) n,c) I))
          (z:C->C)`;
        `ring_fractionate
          (adic_completion_ring (ring_of_integers (k:A ring)) P)
          {a | ring_regular
                (adic_completion_ring (ring_of_integers k) P) a}
          (adic_completion_ring_map (ring_of_integers k) P t)`]
       LOCAL_BRAUER_CLASS_COSET) THEN
      ASM_SMT_TAC[o_THM]];
    DISCH_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`K:adic_number ring`; `c:C ring`; `(ph:adic_number_b->C) o
       (i:adic_number->adic_number_b)`; `n:num`; `s:(C->C)->bool`;
      `ring_fractionate
        (adic_completion_ring (ring_of_integers (k:A ring)) P)
        {a | ring_regular
              (adic_completion_ring (ring_of_integers k) P) a}
        (adic_completion_ring_map (ring_of_integers k) P t0)`]
     LOCAL_BRAUER_CLASS_COSET) THEN
    ASM_SMT_TAC[o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The texts.                                                                *)
(* ------------------------------------------------------------------------- *)

let LOCAL_FUNDAMENTAL_CLASS_EXISTS =
  CONV_RULE(PURE_REWRITE_CONV
  [locu_carry; locu_data; locu_class_eq; locu_h2; locu_map])
 (prove
  (`!k:A ring l:B ring h P W (c:C ring) ph. number_field k /\ number_field l
   /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\ prime_ideal
   (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) ==> ?u. prime_ideal (ring_of_integers k) P
   /\ ~(P = {ring_0 k}) /\ prime_ideal (ring_of_integers l) W /\ IMAGE h P
   SUBSET W /\ algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u IN group_carrier(locu_h2 (k,l) h W) /\
   locu_carry (k,l) h P W (c,ph) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `locu_class (k:A ring,l:B ring) (h:A->B) P W` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL LOCU_MAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
                `W:B->bool`; `c:C ring`; `ph:adic_number_b->C`;
                `locu_class (k:A ring,l:B ring) (h:A->B) P W`]
    LOCU_BRIDGE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]));;

let LOCAL_FUNDAMENTAL_CLASS_STRUCTURE =
  CONV_RULE(PURE_REWRITE_CONV
  [locu_carry; locu_data; locu_class_eq; locu_h2; locu_map])
 (prove
  (`!k:A ring l:B ring h P W (c:C ring) ph u S. number_field k /\
   number_field l /\ ring_homomorphism(k,l) h /\ galois_extension(k,l) h /\
   prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ prime_ideal
   (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
   algebraically_closed_field c /\ ring_monomorphism
   (fraction_ring(adic_completion_ring (ring_of_integers l) W),c) ph /\
   algebraic_extension (fraction_ring(adic_completion_ring (ring_of_integers
   k) P),c) (ph o adic_completion_field_hom (ring_of_integers
   k,ring_of_integers l) h P W) /\ u IN group_carrier(locu_h2 (k,l) h W) /\
   locu_carry (k,l) h P W (c,ph) u /\ S subgroup_of decomposition_group(k,l)
   h W ==> trivial_group(FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 1)) /\
   group_carrier(FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2)) HAS_SIZE CARD S /\
   subgroup_generated (FST(group_cohomology (subgroup_generated
   (decomposition_group(k,l) h W) S)
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2))
   {group_cohomology_restriction (decomposition_group(k,l) h W) S
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2 u} =
   FST(group_cohomology (subgroup_generated (decomposition_group(k,l) h W)
   S) (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l)
   W)),\n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers l) W))) x n) (\f y. adic_completion_field_hom
   (ring_of_integers l,ring_of_integers l) f W W y) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL LOCU_BRIDGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL LOCU_MAIN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `S:(B->B)->bool` o el 3 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[]));;

(* ------------------------------------------------------------------------- *)
(* The text on towers. For number fields k -> l -> l' and primes P under W   *)
(* under W', a map r of the Galois group of l' over k to that of l over k    *)
(* with s(j y) = j(r s y) is a homomorphism, maps D_W' into D_W and is       *)
(* compatible with the completed actions                                     *)
(* (LOCAL_TOWER_DECOMPOSITION_RESTRICTION).                                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_TOWER_DECOMPOSITION_RESTRICTION = prove
 (`!k:A ring l:B ring h P W (l':D ring) j W' r.
        number_field k /\ number_field l /\ number_field l' /\
        ring_homomorphism(k,l) h /\ ring_homomorphism(l,l') j /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        prime_ideal (ring_of_integers l') W' /\ IMAGE j W SUBSET W' /\
        (!s y. s IN group_carrier
         (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) /\ y IN
         ring_carrier l ==> s(j y) = j(r s y)) /\
        (!s. s IN group_carrier
         (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) ==> r s
         IN group_carrier (galois_group(k:A ring,l:B ring) (h:A->B)))
        ==> group_homomorphism((galois_group(k:A ring,l':D ring)
                      ((j:B->D) o (h:A->B))),(
                      galois_group(k:A ring,l:B ring) (h:A->B))) r /\
            group_homomorphism((decomposition_group(k:A ring,l':D ring)
                          ((j:B->D) o (h:A->B)) (W':D->bool)),(
                          decomposition_group(k:A ring,l:B ring) (h:A->B)
                          (W:B->bool))) r /\
            (!s y. s IN group_carrier (
                   decomposition_group(k:A ring,l':D ring)
                   ((j:B->D) o (h:A->B)) (W':D->bool)) /\ y IN
             ring_carrier (fraction_ring(adic_completion_ring
                         (ring_of_integers (l:B ring)) (W:B->bool)))
                   ==> (adic_completion_field_hom (ring_of_integers
                              (l:B ring),ring_of_integers (l':D ring))
                        (j:B->D) (W:B->bool) (W':D->bool))(
                           adic_completion_field_hom (ring_of_integers
                                 (l:B ring),ring_of_integers l)
                           ((r:(D->D)->B->B) s) (W:B->bool) W y) =
                     adic_completion_field_hom
                     (ring_of_integers (l':D ring),ring_of_integers l')
                     (s:D->D) (W':D->bool) W' ((adic_completion_field_hom
                                 (ring_of_integers
                                  (l:B ring),ring_of_integers (l':D ring))
                                 (j:B->D) (W:B->bool) (W':D->bool)) y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "rj") (LABEL_TAC "rg"))))))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`;
               `W:B->bool`; `l':D ring`; `j:B->D`; `W':D->bool`]
    LOCAL_TOWER_COMPLETION) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field (l:B ring) /\ field (l':D ring) /\
    ring_monomorphism(l,l') (j:B->D) /\
                ring_monomorphism((ring_of_integers (l:B ring)),(
                              ring_of_integers (l':D ring))) (j:B->D) /\
                ring_carrier (ring_of_integers (l:B ring)) SUBSET
                  ring_carrier l /\ (W:B->bool) SUBSET ring_carrier
                  (ring_of_integers (l:B ring)) /\
                (W':D->bool) SUBSET ring_carrier (ring_of_integers (l':D ring))`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; RING_OF_INTEGERS_SUBSET] THEN
    SUBGOAL_THEN `ring_monomorphism(l:B ring,l':D ring) j` ASSUME_TAC THENL
     [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
      ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; FIELD_IMP_NONTRIVIAL_RING];
      ASM_SIMP_TAC[RING_MONOMORPHISM_RING_OF_INTEGERS]] THEN
    CONJ_TAC THEN MATCH_MP_TAC RING_IDEAL_IMP_SUBSET THEN MATCH_MP_TAC
      PRIME_IMP_RING_IDEAL THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s y. s IN group_carrier
    (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) /\ y IN
    ring_carrier l ==> (r:(D->D)->B->B) s y IN ring_carrier l`
    (LABEL_TAC "rl") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rg" (MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o C MP
            (ASSUME `(s:D->D) IN group_carrier
             (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`) o
      SPEC `s:D->D`) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PERMUTES_IN_IMAGE th]) THEN
      FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s1 s2. s1 IN group_carrier
    (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) /\ s2 IN
    group_carrier (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))
                        ==> (r:(D->D)->B->B) ((s1:D->D) o s2) = r s1 o r
                          s2` (LABEL_TAC "rmul") THENL
   [REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC
    `y:B` THEN REWRITE_TAC[o_THM] THEN
    SUBGOAL_THEN `((s1:D->D) o s2) IN group_carrier
      (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))` ASSUME_TAC
      THENL
     [MP_TAC(ISPECL [`(galois_group(k:A ring,l':D ring)
                       ((j:B->D) o (h:A->B)))`; `s1:D->D`; `s2:D->D`]
            GROUP_MUL) THEN ASM_REWRITE_TAC[GALOIS_GROUP];
      ALL_TAC] THEN
    ASM_CASES_TAC `(y:B) IN ring_carrier l` THENL
     [MP_TAC(ISPECL [`l:B ring`; `l':D ring`; `j:B->D`; `(r:(D->D)->B->B)
                  ((s1:D->D) o s2) y`; `(r:(D->D)->B->B) s1 (r s2 y)`]
        RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      USE_THEN "rj" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
                                (ASSUME `((s1:D->D) o s2) IN group_carrier
                                 (galois_group(k:A ring,l':D ring)
                                  ((j:B->D) o (h:A->B)))`)
        (ASSUME `(y:B) IN ring_carrier l`)))]) THEN
      ASM_SIMP_TAC[o_THM];
      SUBGOAL_THEN `!s. s IN group_carrier
        (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) ==>
        (r:(D->D)->B->B) s y = y` (fun th -> ASM_SIMP_TAC[th]) THEN
      REPEAT STRIP_TAC THEN
      USE_THEN "rg" (MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o C MP
              (ASSUME `(s:D->D) IN group_carrier
               (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`)
              o
        SPEC `s:D->D`) THEN
      REWRITE_TAC[permutes] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
        FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism((galois_group(k:A ring,l':D ring)
                ((j:B->D) o (h:A->B))),(galois_group(k:A ring,l:B ring)
                (h:A->B))) (r:(D->D)->B->B)` (LABEL_TAC "rhom") THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [USE_THEN "rg" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))] THEN
      USE_THEN "rmul" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN group_carrier (
          decomposition_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))
          (W':D->bool)) ==> (s:D->D) IN group_carrier
    (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) /\ IMAGE s W'
    = W'`
    (LABEL_TAC "dw2") THENL
   [REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN group_carrier
    (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))) ==> !y. y IN
    ring_carrier (ring_of_integers (l:B ring)) ==> (r:(D->D)->B->B) s y IN
    ring_carrier (ring_of_integers (l:B ring))`
    (LABEL_TAC "rok") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "rg"
      (MP_TAC o MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM o
      C MP (ASSUME `(s:D->D) IN group_carrier
            (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`) o
        SPEC `s:D->D`) THEN
    REWRITE_TAC[ring_automorphism] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN group_carrier (
          decomposition_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))
          (W':D->bool)) ==> IMAGE ((r:(D->D)->B->B) s) W SUBSET W`
    (LABEL_TAC "rsub") THENL
   [X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
    USE_THEN "dw2" (STRIP_ASSUME_TAC o C MP (ASSUME `(s:D->D) IN
                  group_carrier (decomposition_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC
            `s:D->D`) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:B` THEN
      DISCH_TAC THEN
    SUBGOAL_THEN `(w:B) IN ring_carrier (ring_of_integers (l:B ring))`
      ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
      check (fun th -> is_eq(concl th) && rhs(concl th) = `W:B->bool`)) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "rok" (MATCH_MP_TAC o C MP (ASSUME `(s:D->D) IN
                  group_carrier (galois_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)))`) o SPEC `s:D->D`) THEN
      FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "rj" (fun th -> REWRITE_TAC[GSYM(MATCH_MP th (CONJ
                                (ASSUME `(s:D->D) IN group_carrier
                                 (galois_group(k:A ring,l':D ring)
                                  ((j:B->D) o (h:A->B)))`)
        (MATCH_MP (SET_RULE `!x:B. s SUBSET t /\ x IN s ==> x IN t`)
         (CONJ (ASSUME `ring_carrier (ring_of_integers (l:B ring)) SUBSET
                ring_carrier l`)
          (ASSUME `(w:B) IN ring_carrier (ring_of_integers (l:B ring))`)
              ))))]) THEN
      FIRST_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> concl th = `IMAGE (s:D->D) W' = W'`)) THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN group_carrier (
          decomposition_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))
          (W':D->bool)) ==> (r:(D->D)->B->B) s IN group_carrier
    (decomposition_group(k:A ring,l:B ring) (h:A->B) (W:B->bool))`
    (LABEL_TAC "rdw") THENL
   [X_GEN_TAC `s:D->D` THEN DISCH_TAC THEN
    USE_THEN "dw2" (STRIP_ASSUME_TAC o C MP (ASSUME `(s:D->D) IN
                  group_carrier (decomposition_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC
            `s:D->D`) THEN
    SUBGOAL_THEN `inverse (s:D->D) IN group_carrier (
            decomposition_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B))
            (W':D->bool))` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(decomposition_group(k:A ring,l':D ring)
                       ((j:B->D) o (h:A->B)) (W':D->bool))`; `s:D->D`]
            GROUP_INV) THEN ASM_REWRITE_TAC[
            CONJUNCT1(CONJUNCT2(CONJUNCT2 DECOMPOSITION_GROUP))]; ALL_TAC]
       THEN
    USE_THEN "dw2" (STRIP_ASSUME_TAC o C MP (ASSUME `inverse (s:D->D) IN
                  group_carrier (decomposition_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)) (W':D->bool))`) o
      SPEC `inverse (s:D->D)`) THEN
    SUBGOAL_THEN `(r:(D->D)->B->B) (inverse s) = inverse (r s)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(galois_group(k:A ring,l':D ring)
                       ((j:B->D) o (h:A->B)))`;
                  `(galois_group(k:A ring,l:B ring) (h:A->B))`;
                  `(r:(D->D)->B->B)`] GROUP_HOMOMORPHISM_INV) THEN
      USE_THEN "rhom" (fun th -> REWRITE_TAC[th]) THEN
      DISCH_THEN(MP_TAC o SPEC `s:D->D`) THEN
        ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 GALOIS_GROUP))];
      ALL_TAC] THEN
    REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
     [USE_THEN "rg" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [USE_THEN "rsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "rsub" (MP_TAC o C MP (ASSUME `inverse (s:D->D) IN
                  group_carrier (decomposition_group(k:A ring,l':D ring)
                        ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC
            `inverse (s:D->D)`) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "rg" (MP_TAC o MATCH_MP GALOIS_GROUP_PERMUTES o C MP
            (ASSUME `(s:D->D) IN group_carrier
             (galois_group(k:A ring,l':D ring) ((j:B->D) o (h:A->B)))`) o
      SPEC `s:D->D`) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN DISCH_TAC THEN
      X_GEN_TAC `w:B` THEN DISCH_TAC THEN
    EXISTS_TAC `inverse ((r:(D->D)->B->B) s) (w:B)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "rhom" (fun th -> REWRITE_TAC[th]) THEN CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [USE_THEN "rdw" ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2(CONJUNCT2 DECOMPOSITION_GROUP))] THEN
      MAP_EVERY X_GEN_TAC [`x:D->D`; `y:D->D`] THEN STRIP_TAC THEN
    USE_THEN "rmul" MATCH_MP_TAC THEN CONJ_TAC THENL
     [USE_THEN "dw2" (MP_TAC o C MP (ASSUME `(x:D->D) IN group_carrier
                  (decomposition_group(k:A ring,l':D ring)
                   ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC `x:D->D`);
      USE_THEN "dw2" (MP_TAC o C MP (ASSUME `(y:D->D) IN group_carrier
                    (decomposition_group(k:A ring,l':D ring)
                     ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC `y:D->D`)
          ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:D->D`; `y:adic_number_b`]
    THEN STRIP_TAC THEN
  USE_THEN "dw2" (STRIP_ASSUME_TAC o C MP (ASSUME `(s:D->D) IN
                group_carrier (decomposition_group(k:A ring,l':D ring)
                      ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC
          `s:D->D`) THEN
  USE_THEN "rdw" (MP_TAC o C MP (ASSUME `(s:D->D) IN group_carrier
                (decomposition_group(k:A ring,l':D ring)
                 ((j:B->D) o (h:A->B)) (W':D->bool))`) o SPEC `s:D->D`)
    THEN
  REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_monomorphism(
          (ring_of_integers (l:B ring)),(ring_of_integers (l:B ring)))
    ((r:(D->D)->B->B) s) /\ ring_monomorphism(
          (ring_of_integers (l':D ring)),(ring_of_integers (l':D ring)))
    (s:D->D)`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_ISOMORPHISM_IMP_MONOMORPHISM THEN
    REWRITE_TAC[GSYM ring_automorphism] THEN
    MATCH_MP_TAC GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM THEN
      ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `{x | x IN ring_carrier (ring_of_integers (l:B ring)) /\
          (r:(D->D)->B->B) s x IN W} = W /\
                {x | x IN ring_carrier (ring_of_integers (l':D ring)) /\
                 (s:D->D) x IN W'} = W'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(SET_RULE `!(f:X->X) (R:X->bool) (I:X->bool).
                (!x y. x IN R /\ y IN R /\ f x = f y ==> x = y) /\ I
                  SUBSET R /\ IMAGE f I = I
                ==> {y | y IN R /\ f y IN I} = I`) THEN
                  ASM_REWRITE_TAC[ETA_AX] THENL
     [MAP_EVERY X_GEN_TAC [`x:B`; `z:B`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`(ring_of_integers (l:B ring))`;
                   `(ring_of_integers (l:B ring))`; `(r:(D->D)->B->B) s`;
                   `x:B`; `z:B`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:D`; `z:D`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`(ring_of_integers (l':D ring))`;
                   `(ring_of_integers (l':D ring))`; `s:D->D`; `x:D`;
                   `z:D`] RING_MONOMORPHISM_INJECTIVE_EQ) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(ring_of_integers (l:B ring))`;
               `(ring_of_integers (l:B ring))`;
               `(ring_of_integers (l':D ring))`; `(r:(D->D)->B->B) s`;
               `j:B->D`; `W:B->bool`; `W:B->bool`; `W':D->bool`;
                 `(fraction_ring(adic_completion_ring
                         (ring_of_integers (l:B ring)) (W:B->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l':D ring)) (W':D->bool)))`;
                   `(ring_fractionate (adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool)) a})
                     `; `(ring_fractionate (adic_completion_ring
                               (ring_of_integers (l:B ring)) (W:B->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l:B ring)) (W:B->bool))
                          a})`; `(ring_fractionate (adic_completion_ring
                               (ring_of_integers (l':D ring)) (W':D->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l':D ring))
                                (W':D->bool)) a})`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
  ANTS_TAC THENL
    [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC]
    THEN
  DISCH_THEN(MP_TAC o SPEC `y:adic_number_b`) THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL [`(ring_of_integers (l:B ring))`;
               `(ring_of_integers (l':D ring))`;
               `(ring_of_integers (l':D ring))`; `j:B->D`; `s:D->D`;
               `W:B->bool`; `W':D->bool`; `W':D->bool`;
                 `(fraction_ring(adic_completion_ring
                         (ring_of_integers (l:B ring)) (W:B->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l':D ring)) (W':D->bool)))`;
                   `(fraction_ring(adic_completion_ring
                           (ring_of_integers (l':D ring)) (W':D->bool)))`;
                   `(ring_fractionate (adic_completion_ring
                           (ring_of_integers (l:B ring)) (W:B->bool))
                     {a | ring_regular (adic_completion_ring
                            (ring_of_integers (l:B ring)) (W:B->bool)) a})
                     `; `(ring_fractionate (adic_completion_ring
                               (ring_of_integers (l':D ring)) (W':D->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l':D ring))
                                (W':D->bool)) a})`; `(ring_fractionate
                         (adic_completion_ring
                          (ring_of_integers (l':D ring)) (W':D->bool))
                         {a | ring_regular (adic_completion_ring
                                (ring_of_integers (l':D ring))
                                (W':D->bool)) a})`]
    DEDEKIND_ADIC_COMPLETION_FIELD_MAP_COMPOSE) THEN
  ANTS_TAC THENL
    [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC]
    THEN
  DISCH_THEN(MP_TAC o SPEC `y:adic_number_b`) THEN
    REWRITE_TAC[GSYM adic_completion_field_hom] THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_THM_TAC THEN MATCH_MP_TAC ADIC_COMPLETION_FIELD_HOM_EQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `a:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN CONV_TAC
    SYM_CONV THEN
  USE_THEN "rj" MATCH_MP_TAC THEN ASM SET_TAC[]);;

the_interface := localfield_fundamental_saved_interface;;
