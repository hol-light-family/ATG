(* ========================================================================= *)
(* Local fields, the class field theory local side: the Brauer group of a    *)
(* finite extension of Q_q is split by unramified extensions. The setting is *)
(* that of FLT/localfield_euler.ml: k is a finite extension of Q_q through   *)
(* h, c is an algebraically closed algebraic Galois extension of k through   *)
(* j, G_K = galois_group(k,c) j carries the Krull topology, and Br =         *)
(* H^2_cont(G_K,c^x) for the unit group of c with the action \f x. f x. For  *)
(* e in finite_galois_subfields(k,c) j the level L_e = subfield_generated c  *)
(* e has the open normal subgroup U_e = galois_group(L_e,c) I of G_K, and    *)
(* H^2(G_K/U_e,(c^x)^U_e) is isomorphic to H^2(Gal(L_e/k),L_e^x). The        *)
(* unramified levels are the cyclotomic levels L_N = k(mu_(q^N-1)),          *)
(* generated over j(k) by the roots of x^(q^N-1) = 1 in c.                   *)
(*                                                                           *)
(* Main results. Every class of Br is inflated from a level L_N with N > 0   *)
(* (PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED).                        *)
(*                                                                           *)
(* The splitting is proved by an equality of inflation images. A class comes *)
(* from a finite level L_e (GALOIS_GROUP_CONTINUOUS_COHOMOLOGY_LEVEL); take  *)
(* N with [L_N:k] = [L_e:k]. Then |H^2(Gal(L_e/k),L_e^x)| <= [L_e:k]         *)
(* (PADIC_GALOIS_LEVEL_COHOMOLOGY_2_CARD_LE, from the solvability of         *)
(* Gal(L_e/k)), H^2 of the level L_N is cyclic of order [L_N:k], and every   *)
(* element of j(k^x) is a norm from L_e L_N to L_e                           *)
(* (PADIC_ROOTS_OF_UNITY_COMPOSITUM_NORMS: the compositum is unramified over *)
(* L_e of degree dividing the ramification index of L_e/k, and integral      *)
(* units are norms). The generic GROUP_CONTINUOUS_INFLATION_2_CYCLIC_EQ then *)
(* makes the two inflation images equal.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 44 theorems of this file are kept.  *)

needs "FLT/localfield_euler.ml";;
needs "FLT/localfield_solvable.ml";;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas on cyclic groups and norms.                                *)
(*                                                                           *)
(* Every class of H^2 of a finite cyclic group is the class of a carry       *)
(* cocycle (GROUP_COHOMOLOGY_2_CYCLIC_CARRY), the carry cocycle of m is a    *)
(* coboundary iff m is a norm (GROUP_CARRY_COCYCLE_COBOUNDARY_EQ), and the   *)
(* pullback of a carry cocycle along a homomorphism from a finite cyclic     *)
(* group H is a coboundary when the image of its invariant is an H-norm      *)
(* (GROUP_CARRY_COCYCLE_PULLBACK_COBOUNDARY); the first two are in           *)
(* Algebra/tate_cohomology.ml, the third in FLT/contcohomology.ml. The       *)
(* image of a finite cyclic group under a monomorphism is a finite cyclic    *)
(* subgroup of the same order (GROUP_MONOMORPHISM_CYCLIC_IMAGE), and an      *)
(* image that contains the image of an injective map on a set that is not    *)
(* smaller is equal to it (IMAGE_EQ_IMAGE_INJ_CARD_LE).                      *)
(* ------------------------------------------------------------------------- *)

let GROUP_MONOMORPHISM_CYCLIC_IMAGE = prove
 (`!(G:A group) (H:B group) f n.
        group_monomorphism (G,H) f /\ cyclic_group G /\
        group_carrier G HAS_SIZE n
        ==> IMAGE f (group_carrier G) subgroup_of H /\
            FINITE(IMAGE f (group_carrier G)) /\
            CARD(IMAGE f (group_carrier G)) = n /\
            cyclic_group(subgroup_generated H (IMAGE f (group_carrier G)))`,
  ASM_SMT_TAC[group_monomorphism; HAS_SIZE; group_image; SUBGROUP_GROUP_IMAGE; FINITE_IMAGE;
    CARD_IMAGE_INJ; CYCLIC_GROUP_EPIMORPHIC_IMAGE; group_epimorphism;
    GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ; CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET_REFL]);;

let IMAGE_EQ_IMAGE_INJ_CARD_LE = prove
 (`!(f:A->C) (g:B->C) s t.
        FINITE s /\ CARD s <= CARD t /\
        (!x y. x IN t /\ y IN t /\ g x = g y ==> x = y) /\
        IMAGE g t SUBSET IMAGE f s
        ==> IMAGE f s = IMAGE g t`,
  ASM_SMT_TAC[FINITE_IMAGE; FINITE_IMAGE_INJ_EQ; FINITE_SUBSET; CARD_SUBSET_LE; CARD_IMAGE_LE;
    CARD_IMAGE_INJ]);;

let GROUP_MODULE_NORM_COMPATIBLE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) H (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) (f:B->C) x.
        group_module r G M act /\ group_module r H N act' /\
        FINITE(group_carrier H) /\ group_isomorphism(H,G) p /\
        group_homomorphism (FST M,FST N) f /\
        (!g y. g IN group_carrier H /\ y IN group_carrier(FST M)
               ==> f(act (p g) y) = act' g (f y)) /\
        x IN group_carrier(FST M)
        ==> f(group_module_norm G M act x) = group_module_norm H N act' (f x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP o
    check (fun th -> rand(concl th) = `act:K->B->B`)) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[FST] o
    MATCH_MP GROUP_MODULE_IMP_ABELIAN_GROUP o
    check (fun th -> rand(concl th) = `act':L->C->C`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  SUBGOAL_THEN `FINITE(group_carrier(G:K group))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[group_module_norm] THEN
  MP_TAC(ISPECL [`FST(M:B group#(A->B->B))`; `FST(N:C group#(A->C->C))`;
                 `f:B->C`; `group_carrier(G:K group)`; `\g. (act:K->B->B) g x`]
    GROUP_SUM_HOMOMORPHIC_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[GROUP_SUM_IMAGE; GROUP_SUM_EQ;
    o_THM]);;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas on continuous cohomology.                                  *)
(* Restriction to an open subgroup U after inflation from G/W kills a class  *)
(* whose pullback to (U)/V is a coboundary                                   *)
(* (GROUP_CONTINUOUS_RESTRICTION_INFLATION_COBOUNDARY). For open normal U    *)
(* and W with trivial H^1_cont, G/W and U/(U INTER W) cyclic, |H^2(G/U)| <=  *)
(* |H^2(G/W)| and every G-invariant a norm from U/(U INTER W), the inflation *)
(* images from G/U and from G/W are equal                                    *)
(* (GROUP_CONTINUOUS_INFLATION_2_CYCLIC_EQ).                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_RESTRICTION_INFLATION_COBOUNDARY = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U V W n c.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U subgroup_of G /\ open_in top U /\
        V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
        W normal_subgroup_of G /\ open_in top W /\ V SUBSET W /\
        c IN group_cocycles (quotient_group G W)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G W) M act),SND M)
               (group_quotient_action act) n /\
        group_compatible_cochain_map
          (quotient_group (subgroup_generated G U) V) n
          (\X. right_coset G W (@g. g IN X)) (\x:B. x) c IN
        group_coboundaries (quotient_group (subgroup_generated G U) V)
          (subgroup_generated (FST M)
            (group_invariants (subgroup_generated G V) M act),SND M)
          (group_quotient_action act) n
        ==> group_continuous_restriction G top U M act n
              (group_continuous_inflation G top W M act n
                (right_coset
                  (subgroup_generated
                    (FST(group_cochains (quotient_group G W)
                          (subgroup_generated (FST M)
                            (group_invariants (subgroup_generated G W) M act),
                           SND M) n))
                    (group_cocycles (quotient_group G W)
                      (subgroup_generated (FST M)
                        (group_invariants (subgroup_generated G W) M act),
                       SND M)
                      (group_quotient_action act) n))
                  (group_coboundaries (quotient_group G W)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G W) M act),
                     SND M)
                    (group_quotient_action act) n) c)) =
            group_id(FST(group_continuous_cohomology (subgroup_generated G U)
                           (subtopology top U) M act n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> concl th = `(V:K->bool) normal_subgroup_of G`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET o
    check (fun th -> concl th = `(U:K->bool) subgroup_of G`)) THEN
  SUBGOAL_THEN
   `!s s':num->K->bool. (!i. i < n ==> s i = s' i)
                        ==> (c:(num->K->bool)->B) s = c s'`
  (LABEL_TAC "cext") THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `W:K->bool`]
      (PURE_REWRITE_RULE[module_on; group_div]
        GROUP_MODULE_QUOTIENT_GROUP)) THEN
    ASM_SMT_TAC[SUBGROUP_GROUP_COCYCLES; SUBGROUP_OF_IMP_SUBSET;
      IN_GROUP_COCHAINS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `W:K->bool`; `n:num`]
                GROUP_CONTINUOUS_INFLATION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K->bool)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `n:num`]
                GROUP_CONTINUOUS_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC
   `RESTRICTION (group_tuples G n)
      (\t. (c:(num->K->bool)->B) (right_coset G (W:K->bool) o t))` o
   CONJUNCT2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GROUP_CONTINUOUS_INFLATION_COCYCLES];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `(V:K->bool) normal_subgroup_of subgroup_generated G U`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in (subtopology top U) (V:K->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `V:K->bool = U INTER V` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[OPEN_IN_SUBTOPOLOGY_INTER_OPEN]];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = group_compatible_cochain_map
          (quotient_group (subgroup_generated G U) V) n
          (\X. right_coset G (W:K->bool) (@g. g IN X)) (\x:B. x)
          (c:(num->K->bool)->B)` THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples (subgroup_generated G (U:K->bool)) n)
      (RESTRICTION (group_tuples G n)
        (\t. (c:(num->K->bool)->B) (right_coset G (W:K->bool) o t))) =
    RESTRICTION (group_tuples (subgroup_generated G U) n)
      (\t. (d:(num->K->bool)->B)
             (right_coset (subgroup_generated G U) (V:K->bool) o t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[RESTRICTION_EXTENSION] THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(t:num->K) IN group_tuples G n` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `right_coset (subgroup_generated G U) (V:K->bool) o (t:num->K) IN
      group_tuples (quotient_group (subgroup_generated G U) V) n`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_TUPLES_COMPOSE; GROUP_HOMOMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    EXPAND_TAC "d" THEN REWRITE_TAC[group_compatible_cochain_map] THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    USE_THEN "cext" MATCH_MP_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; RIGHT_COSET_SUBGROUP_GENERATED] THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`G:K group`; `W:K->bool`; `V:K->bool`]
      QUOTIENT_GROUP_TRANSITION) THEN
    ASM_SMT_TAC[IN_GROUP_TUPLES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r (quotient_group (subgroup_generated G U) (V:K->bool))
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated (G:K group) (V:K->bool)) M
          (act:K->B->B)),SND M)
      (group_quotient_action (act:K->B->B))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`]
       (PURE_REWRITE_RULE[module_on; group_div] GROUP_MODULE_QUOTIENT_GROUP)) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; SUBGROUP_GENERATED_IDEMPOT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(d:(num->K->bool)->B) IN group_cocycles
      (quotient_group (subgroup_generated G U) (V:K->bool))
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated (G:K group) (V:K->bool)) M
          (act:K->B->B)),SND M)
      (group_quotient_action (act:K->B->B)) n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_COBOUNDARIES_SUBSET_COCYCLES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                 `subtopology top (U:K->bool)`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`; `n:num`]
                GROUP_CONTINUOUS_INFLATION) THEN
  ASM_SMT_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
    SUBGROUP_GENERATED_IDEMPOT; MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN;
    GROUP_COHOMOLOGY_CLASS_CLAUSES; GROUP_COHOMOLOGY_CLASS_ALT; GROUP_HOMOMORPHISM_OF_ID]);;

let GROUP_CONTINUOUS_INFLATION_2_CYCLIC_EQ = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U W S t.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U /\
        W normal_subgroup_of G /\ open_in top W /\
        trivial_group(FST(group_continuous_cohomology (subgroup_generated G U)
                            (subtopology top U) M act 1)) /\
        trivial_group(FST(group_continuous_cohomology (subgroup_generated G W)
                            (subtopology top W) M act 1)) /\
        FINITE(group_carrier(FST(group_cohomology (quotient_group G U)
          (subgroup_generated (FST M)
            (group_invariants (subgroup_generated G U) M act),SND M)
          (group_quotient_action act) 2))) /\
        CARD(group_carrier(FST(group_cohomology (quotient_group G U)
          (subgroup_generated (FST M)
            (group_invariants (subgroup_generated G U) M act),SND M)
          (group_quotient_action act) 2))) <=
        CARD(group_carrier(FST(group_cohomology (quotient_group G W)
          (subgroup_generated (FST M)
            (group_invariants (subgroup_generated G W) M act),SND M)
          (group_quotient_action act) 2))) /\
        S IN group_carrier(quotient_group G W) /\
        subgroup_generated (quotient_group G W) {S} = quotient_group G W /\
        t IN group_carrier(quotient_group (subgroup_generated G U)
                (U INTER W)) /\
        subgroup_generated (quotient_group (subgroup_generated G U) (U INTER W))
          {t} =
        quotient_group (subgroup_generated G U) (U INTER W) /\
        (!m. m IN group_invariants G M act
             ==> m IN group_image
                   (subgroup_generated (FST M)
                     (group_invariants (subgroup_generated G (U INTER W))
                      M act),
                    subgroup_generated (FST M)
                     (group_invariants (subgroup_generated G (U INTER W))
                      M act))
                   (group_module_norm
                     (quotient_group (subgroup_generated G U) (U INTER W))
                     (subgroup_generated (FST M)
                       (group_invariants (subgroup_generated G (U INTER W)) M
                          act),
                      SND M)
                     (group_quotient_action act)))
        ==> IMAGE (group_continuous_inflation G top U M act 2)
             (group_carrier(FST(group_cohomology (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),SND M)
               (group_quotient_action act) 2))) =
            IMAGE (group_continuous_inflation G top W M act 2)
             (group_carrier(FST(group_cohomology (quotient_group G W)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G W) M act),SND M)
               (group_quotient_action act) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> concl th = `(U:K->bool) normal_subgroup_of G`)) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP o
    check (fun th -> concl th = `(W:K->bool) normal_subgroup_of G`)) THEN
  SUBGOAL_THEN
   `(U INTER W:K->bool) normal_subgroup_of G /\ open_in top
     (U INTER W:K->bool) /\
    U INTER W SUBSET U /\ U INTER W SUBSET W`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_OF_INTER; OPEN_IN_INTER; INTER_SUBSET];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_CONTINUOUS_INFLATION_RESTRICTION_2) THEN
  ASM_REWRITE_TAC[module_exactness] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "exU")) o CONJUNCT2) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `M:B
               group#(A->B->B)`; `act:K->B->B`;
                 `W:K->bool`] GROUP_CONTINUOUS_INFLATION_RESTRICTION_2) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2
     (LABEL_TAC "homW" o
      MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN)
     (LABEL_TAC "monoW"))
   (K ALL_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
               `act:K->B->B`; `W:K->bool`]
    (PURE_REWRITE_RULE[module_on; group_div] GROUP_MODULE_QUOTIENT_GROUP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "modW") THEN
  SUBGOAL_THEN
    `FINITE(group_carrier (quotient_group (G:K group) (W:K->bool)))`
    ASSUME_TAC THENL
   [ASM_SIMP_TAC[PROFINITE_GROUP_FINITE_QUOTIENT];
    ALL_TAC] THEN
  (* the group H' = quotient of U by U INTER W *)
  SUBGOAL_THEN `(U INTER W:K->bool) normal_subgroup_of subgroup_generated G U`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module r (quotient_group
           (subgroup_generated (G:K group) (U:K->bool))
           (U INTER (W:K->bool))) (subgroup_generated
           (FST(M:B group#(A->B->B))) (group_invariants (
                       subgroup_generated (G:K group)
                       ((U:K->bool) INTER (W:K->bool))) M (act:K->B->B))
             ,SND M) (group_quotient_action (act:K->B->B)) /\
    FINITE(group_carrier (quotient_group
                 (subgroup_generated (G:K group) (U:K->bool))
                 (U INTER (W:K->bool)))) /\
    group_homomorphism ((quotient_group
                  (subgroup_generated (G:K group) (U:K->bool))
                  (U INTER (W:K->bool))),(quotient_group (G:K group)
                  (W:K->bool)))
      (\X. right_coset G (W:K->bool) (@g. g IN X)) /\
    group_carrier (quotient_group
            (subgroup_generated (G:K group) (U:K->bool))
            (U INTER (W:K->bool))) SUBSET
      group_carrier(quotient_group G (U INTER W:K->bool))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                     `M:B group#(A->B->B)`; `act:K->B->B`; `U INTER W:K->bool`]
        (PURE_REWRITE_RULE[module_on; group_div]
          GROUP_MODULE_QUOTIENT_GROUP)) THEN
      ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                   SUBGROUP_GENERATED_IDEMPOT];
      ASM_SMT_TAC[PROFINITE_GROUP_FINITE_QUOTIENT; PROFINITE_GROUP_OPEN_SUBGROUP;
        OPEN_IN_SUBTOPOLOGY_INTER_OPEN];
      ASM_SMT_TAC[QUOTIENT_GROUP_SUBGROUP_GENERATED;
        GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
        QUOTIENT_GROUP_TRANSITION];
      ASM_SMT_TAC[QUOTIENT_GROUP_SUBGROUP_GENERATED;
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `W:K->bool`; `U INTER W:K->bool`]
    (PURE_REWRITE_RULE[module_on; group_div]
      GROUP_QUOTIENT_TRANSITION_COMPATIBLE)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC IMAGE_EQ_IMAGE_INJ_CARD_LE THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "exU" (fun th -> REWRITE_TAC[REWRITE_RULE[group_image] th]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; group_kernel; IN_ELIM_THM] THEN
  X_GEN_TAC `z:((num->K->bool)->B)->bool` THEN DISCH_TAC THEN
  USE_THEN "modW" (MP_TAC o
    SPECL [`S:K->bool`; `z:((num->K->bool)->B)->bool`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ; GROUP_COHOMOLOGY_CLASS_ALT]
      GROUP_COHOMOLOGY_2_CYCLIC_CARRY)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `(m:B) IN group_invariants (G:K group)
    (M:B group#(A->B->B)) (act:K->B->B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[module_on; GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS];
    ALL_TAC] THEN
  USE_THEN "modW" (MP_TAC o SPECL [`S:K->bool`; `m:B`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_CARRY_COCYCLE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  CONJ_TAC THENL
   [USE_THEN "homW" (MATCH_MP_TAC o CONJUNCT1 o
      REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[GROUP_CONTINUOUS_RESTRICTION_INFLATION_COBOUNDARY;
      GROUP_CARRY_COCYCLE_PULLBACK_COBOUNDARY]]);;

(* ------------------------------------------------------------------------- *)
(* Galois levels, for any Galois extension c of k. The Krull topology and    *)
(* the Galois group of an intermediate field are those of FLT/kummer.ml      *)
(* (KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP); the fixing groups of              *)
(* generated subfields (IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION,        *)
(* GALOIS_GROUP_INTER_SUBFIELD_GENERATED_UNION). At a level L_e: Hilbert 90  *)
(* for U_e (GALOIS_GROUP_LEVEL_HILBERT_90), G_K/U_e is isomorphic to         *)
(* Gal(L_e/k) (GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC), the U_e-invariants   *)
(* of c^x are a module of the finite group G_K/U_e with carrier L_e^x and    *)
(* invariants j(k^x) (GALOIS_GROUP_LEVEL_MODULE), the quotient by Gal(c/e)   *)
(* is Gal(e/k) through an isomorphism that carries H^i(Gal(e/k),e^x)         *)
(* isomorphically onto the cohomology of the quotient with coefficients in   *)
(* the Gal(c/e)-invariants of c^x                                            *)
(* (GALOIS_GROUP_LEVEL_COHOMOLOGY_UNIT_GROUP_MAP, an instance of             *)
(* GALOIS_QUOTIENT_COHOMOLOGY_UNIT_GROUP_MAP of FLT/kummer.ml), so the       *)
(* cohomology of G_K/U_e with values in (c^x)^U_e is that of Gal(L_e/k) with *)
(* values in L_e^x (GALOIS_GROUP_LEVEL_QUOTIENT_COHOMOLOGY_UNIT_GROUP),      *)
(* inflation to H^2_cont(G_K,c^x) is injective                               *)
(* (GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2), every continuous class      *)
(* comes from a level (GALOIS_GROUP_CONTINUOUS_COHOMOLOGY_LEVEL, which is    *)
(* GALOIS_CONTINUOUS_COHOMOLOGY_FINITE_LEVEL of FLT/kummer.ml), and the      *)
(* norms of the quotients are the field norms                                *)
(* (GALOIS_GROUP_LEVEL_QUOTIENT_NORM, GALOIS_GROUP_LEVEL_INTER_NORM,         *)
(* GALOIS_GROUP_LEVEL_INTER_NORMS). If G_K/U_e is cyclic, generated by s,    *)
(* and w in k^x is not a norm from L_e, the carry cocycle of (s, j w) is not *)
(* a coboundary (GALOIS_GROUP_LEVEL_CARRY_NONTRIVIAL, by                     *)
(* GROUP_CARRY_COCYCLE_COBOUNDARY_EQ and GALOIS_GROUP_LEVEL_QUOTIENT_NORM).  *)
(* ------------------------------------------------------------------------- *)

let IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION = prove
 (`!(j:A->B) k c t f.
        field_extension(k,c) j /\ IMAGE j (ring_carrier k) SUBSET t /\
        t SUBSET ring_carrier c
        ==> (f IN group_carrier(galois_group(subfield_generated c t,c) I) <=>
             f IN group_carrier(galois_group(k,c) j) /\
             !x. x IN t ==> f x = x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV)
    [GSYM SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  SUBGOAL_THEN
   `(t:B->bool) SUBSET ring_carrier(subfield_generated c t)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:A->B`; `f:B->B`; `k:A ring`; `c:B ring`;
                 `ring_carrier(subfield_generated (c:B ring) t)`]
    IN_GALOIS_GROUP_INTERMEDIATE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBFIELD_SUBFIELD_GENERATED] THEN ASM SET_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `(f:B->B) IN
    group_carrier(galois_group(k:A ring,c:B ring) j)` THEN
  ASM_REWRITE_TAC[] THEN EQ_TAC THENL [ASM SET_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated c (t:B->bool)) SUBSET fixed_field c {f}`
  MP_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_GENERATED_MINIMAL; IN_FIXED_FIELD; SUBFIELD_OF_FIXED_FIELD;
     IN_GALOIS_GROUP; ring_automorphism; ring_endomorphism;
     RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    REWRITE_TAC[SUBSET; IN_FIXED_FIELD; IN_SING] THEN MESON_TAC[]]);;

let GALOIS_GROUP_INTER_SUBFIELD_GENERATED_UNION = prove
 (`!(j:A->B) k c e s.
        field_extension(k,c) j /\ e subfield_of c /\
        IMAGE j (ring_carrier k) SUBSET e /\ s SUBSET ring_carrier c
        ==> group_carrier(galois_group(subfield_generated c e,c) I) INTER
            group_carrier(galois_group
              (subfield_generated c (IMAGE j (ring_carrier k) UNION s),c) I) =
            group_carrier(galois_group(subfield_generated c (e UNION s),c) I)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET) THEN
  REWRITE_TAC[EXTENSION; IN_INTER] THEN X_GEN_TAC `f:B->B` THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`; `f:B->B`]
    IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`;
                 `IMAGE (j:A->B) (ring_carrier k) UNION s`; `f:B->B`]
    IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`;
                 `(e:B->bool) UNION s`; `f:B->B`]
    IN_GALOIS_GROUP_SUBFIELD_GENERATED_EXTENSION) THEN
  ASM_SMT_TAC[]);;

let GALOIS_GROUP_LEVEL_HILBERT_90 = prove
 (`!(j:A->B) k c e.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> galois_extension(subfield_generated c e,c) I /\
            trivial_group(FST(group_continuous_cohomology
              (subgroup_generated (galois_group(k,c) j)
                (group_carrier(galois_group(subfield_generated c e,c) I)))
              (subtopology (krull_topology(k,c) j)
                (group_carrier(galois_group(subfield_generated c e,c) I)))
              (unit_group c,\n x. group_zpow (unit_group c) x n)
              (\f x. f x) 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`)) THEN
  MP_TAC(SPEC_ALL KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  ASM_SMT_TAC[GALOIS_EXTENSION_INTERMEDIATE; I_O_ID; FIELD_EXTENSION_SUBFIELD_GENERATED;
    GALOIS_IMP_FIELD_EXTENSION; field_extension;
      GROUP_CONTINUOUS_COHOMOLOGY_1_GALOIS_UNIT_GROUP]);;

let GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC = prove
 (`!(j:A->B) k c e.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> quotient_group (galois_group(k,c) j)
              (group_carrier(galois_group(subfield_generated c e,c) I))
            isomorphic_group galois_group(k,subfield_generated c e) j`,
  ASM_SMT_TAC[GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL; GROUP_EPIMORPHISM;
    FIRST_GROUP_ISOMORPHISM_THEOREM; SUBGROUP_GENERATED_GROUP_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* The standing facts of a level L_e: G_K/U_e is finite, the U_e-invariants  *)
(* of c^x with the quotient action are a module of G_K/U_e, their carrier is *)
(* L_e^x and the invariants of G_K/U_e in them are j(k^x).                   *)
(* ------------------------------------------------------------------------- *)

let GALOIS_GROUP_LEVEL_MODULE = prove
 (`!(j:A->B) k c e.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> FINITE(group_carrier
              (quotient_group (galois_group(k,c) j)
                (group_carrier(galois_group(subfield_generated c e,c) I)))) /\
            group_module integer_ring
             (quotient_group (galois_group(k,c) j)
               (group_carrier(galois_group(subfield_generated c e,c) I)))
             (subgroup_generated (unit_group c)
               (group_invariants
                 (subgroup_generated (galois_group(k,c) j)
                   (group_carrier(galois_group(subfield_generated c e,c) I)))
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                 (\f x. f x)),
              \n x. group_zpow (unit_group c) x n)
             (group_quotient_action (\f x. f x)) /\
            group_carrier
             (subgroup_generated (unit_group c)
               (group_invariants
                 (subgroup_generated (galois_group(k,c) j)
                   (group_carrier(galois_group(subfield_generated c e,c) I)))
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                 (\f x. f x))) = e DELETE ring_0 c /\
            group_invariants
             (quotient_group (galois_group(k,c) j)
               (group_carrier(galois_group(subfield_generated c e,c) I)))
             (subgroup_generated (unit_group c)
               (group_invariants
                 (subgroup_generated (galois_group(k,c) j)
                   (group_carrier(galois_group(subfield_generated c e,c) I)))
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                 (\f x. f x)),
              \n x. group_zpow (unit_group c) x n)
             (group_quotient_action (\f x. f x)) =
            IMAGE j (ring_carrier k DELETE ring_0 k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_LEVEL_HILBERT_90) THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP ISOMORPHIC_GROUP_FINITENESS) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,c:B ring) j`;
    `(unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)`;
    `\f x. (f:B->B) x`;
    `group_carrier(galois_group(subfield_generated (c:B ring) e,c) I)`]
   (PURE_REWRITE_RULE[module_on] th)))
   [GROUP_MODULE_QUOTIENT_GROUP;
    GROUP_INVARIANTS_QUOTIENT_GROUP_INVARIANTS] THEN
  ASM_REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[th])) THEN
  ASM_SIMP_TAC[FINITE_GALOIS_GROUP; GROUP_INVARIANTS_GALOIS_UNIT_GROUP;
    MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP (MATCH_MP SUBMODULE_IMP_SUBGROUP (MATCH_MP
    SUBMODULE_GROUP_INVARIANTS (SPEC_ALL(MATCH_MP GROUP_MODULE_SUBGROUP_GENERATED (SPEC_ALL
    GROUP_MODULE_GALOIS_UNIT_GROUP))))); KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP; IMAGE_I;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD; CONJUNCT2 SUBFIELD_GENERATED]);;

let GALOIS_GROUP_LEVEL_COHOMOLOGY_UNIT_GROUP_MAP = prove
 (`!(j:A->B) k c e i.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> ?q. group_isomorphism
                 (quotient_group (galois_group(k,c) j)
                   (group_carrier(galois_group(subfield_generated c e,c) I)),
                  galois_group(k,subfield_generated c e) j) q /\
                (!f. f IN group_carrier(galois_group(k,c) j)
                     ==> q(right_coset (galois_group(k,c) j)
                            (group_carrier
                              (galois_group(subfield_generated c e,c) I)) f) =
                         (\x. if x IN e then f x else x)) /\
                module_isomorphism integer_ring
                 (group_cohomology (galois_group(k,subfield_generated c e) j)
                   (unit_group(subfield_generated c e),
                    \n x. group_zpow (unit_group(subfield_generated c e)) x n)
                   (\f x. f x) i,
                  group_cohomology
                   (quotient_group (galois_group(k,c) j)
                     (group_carrier(galois_group(subfield_generated c e,c) I)))
                   (subgroup_generated (unit_group c)
                     (group_invariants
                       (subgroup_generated (galois_group(k,c) j)
                         (group_carrier
                           (galois_group(subfield_generated c e,c) I)))
                       (unit_group c,\n x. group_zpow (unit_group c) x n)
                       (\f x. f x)),
                    \n x. group_zpow (unit_group c) x n)
                   (group_quotient_action (\f x. f x)) i)
                 (group_compatible_cohomology_map
                   (quotient_group (galois_group(k,c) j)
                     (group_carrier(galois_group(subfield_generated c e,c) I)))
                   (subgroup_generated (unit_group c)
                     (group_invariants
                       (subgroup_generated (galois_group(k,c) j)
                         (group_carrier
                           (galois_group(subfield_generated c e,c) I)))
                       (unit_group c,\n x. group_zpow (unit_group c) x n)
                       (\f x. f x)),
                    \n x. group_zpow (unit_group c) x n)
                   (group_quotient_action (\f x. f x)) i q (\x. x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_LEVEL_HILBERT_90) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`galois_group(k:A ring,c:B ring) j`;
    `galois_group(k:A ring,subfield_generated (c:B ring) e) j`;
    `group_carrier(galois_group(subfield_generated (c:B ring) e,c) I)`;
    `c:B ring`; `e:B->bool`; `i:num`]
   GALOIS_QUOTIENT_COHOMOLOGY_UNIT_GROUP_MAP) THEN
  ASM_SMT_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FIXED_FIELD_GALOIS_GROUP; IMAGE_I;
    CARRIER_SUBFIELD_GENERATED_SUBFIELD; GALOIS_IMP_FIELD_EXTENSION; field_extension]);;

let GALOIS_GROUP_LEVEL_QUOTIENT_COHOMOLOGY_UNIT_GROUP = prove
 (`!(j:A->B) k c e i.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> FST(group_cohomology
                 (quotient_group (galois_group(k,c) j)
                   (group_carrier(galois_group(subfield_generated c e,c) I)))
                 (subgroup_generated (unit_group c)
                   (group_invariants
                     (subgroup_generated (galois_group(k,c) j)
                       (group_carrier(galois_group(subfield_generated c e,c)
                                      I)))
                     (unit_group c,\n x. group_zpow (unit_group c) x n)
                     (\f x. f x)),
                  \n x. group_zpow (unit_group c) x n)
                 (group_quotient_action (\f x. f x)) i)
            isomorphic_group
            FST(group_cohomology (galois_group(k,subfield_generated c e) j)
                 (unit_group(subfield_generated c e),
                  \n x. group_zpow (unit_group(subfield_generated c e)) x n)
                 (\f x. f x) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_LEVEL_COHOMOLOGY_UNIT_GROUP_MAP) THEN
  ASM_MESON_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM;
                GROUP_ISOMORPHISM_IMP_ISOMORPHIC; ISOMORPHIC_GROUP_SYM]);;

let GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2 = prove
 (`!(j:A->B) k c e.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> module_monomorphism integer_ring
             (group_cohomology
               (quotient_group (galois_group(k,c) j)
                 (group_carrier(galois_group(subfield_generated c e,c) I)))
               (subgroup_generated (unit_group c)
                 (group_invariants
                   (subgroup_generated (galois_group(k,c) j)
                     (group_carrier(galois_group(subfield_generated c e,c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)),
                \n x. group_zpow (unit_group c) x n)
               (group_quotient_action (\f x. f x)) 2,
              group_continuous_cohomology (galois_group(k,c) j)
               (krull_topology(k,c) j)
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2)
             (group_continuous_inflation (galois_group(k,c) j)
               (krull_topology(k,c) j)
               (group_carrier(galois_group(subfield_generated c e,c) I))
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2) /\
            module_exactness integer_ring
             (group_cohomology
               (quotient_group (galois_group(k,c) j)
                 (group_carrier(galois_group(subfield_generated c e,c) I)))
               (subgroup_generated (unit_group c)
                 (group_invariants
                   (subgroup_generated (galois_group(k,c) j)
                     (group_carrier(galois_group(subfield_generated c e,c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)),
                \n x. group_zpow (unit_group c) x n)
               (group_quotient_action (\f x. f x)) 2,
              group_continuous_cohomology (galois_group(k,c) j)
               (krull_topology(k,c) j)
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2,
              group_continuous_cohomology
               (subgroup_generated (galois_group(k,c) j)
                 (group_carrier(galois_group(subfield_generated c e,c) I)))
               (subtopology (krull_topology(k,c) j)
                 (group_carrier(galois_group(subfield_generated c e,c) I)))
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2)
             (group_continuous_inflation (galois_group(k,c) j)
               (krull_topology(k,c) j)
               (group_carrier(galois_group(subfield_generated c e,c) I))
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2,
              group_continuous_restriction (galois_group(k,c) j)
               (krull_topology(k,c) j)
               (group_carrier(galois_group(subfield_generated c e,c) I))
               (unit_group c,\n x. group_zpow (unit_group c) x n)
               (\f x. f x) 2)`,
  ASM_SMT_TAC[GROUP_CONTINUOUS_INFLATION_RESTRICTION_2; SND; PROFINITE_GALOIS_GROUP;
    GALOIS_IMP_NORMAL_EXTENSION; DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP;
    GALOIS_GROUP_LEVEL_HILBERT_90; GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL]);;

let GALOIS_GROUP_CONTINUOUS_COHOMOLOGY_LEVEL = prove
 (`!r (j:A->B) k c (M:C group#(D->C->C)) (act:(B->B)->C->C) n y.
        galois_extension(k,c) j /\
        discrete_group_module r (galois_group(k,c) j) (krull_topology(k,c) j)
          M act /\
        y IN group_carrier(FST(group_continuous_cohomology
                 (galois_group(k,c) j) (krull_topology(k,c) j) M act n))
        ==> ?e x. e IN finite_galois_subfields(k,c) j /\
                  x IN group_carrier(FST(group_cohomology
                         (quotient_group (galois_group(k,c) j)
                           (group_carrier
                             (galois_group(subfield_generated c e,c) I)))
                         (subgroup_generated (FST M)
                           (group_invariants
                             (subgroup_generated (galois_group(k,c) j)
                               (group_carrier
                                 (galois_group(subfield_generated c e,c) I)))
                             M act),SND M)
                         (group_quotient_action act) n)) /\
                  group_continuous_inflation (galois_group(k,c) j)
                    (krull_topology(k,c) j)
                    (group_carrier(galois_group(subfield_generated c e,c) I))
                    M act n x = y`,
  MATCH_ACCEPT_TAC GALOIS_CONTINUOUS_COHOMOLOGY_FINITE_LEVEL);;

let GALOIS_GROUP_LEVEL_QUOTIENT_NORM = prove
 (`!(j:A->B) k c e y.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
        y IN e /\ ~(y = ring_0 c)
        ==> group_module_norm
              (quotient_group (galois_group(k,c) j)
                (group_carrier(galois_group(subfield_generated c e,c) I)))
              (subgroup_generated (unit_group c)
                (group_invariants
                  (subgroup_generated (galois_group(k,c) j)
                    (group_carrier(galois_group(subfield_generated c e,c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. f x)),
               \n x. group_zpow (unit_group c) x n)
              (group_quotient_action (\f x. f x)) y =
            group_module_norm (galois_group(k,subfield_generated c e) j)
              (unit_group(subfield_generated c e),
               \n x. group_zpow (unit_group(subfield_generated c e)) x n)
              (\f x. f x) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:A->B`; `k:A ring`; `c:B ring`; `e:B->bool`]
    GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_LEVEL_HILBERT_90) THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_LEVEL_MODULE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(c:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(k:A ring,c:B ring) j`;
    `galois_group(k:A ring,subfield_generated (c:B ring) e) j`;
    `group_carrier(galois_group(subfield_generated (c:B ring) e,c) I)`;
    `c:B ring`; `e:B->bool`; `0`]
   GALOIS_QUOTIENT_COHOMOLOGY_UNIT_GROUP_MAP) THEN
  ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FIXED_FIELD_GALOIS_GROUP;
               IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:((B->B)->bool)->B->B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:A ring,subfield_generated (c:B ring) e) j`;
    `(unit_group(subfield_generated (c:B ring) e),
      \n x. group_zpow (unit_group(subfield_generated c e)) x n)`;
    `\f x. (f:B->B) x`;
    `quotient_group (galois_group(k:A ring,c:B ring) j)
      (group_carrier(galois_group(subfield_generated c e,c) I))`;
    `(subgroup_generated (unit_group c)
       (group_invariants
         (subgroup_generated (galois_group(k:A ring,c:B ring) j)
           (group_carrier(galois_group(subfield_generated c e,c) I)))
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)),
      \n x. group_zpow (unit_group c) x n)`;
    `group_quotient_action (\f x. (f:B->B) x)`;
    `q:((B->B)->bool)->B->B`; `\x:B. x`; `y:B`]
   GROUP_MODULE_NORM_COMPATIBLE) THEN
  ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; UNIT_GROUP; IN_ELIM_THM;
               FIELD_UNIT; FIELD_SUBFIELD_GENERATED;
               CARRIER_SUBFIELD_GENERATED_SUBFIELD;
               CONJUNCT2 SUBFIELD_GENERATED] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let GALOIS_GROUP_LEVEL_INTER_NORM = prove
 (`!(j:A->B) k c e s y.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
        s SUBSET ring_carrier c /\
        ring_carrier(subfield_generated (c:B ring)
                ((e:B->bool) UNION (s:B->bool))) IN
            finite_galois_subfields(
                (subfield_generated (c:B ring) (e:B->bool)),c) I /\
        y IN ring_carrier(subfield_generated (c:B ring)
                ((e:B->bool) UNION (s:B->bool))) /\ ~(y = ring_0 c)
        ==> y IN group_carrier(subgroup_generated (unit_group c)
                (group_invariants (subgroup_generated
                       (galois_group(k:A ring,c:B ring) (j:A->B))
                       (group_carrier(galois_group(subfield_generated
                                    (c:B ring) (e:B->bool),c) I) INTER
                        group_carrier(galois_group(subfield_generated
                                    (c:B ring) (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (unit_group
                       (c:B ring),\n x. group_zpow (unit_group c) x n)
                 (\f x. (f:B->B) x))) /\
            group_module_norm (quotient_group (subgroup_generated
                          (galois_group(k:A ring,c:B ring) (j:A->B))
                          (group_carrier(galois_group(subfield_generated
                                       (c:B ring) (e:B->bool),c) I)))
                    (group_carrier(galois_group(subfield_generated
                                 (c:B ring) (e:B->bool),c) I) INTER
                     group_carrier(galois_group(subfield_generated
                                 (c:B ring) (IMAGE (j:A->B)
                                       (ring_carrier (k:A ring)) UNION
                                       (s:B->bool)),c) I))) ((
                          subgroup_generated (unit_group c) (
                                group_invariants (subgroup_generated
                                      (galois_group(k:A ring,c:B ring)
                                       (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)
                                          INTER group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (unit_group
                                      (c:B ring),\n x. group_zpow
                                      (unit_group c) x n)
                                (\f x. (f:B->B) x))),\n x. group_zpow
                    (unit_group (c:B ring)) x n)
              (group_quotient_action (\f x. (f:B->B) x)) y =
            group_module_norm (galois_group((subfield_generated (c:B ring)
                                (e:B->bool)),(subfield_generated
                                (c:B ring) ((e:B->bool) UNION (s:B->bool))))
                    I)
              (unit_group(subfield_generated (c:B ring)
                     ((e:B->bool) UNION (s:B->bool))),\n x. group_zpow
               (unit_group(subfield_generated (c:B ring)
                      ((e:B->bool) UNION (s:B->bool)))) x n)
              (\f x. f x) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:B->bool) IN finite_galois_subfields(k:A ring,c:B ring) j`)) THEN
  SUBGOAL_THEN `field_extension(k:A ring,c:B ring) j /\ field(c:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBFIELD_OF_IMP_SUBSET o check (fun th ->
    concl th = `(e:B->bool) subfield_of c`)) THEN
  ASM_SIMP_TAC[GALOIS_GROUP_INTER_SUBFIELD_GENERATED_UNION] THEN
  MP_TAC(SPEC_ALL KRULL_TOPOLOGY_INTERMEDIATE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `ring_carrier(subfield_generated (c:B ring) (e:B->bool)) = e /\
    ring_carrier(subfield_generated c (e UNION s)) subfield_of c /\
    e SUBSET ring_carrier(subfield_generated c (e UNION s)) /\
    subfield_generated c (ring_carrier(subfield_generated c (e UNION s))) =
    subfield_generated c (e UNION s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBFIELD_GENERATED_SUBFIELD; SUBFIELD_SUBFIELD_GENERATED;
      SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; SUBFIELD_GENERATED_SUBSET_CARRIER_SUBSET];
    ALL_TAC] THEN
  ABBREV_TAC `ke = subfield_generated (c:B ring) (e:B->bool)` THEN
  ABBREV_TAC `fl = subfield_generated (c:B ring) (e UNION s)` THEN
  ABBREV_TAC `v = group_carrier(galois_group(fl:B ring,c) I)` THEN
  SUBGOAL_THEN
   `(v:(B->B)->bool) subgroup_of galois_group(k:A ring,c:B ring) (j:A->B) /\
    v subgroup_of galois_group(ke,c) I`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_INTERMEDIATE_SUBGROUP; IMAGE_I];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_invariants (subgroup_generated (galois_group(k:A ring,c:B ring) j) v)
      (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:B->B) x) =
    group_invariants (subgroup_generated (galois_group(ke,c) I) v)
      (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. (f:B->B) x)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_invariants; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_LEVEL_HILBERT_90) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`I:B->B`; `ke:B ring`; `c:B ring`;
                 `ring_carrier(fl:B ring)`; `y:B`]
    GALOIS_GROUP_LEVEL_QUOTIENT_NORM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[]) THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] SUBGROUP_GENERATED_SUBSET_CARRIER) THEN
  REWRITE_TAC[IN_INTER; group_invariants; IN_ELIM_THM; UNIT_GROUP] THEN
  ASM_SMT_TAC[FIELD_UNIT; CARRIER_SUBGROUP_GENERATED_SUBGROUP; IN_GALOIS_GROUP;
    I_THM; SUBFIELD_OF_IMP_SUBSET]);;

let GALOIS_GROUP_LEVEL_INTER_NORMS = prove
 (`!(j:A->B) k c e s.
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
        s SUBSET ring_carrier c /\
        ring_carrier(subfield_generated (c:B ring)
                ((e:B->bool) UNION (s:B->bool))) IN
            finite_galois_subfields(
                (subfield_generated (c:B ring) (e:B->bool)),c) I /\
        (!m. m IN group_invariants
         (galois_group(k:A ring,c:B ring) (j:A->B))
         (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
         (\f x. (f:B->B) x)
             ==> ?y. y IN ring_carrier(subfield_generated (c:B ring)
                     ((e:B->bool) UNION (s:B->bool))) /\ ~(y = ring_0 c)
               /\
                     group_module_norm (galois_group((subfield_generated
                                         (c:B ring) (e:B->bool)),(
                                         subfield_generated (c:B ring)
                                         ((e:B->bool) UNION (s:B->bool))))
                             I)
                       (unit_group(subfield_generated (c:B ring)
                              ((e:B->bool) UNION (s:B->bool))),\n x.
                        group_zpow (unit_group(subfield_generated
                                    (c:B ring)
                                    ((e:B->bool) UNION (s:B->bool)))) x n)
                       (\f x. f x) y = m)
        ==> !m. m IN group_invariants
          (galois_group(k:A ring,c:B ring) (j:A->B))
          (unit_group (c:B ring),\n x. group_zpow (unit_group c) x n)
          (\f x. (f:B->B) x)
                ==> m IN group_image ((subgroup_generated (unit_group c)
                              (group_invariants (subgroup_generated
                                     (galois_group(k:A ring,c:B ring)
                                      (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)
                                          INTER group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (unit_group
                                     (c:B ring),\n x. group_zpow
                                     (unit_group c) x n)
                               (\f x. (f:B->B) x))),(subgroup_generated
                              (unit_group c) (group_invariants (
                                          subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)
                                          INTER group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (unit_group
                                          (c:B ring),\n x. group_zpow
                                          (unit_group c) x n)
                                    (\f x. (f:B->B) x))))
                          (group_module_norm (quotient_group (
                                       subgroup_generated (
                                          galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)))
                                 (group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (e:B->bool),c) I) INTER
                                  group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (
                                 (subgroup_generated (unit_group c)
                                  (group_invariants (subgroup_generated
                                         (galois_group(k:A ring,c:B ring)
                                          (j:A->B)) (group_carrier(
                                          galois_group(subfield_generated
                                          (c:B ring) (e:B->bool),c) I)
                                          INTER group_carrier(galois_group(
                                          subfield_generated (c:B ring)
                                          (IMAGE (j:A->B)
                                          (ring_carrier (k:A ring)) UNION
                                          (s:B->bool)),c) I))) (unit_group
                                         (c:B ring),\n x. group_zpow
                                         (unit_group c) x n)
                                   (\f x. (f:B->B) x))),\n x. group_zpow
                                 (unit_group (c:B ring)) x n)
                           (group_quotient_action (\f x. (f:B->B) x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:B`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN EXISTS_TAC `y:B` THEN
  ASM_SIMP_TAC[GALOIS_GROUP_LEVEL_INTER_NORM]);;

let GALOIS_GROUP_LEVEL_CARRY_NONTRIVIAL = prove
 (`!(j:B->C) k c e s w.
     galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j /\
     s IN group_carrier
            (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
               (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                           c) I))) /\
     subgroup_generated
       (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
          (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)))
       {s} =
     quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
       (group_carrier(galois_group(subfield_generated c (e:C->bool),c) I)) /\
     w IN ring_carrier k /\ ~(w = ring_0 k) /\
     (!y. y IN e /\ ~(y = ring_0 c)
          ==> ~(group_module_norm (galois_group(k,subfield_generated c e) j)
                  (unit_group(subfield_generated c e),
                   \n x. group_zpow (unit_group(subfield_generated c e)) x n)
                  (\f x. f x) y = j w))
     ==> ~(group_carry_cocycle
             (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
                (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                            c) I)))
             (subgroup_generated (unit_group (c:C ring))
                (group_invariants
                  (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
                    (group_carrier(galois_group(subfield_generated c
                                                  (e:C->bool),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. (f:C->C) x)),
              \n x. group_zpow (unit_group c) x n) s (j w) IN
           group_coboundaries
             (quotient_group (galois_group(k:B ring,c:C ring) (j:B->C))
                (group_carrier(galois_group(subfield_generated c (e:C->bool),
                                            c) I)))
             (subgroup_generated (unit_group (c:C ring))
                (group_invariants
                  (subgroup_generated (galois_group(k:B ring,c) (j:B->C))
                    (group_carrier(galois_group(subfield_generated c
                                                  (e:C->bool),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. (f:C->C) x)),
              \n x. group_zpow (unit_group c) x n)
             (group_quotient_action (\f x. f x)) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`]
    GALOIS_GROUP_LEVEL_MODULE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mod") STRIP_ASSUME_TAC)) THEN
  USE_THEN "mod" (MP_TAC o SPECL [`s:(C->C)->bool`; `(j:B->C) w`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_CARRY_COCYCLE_COBOUNDARY_EQ)) THEN
  ASM_REWRITE_TAC[IN_IMAGE; IN_DELETE] THEN ANTS_TAC THENL
   [EXISTS_TAC `w:B` THEN ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[group_image; IN_IMAGE; IN_DELETE; NOT_EXISTS_THM] THEN
  X_GEN_TAC `y:C` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`; `y:C`]
    GALOIS_GROUP_LEVEL_QUOTIENT_NORM) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The p-adic levels. For L finite Galois over k, |H^2(Gal(L/k),L^x)| <=     *)
(* [L:k] (PADIC_GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_LE, by                  *)
(* GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_SOLVABLE of                          *)
(* FLT/localfield_brauer.ml and                                              *)
(* PADIC_FINITE_EXTENSION_GALOIS_GROUP_SOLVABLE of                           *)
(* FLT/localfield_solvable.ml), and so at every level                        *)
(* (PADIC_GALOIS_LEVEL_COHOMOLOGY_2_CARD_LE). The level k(mu_n), for n       *)
(* nonzero and prime to q, is a finite Galois level with G_K/U cyclic and    *)
(* H^2 of order [k(mu_n):k] (PADIC_ROOTS_OF_UNITY_LEVEL). For the levels     *)
(* L_N: inflation is a monomorphism from a cyclic group of order [L_N:k]     *)
(* (PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER), the images B_N increase with N under *)
(* divisibility (PADIC_ROOTS_OF_UNITY_LEVEL_NEST), and B_N is a finite       *)
(* cyclic subgroup of Br of order [L_N:k]                                    *)
(* (PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER_IMAGE).                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_LE = prove
 (`!q (k:B ring) (l:C ring) h j.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        finite_extension(k,l) j /\ galois_extension(k,l) j
        ==> FINITE(group_carrier(FST(group_cohomology (galois_group(k,l) j)
                     (unit_group l,\n x. group_zpow (unit_group l) x n)
                     (\f x. f x) 2))) /\
            CARD(group_carrier(FST(group_cohomology (galois_group(k,l) j)
                     (unit_group l,\n x. group_zpow (unit_group l) x n)
                     (\f x. f x) 2))) <=
            CARD(group_carrier(galois_group(k,l) j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `l:C ring`;
    `h:padic_number->B`; `j:B->C`;
    `subring_generated (k:B ring)
       {x | integral_element (padic_integer_ring q,k)
             (h o padic_integer_inclusion q) x}`]
    PADIC_FINITE_GALOIS_COMPLETE_DVR) THEN
  ASM_SMT_TAC[GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_SOLVABLE;
    PADIC_FINITE_EXTENSION_GALOIS_GROUP_SOLVABLE; GALOIS_IMP_NORMAL_EXTENSION]);;

let PADIC_GALOIS_LEVEL_COHOMOLOGY_2_CARD_LE = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) e.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        galois_extension(k,c) j /\ e IN finite_galois_subfields(k,c) j
        ==> FINITE(group_carrier(FST(group_cohomology (quotient_group
                                  (galois_group(k,c) j) (group_carrier(
                                          galois_group(subfield_generated
                                          c e,c) I))) (subgroup_generated
                                  (unit_group c) (group_invariants
                                        (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          subfield_generated c e,c) I)))
                                        (unit_group c,\n x. group_zpow
                                         (unit_group c) x n) (\f x. f x)),
                                  \n x. group_zpow (unit_group c) x n)
                            (group_quotient_action (\f x. f x)) 2))) /\
            CARD(group_carrier(FST(group_cohomology (quotient_group
                                   (galois_group(k,c) j) (group_carrier(
                                          galois_group(subfield_generated
                                          c e,c) I))) (subgroup_generated
                                   (unit_group c) (group_invariants
                                         (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          subfield_generated c e,c) I)))
                                         (unit_group c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                     , \n x. group_zpow (unit_group c) x n)
                             (group_quotient_action (\f x. f x)) 2))) <=
            extension_degree(k,subfield_generated c e) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `e:C->bool`; `2`]
    GALOIS_GROUP_LEVEL_QUOTIENT_COHOMOLOGY_UNIT_GROUP) THEN
  ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS; PADIC_GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_LE;
    GALOIS_EXTENSION_EQ_CARD; ISOMORPHIC_GROUP_FINITENESS; ISOMORPHIC_GROUP_ORDER]);;

let PADIC_ROOTS_OF_UNITY_LEVEL = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) n.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\ ~(q divides n) /\ ~(n = 0)
        ==> ring_carrier(subfield_generated c (IMAGE j (ring_carrier k)
                      UNION {x | x IN ring_carrier c /\ ring_pow c x n =
                            ring_1 c})) IN finite_galois_subfields(k,c) j
          /\
            subfield_generated c (ring_carrier(subfield_generated c
                          (IMAGE j (ring_carrier k) UNION {x | x IN
                                 ring_carrier c /\ ring_pow c x n = ring_1
                                 c}))) = (subfield_generated c (IMAGE j
                          (ring_carrier k) UNION {x | x IN ring_carrier c
                                /\ ring_pow c x n = ring_1 c})) /\
            group_carrier(FST(group_cohomology (quotient_group
                                (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x n = ring_1 c}))
                                            ,c) I))) (subgroup_generated
                                (unit_group c) (group_invariants
                                      (subgroup_generated
                                       (galois_group(k,c) j) (
                                            group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                      (\f x. f x)), \n x. group_zpow
                                (unit_group c) x n)
                          (group_quotient_action (\f x. f x)) 2)) HAS_SIZE
              extension_degree(k,(subfield_generated c (IMAGE j
                                (ring_carrier k) UNION {x | x IN
                                      ring_carrier c /\ ring_pow c x n =
                                      ring_1 c}))) j /\
            cyclic_group(quotient_group (galois_group(k,c) j)
                          (group_carrier(galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x n = ring_1 c}))
                                         ,c) I)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `kn = (subfield_generated (c:C ring) (IMAGE (j:B->C)
                (ring_carrier (k:B ring)) UNION
                {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c}))`
    THEN
  SUBGOAL_THEN
   `ring_carrier(kn:C ring) IN finite_galois_subfields(k:B ring,c) j /\
    subfield_generated c (ring_carrier kn) = kn`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS;
      GALOIS_IMP_FIELD_EXTENSION; PADIC_FINITE_EXTENSION_CHAR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(kn:C ring)`;
                 `2`] GALOIS_GROUP_LEVEL_QUOTIENT_COHOMOLOGY_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:padic_number->B`; `j:B->C`; `n:num`; `kn:C ring`]
    PADIC_ROOTS_OF_UNITY_GROUP_COHOMOLOGY_2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(
          (fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th])
          o
      check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                           "isomorphic_group" with Failure _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(kn:C ring)`]
    GALOIS_GROUP_LEVEL_QUOTIENT_ISOMORPHIC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_CYCLICITY th]) THEN
  SUBGOAL_THEN
   `?M. maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring q,k:B ring)
                 ((h:padic_number->B) o
                  padic_integer_inclusion q) x}) M`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PADIC_FINITE_EXTENSION_COMPLETE_DVR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:padic_number->B`; `j:B->C`; `M:B->bool`; `n:num`]
    PADIC_ROOTS_OF_UNITY_FROBENIUS_GENERATOR) THEN
  ASM_SMT_TAC[cyclic_group]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) N.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\ 0 < N
        ==> ring_carrier(subfield_generated c (IMAGE j (ring_carrier k)
                      UNION {x | x IN ring_carrier c /\ ring_pow c x
                            (q EXP N - 1) = ring_1 c})) IN
          finite_galois_subfields(k,c) j /\
            cyclic_group(FST(group_cohomology (quotient_group
                                (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                subgroup_generated (unit_group c)
                                (group_invariants (subgroup_generated
                                       (galois_group(k,c) j) (
                                            group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                       c,\n x. group_zpow (unit_group c) x
                                       n) (\f x. f x)), \n x. group_zpow
                                (unit_group c) x n)
                          (group_quotient_action (\f x. f x)) 2)) /\
            group_carrier(FST(group_cohomology (quotient_group
                                (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                subgroup_generated (unit_group c)
                                (group_invariants (subgroup_generated
                                       (galois_group(k,c) j) (
                                            group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                       c,\n x. group_zpow (unit_group c) x
                                       n) (\f x. f x)), \n x. group_zpow
                                (unit_group c) x n)
                          (group_quotient_action (\f x. f x)) 2)) HAS_SIZE
              extension_degree(k,(subfield_generated c (IMAGE j
                                (ring_carrier k) UNION {x | x IN
                                      ring_carrier c /\ ring_pow c x
                                      (q EXP N - 1) = ring_1 c}))) j /\
            group_monomorphism
             (FST(group_cohomology (quotient_group (galois_group(k,c) j)
                        (group_carrier(galois_group((subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                        subgroup_generated (unit_group c) (
                              group_invariants (subgroup_generated
                                    (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                    c,\n x. group_zpow (unit_group c) x n)
                              (\f x. f x)), \n x. group_zpow
                        (unit_group c) x n)
                  (group_quotient_action (\f x. f x)) 2),
              FST(group_continuous_cohomology (galois_group(k,c) j)
                  (krull_topology(k,c) j)
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. f x) 2))
             (group_continuous_inflation (galois_group(k,c) j)
              (krull_topology(k,c) j) (group_carrier(galois_group(
                                (subfield_generated c (IMAGE j
                                       (ring_carrier k) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I))
              (unit_group c,\n x. group_zpow (unit_group c) x n)
              (\f x. f x) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `N:num`] PRIME_NOT_DIVIDES_EXP_SUB_1) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < N ==> ~(N = 0)`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:padic_number->B`; `j:B->C`;
                 `q EXP N - 1`] PADIC_ROOTS_OF_UNITY_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kn = (subfield_generated (c:C ring) (IMAGE (j:B->C)
                (ring_carrier (k:B ring)) UNION {x | x IN ring_carrier c
                      /\ ring_pow c x (q EXP N - 1) = ring_1 c}))` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; `ring_carrier(kn:C ring)`;
                 `2`] GALOIS_GROUP_LEVEL_QUOTIENT_COHOMOLOGY_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:padic_number->B`; `j:B->C`; `q EXP N - 1`; `kn:C ring`]
    PADIC_ROOTS_OF_UNITY_GROUP_COHOMOLOGY_2) THEN
  ASM_SMT_TAC[ISOMORPHIC_GROUP_CYCLICITY; GALOIS_GROUP_LEVEL_INFLATION_RESTRICTION_2;
    MODULE_MONOMORPHISM_INJECTIVE; group_monomorphism;
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_NEST = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) N N2.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\ 0 < N /\ 0 < N2 /\ N divides N2
        ==> IMAGE (group_continuous_inflation (galois_group(k,c) j)
                (krull_topology(k,c) j) (group_carrier(galois_group(
                                  (subfield_generated c (IMAGE j
                                         (ring_carrier k) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))
                (unit_group c,\n x. group_zpow (unit_group c) x n)
                (\f x. f x) 2) (group_carrier(FST(group_cohomology
                            (quotient_group (galois_group(k,c) j)
                             (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                  subgroup_generated (unit_group c)
                                  (group_invariants (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                         c,\n x. group_zpow (unit_group c)
                                         x n) (\f x. f x)), \n x.
                                  group_zpow (unit_group c) x n)
                            (group_quotient_action (\f x. f x)) 2)))
          SUBSET
            IMAGE (group_continuous_inflation (galois_group(k,c) j)
                   (krull_topology(k,c) j) (group_carrier(galois_group(
                                     (subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N2 - 1) =
                                          ring_1 c})),c) I))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x) 2) (group_carrier(FST(group_cohomology
                                (quotient_group (galois_group(k,c) j)
                                 (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N2 - 1) =
                                          ring_1 c})),c) I))) (
                                      subgroup_generated (unit_group c)
                                      (group_invariants (
                                          subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N2 - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                        , \n x. group_zpow (unit_group c)
                                      x n)
                                (group_quotient_action (\f x. f x)) 2)))`,
  let u1 =
   `group_carrier(galois_group(subfield_generated (c:C ring)
      (IMAGE (j:B->C) (ring_carrier k) UNION
       {x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) = ring_1 c}),
     c) I)`
  and u2 =
   `group_carrier(galois_group(subfield_generated (c:C ring)
      (IMAGE (j:B->C) (ring_carrier k) UNION
       {x | x IN ring_carrier c /\ ring_pow c x (q EXP N2 - 1) = ring_1 c}),
     c) I)` in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun n ->
    MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`; `h:padic_number->B`;
                   `j:B->C`; n] PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL) o CONJUNCT1) THEN
    ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2))
   [`N:num`; `N2:num`] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `z:((num->(C->C)->bool)->C)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
    `krull_topology(k:B ring,c:C ring) (j:B->C)`;
    `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
    `\f x. (f:C->C) x`; u1; u2; `2`; `z:((num->(C->C)->bool)->C)->bool`]
    GROUP_CONTINUOUS_INFLATION_TRANSITION) THEN
  ASM_SIMP_TAC[PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
    DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; GALOIS_GROUP_ANTIMONO; IMAGE_I;
    PADIC_ROOTS_OF_UNITY_SUBFIELD_MONO] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(k:B ring,c:C ring) (j:B->C)`;
    `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x n)`;
    `\f x. (f:C->C) x`; u1; u2; `2`]
    (REWRITE_RULE[GROUP_COHOMOLOGY_CLASS_ALT; module_on]
      GROUP_INFLATION_TRANSITION)) THEN
  ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; GALOIS_GROUP_ANTIMONO; IMAGE_I;
    PADIC_ROOTS_OF_UNITY_SUBFIELD_MONO] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER_IMAGE = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) N.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\ 0 < N
        ==> IMAGE (group_continuous_inflation (galois_group(k,c) j)
                (krull_topology(k,c) j) (group_carrier(galois_group(
                                  (subfield_generated c (IMAGE j
                                         (ring_carrier k) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))
                (unit_group c,\n x. group_zpow (unit_group c) x n)
                (\f x. f x) 2) (group_carrier(FST(group_cohomology
                            (quotient_group (galois_group(k,c) j)
                             (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                  subgroup_generated (unit_group c)
                                  (group_invariants (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                         c,\n x. group_zpow (unit_group c)
                                         x n) (\f x. f x)), \n x.
                                  group_zpow (unit_group c) x n)
                            (group_quotient_action (\f x. f x)) 2)))
          subgroup_of
              FST(group_continuous_cohomology (galois_group(k,c) j)
                  (krull_topology(k,c) j)
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. f x) 2) /\
            FINITE(IMAGE (group_continuous_inflation (galois_group(k,c) j)
                         (krull_topology(k,c) j) (group_carrier(
                                     galois_group((subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (unit_group
                               c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2) (group_carrier(FST(
                                     group_cohomology (quotient_group
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n)
                                     (group_quotient_action (\f x. f x)) 2))))
              /\
            CARD(IMAGE (group_continuous_inflation (galois_group(k,c) j)
                       (krull_topology(k,c) j) (group_carrier(galois_group(
                                         (subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))
                       (unit_group c,\n x. group_zpow (unit_group c) x n)
                       (\f x. f x) 2) (group_carrier(FST(group_cohomology
                                   (quotient_group (galois_group(k,c) j)
                                    (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                         subgroup_generated (unit_group c)
                                         (group_invariants (
                                          subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                           , \n x. group_zpow
                                         (unit_group c) x n)
                                   (group_quotient_action (\f x. f x)) 2))))
              =
            extension_degree(k,(subfield_generated c (IMAGE j
                                (ring_carrier k) UNION {x | x IN
                                      ring_carrier c /\ ring_pow c x
                                      (q EXP N - 1) = ring_1 c}))) j /\
            cyclic_group(subgroup_generated
              (FST(group_continuous_cohomology (galois_group(k,c) j)
                   (krull_topology(k,c) j)
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x) 2))
              (IMAGE (group_continuous_inflation (galois_group(k,c) j)
                     (krull_topology(k,c) j) (group_carrier(galois_group(
                                       (subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))
                     (unit_group c,\n x. group_zpow (unit_group c) x n)
                     (\f x. f x) 2) (group_carrier(FST(group_cohomology
                                 (quotient_group (galois_group(k,c) j)
                                  (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                       subgroup_generated (unit_group c)
                                       (group_invariants (
                                          subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                         , \n x. group_zpow (unit_group c)
                                       x n)
                                 (group_quotient_action (\f x. f x)) 2))))
                  )`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GROUP_MONOMORPHISM_CYCLIC_IMAGE THEN
  ASM_SIMP_TAC[PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER]);;

(* ------------------------------------------------------------------------- *)
(* Splitting by unramified levels. If [L_e:k] <= [k(mu_n):k] and every       *)
(* G_K-invariant of c^x is a norm from the compositum, the inflation images  *)
(* of the two levels are equal (PADIC_GALOIS_INFLATION_2_UNRAMIFIED_EQ), so  *)
(* every class of Br comes from some L_N once these norms are available      *)
(* (PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_SPLIT, with field norms  *)
(* PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_FROM_NORMS). The norms:   *)
(* when [k(mu_n):k] divides [L_e:k], [L_e(mu_n):L_e] divides the             *)
(* ramification index of L_e over k                                          *)
(* (PADIC_ROOTS_OF_UNITY_COMPOSITUM_DEGREE), integral units of a p-adic      *)
(* field are norms from k(mu_n) (PADIC_ROOTS_OF_UNITY_UNITS_NORMS, from the  *)
(* unramified unit cohomology of FLT/localfield_unitcoh.ml), and so every    *)
(* element of j(k^x) is a norm from L_e(mu_n) to L_e                         *)
(* (PADIC_ROOTS_OF_UNITY_COMPOSITUM_NORMS). Hence                            *)
(* PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED.                          *)
(* ------------------------------------------------------------------------- *)

let PADIC_GALOIS_INFLATION_2_UNRAMIFIED_EQ = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) e n.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        e IN finite_galois_subfields(k,c) j /\ ~(q divides n) /\ ~(n = 0) /\
        extension_degree(k,subfield_generated c e) j <=
        extension_degree(k,(subfield_generated c (IMAGE j (ring_carrier k)
                            UNION {x | x IN ring_carrier c /\ ring_pow c x
                                  n = ring_1 c}))) j /\
        (!m. m IN group_invariants (galois_group(k,c) j)
         (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
             ==> m IN group_image ((subgroup_generated (unit_group c)
                           (group_invariants (subgroup_generated
                                  (galois_group(k,c) j) (group_carrier(
                                          galois_group(subfield_generated
                                          c e,c) I) INTER group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x n = ring_1 c}))
                                            ,c) I))) (unit_group c,\n x.
                                  group_zpow (unit_group c) x n)
                            (\f x. f x))),(subgroup_generated
                           (unit_group c) (group_invariants (
                                       subgroup_generated
                                       (galois_group(k,c) j) (
                                            group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                          INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                       group_zpow (unit_group c) x n)
                                 (\f x. f x))))
                       (group_module_norm (quotient_group (
                                    subgroup_generated
                                    (galois_group(k,c) j) (group_carrier(
                                          galois_group(subfield_generated
                                          c e,c) I))) (group_carrier(
                                          galois_group(subfield_generated
                                          c e,c) I) INTER group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x n = ring_1 c}))
                                            ,c) I))) ((subgroup_generated
                                    (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                          INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. f x))),\n x. group_zpow
                              (unit_group c) x n)
                        (group_quotient_action (\f x. f x))))
        ==> IMAGE (group_continuous_inflation (galois_group(k,c) j)
                (krull_topology(k,c) j)
                (group_carrier(galois_group(subfield_generated c e,c) I))
                (unit_group c,\n x. group_zpow (unit_group c) x n)
                (\f x. f x) 2) (group_carrier(FST(group_cohomology
                            (quotient_group (galois_group(k,c) j)
                             (group_carrier(
                                    galois_group(subfield_generated c e,c)
                                    I))) (subgroup_generated
                                  (unit_group c) (group_invariants
                                        (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          subfield_generated c e,c) I)))
                                        (unit_group c,\n x. group_zpow
                                         (unit_group c) x n) (\f x. f x)),
                                  \n x. group_zpow (unit_group c) x n)
                            (group_quotient_action (\f x. f x)) 2))) =
            IMAGE (group_continuous_inflation (galois_group(k,c) j)
                   (krull_topology(k,c) j) (group_carrier(galois_group(
                                     (subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                               I))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x) 2) (group_carrier(FST(group_cohomology
                                (quotient_group (galois_group(k,c) j)
                                 (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                        I))) (subgroup_generated
                                      (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. f x)), \n x. group_zpow
                                      (unit_group c) x n)
                                (group_quotient_action (\f x. f x)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PADIC_ROOTS_OF_UNITY_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `kn = (subfield_generated (c:C ring) (IMAGE (j:B->C)
                (ring_carrier (k:B ring)) UNION
                {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c}))`
    THEN STRIP_TAC THEN
  MAP_EVERY (fun t ->
    MAP_EVERY (fun th ->
      MP_TAC(ISPECL [`j:B->C`; `k:B ring`; `c:C ring`; t] th))
     [GALOIS_GROUP_LEVEL_HILBERT_90;
      GALOIS_GROUP_RESTRICTION_FINITE_GALOIS_KRULL] THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2))
   [`e:C->bool`; `ring_carrier(kn:C ring)`] THEN
  ASM_SMT_TAC[CYCLIC_QUOTIENT_SUBGROUP_INTER; NORMAL_SUBGROUP_IMP_SUBGROUP; cyclic_group;
    GROUP_CONTINUOUS_INFLATION_2_CYCLIC_EQ; PROFINITE_GALOIS_GROUP; GALOIS_IMP_NORMAL_EXTENSION;
    DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP; HAS_SIZE; PADIC_GALOIS_LEVEL_COHOMOLOGY_2_CARD_LE]);;

let PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_SPLIT = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C).
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        (!e n. e IN finite_galois_subfields(k,c) j /\ ~(q divides n) /\
               ~(n = 0) /\
               extension_degree(k,(subfield_generated c (IMAGE j
                                   (ring_carrier k) UNION {x | x IN
                                         ring_carrier c /\ ring_pow c x n
                                         = ring_1 c}))) j divides
               extension_degree(k,subfield_generated c e) j
               ==> !m. m IN group_invariants (galois_group(k,c) j)
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                 (\f x. f x)
                       ==> m IN group_image ((subgroup_generated
                                     (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                          INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. f x))),(
                                     subgroup_generated (unit_group c)
                                     (group_invariants (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                          INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                      (\f x. f x))))
                                 (group_module_norm (quotient_group
                                        (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          subfield_generated c e,c) I)))
                                        (group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                         INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) ((subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          subfield_generated c e,c) I)
                                          INTER group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c})),c)
                                          I))) (unit_group c,\n x.
                                          group_zpow (unit_group c) x n)
                                          (\f x. f x))),\n x. group_zpow
                                        (unit_group c) x n)
                                  (group_quotient_action (\f x. f x))))
        ==> !y. y IN group_carrier(FST(group_continuous_cohomology
                       (galois_group(k,c) j) (krull_topology(k,c) j)
                         (unit_group c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2))
                ==> ?N. 0 < N /\
                        y IN IMAGE (group_continuous_inflation
                                (galois_group(k,c) j)
                                (krull_topology(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (unit_group
                                      c,\n x. group_zpow (unit_group c) x
                                      n) (\f x. f x) 2) (group_carrier(
                                      FST(group_cohomology (quotient_group
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n) (
                                          group_quotient_action
                                          (\f x. f x)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `y:((num->C->C)->C)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `j:B->C`; `k:B ring`; `c:C ring`;
                 `(unit_group (c:C ring),\n x. group_zpow (unit_group c) x
                   n)`; `(\f x. (f:C->C) x)`; `2`;
                   `y:((num->C->C)->C)->bool`]
    GALOIS_GROUP_CONTINUOUS_COHOMOLOGY_LEVEL) THEN
  ASM_REWRITE_TAC[DISCRETE_GROUP_MODULE_GALOIS_UNIT_GROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:C->bool`
    (X_CHOOSE_THEN `x:((num->(C->C)->bool)->C)->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `?M. maximal_ideal
         (subring_generated k
           {x | integral_element (padic_integer_ring q,k:B ring)
                 ((h:padic_number->B) o
                  padic_integer_inclusion q) x}) M`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PADIC_FINITE_EXTENSION_COMPLETE_DVR];
    ALL_TAC] THEN
  SUBGOAL_THEN `0 <
    extension_degree(k:B ring,subfield_generated (c:C ring) (e:C->bool))
    (j:B->C)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_FINITE_GALOIS_SUBFIELDS; EXTENSION_DEGREE_EQ_0; finite_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:padic_number->B`; `j:B->C`;
                 `M:B->bool`; `extension_degree(k:B
                         ring,subfield_generated (c:C ring) (e:C->bool))
                   (j:B->C)`]
    PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`q:num`; `N:num`] PRIME_NOT_DIVIDES_EXP_SUB_1) THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < N ==> ~(N = 0)`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:padic_number->B`; `j:B->C`; `e:C->bool`; `q EXP N - 1`]
    PADIC_GALOIS_INFLATION_2_UNRAMIFIED_EQ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LE_REFL; DIVIDES_REFL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SMT_TAC[FUN_IN_IMAGE]);;

let PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_FROM_NORMS = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C).
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        (!e n. e IN finite_galois_subfields(k,c) j /\ ~(q divides n) /\
               ~(n = 0) /\
               extension_degree(k,(subfield_generated c (IMAGE j
                                   (ring_carrier k) UNION {x | x IN
                                         ring_carrier c /\ ring_pow c x n
                                         = ring_1 c}))) j divides
               extension_degree(k,subfield_generated c e) j
               ==> !m. m IN group_invariants (galois_group(k,c) j)
                 (unit_group c,\n x. group_zpow (unit_group c) x n)
                 (\f x. f x)
                       ==> ?y. y IN ring_carrier(subfield_generated c
                               (e UNION {x | x IN ring_carrier c /\
                                      ring_pow c x n = ring_1 c})) /\
                         ~(y = ring_0 c) /\
                               group_module_norm
                                 (galois_group(subfield_generated c
                                        e,(subfield_generated c
                                          (e UNION {x | x IN ring_carrier
                                          c /\ ring_pow c x n = ring_1 c})))
                                  I)
                                 (unit_group(subfield_generated c
                                        (e UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x n = ring_1 c})),
                                  \i x. group_zpow (unit_group(
                                          subfield_generated c (e UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c}))) x
                                    i)
                                 (\f x. f x) y = m)
        ==> !y. y IN group_carrier(FST(group_continuous_cohomology
                       (galois_group(k,c) j) (krull_topology(k,c) j)
                         (unit_group c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2))
                ==> ?N. 0 < N /\
                        y IN IMAGE (group_continuous_inflation
                                (galois_group(k,c) j)
                                (krull_topology(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (unit_group
                                      c,\n x. group_zpow (unit_group c) x
                                      n) (\f x. f x) 2) (group_carrier(
                                      FST(group_cohomology (quotient_group
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n) (
                                          group_quotient_action
                                          (\f x. f x)) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_SPLIT THEN
  EXISTS_TAC `h:padic_number->B` THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GALOIS_GROUP_LEVEL_INTER_NORMS THEN
  ASM_REWRITE_TAC[SUBSET_RESTRICT] THEN CONJ_TAC THENL
   [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:C->bool) IN finite_galois_subfields(k:B ring,c:C ring) j`)) THEN
  SUBGOAL_THEN `field(c:C ring) /\ ring_char(c:C ring) = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[GALOIS_IMP_FIELD_EXTENSION; field_extension;
                  RING_CHAR_MONOMORPHIC_IMAGE; PADIC_FINITE_EXTENSION_CHAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`I:C->C`; `subfield_generated (c:C ring) e`; `c:C ring`;
                 `n:num`] ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS) THEN
  ASM_SIMP_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; RING_CHAR_SUBFIELD_GENERATED;
               IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD]);;

let PADIC_ROOTS_OF_UNITY_COMPOSITUM_DEGREE = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) e n.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        e IN finite_galois_subfields(k,c) j /\ ~(q divides n) /\
        extension_degree(k,(subfield_generated c (IMAGE j (ring_carrier k)
                            UNION {x | x IN ring_carrier c /\ ring_pow c x
                                  n = ring_1 c}))) j divides
        extension_degree(k,subfield_generated c e) j
        ==> ?M1 M2 ee ff.
              maximal_ideal (subring_generated k {x | integral_element
                            (padic_integer_ring q,k)
                            (h o padic_integer_inclusion q) x}) M1 /\
                maximal_ideal (subring_generated (subfield_generated c e)
                      {x | integral_element
                       (padic_integer_ring q,subfield_generated c e)
                       ((j o h) o padic_integer_inclusion q) x}) M2 /\
              (!x. integral_element (padic_integer_ring q,k)
                     (h o padic_integer_inclusion q) x
                   ==> integral_element
                        (padic_integer_ring q,subfield_generated c e)
                        ((j o h) o padic_integer_inclusion q) (j x)) /\
              0 < ee /\ 0 < ff /\
              ideal_generated (subring_generated (subfield_generated c e)
                      {x | integral_element
                       (padic_integer_ring q,subfield_generated c e)
                       ((j o h) o padic_integer_inclusion q) x})
                (IMAGE j M1) = ideal_pow (subring_generated
                      (subfield_generated c e) {x | integral_element
                            (padic_integer_ring q,subfield_generated c e)
                            ((j o h) o padic_integer_inclusion q) x}) M2
                ee /\
              CARD(ring_carrier(quotient_ring (subring_generated
                               (subfield_generated c e) {x |
                                     integral_element (padic_integer_ring
                                          q,subfield_generated c e)
                                     ((j o h) o padic_integer_inclusion q)
                                     x}) M2)) =
              CARD(ring_carrier(quotient_ring (subring_generated k
                               {x | integral_element
                                (padic_integer_ring q,k)
                                (h o padic_integer_inclusion q) x}) M1))
                EXP ff /\
              extension_degree(k,subfield_generated c e) j = ee * ff /\
              extension_degree(subfield_generated c e,(subfield_generated
                            c (e UNION {x | x IN ring_carrier c /\
                                     ring_pow c x n = ring_1 c}))) I
                divides ee`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS] o check (fun th -> concl th =
      `(e:C->bool) IN finite_galois_subfields(k:B ring,c:C ring) j`)) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `subfield_generated (c:C ring) e`;
                 `h:padic_number->B`; `j:B->C`]
    PADIC_FINITE_EXTENSION_RELATIVE_RAMIFICATION_INERTIA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `M2:C->bool`
    (X_CHOOSE_THEN `ee:num` (X_CHOOSE_THEN `ff:num` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC [`M1:B->bool`; `M2:C->bool`; `ee:num`; `ff:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `c:C ring`;
                 `h:padic_number->B`; `j:B->C`; `M1:B->bool`; `n:num`]
                   PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `subfield_generated (c:C ring) e`; `c:C ring`;
                 `(j:B->C) o (h:padic_number->B)`;
                 `I:C->C`; `M2:C->bool`; `n:num`]
    PADIC_ROOTS_OF_UNITY_EXTENSION_DEGREE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[algebraic_extension; FIELD_EXTENSION_SUBFIELD_GENERATED] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_EXTENSION_TRANS];
      MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`;
                     `subfield_generated (c:C ring) e`; `c:C ring`]
        ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
      ASM_SMT_TAC[finite_extension; I_O_ID; algebraic_extension; field_extension;
        FIELD_EXTENSION_SUBFIELD_GENERATED]];
    ASM_SIMP_TAC[IMAGE_I; CARRIER_SUBFIELD_GENERATED_SUBFIELD] THEN DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[ORDER_EXP_DIVIDES]);;

let PADIC_ROOTS_OF_UNITY_UNITS_NORMS = prove
 (`!q (k:B ring) (l:C ring) h (j:B->C) n u.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        ~(q divides n) /\
        ring_unit k u /\
        integral_element (padic_integer_ring q,k)
          (h o padic_integer_inclusion q) u /\
        integral_element (padic_integer_ring q,k)
          (h o padic_integer_inclusion q) (ring_inv k u)
        ==> ?w. w IN ring_carrier(subfield_generated l (IMAGE j
                      (ring_carrier k) UNION {x | x IN ring_carrier l /\
                            ring_pow l x n = ring_1 l})) /\
          ~(w = ring_0 l) /\
                group_module_norm (galois_group(k,(subfield_generated l
                                    (IMAGE j (ring_carrier k) UNION
                                     {x | x IN ring_carrier l /\ ring_pow
                                      l x n = ring_1 l}))) j)
                  (unit_group(subfield_generated l (IMAGE j
                               (ring_carrier k) UNION {x | x IN
                                     ring_carrier l /\ ring_pow l x n =
                                     ring_1 l})),\i x. group_zpow
                   (unit_group(subfield_generated l (IMAGE j
                                (ring_carrier k) UNION {x | x IN
                                      ring_carrier l /\ ring_pow l x n =
                                      ring_1 l}))) x i)
                  (\f x. f x) w = j u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `k:B ring`; `l:C ring`; `h:padic_number->B`; `j:B->C`; `n:num`;
    `subfield_generated (l:C ring)
      (IMAGE (j:B->C) (ring_carrier k) UNION
       {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})`;
    `subring_generated k
      {x | integral_element (padic_integer_ring q,k)
            ((h:padic_number->B) o
             padic_integer_inclusion q) x}`]
   PADIC_ROOTS_OF_UNITY_UNRAMIFIED_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `kn = subfield_generated (l:C ring)
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})` THEN
  ABBREV_TAC
   `r = subring_generated k
         {x | integral_element (padic_integer_ring q,k)
               ((h:padic_number->B) o
                padic_integer_inclusion q) x}` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` (X_CHOOSE_THEN `g:(B#B->bool)->C`
   (X_CHOOSE_THEN `s:C->C` (X_CHOOSE_THEN `Q:C->bool` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `field(l:C ring) /\ ring_homomorphism(k:B ring,kn:C ring) j`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[algebraic_extension; finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:B ring`; `kn:C ring`; `g:(B#B->bool)->C`; `m:B->bool`;
                 `s:C->C`; `Q:C->bool`]
    GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  ABBREV_TAC
   `ius = {v | ring_unit kn v /\
               integral_element (padic_integer_ring q,kn)
                (((j:B->C) o
                  (h:padic_number->B)) o
                 padic_integer_inclusion q) v /\
               integral_element (padic_integer_ring q,kn)
                ((j o h) o padic_integer_inclusion q) (ring_inv kn v)}` THEN
  MP_TAC(ISPECL [`r:B ring`; `kn:C ring`; `g:(B#B->bool)->C`]
    GROUP_SUBMODULE_INTEGRAL_UNITS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,kn:C ring) j`;
                 `(unit_group kn,\n x. group_zpow (unit_group kn) x n):
                  C group#(int->C->C)`;
                 `\f x. (f:C->C) x`; `ius:C->bool`]
    (PURE_REWRITE_RULE[module_on; group_div]
      GROUP_SUBMODULE_IMP_GROUP_MODULE)) THEN
  ASM_REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,kn:C ring) j`;
                 `(subgroup_generated (unit_group kn) ius,
                   \n x. group_zpow (unit_group kn) x n):C group#(int->C->C)`;
                 `\f x. (f:C->C) x`] TRIVIAL_GROUP_TATE_COHOMOLOGY_0) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_GALOIS_GROUP];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `(j:B->C) u`) THEN
  SUBGOAL_THEN `(ius:C->bool) subgroup_of unit_group kn` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(j:B->C) u IN ius` ASSUME_TAC THENL
   [EXPAND_TAC "ius" THEN ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE;
     RING_HOMOMORPHISM_INV];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[group_invariants; IN_ELIM_THM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      IN_GALOIS_GROUP; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_image; IN_IMAGE; CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:C` THEN
  SUBGOAL_THEN `ring_unit (kn:C ring) w` ASSUME_TAC THENL
   [UNDISCH_TAC `(w:C) IN ius` THEN EXPAND_TAC "ius" THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUBFIELD_GENERATED; RING_UNIT_0; FIELD_IMP_NONTRIVIAL_RING;
     FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  ASM_SMT_TAC[group_module_norm; GROUP_SUM_SUBGROUP_GENERATED; group_submodule]);;

let PADIC_ROOTS_OF_UNITY_COMPOSITUM_NORMS = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) e n.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j /\
        e IN finite_galois_subfields(k,c) j /\ ~(q divides n) /\
        ~(n = 0) /\
        extension_degree(k,(subfield_generated c (IMAGE j (ring_carrier k)
                            UNION {x | x IN ring_carrier c /\ ring_pow c x
                                  n = ring_1 c}))) j divides
        extension_degree(k,subfield_generated c e) j
        ==> !m. m IN group_invariants (galois_group(k,c) j)
          (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
                ==> ?y. y IN ring_carrier(subfield_generated c (e UNION
                              {x | x IN ring_carrier c /\ ring_pow c x n =
                               ring_1 c})) /\ ~(y = ring_0 c) /\
                        group_module_norm
                          (galois_group(subfield_generated c e,(
                                       subfield_generated c (e UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x n = ring_1 c}))) I)
                          (unit_group(subfield_generated c (e UNION
                                       {x | x IN ring_carrier c /\
                                        ring_pow c x n = ring_1 c})),
                           \i x. group_zpow (unit_group(subfield_generated
                                         c (e UNION {x | x IN ring_carrier
                                          c /\ ring_pow c x n = ring_1 c})))
                             x i)
                          (\f x. f x) y = m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [IN_FINITE_GALOIS_SUBFIELDS]) THEN
  SUBGOAL_THEN
   `field_extension(k:B ring,c:C ring) j /\ field(c:C ring) /\
    field(subfield_generated (c:C ring) (e:C->bool)) /\
    ring_carrier(subfield_generated (c:C ring) (e:C->bool)) = e /\
    field_extension(subfield_generated (c:C ring) (e:C->bool),c) I /\
    ring_homomorphism(k:B ring,subfield_generated (c:C ring) (e:C->bool)) j /\
    finite_extension(padic_number_field q,subfield_generated (c:C ring) e)
      ((j:B->C) o (h:padic_number->B)) /\
    algebraic_extension(subfield_generated (c:C ring) (e:C->bool),c) I`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[algebraic_extension];
      SIMP_TAC[field_extension];
      STRIP_TAC THEN
      ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED;
                   CARRIER_SUBFIELD_GENERATED_SUBFIELD;
                   FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[finite_extension; field_extension;
          RING_MONOMORPHISM_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_SMT_TAC[FINITE_EXTENSION_TRANS];
        MP_TAC(ISPECL [`j:B->C`; `I:C->C`; `k:B ring`;
                       `subfield_generated (c:C ring) (e:C->bool)`;
                       `c:C ring`] ALGEBRAIC_EXTENSION_TRANS_EQ) THEN
        ASM_SMT_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED; finite_extension;
          I_O_ID]]];
    ALL_TAC] THEN
  ABBREV_TAC `ke = subfield_generated (c:C ring) (e:C->bool)` THEN
  ABBREV_TAC
   `fl = subfield_generated (c:C ring)
          (e UNION
           {x | x IN ring_carrier c /\ ring_pow c x n = ring_1 c})` THEN
  ABBREV_TAC
   `rk = subring_generated k
          {x | integral_element (padic_integer_ring q,k:B ring)
                ((h:padic_number->B) o
                 padic_integer_inclusion q) x}` THEN
  X_CHOOSE_THEN `re:C ring` (LABEL_TAC "re" o SYM)
   (ISPEC
     `subring_generated ke
       {x | integral_element (padic_integer_ring q,ke:C ring)
             (((j:B->C) o
               (h:padic_number->B)) o
              padic_integer_inclusion q) x}` EXISTS_REFL) THEN
  ASM_SIMP_TAC[GROUP_INVARIANTS_GALOIS_UNIT_GROUP; FORALL_IN_IMAGE; IN_DELETE] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PADIC_ROOTS_OF_UNITY_COMPOSITUM_DEGREE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:B->bool` (X_CHOOSE_THEN `M2:C->bool`
    (X_CHOOSE_THEN `ee:num` (X_CHOOSE_THEN `ff:num` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `h:padic_number->B`]
    PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `ke:C ring`; `(j:B->C) o (h:padic_number->B)`]
    PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(padic_integer_ring q,padic_number_field q)
     (padic_integer_inclusion q) /\
    ring_homomorphism(padic_number_field q,k:B ring)
      (h:padic_number->B) /\
    ring_monomorphism(k:B ring,ke:C ring) j`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; padic_integer_inclusion;
      padic_number_field; RING_MONOMORPHISM_FRACTIONATE; finite_extension;
      field_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | integral_element (padic_integer_ring q,k:B ring)
          ((h:padic_number->B) o
           padic_integer_inclusion q) x} subring_of k /\
    {x | integral_element (padic_integer_ring q,ke:C ring)
          (((j:B->C) o (h:padic_number->B)) o
           padic_integer_inclusion q) x} subring_of ke`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "oe")) THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
    MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `padic_number_field q` THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_monomorphism(rk:B ring,re:C ring) (j:B->C)`
  ASSUME_TAC THENL
   [USE_THEN "re" (SUBST1_TAC o SYM) THEN EXPAND_TAC "rk" THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_INTO_SUBRING; RING_MONOMORPHISM_FROM_SUBRING_GENERATED; SUBSET;
      FORALL_IN_IMAGE; IN_ELIM_THM; CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(M2:C->bool = {ring_0(re:C ring)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IDEAL_0; DVR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:B ring`; `re:C ring`; `j:B->C`; `M1:B->bool`;
                 `M2:C->bool`; `ee:num`]
    RAMIFICATION_INDEX_FROM_IDEAL_POW) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                 ARITH_RULE `0 < e ==> ~(e = 0)`];
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(M1:B->bool = {ring_0(rk:B ring)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IDEAL_0; DVR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rk:B ring`; `re:C ring`; `k:B ring`; `ke:C ring`; `j:B->C`;
                 `I:B->B`; `I:C->C`; `j:B->C`; `M2:C->bool`; `x:B`]
    DEDEKIND_VALUATION_RAMIFICATION_INDEX) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL; I_THM] THEN
    USE_THEN "re" (SUBST1_TAC o SYM) THEN
    REWRITE_TAC[I_DEF; RING_MONOMORPHISM_INCLUSION];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`ke:C ring`; `ke:C ring`; `I:C->C`;
    `{x | integral_element (padic_integer_ring q,ke:C ring)
           (((j:B->C) o (h:padic_number->B)) o
            padic_integer_inclusion q) x}`; `M2:C->bool`]
    GALOIS_DVR_VALUATION) THEN
  USE_THEN "re" (fun th -> REWRITE_TAC[th]) THEN
  ANTS_TAC THENL
   [USE_THEN "oe" (MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[IN_GALOIS_GROUP; I_THM; SUBSET] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `vl = dedekind_valuation (re:C ring,ke:C ring) I M2` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vmul") (CONJUNCTS_THEN2
    (LABEL_TAC "v0") (CONJUNCTS_THEN2 (X_CHOOSE_THEN `p:C` STRIP_ASSUME_TAC)
    (K ALL_TAC)))) THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(ke:C ring),integer_group) (vl:C->int)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; INTEGER_GROUP; SUBSET; IN_UNIV; IN_ELIM_THM;
      FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `d = extension_degree(ke:C ring,fl:C ring) I` THEN
  UNDISCH_TAC `(d:num) divides ee` THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST_ALL_TAC) THEN
  SUBGOAL_THEN
   `(p:C) IN group_carrier(unit_group(ke:C ring)) /\
    (j:B->C) x IN group_carrier(unit_group ke)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT;
                 RING_MONOMORPHISM_EQ_0] THEN
    CONJ_TAC THENL
     [USE_THEN "oe" (MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
      ASM_SIMP_TAC[SUBSET];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `vk = dedekind_valuation (rk:B ring,k) I (M1:B->bool) (x:B)` THEN
  ABBREV_TAC
   `z = group_zpow (unit_group(ke:C ring)) (p:C) (&t * vk)` THEN
  ABBREV_TAC
   `w0 = group_div (unit_group(ke:C ring)) ((j:B->C) x)
                   (group_pow (unit_group ke) (z:C) d)` THEN
  SUBGOAL_THEN
   `(z:C) IN group_carrier(unit_group(ke:C ring)) /\
    (w0:C) IN group_carrier(unit_group ke) /\ (vl:C->int) w0 = &0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[GROUP_ZPOW];
      DISCH_TAC THEN EXPAND_TAC "w0" THEN ASM_SIMP_TAC[GROUP_DIV; GROUP_POW];
      STRIP_TAC THEN EXPAND_TAC "w0" THEN
      FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th;
                     MATCH_MP GROUP_HOMOMORPHISM_POW th; GROUP_POW]) THEN
      EXPAND_TAC "z" THEN
      FIRST_ASSUM(fun th ->
              ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) THEN
      ASM_REWRITE_TAC[GROUP_ZPOW_INTEGER_GROUP; GROUP_POW_INTEGER_GROUP;
                      group_div; INTEGER_GROUP; GSYM INT_OF_NUM_MUL] THEN
      INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w0:C) IN ring_carrier(ke:C ring) /\ ~(w0 = ring_0 ke)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(w0:C) IN group_carrier(unit_group(ke:C ring))` THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
    ALL_TAC] THEN
  USE_THEN "v0" (MP_TAC o SPEC `w0:C`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`q:num`; `ke:C ring`; `c:C ring`;
                 `(j:B->C) o (h:padic_number->B)`; `I:C->C`; `n:num`; `w0:C`]
    PADIC_ROOTS_OF_UNITY_UNITS_NORMS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ASM_REWRITE_TAC[IMAGE_I; I_THM]] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:C` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`I:C->C`; `ke:C ring`; `c:C ring`; `n:num`]
      ROOTS_OF_UNITY_FINITE_GALOIS_SUBFIELDS) THEN
  ASM_SIMP_TAC[IMAGE_I; IN_FINITE_GALOIS_SUBFIELDS;
                  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED; PADIC_FINITE_EXTENSION_CHAR] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `field(fl:C ring) /\
    ring_carrier fl SUBSET ring_carrier c /\
    ring_mul fl = ring_mul c /\ ring_0 fl:C = ring_0 c /\
    ring_pow fl = ring_pow (c:C ring) /\ ring_0 ke = ring_0 c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_SUBFIELD_GENERATED; SUBFIELD_GENERATED;
     RING_CARRIER_SUBFIELD_GENERATED_SUBSET; FIELD_SUBFIELD_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(galois_group(ke:C ring,fl:C ring) I)) = d`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:C) IN ring_carrier(ke:C ring) /\ ~(z = ring_0 c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(z:C) IN group_carrier(unit_group(ke:C ring))` THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(z:C) IN group_carrier(unit_group fl) /\
    (w:C) IN group_carrier(unit_group fl) /\
    (z:C) IN group_invariants (galois_group(ke:C ring,fl) I)
               (unit_group fl,\i x. group_zpow (unit_group fl) x i)
               (\f x. f x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_invariants; IN_ELIM_THM; UNIT_GROUP; FIELD_UNIT] THEN
    ASM_SMT_TAC[IN_GALOIS_GROUP; I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`galois_group(ke:C ring,fl:C ring) I`;
                 `(unit_group fl,\i x. group_zpow (unit_group fl) x i):
                  C group#(int->C->C)`; `\f x. (f:C->C) x`; `z:C`]
    GROUP_MODULE_NORM_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(ke:C ring,fl:C ring) I`;
                 `(unit_group fl,\i x. group_zpow (unit_group fl) x i):
                  C group#(int->C->C)`; `\f x. (f:C->C) x`]
    GROUP_MODULE_NORM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
    CONJUNCT1) THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "nhom") THEN
  EXISTS_TAC `group_mul (unit_group fl) (w:C) z` THEN
  SUBGOAL_THEN `group_mul (unit_group fl) (w:C) z IN
    group_carrier(unit_group fl)`
  MP_TAC THENL [ASM_SIMP_TAC[GROUP_MUL]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [CONJUNCT1 UNIT_GROUP] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; FIELD_UNIT] THEN
  STRIP_TAC THEN
  USE_THEN "nhom" (MP_TAC o SPECL [`w:C`; `z:C`] o CONJUNCT2 o
    GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(j:B->C) x IN e` ASSUME_TAC THENL
   [UNDISCH_TAC `IMAGE (j:B->C) (ring_carrier k) SUBSET e` THEN
    UNDISCH_TAC `(x:B) IN ring_carrier k` THEN SET_TAC[];
    ALL_TAC] THEN
  UNDISCH_THEN
   `group_div (unit_group(ke:C ring)) ((j:B->C) x)
              (group_pow (unit_group ke) (z:C) d) = w0`
   (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[group_div; UNIT_GROUP; UNIT_GROUP_POW] THEN
  ASM_SMT_TAC[SUBFIELD_GENERATED; RING_POW_SUBFIELD_GENERATED;
    RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
    RING_MUL_RID; RING_POW; FIELD_POW_EQ_0; FIELD_UNIT]);;

let PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C).
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,c) j /\ algebraically_closed_field c /\
        galois_extension(k,c) j
        ==> !y. y IN group_carrier(FST(group_continuous_cohomology
                       (galois_group(k,c) j) (krull_topology(k,c) j)
                         (unit_group c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2))
                ==> ?N. 0 < N /\
                        y IN IMAGE (group_continuous_inflation
                                (galois_group(k,c) j)
                                (krull_topology(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)) (unit_group
                                      c,\n x. group_zpow (unit_group c) x
                                      n) (\f x. f x) 2) (group_carrier(
                                      FST(group_cohomology (quotient_group
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                                          subgroup_generated
                                          (unit_group c) (group_invariants
                                          (subgroup_generated
                                          (galois_group(k,c) j)
                                          (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                          c,\n x. group_zpow
                                          (unit_group c) x n) (\f x. f x))
                                            , \n x. group_zpow
                                          (unit_group c) x n) (
                                          group_quotient_action
                                          (\f x. f x)) 2)))`,
  ASM_SIMP_TAC[PADIC_GALOIS_CONTINUOUS_COHOMOLOGY_2_UNRAMIFIED_FROM_NORMS;
    PADIC_ROOTS_OF_UNITY_COMPOSITUM_NORMS]);;

(* ------------------------------------------------------------------------- *)
(* The carry class of a uniformizer. For a level L_N of degree d > 1 over k  *)
(* and a uniformizer t of k (maximal_ideal O_k (ideal_generated O_k {t})),   *)
(* j t is not a norm from L_N: otherwise every element u t^(v x) of k^x      *)
(* would be one (integral units are norms,                                   *)
(* PADIC_ROOTS_OF_UNITY_UNITS_NORMS), against                                *)
(* |Tate H^0| = d > 1 (GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP,            *)
(* TRIVIAL_GROUP_TATE_COHOMOLOGY_0)                                          *)
(* (PADIC_ROOTS_OF_UNITY_UNIFORMIZER_NOT_NORM). Hence for s generating       *)
(* G_K/U_LN the carry cocycle of j t is not a coboundary                     *)
(* (PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_NONTRIVIAL, the instance of             *)
(* GALOIS_GROUP_LEVEL_CARRY_NONTRIVIAL at L_N), and its class lies in the    *)
(* H^2 of the level with a nonzero inflation to Br                           *)
(* (PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_BRAUER).                                *)
(* ------------------------------------------------------------------------- *)

let PADIC_ROOTS_OF_UNITY_UNIFORMIZER_NOT_NORM = prove
 (`!q (k:B ring) (l:C ring) h (j:B->C) n t.
        prime q /\ finite_extension(padic_number_field q,k) h /\
        algebraic_extension(k,l) j /\ algebraically_closed_field l /\
        ~(q divides n) /\ ~(extension_degree(k,(subfield_generated l
                            (IMAGE j (ring_carrier k) UNION {x | x IN
                                   ring_carrier l /\ ring_pow l x n =
                                   ring_1 l}))) j = 1) /\
        t IN ring_carrier(subring_generated k {x | integral_element
                      (padic_integer_ring q,k)
                      (h o padic_integer_inclusion q) x}) /\ maximal_ideal
          (subring_generated k {x | integral_element
                 (padic_integer_ring q,k) (h o padic_integer_inclusion q)
                 x}) (ideal_generated (subring_generated k {x |
                            integral_element (padic_integer_ring q,k)
                            (h o padic_integer_inclusion q) x}) {t})
        ==> !w. w IN ring_carrier(subfield_generated l (IMAGE j
                      (ring_carrier k) UNION {x | x IN ring_carrier l /\
                            ring_pow l x n = ring_1 l})) /\
          ~(w = ring_0 l)
                ==> ~(group_module_norm (galois_group(k,(
                                        subfield_generated l (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier l /\
                                          ring_pow l x n = ring_1 l}))) j)
                        (unit_group(subfield_generated l (IMAGE j
                                     (ring_carrier k) UNION {x | x IN
                                          ring_carrier l /\ ring_pow l x n
                                          = ring_1 l})),\i x. group_zpow
                         (unit_group(subfield_generated l (IMAGE j
                                      (ring_carrier k) UNION {x | x IN
                                          ring_carrier l /\ ring_pow l x n
                                          = ring_1 l}))) x i)
                        (\f x. f x) w = j t)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `kn = subfield_generated (l:C ring)
          (IMAGE (j:B->C) (ring_carrier k) UNION
           {x | x IN ring_carrier l /\ ring_pow l x n = ring_1 l})` THEN
  ABBREV_TAC
   `r = subring_generated k
         {x | integral_element (padic_integer_ring q,k:B ring)
               ((h:padic_number->B) o
                padic_integer_inclusion q) x}` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `k:B ring`; `l:C ring`; `h:padic_number->B`; `j:B->C`; `n:num`;
    `kn:C ring`; `r:B ring`] PADIC_ROOTS_OF_UNITY_UNRAMIFIED_DVR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o CONJUNCT2))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m:B->bool` (X_CHOOSE_THEN `g:(B#B->bool)->C`
   (X_CHOOSE_THEN `s:C->C` (X_CHOOSE_THEN `Q:C->bool` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `h:padic_number->B`;
    `t:B`] PADIC_FINITE_EXTENSION_UNIFORMIZER_NONZERO) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `h:padic_number->B`]
   PADIC_FINITE_EXTENSION_COMPLETE_DVR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(k:B ring,l:C ring) j /\ field l /\ field k /\
    ring_homomorphism(k,kn:C ring) j /\
    {x | integral_element (padic_integer_ring q,k:B ring)
          ((h:padic_number->B) o
           padic_integer_inclusion q) x} subring_of k`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[algebraic_extension];
      ASM_MESON_TAC[algebraic_extension; field_extension];
      ASM_MESON_TAC[algebraic_extension; field_extension];
      ASM_MESON_TAC[finite_extension; field_extension;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      MATCH_MP_TAC INTEGRAL_CLOSURE_SUBRING THEN
      ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; padic_integer_inclusion; padic_number_field;
        RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_MONOMORPHISM_FRACTIONATE; finite_extension;
        field_extension]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN {x | integral_element (padic_integer_ring q,k:B ring)
                   ((h:padic_number->B) o
                    padic_integer_inclusion q) x} /\
    ideal_generated r {t:B} = m /\
    field(kn:C ring) /\ ring_0 kn = ring_0(l:C ring)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
      ASM_SMT_TAC[LOCAL_RING_MAXIMAL_IDEAL_NONUNITS; DVR];
      EXPAND_TAC "kn" THEN ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED];
      EXPAND_TAC "kn" THEN REWRITE_TAC[CONJUNCT2 SUBFIELD_GENERATED]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(group_invariants (galois_group(k:B ring,kn:C ring) j)
        (unit_group kn,\i x. group_zpow (unit_group kn) x i) (\f x. f x)
      SUBSET
      group_image (unit_group kn,unit_group kn)
        (group_module_norm (galois_group(k,kn) j)
          (unit_group kn,\i x. group_zpow (unit_group kn) x i) (\f x. f x)))`
  (LABEL_TAC "nonorm") THENL
   [ASM_SMT_TAC[TRIVIAL_GROUP_TATE_COHOMOLOGY_0;
     GROUP_MODULE_GALOIS_UNIT_GROUP;
     FINITE_GALOIS_GROUP; TRIVIAL_GROUP_HAS_SIZE_1;
     GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP; GALOIS_EXTENSION_EQ_CARD;
     HAS_SIZE];
    ALL_TAC] THEN
  X_GEN_TAC `w:C` THEN STRIP_TAC THEN DISCH_TAC THEN
  REMOVE_THEN "nonorm" MP_TAC THEN ASM_SIMP_TAC[GROUP_INVARIANTS_GALOIS_UNIT_GROUP; SUBSET;
    FORALL_IN_IMAGE; IN_DELETE] THEN
  X_GEN_TAC `x:B` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`integer_ring`; `galois_group(k:B ring,kn:C ring) j`;
                 `(unit_group kn,\i x. group_zpow (unit_group (kn:C ring))
                   x i)`;
                 `\f x. (f:C->C) x`] GROUP_MODULE_NORM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
             CONJUNCT1) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
  SUBGOAL_THEN
   `(j:B->C) t IN
    group_image (unit_group kn,unit_group kn)
     (group_module_norm (galois_group(k:B ring,kn) j)
       (unit_group kn,\i x. group_zpow (unit_group kn) x i)
       (\f x. (f:C->C) x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_image; IN_IMAGE] THEN EXISTS_TAC `w:C` THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:B ring`; `k:B ring`; `I:B->B`;
    `{x | integral_element (padic_integer_ring q,k:B ring)
           ((h:padic_number->B) o
            padic_integer_inclusion q) x}`; `m:B->bool`]
    GALOIS_DVR_VALUATION) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_GALOIS_GROUP; I_THM; SUBRING_OF_IMP_SUBSET];
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `vk = dedekind_valuation (r:B ring,k) I (m:B->bool)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vmul") (CONJUNCTS_THEN2
    (LABEL_TAC "v0") (K ALL_TAC))) THEN
  MP_TAC(ISPECL [`k:B ring`;
    `{x | integral_element (padic_integer_ring q,k:B ring)
           ((h:padic_number->B) o
            padic_integer_inclusion q) x}`; `t:B`]
    DVR_SUBRING_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "tdiv") (LABEL_TAC "tunit")))) THEN
  SUBGOAL_THEN
   `dedekind_domain(r:B ring) /\ ring_monomorphism(r,k) (I:B->B) /\
    prime_ideal r (m:B->bool) /\ (t:B) IN m /\
    ring_1 r = ring_1(k:B ring) /\ ring_0 r = ring_0 k /\
    ~(ring_1(k:B ring) = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR_IMP_DEDEKIND; field_of_fractions; MAXIMAL_IMP_PRIME_IDEAL;
     IDEAL_GENERATED_INC; SING_SUBSET; SUBRING_GENERATED;
     TRIVIAL_RING_10; FIELD_IMP_NONTRIVIAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `(vk:B->int) t = &1` ASSUME_TAC THENL
   [EXPAND_TAC "vk" THEN
    MP_TAC(ISPECL [`r:B ring`; `k:B ring`; `I:B->B`; `m:B->bool`; `t:B`;
                   `t:B`; `ring_1(r:B ring)`] DEDEKIND_VALUATION) THEN
    ASM_SMT_TAC[RING_1; I_THM; RING_MUL_LID; IDEAL_GENERATED_SING_EQ_CARRIER;
      IDEAL_VALUATION_PRIME; IDEAL_VALUATION_CARRIER; maximal_ideal;
      proper_ideal];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t:B) IN group_carrier(unit_group k) /\
    (x:B) IN group_carrier(unit_group k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group(k:B ring),integer_group) (vk:B->int)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; INTEGER_GROUP; SUBSET; IN_UNIV; IN_ELIM_THM;
      FIELD_UNIT];
    ALL_TAC] THEN
  ABBREV_TAC `z = group_zpow (unit_group k) (t:B) ((vk:B->int) x)` THEN
  ABBREV_TAC `u = group_div (unit_group k) (x:B) z` THEN
  SUBGOAL_THEN
   `(z:B) IN group_carrier(unit_group k) /\
    (u:B) IN group_carrier(unit_group k) /\
    (vk:B->int) u = &0 /\ x = group_mul (unit_group k) u z`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (p /\ q ==> r /\ s)
                       ==> p /\ q /\ r /\ s`) THEN
    REPEAT CONJ_TAC THENL
     [EXPAND_TAC "z" THEN ASM_SIMP_TAC[GROUP_ZPOW];
      DISCH_TAC THEN EXPAND_TAC "u" THEN ASM_SIMP_TAC[GROUP_DIV];
      STRIP_TAC THEN CONJ_TAC THENL
       [EXPAND_TAC "u" THEN
        FIRST_ASSUM(fun th ->
                ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th]) THEN
        EXPAND_TAC "z" THEN
        FIRST_ASSUM(fun th ->
          ASM_SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_ZPOW th]) THEN
        ASM_REWRITE_TAC[GROUP_ZPOW_INTEGER_GROUP; group_div;
                        INTEGER_GROUP] THEN
        INT_ARITH_TAC;
        ASM_SMT_TAC[group_div; GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_RID;
          GROUP_INV]]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL PADIC_ROOTS_OF_UNITY_UNITS_NORMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    USE_THEN "v0" (MP_TAC o SPEC `u:B`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(u:B) IN group_carrier(unit_group k)` THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
      ALL_TAC] THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w1:C` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(j:B->C) u IN
    group_image (unit_group kn,unit_group kn)
     (group_module_norm (galois_group(k:B ring,kn) j)
       (unit_group kn,\i x. group_zpow (unit_group kn) x i)
       (\f x. (f:C->C) x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[group_image; IN_IMAGE] THEN EXISTS_TAC `w1:C` THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP; GROUP_HOMOMORPHISM_MUL;
    IN_SUBGROUP_MUL; GROUP_HOMOMORPHISM_ZPOW; IN_SUBGROUP_ZPOW]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_NONTRIVIAL = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) N t s.
     prime q /\ finite_extension(padic_number_field q,k) h /\
     algebraic_extension(k,c) j /\ algebraically_closed_field c /\
     galois_extension(k,c) j /\ 0 < N /\ ~(extension_degree(k,(
                         subfield_generated c (IMAGE j (ring_carrier k)
                               UNION {x | x IN ring_carrier c /\ ring_pow
                                     c x (q EXP N - 1) = ring_1 c}))) j =
             1) /\
     t IN ring_carrier(subring_generated k {x | integral_element
                   (padic_integer_ring q,k)
                   (h o padic_integer_inclusion q) x}) /\ maximal_ideal
       (subring_generated k {x | integral_element (padic_integer_ring q,k)
              (h o padic_integer_inclusion q) x}) (ideal_generated
             (subring_generated k {x | integral_element
                    (padic_integer_ring q,k)
                    (h o padic_integer_inclusion q) x}) {t}) /\
     s IN group_carrier(quotient_group (galois_group(k,c) j) (
                     group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) /\ subgroup_generated (quotient_group
             (galois_group(k,c) j) (group_carrier(galois_group(
                               (subfield_generated c (IMAGE j
                                      (ring_carrier k) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
       {s} = (quotient_group (galois_group(k,c) j) (group_carrier(
                         galois_group((subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
     ==> ~(group_carry_cocycle (quotient_group (galois_group(k,c) j)
                 (group_carrier(galois_group((subfield_generated c
                                    (IMAGE j (ring_carrier k) UNION
                                     {x | x IN ring_carrier c /\ ring_pow
                                      c x (q EXP N - 1) = ring_1 c})),c) I)))
           (subgroup_generated (unit_group c) (group_invariants
                  (subgroup_generated (galois_group(k,c) j) (group_carrier(
                               galois_group((subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
                  (unit_group c,\n x. group_zpow (unit_group c) x n)
                  (\f x. f x)), \n x. group_zpow (unit_group c) x n) s
           (j t) IN
           group_coboundaries (quotient_group (galois_group(k,c) j)
                   (group_carrier(galois_group((subfield_generated c
                                      (IMAGE j (ring_carrier k) UNION
                                       {x | x IN ring_carrier c /\
                                        ring_pow c x (q EXP N - 1) =
                                        ring_1 c})),c) I))) (
                   subgroup_generated (unit_group c) (group_invariants
                         (subgroup_generated (galois_group(k,c) j)
                          (group_carrier(galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                               c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x)), \n x. group_zpow (unit_group c) x n)
             (group_quotient_action (\f x. f x)) 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `h:padic_number->B`;
    `t:B`] PADIC_FINITE_EXTENSION_UNIFORMIZER_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`j:B->C`; `k:B ring`; `c:C ring`;
    `ring_carrier(subfield_generated (c:C ring)
      (IMAGE (j:B->C) (ring_carrier k) UNION
       {x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) = ring_1 c}))`;
    `s:(C->C)->bool`; `t:B`] GALOIS_GROUP_LEVEL_CARRY_NONTRIVIAL) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL
   [`q:num`; `k:B ring`; `c:C ring`; `h:padic_number->B`; `j:B->C`;
    `q EXP N - 1`; `t:B`] PADIC_ROOTS_OF_UNITY_UNIFORMIZER_NOT_NORM) THEN
  ASM_SIMP_TAC[PRIME_NOT_DIVIDES_EXP_SUB_1; ARITH_RULE `0 < N ==> ~(N = 0)`]);;

let PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_BRAUER = prove
 (`!q (k:B ring) (c:C ring) h (j:B->C) N t s.
     prime q /\ finite_extension(padic_number_field q,k) h /\
     algebraic_extension(k,c) j /\ algebraically_closed_field c /\
     galois_extension(k,c) j /\ 0 < N /\ ~(extension_degree(k,(
                         subfield_generated c (IMAGE j (ring_carrier k)
                               UNION {x | x IN ring_carrier c /\ ring_pow
                                     c x (q EXP N - 1) = ring_1 c}))) j =
             1) /\
     t IN ring_carrier(subring_generated k {x | integral_element
                   (padic_integer_ring q,k)
                   (h o padic_integer_inclusion q) x}) /\ maximal_ideal
       (subring_generated k {x | integral_element (padic_integer_ring q,k)
              (h o padic_integer_inclusion q) x}) (ideal_generated
             (subring_generated k {x | integral_element
                    (padic_integer_ring q,k)
                    (h o padic_integer_inclusion q) x}) {t}) /\
     s IN group_carrier(quotient_group (galois_group(k,c) j) (
                     group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) /\ subgroup_generated (quotient_group
             (galois_group(k,c) j) (group_carrier(galois_group(
                               (subfield_generated c (IMAGE j
                                      (ring_carrier k) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I)))
       {s} = (quotient_group (galois_group(k,c) j) (group_carrier(
                         galois_group((subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
     ==> right_coset
           (subgroup_generated (FST(group_cochains (quotient_group
                              (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                              subgroup_generated (unit_group c)
                              (group_invariants (subgroup_generated
                                     (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                     c,\n x. group_zpow (unit_group c) x n)
                               (\f x. f x)), \n x. group_zpow
                              (unit_group c) x n) 2))
              (group_cocycles (quotient_group (galois_group(k,c) j)
                     (group_carrier(galois_group((subfield_generated c
                                        (IMAGE j (ring_carrier k) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                     subgroup_generated (unit_group c) (group_invariants
                           (subgroup_generated (galois_group(k,c) j)
                            (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                 c,\n x. group_zpow (unit_group c) x n)
                           (\f x. f x)), \n x. group_zpow (unit_group c) x
                     n) (group_quotient_action (\f x. f x)) 2))
           (group_coboundaries (quotient_group (galois_group(k,c) j)
                  (group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) (subgroup_generated (unit_group c)
                  (group_invariants (subgroup_generated
                         (galois_group(k,c) j) (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)), \n x. group_zpow (unit_group c) x n)
            (group_quotient_action (\f x. f x)) 2)
           (group_carry_cocycle (quotient_group (galois_group(k,c) j)
                  (group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) (subgroup_generated (unit_group c)
                  (group_invariants (subgroup_generated
                         (galois_group(k,c) j) (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)), \n x. group_zpow (unit_group c) x n) s
            (j t)) IN
         group_carrier(FST(group_cohomology (quotient_group
                             (galois_group(k,c) j) (group_carrier(
                                         galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                             subgroup_generated (unit_group c) (
                                   group_invariants (subgroup_generated
                                         (galois_group(k,c) j) (
                                          group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                         c,\n x. group_zpow (unit_group c)
                                         x n) (\f x. f x)), \n x.
                             group_zpow (unit_group c) x n)
                       (group_quotient_action (\f x. f x)) 2)) /\
         ~((group_continuous_inflation (galois_group(k,c) j)
            (krull_topology(k,c) j) (group_carrier(galois_group(
                              (subfield_generated c (IMAGE j
                                     (ring_carrier k) UNION {x | x IN
                                          ring_carrier c /\ ring_pow c x
                                          (q EXP N - 1) = ring_1 c})),c) I))
            (unit_group c,\n x. group_zpow (unit_group c) x n) (\f x. f x)
            2) (right_coset
           (subgroup_generated (FST(group_cochains (quotient_group
                              (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                              subgroup_generated (unit_group c)
                              (group_invariants (subgroup_generated
                                     (galois_group(k,c) j) (group_carrier(
                                          galois_group((subfield_generated
                                          c (IMAGE j (ring_carrier k)
                                          UNION {x | x IN ring_carrier c
                                          /\ ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                     c,\n x. group_zpow (unit_group c) x n)
                               (\f x. f x)), \n x. group_zpow
                              (unit_group c) x n) 2))
              (group_cocycles (quotient_group (galois_group(k,c) j)
                     (group_carrier(galois_group((subfield_generated c
                                        (IMAGE j (ring_carrier k) UNION
                                         {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (
                     subgroup_generated (unit_group c) (group_invariants
                           (subgroup_generated (galois_group(k,c) j)
                            (group_carrier(galois_group((
                                          subfield_generated c (IMAGE j
                                          (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I))) (unit_group
                                 c,\n x. group_zpow (unit_group c) x n)
                           (\f x. f x)), \n x. group_zpow (unit_group c) x
                     n) (group_quotient_action (\f x. f x)) 2))
           (group_coboundaries (quotient_group (galois_group(k,c) j)
                  (group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) (subgroup_generated (unit_group c)
                  (group_invariants (subgroup_generated
                         (galois_group(k,c) j) (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)), \n x. group_zpow (unit_group c) x n)
            (group_quotient_action (\f x. f x)) 2)
           (group_carry_cocycle (quotient_group (galois_group(k,c) j)
                  (group_carrier(galois_group((subfield_generated c
                                     (IMAGE j (ring_carrier k) UNION
                                      {x | x IN ring_carrier c /\ ring_pow
                                       c x (q EXP N - 1) = ring_1 c})),c)
                         I))) (subgroup_generated (unit_group c)
                  (group_invariants (subgroup_generated
                         (galois_group(k,c) j) (group_carrier(galois_group(
                                          (subfield_generated c
                                          (IMAGE j (ring_carrier k) UNION
                                          {x | x IN ring_carrier c /\
                                          ring_pow c x (q EXP N - 1) =
                                          ring_1 c})),c) I)))
                   (unit_group c,\n x. group_zpow (unit_group c) x n)
                   (\f x. f x)), \n x. group_zpow (unit_group c) x n) s
            (j t))) = group_id(FST(group_continuous_cohomology
                         (galois_group(k,c) j) (krull_topology(k,c) j)
                         (unit_group c,\n x. group_zpow (unit_group c) x n)
                         (\f x. f x) 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PADIC_ROOTS_OF_UNITY_LEVEL_CARRY_NONTRIVIAL) THEN
  MP_TAC(SPEC_ALL PADIC_ROOTS_OF_UNITY_LEVEL_BRAUER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`q:num`; `k:B ring`; `h:padic_number->B`;
    `t:B`] PADIC_FINITE_EXTENSION_UNIFORMIZER_NONZERO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`j:B->C`; `k:B ring`; `c:C ring`;
    `ring_carrier(subfield_generated (c:C ring)
      (IMAGE (j:B->C) (ring_carrier k) UNION
       {x | x IN ring_carrier c /\ ring_pow c x (q EXP N - 1) = ring_1 c}))`]
   GALOIS_GROUP_LEVEL_MODULE) THEN
  ASM_REWRITE_TAC[SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "mod") STRIP_ASSUME_TAC)) THEN
  USE_THEN "mod" (MP_TAC o SPECL [`s:(C->C)->bool`; `(j:B->C) t`] o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] GROUP_CARRY_COCYCLE)) THEN
  ASM_SMT_TAC[IN_IMAGE; GROUP_COHOMOLOGY_CLASS_ALT; GROUP_COHOMOLOGY_CLASS_IN_CARRIER;
    GROUP_MONOMORPHISM_ALT_EQ; GROUP_COHOMOLOGY_CLASS_EQ_ID]);;
