(* ========================================================================= *)
(* Idelic Artin reciprocity for cyclic extensions. For a cyclic extension    *)
(* l/k of number fields, some epimorphism art from the ideles of k onto      *)
(* Gal(l/k) has kernel exactly NG = k^x N(I_l), and for some finite set S of *)
(* primes containing the ramified ones and some modulus m0 supported in S,   *)
(* art agrees with the Frobenius map art_S outside S on the ideles adjusted  *)
(* for m0 (IDELIC_ARTIN_MAP_CYCLIC). The proof counts on                     *)
(* IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS. Write J for the adjusted ideles.    *)
(* Then J INTER ker art_S lies in J INTER NG by                              *)
(* IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS, and both have index [l:k] in J      *)
(* (IDELE_ADJUSTER_FROBENIUS_INDEX, IDELE_ADJUSTER_NORM_INDEX), so they are  *)
(* equal (IDELE_FROBENIUS_OUTSIDE_KERNEL_EQ_NORMS, by                        *)
(* ABELIAN_SUBGROUP_EQ_INDEX). Every idele u has an x in J with u/x          *)
(* principal (IDELE_ADJUSTER_REPRESENTATIVE). So art(u) = art_S(x) is well   *)
(* defined; it is onto by IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE, and   *)
(* its kernel is NG (GROUP_EPIMORPHISM_VIA_REPRESENTATIVES, a statement      *)
(* about groups). S is a finite set of primes outside which the inertia      *)
(* groups are trivial (NUMBER_FIELD_INERTIA_TRIVIAL_OUTSIDE_FINITE).         *)
(*                                                                           *)
(* Section 1 has the tools and section 2 IDELIC_ARTIN_MAP_CYCLIC.            *)
(*                                                                           *)
(* The file loads FLT/cyclotomic_reciprocity.ml.                             *)
(* FLT/ideleclass_fundamental.ml loads it in turn.                           *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 13 theorems of this file are kept.   *)

needs "FLT/cyclotomic_reciprocity.ml";;

(* ------------------------------------------------------------------------- *)
(* The set-up of IDELIC_ARTIN_MAP_CYCLIC: a homomorphism f of an abelian     *)
(* group G that is onto on a subgroup j, where every element of G is in j    *)
(* modulo a subgroup p and the kernel of f on j is j INTER n with p inside   *)
(* n, gives an epimorphism of G with kernel n that is f on j (g u = f x for  *)
(* any x in j with u/x in p); the primes of k ramified in l; an idele is an  *)
(* adjusted idele times a principal idele; and the kernel of the Frobenius   *)
(* map on the adjusted ideles.                                               *)
(* ------------------------------------------------------------------------- *)

let GROUP_EPIMORPHISM_VIA_REPRESENTATIVES = prove
 (`!(G:A group) (H:B group) j n p f.
        abelian_group G /\ j subgroup_of G /\ n subgroup_of G /\
        p subgroup_of G /\ p SUBSET n /\
        group_homomorphism(G,H) f /\
        (!x. x IN j ==> (f x = group_id H <=> x IN n)) /\
        (!u. u IN group_carrier G ==> ?x. x IN j /\ group_div G u x IN p) /\
        IMAGE f j = group_carrier H
        ==> ?g. group_epimorphism(G,H) g /\
                {x | x IN group_carrier G /\ g x = group_id H} = n /\
                !x. x IN j ==> g x = f x`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `c:A->A` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u x y:A. u IN group_carrier G /\ x IN j /\ y IN j /\
              group_div G u x IN p /\ group_div G u y IN p
              ==> (f:A->B) x = f y`
  (LABEL_TAC "key") THENL
   [ASM_SMT_TAC[RIGHT_COSET_EQ; IN_SUBGROUP_DIV; GROUP_DIV_EQ_ID;
     GROUP_HOMOMORPHISM_DIV; GROUP_HOMOMORPHISM_IN_CARRIER;
       SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN j ==> (f:A->B) (c x) = f x` (LABEL_TAC "self") THENL
   [ASM_MESON_TAC[GROUP_DIV_REFL; IN_SUBGROUP_ID; SUBGROUP_OF_IMP_SUBSET;
      SUBSET]; ALL_TAC] THEN
  EXISTS_TAC `(f:A->B) o (c:A->A)` THEN
  REWRITE_TAC[group_epimorphism; GROUP_HOMOMORPHISM; o_THM; SUBSET;
    FORALL_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER; SUBGROUP_OF_IMP_SUBSET;
      SUBSET];
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `group_div G (group_mul G u v) (group_mul G (c u) (c v):A) IN p`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; RIGHT_COSET_EQ; GROUP_MUL;
        QUOTIENT_GROUP_MUL; SUBGROUP_OF_IMP_SUBSET];
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_MUL; GROUP_MUL; IN_SUBGROUP_MUL;
        SUBGROUP_OF_IMP_SUBSET]];
    ASM_SMT_TAC[o_THM;
      IN_IMAGE; SUBGROUP_OF_IMP_SUBSET];
    ASM_SMT_TAC[RIGHT_COSET_EQ_SUBGROUP; RIGHT_COSET_EQ;
      SUBGROUP_OF_IMP_SUBSET];
    USE_THEN "self" ACCEPT_TAC]);;

let NUMBER_FIELD_INERTIA_TRIVIAL_OUTSIDE_FINITE = prove
 (`!k:A ring l:B ring h.
        field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h
        ==> ?S. FINITE S /\
                (!P. P IN S
                     ==> prime_ideal (ring_of_integers k) P /\
                         ~(P = {ring_0 k})) /\
                (!P Q. prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k}) /\ ~(P IN S) /\
                       prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
                       ==> group_carrier(inertia_group(k,l) h
                                          (ring_of_integers l) Q) = {I}) /\
                (!P. prime_ideal (ring_of_integers k) P /\
                     ~(P = {ring_0 k}) /\
                     weakly_unramified
                      (ring_of_integers k,ring_of_integers l) h P
                     ==> ~(P IN S))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~weakly_unramified (ring_of_integers k,ring_of_integers l)
                            (h:A->B) P}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    ASM_SMT_TAC[FINITE_RAMIFIED; UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED];
    SIMP_TAC[];
    ASM_SMT_TAC[NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP; weakly_unramified];
    SIMP_TAC[]]);;

let IDELE_ADJUSTER_REPRESENTATIVE = prove
 (`!k:A ring m
    (u:adele).
        number_field k /\ ring_ideal (ring_of_integers k) m /\
        ~(m = {ring_0 k}) /\ u IN group_carrier(unit_group(adele_ring k))
        ==> ?x. idele_adjuster k m x (ring_1 k) /\
                x IN group_carrier(unit_group(adele_ring k)) /\
                group_div (unit_group(adele_ring k)) u x IN
                principal_ideles k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_ADJUSTER_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `u IN group_carrier(unit_group(adele_ring(k:A ring)))` THEN
    SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
    DISCH_THEN(X_CHOOSE_TAC `a:A`)] THEN
  SUBGOAL_THEN `adele_map k (a:A) IN principal_ideles k` ASSUME_TAC THENL
   [ASM_SMT_TAC[principal_ideles; FUN_IN_IMAGE; FIELD_UNIT; idele_adjuster;
      NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `adele_map k (a:A) IN group_carrier(unit_group(adele_ring k))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[PRINCIPAL_IDELES_SUBGROUP; SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[group_div; ring_div; UNIT_GROUP; ABELIAN_UNIT_GROUP;
    ABELIAN_GROUP_DIV_EQ; GROUP_DIV; GROUP_MUL_ASSOC; GROUP_MUL_LINV;
    GROUP_MUL_RID; GROUP_INV; IDELE_ADJUSTER_RATIO_ONE]);;

let PRINCIPAL_IDELES_SUBSET_NORM_GROUP = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h
        ==> group_setmul (unit_group(adele_ring k)) (principal_ideles k)
             (IMAGE (idelic_norm (k,l) h)
                    (group_carrier(unit_group(adele_ring l)))) subgroup_of
            unit_group(adele_ring k) /\
            principal_ideles k SUBSET
            group_setmul (unit_group(adele_ring k)) (principal_ideles k)
             (IMAGE (idelic_norm (k,l) h)
                    (group_carrier(unit_group(adele_ring l))))`,
  SIMP_TAC[IDELE_NORM_GROUP_SUBGROUP]);;

let IDELE_FROBENIUS_OUTSIDE_KERNEL_EQ_NORMS = prove
 (`!(k:A ring) (l:B ring) h S.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
        FINITE S /\
        (!P. P IN S
             ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
        (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(P IN S) /\
               prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
               ==> group_carrier(inertia_group(k,l) h (ring_of_integers l) Q) =
                   {I})
        ==> ?m0. ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
                 (!P. prime_ideal (ring_of_integers k) P /\
                      ~(P = {ring_0 k}) /\ m0 SUBSET P
                      ==> P IN S) /\
                 !x. idele_adjuster k m0 x (ring_1 k)
                     ==> (idele_frobenius_outside (k,l) h S x =
                          group_id(galois_group(k,l) h) <=>
                          x IN group_setmul (unit_group(adele_ring k))
                                (principal_ideles k)
                                (IMAGE (idelic_norm (k,l) h)
                                  (group_carrier(unit_group(adele_ring l)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_FROBENIUS_OUTSIDE_KERNEL_NORMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `m0:A->bool` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `NG = group_setmul (unit_group(adele_ring k)) (principal_ideles k)
          (IMAGE (idelic_norm (k:A ring,l:B ring) (h:A->B))
                 (group_carrier(unit_group(adele_ring l))))` THEN
  MP_TAC(ISPECL [`k:A ring`; `m0:A->bool`] IDELE_ADJUSTER_ONE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `J = {x | idele_adjuster (k:A ring) m0 x (ring_1 k)}` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!x. idele_adjuster (k:A ring) m0 x (ring_1 k) <=> x IN J`
  (LABEL_TAC "adjJ") THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN J /\
         idele_frobenius_outside (k,l) (h:A->B) S x =
         group_id(galois_group(k,l) h)} =
    {x | x IN J /\ x IN NG}`
  MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    USE_THEN "adjJ" (fun th -> REWRITE_TAC[th]) THEN MESON_TAC[]] THEN
  (* both have index [l:k] in J, and the first is inside the second *)
  MATCH_MP_TAC ABELIAN_SUBGROUP_EQ_INDEX THEN
  EXISTS_TAC
   `subgroup_generated (unit_group(adele_ring(k:A ring))) (J:adele->bool)` THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `m0:A->bool`]
    IDELE_ADJUSTER_NORM_INDEX) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `S:(A->bool)->bool`;
                 `m0:A->bool`] IDELE_ADJUSTER_FROBENIUS_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[ABELIAN_SUBGROUP_GENERATED; ABELIAN_UNIT_GROUP];
    SUBGOAL_THEN
     `{x | x IN J /\
           idele_frobenius_outside (k,l) (h:A->B) S x =
           group_id(galois_group(k,l) h)} =
      group_kernel (subgroup_generated (unit_group(adele_ring k)) J,
                    galois_group(k,l) h)
                   (idele_frobenius_outside (k,l) h S)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[group_kernel; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      ASM_SMT_TAC[SUBGROUP_GROUP_KERNEL;
        GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED;
        IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM; CYCLIC_IMP_ABELIAN_GROUP]];
    ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
      CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      SET_RULE `{x:Z | x IN s /\ x IN t} = s INTER t`; INTER_SUBSET] THEN
    ASM_SMT_TAC[SUBGROUP_OF_INTER; SUBGROUP_SETMUL; ABELIAN_UNIT_GROUP;
      PRINCIPAL_IDELES_SUBGROUP; SUBGROUP_GROUP_IMAGE;
      GROUP_HOMOMORPHISM_IDELIC_NORM; group_image];
    ASM_SMT_TAC[GALOIS_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* The idelic Artin map of a cyclic extension.                               *)
(* ------------------------------------------------------------------------- *)

let IDELIC_ARTIN_MAP_CYCLIC = prove
 (`!k:A ring l:B ring h.
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h)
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
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abelian_group(galois_group(k,l) (h:A->B))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CYCLIC_IMP_ABELIAN_GROUP]; ALL_TAC] THEN
  (* the ramified primes and the modulus m0 *)
  MP_TAC(SPEC_ALL NUMBER_FIELD_INERTIA_TRIVIAL_OUTSIDE_FINITE) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
  DISCH_THEN(X_CHOOSE_THEN `S:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL IDELE_FROBENIUS_OUTSIDE_KERNEL_EQ_NORMS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:A->bool` STRIP_ASSUME_TAC) THEN
  (* the Artin map: the Frobenius map of a representative adjusted for m0 *)
  MP_TAC(ISPECL
   [`unit_group(adele_ring(k:A ring))`; `galois_group(k,l) (h:A->B)`;
    `{x | idele_adjuster (k:A ring) m0 x (ring_1 k)}`;
    `group_setmul (unit_group(adele_ring k)) (principal_ideles k)
      (IMAGE (idelic_norm (k:A ring,l:B ring) h)
             (group_carrier(unit_group(adele_ring l))))`;
    `principal_ideles(k:A ring)`;
    `idele_frobenius_outside (k,l) (h:A->B) S`]
   GROUP_EPIMORPHISM_VIA_REPRESENTATIVES) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; ABELIAN_UNIT_GROUP; IDELE_ADJUSTER_ONE_SUBGROUP;
               PRINCIPAL_IDELES_SUBGROUP; PRINCIPAL_IDELES_SUBSET_NORM_GROUP;
               IDELE_FROBENIUS_OUTSIDE_HOMOMORPHISM] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IDELE_ADJUSTER_REPRESENTATIVE;
     IDELE_FROBENIUS_OUTSIDE_ADJUSTER_SURJECTIVE];
    ASM_SMT_TAC[]]);;
