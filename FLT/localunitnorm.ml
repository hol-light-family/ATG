(* ========================================================================= *)
(* Norms of local units at a prime of a Galois extension of number fields.   *)
(* For number fields k, l, l/k Galois via h, a nonzero prime P of O_k and    *)
(* a prime W of O_l over P, with the completions K_P, L_W, the embedding     *)
(* hw : K_P -> L_W, the units U_P, U_W of valuation 0, N = algebra_norm, e   *)
(* the ramification index and the decomposition group D_W cyclic             *)
(* (generator t), acting on L_W:                                             *)
(*                                                                           *)
(*   |H^0(D_W, L_W^x)| = |D_W|                                               *)
(*                  (DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_UNIT_GROUP),      *)
(*   |H^0(D_W, U_W)| = e, [U_P : N U_W] = e, U_P INTER N(L_W^x) = N U_W      *)
(*                  (DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_INTEGRAL_UNITS).  *)
(*                                                                           *)
(* For l/k cyclic and an idelic Artin map art with                           *)
(* the interface of IDELE_CARRY_LOCAL_RECIPROCITY, and jp                    *)
(* the local idele map at P: ker(art o jp) = N(L_W^x), the image             *)
(* of K_P^x is D_W and the image of U_P is I_W                               *)
(*                (DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE).        *)
(*                                                                           *)
(* The closure brings FLT/localfield_unitcoh.ml                              *)
(* (GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP) via                           *)
(* FLT/localfield_fundamental.ml.                                            *)
(* The last theorem needs FLT/idele_invariant_cyclic.ml (local reciprocity   *)
(* for the carry classes) and FLT/idele_frobenius.ml.                        *)
(* ========================================================================= *)

needs "FLT/first_inequality.ml";;
needs "FLT/localfield_fundamental.ml";;
needs "FLT/ideleclass_reciprocity.ml";;
needs "FLT/idelic_compositum.ml";;
needs "FLT/idele_frobenius.ml";;
needs "FLT/idele_invariant_cyclic.ml";;

(* ------------------------------------------------------------------------- *)
(* Index lemmas for integer-valued homomorphisms on an abelian group. The    *)
(* tower lemma is the multiplicativity of the index, [G:H] = [G:M] [M:H],    *)
(* in the form with quotient groups.                                         *)
(* ------------------------------------------------------------------------- *)

let QUOTIENT_GROUP_INDEX_TOWER = prove
 (`!(G:A group) (H:A->bool) (M:A->bool).
        abelian_group G /\ H subgroup_of G /\ M subgroup_of G /\
        H SUBSET M /\ FINITE(group_carrier(quotient_group G H))
        ==> CARD(group_carrier(quotient_group G H)) =
            CARD(group_carrier(quotient_group G M)) *
            CARD(group_carrier
                  (quotient_group (subgroup_generated G M) H))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (right_coset G (H:A->bool)) M subgroup_of quotient_group G H`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_HOMOMORPHIC_IMAGE; GROUP_HOMOMORPHISM_RIGHT_COSET;
      ABELIAN_GROUP_NORMAL_SUBGROUP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LAGRANGE_THEOREM_GROUP_COSETS] THEN
  BINOP_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_GROUP_COSETS_QUOTIENT_GROUP; CARD_EQ_SYM;
     CARD_EQ_CARD_IMP; FINITE_GROUP_COSETS; QUOTIENT_GROUP_CARRIER;
       ABELIAN_GROUP_NORMAL_SUBGROUP];
    AP_TERM_TAC THEN
    ASM_SIMP_TAC[QUOTIENT_GROUP; RIGHT_COSET_SUBGROUP_GENERATED;
                 CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
                   SUBGROUP_OF_SUBGROUP_GENERATED] THEN
    REWRITE_TAC[SIMPLE_IMAGE; ETA_AX]]);;

let QUOTIENT_GROUP_INTEGER_KERNEL_INDEX_LEMMA_1 = prove
 (`!(G:A group) (H:A->bool) (v:A->int) (f:num) (y:A).
        H subgroup_of G /\ group_homomorphism(G,integer_group) v /\
        (!w. w IN H ==> &f divides v w) /\ y IN H /\ v y = &f
        ==> group_setmul G {x | x IN group_carrier G /\ v x = &0} H =
            {x | x IN group_carrier G /\ &f divides v x}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_ZPOW) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_HOMOMORPHISM_INV) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GROUP_HOMOMORPHISM]) THEN
  REWRITE_TAC[INTEGER_GROUP; SUBSET; IN_UNIV] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INTEGER_GROUP; GROUP_ZPOW_INTEGER_GROUP]) THEN
  REWRITE_TAC[group_setmul; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `x:A` THEN EQ_TAC THENL
   [ASM_SMT_TAC[GROUP_MUL; subgroup_of];
    STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `c:int` o REWRITE_RULE[int_divides]) THEN
    EXISTS_TAC `group_mul G x (group_inv G (group_zpow G (y:A) c))` THEN
    ASM_SMT_TAC[GROUP_MUL; IN_SUBGROUP_ZPOW; GROUP_MUL_ASSOC;
      GROUP_MUL_LINV; GROUP_MUL_RID; subgroup_of]]);;

let QUOTIENT_GROUP_INTEGER_KERNEL_INDEX = prove
 (`!(G:A group) (H:A->bool) (U:A->bool) (v:A->int) (f:num) (e:num).
        abelian_group G /\ H subgroup_of G /\
        group_homomorphism(G,integer_group) v /\
        U = {x | x IN group_carrier G /\ v x = &0} /\
        (?z. z IN group_carrier G /\ v z = &1) /\
        (!y. y IN H ==> &f divides v y) /\ (?y. y IN H /\ v y = &f) /\
        ~(f = 0) /\ group_carrier(quotient_group G H) HAS_SIZE e * f
        ==> group_carrier(quotient_group (subgroup_generated G U) (U INTER H))
            HAS_SIZE e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl)) THEN
  SUBGOAL_THEN `{x | x IN group_carrier G /\ (v:A->int) x = &0} subgroup_of G`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:A group`; `integer_group`; `v:A->int`]
      SUBGROUP_GROUP_KERNEL) THEN
    ASM_REWRITE_TAC[group_kernel; INTEGER_GROUP];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL QUOTIENT_GROUP_INTEGER_KERNEL_INDEX_LEMMA_1) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G {x | x IN group_carrier G /\ (v:A->int) x = &0} H
    subgroup_of G`
  MP_TAC THENL
   [ASM_SMT_TAC[GROUP_SETMUL_NORMAL_SUBGROUP;
     ABELIAN_GROUP_NORMAL_SUBGROUP];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN
   `(H:A->bool) SUBSET {x | x IN group_carrier G /\ &f divides (v:A->int) x}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `v:A->int`; `f:num`]
    QUOTIENT_GROUP_INTEGER_DIVIDES_HAS_SIZE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[];
    DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
  MP_TAC(ISPECL [`G:A group`;
                 `{x | x IN group_carrier G /\ (v:A->int) x = &0}`;
                 `H:A->bool`] SECOND_GROUP_ISOMORPHISM_THEOREM) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th]) THEN
  REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(quotient_group G (H:A->bool))` THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
      SUBGROUP_OF_SUBGROUP_GENERATED; QUOTIENT_GROUP;
      RIGHT_COSET_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET;
      IN_ELIM_THM] THEN MESON_TAC[];
    ASM_SMT_TAC[EQ_MULT_LCANCEL; QUOTIENT_GROUP_INDEX_TOWER]]);;

(* ------------------------------------------------------------------------- *)
(* Tate H^0 of the units under a group D isomorphic to the Galois group of   *)
(* a cyclic extension of local fields, and the norm quotients K^x / N(L^x)   *)
(* and U_K / N(U_L) (units of valuation 0) as H^0.                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP_ISOMORPHIC = prove
 (`!(r:A ring) (lw:C ring) (hw:(A#A->bool)->C) (D:K group)
    (actD:K->C->C) (dd:K->C->C) (m:A->bool) (t:K).
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,lw) hw /\
        galois_extension(fraction_ring r,lw) hw /\
        group_isomorphism (D,galois_group(fraction_ring r,lw) hw) dd /\
        (!g x. g IN group_carrier D /\ x IN ring_carrier lw
               ==> actD g x = dd g x) /\
        t IN group_carrier D /\ subgroup_generated D {t} = D
        ==> group_carrier
             (FST(group_tate_cohomology_0 D
                   (unit_group lw,\n x. group_zpow (unit_group lw) x n)
                   actD))
            HAS_SIZE CARD(group_carrier D)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  MP_TAC(ISPECL
   [`galois_group(fraction_ring r,lw) (hw:(A#A->bool)->C)`; `D:K group`;
    `(unit_group lw,\n x. group_zpow (unit_group lw) x n)
     :C group#(int->C->C)`;
    `\(f:C->C) (x:C). f x`; `actD:K->C->C`; `dd:K->C->C`]
   GROUP_TATE_COHOMOLOGY_REINDEX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ABELIAN_UNIT_GROUP; CONJUNCT1 UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RING_UNIT_IN_CARRIER];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(D:K group)) =
    CARD(group_carrier
     (galois_group(fraction_ring r,lw) (hw:(A#A->bool)->C)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[CARD_EQ_CARD_IMP; FINITE_GALOIS_GROUP;
     CARD_EQ_GROUP_ISOMORPHIC_IMAGE];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP THEN
  MAP_EVERY EXISTS_TAC [`m:A->bool`; `(dd:K->C->C) t`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM SET_TAC[];
    ASM_SMT_TAC[SUBGROUP_GENERATED_BY_EPIMORPHIC_IMAGE; GROUP_EPIMORPHISM;
      group_image; IMAGE_CLAUSES; SING_SUBSET]]);;

let GROUP_TATE_COHOMOLOGY_0_UNIT_GROUP_NORM_QUOTIENT = prove
 (`!(kp:A ring) (lw:C ring) (hw:A->C) (D:K group) (actD:K->C->C)
    (nm:C->A).
        field kp /\ field lw /\ ring_monomorphism(kp,lw) hw /\
        FINITE(group_carrier D) /\
        {y | y IN ring_carrier lw /\
             !g. g IN group_carrier D ==> actD g y = y} =
        IMAGE hw (ring_carrier kp) /\
        (!g y. g IN group_carrier D /\ ring_unit lw y
               ==> ring_unit lw (actD g y)) /\
        (!y. y IN ring_carrier lw
             ==> nm y IN ring_carrier kp /\
                 hw(nm y) = ring_product lw (group_carrier D) (\g. actD g y)) /\
        (!x y. x IN ring_carrier lw /\ y IN ring_carrier lw
               ==> nm(ring_mul lw x y) = ring_mul kp (nm x) (nm y))
        ==> quotient_group (unit_group kp)
             (IMAGE nm (group_carrier(unit_group lw))) isomorphic_group
            FST(group_tate_cohomology_0 D
                 (unit_group lw,\n x. group_zpow (unit_group lw) x n) actD)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(kp,lw) (hw:A->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN `!y:C. ring_unit lw y ==> ring_unit kp ((nm:C->A) y)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_PRODUCT; FIELD_UNIT;
     RING_HOMOMORPHISM_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism(unit_group lw,unit_group kp) (nm:C->A)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
      IN_ELIM_THM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_homomorphism(unit_group kp,unit_group lw) (hw:A->C)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_UNIT_GROUP]; ALL_TAC] THEN
  REWRITE_TAC[group_tate_cohomology_0; module_on; quotient_module;
    group_image] THEN
  SUBGOAL_THEN
   `group_invariants D (unit_group lw,\n x. group_zpow (unit_group lw) x n)
     (actD:K->C->C) = IMAGE (hw:A->C) (group_carrier(unit_group kp))`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION]) THEN
    REWRITE_TAC[group_invariants; UNIT_GROUP; EXTENSION; IN_ELIM_THM;
                IN_IMAGE] THEN
    ASM_SMT_TAC[FIELD_UNIT; RING_HOMOMORPHISM_0;
      RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (group_module_norm D
            (unit_group lw,\n x. group_zpow (unit_group lw) x n)
            (actD:K->C->C))
          (group_carrier(unit_group lw)) =
    IMAGE (hw:A->C) (IMAGE (nm:C->A) (group_carrier(unit_group lw)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:C. x IN s ==> (f:C->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; o_THM; group_module_norm] THEN
    ASM_SMT_TAC[UNIT_GROUP_SUM; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[group_image]
    ISOMORPHIC_QUOTIENT_GROUP_MONOMORPHIC_IMAGE) THEN
  ASM_REWRITE_TAC[group_monomorphism] THEN CONJ_TAC THENL
   [REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ring_monomorphism; RING_UNIT_IN_CARRIER];
    ASM_SMT_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_UNIT_GROUP;
      SUBGROUP_GROUP_IMAGE; group_image]]);;

let GROUP_TATE_COHOMOLOGY_0_INTEGRAL_UNITS_NORM_QUOTIENT = prove
 (`!(kp:A ring) (lw:C ring) (hw:A->C) (D:K group) (actD:K->C->C)
    (nm:C->A) (vk:A->int) (vl:C->int) (e:num) (uk:A->bool) (ul:C->bool).
        field kp /\ field lw /\ ring_monomorphism(kp,lw) hw /\
        FINITE(group_carrier D) /\
        {y | y IN ring_carrier lw /\
             !g. g IN group_carrier D ==> actD g y = y} =
        IMAGE hw (ring_carrier kp) /\
        group_homomorphism(unit_group kp,integer_group) vk /\
        group_homomorphism(unit_group lw,integer_group) vl /\
        ~(e = 0) /\ (!a. ring_unit kp a ==> vl(hw a) = &e * vk a) /\
        (!g y. g IN group_carrier D /\ ring_unit lw y
               ==> ring_unit lw (actD g y) /\
                   (vl y = &0 ==> vl(actD g y) = &0)) /\
        (!y. ring_unit lw y
             ==> ring_unit kp (nm y) /\ (vl y = &0 ==> vk(nm y) = &0) /\
                 hw(nm y) = ring_product lw (group_carrier D) (\g. actD g y)) /\
        (!x y. ring_unit lw x /\ ring_unit lw y
               ==> nm(ring_mul lw x y) = ring_mul kp (nm x) (nm y)) /\
        uk = {x | ring_unit kp x /\ vk x = &0} /\
        ul = {x | ring_unit lw x /\ vl x = &0}
        ==> quotient_group (subgroup_generated (unit_group kp) uk)
             (IMAGE nm ul) isomorphic_group
            FST(group_tate_cohomology_0 D
                 (subgroup_generated (unit_group lw) ul,
                  \n x. group_zpow (subgroup_generated (unit_group lw) ul) x n)
                 actD)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ring_homomorphism(kp,lw) (hw:A->C)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:A. x IN uk <=> ring_unit kp x /\ (vk:A->int) x = &0) /\
    (!y:C. y IN ul <=> ring_unit lw y /\ (vl:C->int) y = &0) /\
    uk subgroup_of unit_group kp /\ ul subgroup_of unit_group lw`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`unit_group(kp:A ring)`; `integer_group`; `vk:A->int`]
        SUBGROUP_GROUP_KERNEL);
      MP_TAC(ISPECL [`unit_group(lw:C ring)`; `integer_group`; `vl:C->int`]
        SUBGROUP_GROUP_KERNEL)] THEN
    ASM_REWRITE_TAC[group_kernel; INTEGER_GROUP; UNIT_GROUP; IN_ELIM_THM];
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_var o lhs o concl)))] THEN
  ASM_SIMP_TAC[group_tate_cohomology_0; module_on; quotient_module; group_image;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  SUBGOAL_THEN
   `group_invariants D (subgroup_generated (unit_group lw) ul,
      \n x. group_zpow (subgroup_generated (unit_group lw) ul) x n)
     (actD:K->C->C) = IMAGE (hw:A->C) uk`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[group_invariants; CARRIER_SUBGROUP_GENERATED_SUBGROUP]
     THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [EXTENSION])
        THEN
    REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN DISCH_TAC THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE]
      THEN
    ASM_SMT_TAC[FIELD_UNIT; RING_HOMOMORPHISM_0; INT_ENTIRE;
      RING_UNIT_HOMOMORPHIC_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (group_module_norm D
            (subgroup_generated (unit_group lw) ul,
             \n x. group_zpow (subgroup_generated (unit_group lw) ul) x n)
            (actD:K->C->C)) ul =
    IMAGE (hw:A->C) (IMAGE (nm:C->A) ul)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM IMAGE_o] THEN
    MATCH_MP_TAC(SET_RULE
     `(!x:C. x IN s ==> (f:C->C) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
    ASM_SMT_TAC[o_THM; group_module_norm; GROUP_SUM_SUBGROUP_GENERATED;
      UNIT_GROUP_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(subgroup_generated (unit_group kp) uk,
                       subgroup_generated (unit_group lw) ul) (hw:A->C) /\
    group_homomorphism(subgroup_generated (unit_group lw) ul,
                       subgroup_generated (unit_group kp) uk) (nm:C->A)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_BETWEEN_SUBGROUPS;
        GROUP_HOMOMORPHISM_UNIT_GROUP; SUBSET; FORALL_IN_IMAGE; INT_MUL_RZERO;
        RING_UNIT_HOMOMORPHIC_IMAGE];
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                   CONJUNCT2 SUBGROUP_GENERATED; UNIT_GROUP; SUBSET;
                   FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ISOMORPHIC_QUOTIENT_GROUP_MONOMORPHIC_IMAGE; group_image;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP; group_monomorphism; ring_monomorphism;
    RING_UNIT_IN_CARRIER; ABELIAN_GROUP_NORMAL_SUBGROUP;
    ABELIAN_SUBGROUP_GENERATED; ABELIAN_UNIT_GROUP; SUBGROUP_GROUP_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Completions of number fields: uniformizers, valuations of norms.          *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_ADIC_COMPLETION_UNIFORMIZER = prove
 (`!(k:A ring) (P:A->bool).
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> ?z. ring_unit
                 (fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 z /\
                dedekind_valuation
                 (adic_completion_ring (ring_of_integers k) P,
                  fraction_ring(adic_completion_ring (ring_of_integers k) P))
                 (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                   {a | ring_regular
                         (adic_completion_ring (ring_of_integers k) P) a})
                 (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                   (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))
                 z = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain(ring_of_integers (k:A ring)) /\
    ~(P = {ring_0(ring_of_integers k)})`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
         DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
         DEDEKIND_ADIC_COMPLETION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `field (fraction_ring(adic_completion_ring
                (ring_of_integers (k:A ring)) (P:A->bool)))` ASSUME_TAC
  THENL [ASM_SMT_TAC[field_of_fractions]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
         DEDEKIND_PRIME_IDEAL_UNIFORMIZER) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ideal_valuation (ring_of_integers (k:A ring)) P
    (ideal_generated (ring_of_integers (k:A ring)) {t0:A}) = 1 /\
    ~(t0 = ring_0 (k:A ring)) /\ t0 IN ring_carrier
      (ring_of_integers (k:A ring))`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_ideal (ring_of_integers (k:A ring)) (P:A->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC PRIME_IMP_RING_IDEAL THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(t0:A) IN ring_carrier (ring_of_integers (k:A ring))`
      ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_IDEAL_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC IDEAL_VALUATION_UNIQUE THEN
      ASM_SIMP_TAC[IDEAL_POW_1; ARITH_RULE `SUC 1 = 2`] THEN CONJ_TAC THENL
       [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM_REWRITE_TAC[SING_SUBSET];
        REWRITE_TAC[SUBSET; NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `t0:A` THEN
        ASM_SMT_TAC[IDEAL_GENERATED_INC]];
      ASM_SMT_TAC[IN_RING_IDEAL_0; RING_IDEAL_IDEAL_POW; RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `t0:A`]
    DEDEKIND_ADIC_COMPLETION_VALUATION_FRACTIONATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_OF_INTEGERS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `ring_fractionate (adic_completion_ring
                      (ring_of_integers (k:A ring)) (P:A->bool))
                {a | ring_regular
                 (adic_completion_ring (ring_of_integers k) P) a}
          (adic_completion_ring_map (ring_of_integers (k:A ring))
           (P:A->bool) (t0:A))` THEN
  ASM_SIMP_TAC[FIELD_UNIT] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  ASM_MESON_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
                RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
                  RING_OF_INTEGERS]);;

let NUMBER_FIELD_COMPLETION_UNIT_VALUATION_NORM = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool)
    (kp:adic_number ring)
    (lw:adic_number_b ring)
    (hw:adic_number->
        adic_number_b)
    (vp:adic_number->int)
    (vw:adic_number_b->int).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        kp = fraction_ring(adic_completion_ring (ring_of_integers k) P) /\
        lw = fraction_ring(adic_completion_ring (ring_of_integers l) W) /\
        hw = adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
              h P W /\
        vp = dedekind_valuation
              (adic_completion_ring (ring_of_integers k) P,kp)
              (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
                {a | ring_regular
                      (adic_completion_ring (ring_of_integers k) P) a})
              (ideal_generated (adic_completion_ring (ring_of_integers k) P)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                       P)) /\
        vw = dedekind_valuation
              (adic_completion_ring (ring_of_integers l) W,lw)
              (ring_fractionate (adic_completion_ring (ring_of_integers l) W)
                {a | ring_regular
                      (adic_completion_ring (ring_of_integers l) W) a})
              (ideal_generated (adic_completion_ring (ring_of_integers l) W)
                (IMAGE (adic_completion_ring_map (ring_of_integers l) W)
                       W))
        ==> group_homomorphism(unit_group kp,integer_group) vp /\
            (?z. ring_unit kp z /\ vp z = &1) /\
            (?w. ring_unit lw w /\ vw w = &1) /\
            (!y. ring_unit lw y
                 ==> ring_unit kp (algebra_norm(kp,lw) hw y) /\
                     vp(algebra_norm(kp,lw) hw y) =
                     &(residue_degree (ring_of_integers k,ring_of_integers l)
                        h W) * vw y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(W = {ring_0(l:B ring)})` ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_PRIME_IDEAL_ABOVE; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `W:B->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GROUP_HOMOMORPHISM; INTEGER_GROUP; SUBSET; IN_UNIV;
                UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[DEDEKIND_VALUATION_MUL; FIELD_UNIT; field_of_fractions];
    ASM_SIMP_TAC[NUMBER_FIELD_ADIC_COMPLETION_UNIFORMIZER];
    ASM_SIMP_TAC[NUMBER_FIELD_ADIC_COMPLETION_UNIFORMIZER];
    ASM_SMT_TAC[FIELD_UNIT; NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT;
      NUMBER_FIELD_ADIC_COMPLETION_NORM_VALUATION; field_of_fractions]]);;

let IMAGE_EQ_IMP_FUN_IN = prove
 (`!(f:A->B) s t. IMAGE f s = t ==> !x. x IN s ==> f x IN t`,
  SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition group at a prime W over P, cyclic with generator t:     *)
(* |H^0(D_W, L_W^x)| = |D_W|, and for the units U_P, U_W of valuation 0      *)
(* [U_P : N U_W] = e, U_P INTER N(L_W^x) = N U_W and |H^0(D_W, U_W)| = e.    *)
(* For l/k cyclic: the local image of the Artin map.                         *)
(* ------------------------------------------------------------------------- *)

let DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_UNIT_GROUP = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool) (t:B->B)
   (kp:adic_number ring)
   (lw:adic_number_b ring)
   (hw:adic_number->
       adic_number_b).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        t IN group_carrier(decomposition_group(k,l) h W) /\
        subgroup_generated (decomposition_group(k,l) h W) {t} =
        decomposition_group(k,l) h W /\
        kp = fraction_ring(adic_completion_ring (ring_of_integers k) P) /\
        lw = fraction_ring(adic_completion_ring (ring_of_integers l) W) /\
        hw = adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
              h P W
        ==> group_carrier
             (FST(group_tate_cohomology_0 (decomposition_group(k,l) h W)
                   (unit_group lw,\n x. group_zpow (unit_group lw) x n)
                   (\f y. adic_completion_field_hom
                           (ring_of_integers l,ring_of_integers l) f W W y)))
            HAS_SIZE CARD(group_carrier(decomposition_group(k,l) h W)) /\
            group_carrier
             (quotient_group (unit_group kp)
               (IMAGE (algebra_norm (kp,lw) hw)
                      (group_carrier(unit_group lw))))
            HAS_SIZE CARD(group_carrier(decomposition_group(k,l) h W))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
              MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `FINITE(group_carrier(decomposition_group(k,l) (h:A->B) W))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_FINITENESS; GROUP_ISOMORPHISM_IMP_ISOMORPHIC;
     FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier
     (FST(group_tate_cohomology_0 (decomposition_group(k,l) h W)
       (unit_group(fraction_ring(adic_completion_ring (ring_of_integers l) W)),
        \n x. group_zpow
               (unit_group(fraction_ring
                 (adic_completion_ring (ring_of_integers l) W))) x n)
       (\f y. adic_completion_field_hom
               (ring_of_integers l,ring_of_integers l) f W W y)))
    HAS_SIZE CARD(group_carrier(decomposition_group(k,l) (h:A->B) W))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP_ISOMORPHIC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
    `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`;
    `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
      (h:A->B) P W`;
    `decomposition_group(k,l) (h:A->B) W`;
    `\(f:B->B) (y:adic_number_b).
       adic_completion_field_hom (ring_of_integers l,ring_of_integers l)
        f W W y`;
    `algebra_norm
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P),
       fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W))
      (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
        (h:A->B) P W)`]
   GROUP_TATE_COHOMOLOGY_0_UNIT_GROUP_NORM_QUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALGEBRA_TRACE_NORM_IN_CARRIER] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          (h:A->B) P W`;
        `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
        `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`]
       GALOIS_EXTENSION_EQ_FIXED_FIELD) THEN
      ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2 o
                  GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
      REWRITE_TAC[fixed_field; FORALL_IN_IMAGE; EXTENSION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[];
      REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `g:B->B` o MATCH_MP
                  IMAGE_EQ_IMP_FUN_IN o
                  CONJUNCT1 o CONJUNCT2 o
                  GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
      ASM_REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
                 CONJUNCT1 o CONJUNCT2) THEN
      DISCH_THEN(MP_TAC o SPEC `y:adic_number_b` o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_UNIT_HOMOMORPHIC_IMAGE)) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      ASM_SMT_TAC[NUMBER_FIELD_COMPLETION_NORM_PRODUCT];
      ASM_SMT_TAC[ALGEBRA_NORM_MUL; RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP ISOMORPHIC_GROUP_HAS_ORDER th])
    THEN ASM_REWRITE_TAC[]]);;

let DECOMPOSITION_GROUP_INTEGRAL_UNITS_NORM_INDEX_LEMMA_1 = prove
 (`!(G:A group) (n:num) (m:num).
        group_carrier G HAS_SIZE n * m ==> ~(m = 0) /\ ~(n = 0)`,
  ASM_SMT_TAC[HAS_SIZE_0; GROUP_ID]);;

let DECOMPOSITION_GROUP_INTEGRAL_UNITS_NORM_INDEX = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool) (t:B->B)
   (kp:adic_number ring)
   (lw:adic_number_b ring)
   (hw:adic_number->
       adic_number_b)
   (up:adic_number->bool)
   (uw:adic_number_b->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        t IN group_carrier(decomposition_group(k,l) h W) /\
        subgroup_generated (decomposition_group(k,l) h W) {t} =
        decomposition_group(k,l) h W /\
        kp = fraction_ring(adic_completion_ring (ring_of_integers k) P) /\
        lw = fraction_ring(adic_completion_ring (ring_of_integers l) W) /\
        hw = adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
              h P W /\
        up = {c | ring_unit kp c /\
                  dedekind_valuation
                   (adic_completion_ring (ring_of_integers k) P,kp)
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) P) a})
                   (ideal_generated
                     (adic_completion_ring (ring_of_integers k) P)
                     (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                            P))
                   c = &0} /\
        uw = {y | ring_unit lw y /\
                  dedekind_valuation
                   (adic_completion_ring (ring_of_integers l) W,lw)
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers l) W)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) W) a})
                   (ideal_generated
                     (adic_completion_ring (ring_of_integers l) W)
                     (IMAGE (adic_completion_ring_map (ring_of_integers l) W)
                            W))
                   y = &0}
        ==> group_carrier
             (quotient_group (subgroup_generated (unit_group kp) up)
               (IMAGE (algebra_norm (kp,lw) hw) uw))
            HAS_SIZE
            ramification_index (ring_of_integers k,ring_of_integers l) h W /\
            up INTER IMAGE (algebra_norm (kp,lw) hw)
                           (group_carrier(unit_group lw)) =
            IMAGE (algebra_norm (kp,lw) hw) uw`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhs o concl))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
    `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P)`;
      `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W)`;
      `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
       (h:A->B) P W`] NUMBER_FIELD_COMPLETION_UNIT_VALUATION_NORM) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_UNWIND_THM2] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `z:adic_number` STRIP_ASSUME_TAC)
      (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `w:adic_number_b` STRIP_ASSUME_TAC)
      (LABEL_TAC "nv")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
    `t:B->B`; `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      P)`; `fraction_ring(adic_completion_ring (ring_of_integers (l:B ring))
      W)`; `adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
       (h:A->B) P W`] DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_UNIT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
              DECOMPOSITION_GROUP_INTEGRAL_UNITS_NORM_INDEX_LEMMA_1) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
              MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_IMAGE; UNIT_GROUP] THEN
    ASM_SMT_TAC[INT_ENTIRE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `group_homomorphism(unit_group(fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring))
     W)),unit_group(fraction_ring(adic_completion_ring (ring_of_integers (k:A
     ring)) P)))
     (algebra_norm(fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring)) P),
      fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W))
     (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
       (h:A->B) P W))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; SUBSET; FORALL_IN_IMAGE;
      IN_ELIM_THM; ALGEBRA_NORM_MUL; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`unit_group(fraction_ring(adic_completion_ring (ring_of_integers (k:A
     ring)) P))`;
    `IMAGE (algebra_norm(fraction_ring(adic_completion_ring (ring_of_integers
      (k:A ring)) P),
      fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W))
     (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
       (h:A->B) P W))
       (group_carrier(unit_group(fraction_ring(adic_completion_ring
         (ring_of_integers (l:B ring)) W))))`;
    `{c | ring_unit (fraction_ring(adic_completion_ring (ring_of_integers (k:A
      ring)) P)) c /\
          (dedekind_valuation
     (adic_completion_ring (ring_of_integers (k:A ring)) P,
      fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
     (ideal_generated (adic_completion_ring (ring_of_integers k) P)
       (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))) c = &0}`;
    `dedekind_valuation
     (adic_completion_ring (ring_of_integers (k:A ring)) P,
      fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
     (ideal_generated (adic_completion_ring (ring_of_integers k) P)
       (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))`;
         `residue_degree (ring_of_integers k,ring_of_integers l) (h:A->B) W`;
         `ramification_index (ring_of_integers k,ring_of_integers l) (h:A->B)
         W`] QUOTIENT_GROUP_INTEGER_KERNEL_INDEX) THEN
  ANTS_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ABELIAN_UNIT_GROUP];
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
    REWRITE_TAC[group_image];
    ASM_REWRITE_TAC[];
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    EXISTS_TAC `z:adic_number` THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    REWRITE_TAC[FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[int_divides];
    EXISTS_TAC `(algebra_norm(fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) P),
      fraction_ring(adic_completion_ring (ring_of_integers (l:B ring)) W))
     (adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
       (h:A->B) P W)) w` THEN
    ASM_SIMP_TAC[INT_MUL_RID; FUN_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_INTEGRAL_UNITS_LEMMA2 = prove
 (`!(r:B ring) (g:B->B) (W:B->bool).
        ring_monomorphism(r,r) g /\ W SUBSET ring_carrier r /\ IMAGE g W = W
        ==> {x | x IN ring_carrier r /\ g x IN W} = W`,
  REWRITE_TAC[ring_monomorphism] THEN SET_TAC[]);;

let DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_INTEGRAL_UNITS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) (P:A->bool) (W:B->bool) (t:B->B)
   (kp:adic_number ring)
   (lw:adic_number_b ring)
   (hw:adic_number->
       adic_number_b)
   (up:adic_number->bool)
   (uw:adic_number_b->bool).
        number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
        galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
        t IN group_carrier(decomposition_group(k,l) h W) /\
        subgroup_generated (decomposition_group(k,l) h W) {t} =
        decomposition_group(k,l) h W /\
        kp = fraction_ring(adic_completion_ring (ring_of_integers k) P) /\
        lw = fraction_ring(adic_completion_ring (ring_of_integers l) W) /\
        hw = adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
              h P W /\
        up = {c | ring_unit kp c /\
                  dedekind_valuation
                   (adic_completion_ring (ring_of_integers k) P,kp)
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers k) P)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) P) a})
                   (ideal_generated
                     (adic_completion_ring (ring_of_integers k) P)
                     (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                            P))
                   c = &0} /\
        uw = {y | ring_unit lw y /\
                  dedekind_valuation
                   (adic_completion_ring (ring_of_integers l) W,lw)
                   (ring_fractionate
                     (adic_completion_ring (ring_of_integers l) W)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers l) W) a})
                   (ideal_generated
                     (adic_completion_ring (ring_of_integers l) W)
                     (IMAGE (adic_completion_ring_map (ring_of_integers l) W)
                            W))
                   y = &0}
        ==> group_carrier
             (FST(group_tate_cohomology_0 (decomposition_group(k,l) h W)
                   (subgroup_generated (unit_group lw) uw,
                    \n x. group_zpow (subgroup_generated (unit_group lw) uw)
                                     x n)
                   (\f y. adic_completion_field_hom
                           (ring_of_integers l,ring_of_integers l) f W W y)))
            HAS_SIZE
            ramification_index (ring_of_integers k,ring_of_integers l) h W /\
            group_carrier
             (quotient_group (subgroup_generated (unit_group kp) up)
               (IMAGE (algebra_norm (kp,lw) hw) uw))
            HAS_SIZE
            ramification_index (ring_of_integers k,ring_of_integers l) h W /\
            up INTER IMAGE (algebra_norm (kp,lw) hw)
                           (group_carrier(unit_group lw)) =
            IMAGE (algebra_norm (kp,lw) hw) uw`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP
    DECOMPOSITION_GROUP_INTEGRAL_UNITS_NORM_INDEX th) THEN
                       STRIP_ASSUME_TAC th) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC(CONJUNCT1 th)) THEN
  X_CHOOSE_THEN `vp:adic_number->int`
   (fun th -> SUBST_ALL_TAC(SYM th) THEN ASSUME_TAC th) (ISPEC
   `dedekind_valuation
     (adic_completion_ring (ring_of_integers (k:A ring)) P,
      (kp:adic_number ring))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
     (ideal_generated (adic_completion_ring (ring_of_integers k) P)
       (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))`
   EXISTS_REFL) THEN
  X_CHOOSE_THEN `vw:adic_number_b->int`
   (fun th -> SUBST_ALL_TAC(SYM th) THEN ASSUME_TAC th) (ISPEC
   `dedekind_valuation
     (adic_completion_ring (ring_of_integers (l:B ring)) W,
      (lw:adic_number_b ring))
     (ring_fractionate (adic_completion_ring (ring_of_integers l) W)
       {a | ring_regular (adic_completion_ring (ring_of_integers l) W) a})
     (ideal_generated (adic_completion_ring (ring_of_integers l) W)
       (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W))`
   EXISTS_REFL) THEN
  SUBGOAL_THEN
   `ring_monomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_RING_OF_INTEGERS;
     FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; NUMBER_FIELD_IMP_FIELD; RING_1;
     RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_COMPLETION_GALOIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[field_extension] o
              MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
  SUBGOAL_THEN `FINITE(group_carrier(decomposition_group(k:A ring,l:B ring)
    (h:A->B) W))` ASSUME_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_FINITENESS; GROUP_ISOMORPHISM_IMP_ISOMORPHIC;
     FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier (lw:adic_number_b ring) /\
         !g. g IN group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
           W) ==>
             adic_completion_field_hom (ring_of_integers (l:B
               ring),ring_of_integers l)
        g W W y = y} =
    IMAGE hw (ring_carrier (kp:adic_number ring))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers
      k,ring_of_integers l)
        (h:A->B) P W`; `fraction_ring(adic_completion_ring (ring_of_integers
          (k:A ring)) P)`; `fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) W)`] GALOIS_EXTENSION_EQ_FIXED_FIELD)
          THEN
    ASM_SIMP_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2 o
                GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
    REWRITE_TAC[fixed_field; FORALL_IN_IMAGE; EXTENSION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_COMPLETION_UNIT_VALUATION_NORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "nv")))) THEN
  SUBGOAL_THEN `group_homomorphism(unit_group
    (lw:adic_number_b ring),integer_group)
    (vw:adic_number_b->int)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; GROUP_HOMOMORPHISM;
      INTEGER_GROUP; SUBSET; IN_UNIV; UNIT_GROUP; IN_ELIM_THM; FIELD_UNIT;
      DEDEKIND_VALUATION_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `ring_of_integers l:B ring`;
                 `h:A->B`; `W:B->bool`] DEDEKIND_RAMIFICATION_INDEX_NONZERO)
                   THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!c:adic_number. ring_unit
     (kp:adic_number ring) c
      ==> (vw:adic_number_b->int) (hw c) =
          &(ramification_index (ring_of_integers (k:A ring),ring_of_integers
            (l:B ring))
      (h:A->B) W) * (vp:adic_number->int) c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(g:B->B) (y:adic_number_b).
      g IN group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B) W) /\
        ring_unit (lw:adic_number_b ring) y
      ==> ring_unit lw (adic_completion_field_hom (ring_of_integers (l:B
        ring),ring_of_integers l)
        g W W y) /\
          ((vw:adic_number_b->int) y = &0 ==>
           vw
         (adic_completion_field_hom (ring_of_integers (l:B
         ring),ring_of_integers l)
        g W W y) = &0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `g:B->B` THEN X_GEN_TAC
     `y:adic_number_b` THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `g:B->B` o MATCH_MP
                  IMAGE_EQ_IMP_FUN_IN o
                  CONJUNCT1 o CONJUNCT2 o
                  GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
      ASM_REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN
      DISCH_THEN(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM o
                 CONJUNCT1 o CONJUNCT2) THEN
      DISCH_THEN(MP_TAC o SPEC `y:adic_number_b` o
        MATCH_MP (REWRITE_RULE[IMP_CONJ] RING_UNIT_HOMOMORPHIC_IMAGE)) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
      DISCH_TAC THEN
      SUBGOAL_THEN `(g:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\
                    IMAGE g W = W` STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(g:B->B) IN group_carrier(decomposition_group(k:A ring,l:B
         ring) (h:A->B) W)` THEN
        REWRITE_TAC[DECOMPOSITION_GROUP; IN_ELIM_THM];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `g:B->B`]
        GALOIS_GROUP_RING_OF_INTEGERS_RING_AUTOMORPHISM) THEN
      ASM_REWRITE_TAC[ring_automorphism] THEN
      DISCH_THEN(ASSUME_TAC o MATCH_MP RING_ISOMORPHISM_IMP_MONOMORPHISM) THEN
      MP_TAC(ISPECL [`ring_of_integers (l:B ring)`; `g:B->B`; `W:B->bool`]
        DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_INTEGRAL_UNITS_LEMMA2) THEN
      ASM_SMT_TAC[PRIME_IDEAL_IMP_SUBSET; FIELD_UNIT;
        DEDEKIND_ADIC_COMPLETION_FIELD_HOM_VALUATION; DEDEKIND_RING_OF_INTEGERS;
        RING_OF_INTEGERS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`kp:adic_number ring`; `lw:adic_number_b ring`;
    `hw:adic_number-> adic_number_b`;
    `decomposition_group(k:A ring,l:B ring) (h:A->B) W`;
    `\(f:B->B) (y:adic_number_b).
        adic_completion_field_hom
         (ring_of_integers (l:B ring),ring_of_integers l) f W W y`;
    `algebra_norm (kp:adic_number ring, lw:adic_number_b ring) hw`;
    `vp:adic_number->int`; `vw:adic_number_b->int`;
    `ramification_index
      (ring_of_integers (k:A ring),ring_of_integers (l:B ring)) (h:A->B) W`;
    `up:adic_number->bool`; `uw:adic_number_b->bool`]
    GROUP_TATE_COHOMOLOGY_0_INTEGRAL_UNITS_NORM_QUOTIENT) THEN
  ASM_SMT_TAC[ISOMORPHIC_GROUP_HAS_ORDER; NUMBER_FIELD_COMPLETION_NORM_PRODUCT;
    RING_UNIT_IN_CARRIER; ALGEBRA_NORM_MUL; RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let LOCAL_ARTIN_IMAGE_HV_TEXT =
`!(k:A ring) (l:B ring) (h:A->B)
(art:((A->complex)->complex)#
    ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
(P:A->bool) (W:B->bool)
(kp:((num->A->bool)#(num->A->bool)->bool)ring)
(lw:((num->B->bool)#(num->B->bool)->bool)ring)
(hw:((num->A->bool)#(num->A->bool)->bool)->
   ((num->B->bool)#(num->B->bool)->bool))
(up:((num->A->bool)#(num->A->bool)->bool)->bool)
(jp:((num->A->bool)#(num->A->bool)->bool)->
   ((A->complex)->complex)#
   ((A->bool)->(num->A->bool)#(num->A->bool)->bool)).
    number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
    galois_extension(k,l) h /\ cyclic_group(galois_group(k,l) h) /\
    group_homomorphism(unit_group(adele_ring k),galois_group(k,l) h)
     art /\
    (!x. x IN principal_ideles k
         ==> art x = group_id(galois_group(k,l) h)) /\
    (?S m0.
       FINITE S /\
       (!P. P IN S
            ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})) /\
       (!P Q. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
              ~(P IN S) /\
              prime_ideal (ring_of_integers l) Q /\ IMAGE h P SUBSET Q
              ==> group_carrier(inertia_group(k,l) h
                                 (ring_of_integers l) Q) = {I}) /\
       ring_ideal (ring_of_integers k) m0 /\ ~(m0 = {ring_0 k}) /\
       (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            m0 SUBSET P
            ==> P IN S) /\
       !x. idele_adjuster k m0 x (ring_1 k)
           ==> art x = idele_frobenius_outside (k,l) h S x) /\
    prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
    prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
    kp = fraction_ring(adic_completion_ring (ring_of_integers k) P) /\
    lw = fraction_ring(adic_completion_ring (ring_of_integers l) W) /\
    hw = adic_completion_field_hom (ring_of_integers k,ring_of_integers l)
          h P W /\
    up = {c | ring_unit kp c /\
              dedekind_valuation
               (adic_completion_ring (ring_of_integers k) P,kp)
               (ring_fractionate
                 (adic_completion_ring (ring_of_integers k) P)
                 {a | ring_regular
                       (adic_completion_ring (ring_of_integers k) P) a})
               (ideal_generated
                 (adic_completion_ring (ring_of_integers k) P)
                 (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                        P))
               c = &0} /\
    jp = (\c. (ring_1(infinite_adele_ring k),
               RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                ~(Q = {ring_0 k})}
                (\Q. if Q = P then c
                     else ring_1(fraction_ring(adic_completion_ring
                                               (ring_of_integers k) Q)))))
    ==> (!c. c IN group_carrier(unit_group kp)
             ==> (art(jp c) = group_id(galois_group(k,l) h) <=>
                  c IN IMAGE (algebra_norm (kp,lw) hw)
                             (group_carrier(unit_group lw)))) /\
        IMAGE (art o jp) (group_carrier(unit_group kp)) =
        group_carrier(decomposition_group(k,l) h W) /\
        IMAGE (art o jp) up =
        group_carrier(inertia_group(k,l) h (ring_of_integers l) W)`;;

let LOCAL_ARTIN_IMAGE_HV23_H3S_GOAL =
  let vs,bod =
    strip_forall LOCAL_ARTIN_IMAGE_HV_TEXT
  in list_mk_forall(vs,mk_imp(fst(dest_imp bod),
  `!c. c IN (up:((num->A->bool)#(num->A->bool)->bool)->bool)
       ==> (art:((A->complex)->complex)#
                ((A->bool)->(num->A->bool)#(num->A->bool)->bool)->B->B)
            ((jp:((num->A->bool)#(num->A->bool)->bool)->
                 ((A->complex)->complex)#
                 ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) c)
           IN group_carrier(inertia_group(k:A ring,l:B ring) (h:A->B)
                             (ring_of_integers l) (W:B->bool))`));;

let LOCAL_ARTIN_IMAGE_HV23_H3S =
  prove(LOCAL_ARTIN_IMAGE_HV23_H3S_GOAL,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  X_GEN_TAC `c:adic_number` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_unit (fraction_ring(adic_completion_ring (ring_of_integers k) P))
     (c:adic_number) /\
    dedekind_valuation
     (adic_completion_ring (ring_of_integers k) P,
      fraction_ring(adic_completion_ring (ring_of_integers (k:A ring)) P))
     (ring_fractionate (adic_completion_ring (ring_of_integers k) P)
       {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a})
     (ideal_generated (adic_completion_ring (ring_of_integers k) P)
       (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P)) c = &0`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(c:adic_number) IN (up:adic_number->bool)` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `frobenius_element (k:A ring,l:B ring) (h:A->B) (ring_of_integers l)
      (W:B->bool) IN group_carrier(galois_group(k,l) h) /\
    (!x. x IN ring_carrier(ring_of_integers l)
         ==> ring_sub l (frobenius_element (k,l) h (ring_of_integers l) W x)
              (ring_pow l x (ideal_norm (ring_of_integers k) P)) IN W)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`;
                   `W:B->bool`] NUMBER_FIELD_FROBENIUS_ELEMENT_CONGRUENCE)
                     THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD]; ALL_TAC] THEN
    DISCH_THEN(fun th -> CONJ_TAC THENL
     [MP_TAC(CONJUNCT1 th) THEN REWRITE_TAC[decomposition_group] THEN
      MESON_TAC[GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; SUBSET];
      ACCEPT_TAC(CONJUNCT2 th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(art:adele->B->B)
    ((jp:adic_number->
         adele) c)
    IN group_carrier(galois_group(k:A ring,l:B ring) h)`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `group_homomorphism(unit_group(adele_ring k),
                         galois_group(k:A ring,l:B ring) h)
      (art:adele->B->B)` THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `P:A->bool`] LOCAL_IDELES_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `art:adele->B->B`;
    `P:A->bool`; `W:B->bool`;
    `frobenius_element (k:A ring,l:B ring) (h:A->B) (ring_of_integers l)
      (W:B->bool)`; `c:adic_number`]
   IDELIC_ARTIN_MAP_LOCAL_INERTIA_CYCLIC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[finite_adele_valuation; RESTRICTION; IN_ELIM_THM;
                  GROUP_ZPOW_0] THEN
  UNDISCH_TAC
   `(art:adele->B->B)
    ((jp:adic_number->
         adele) c)
    IN group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[group_div; GROUP_INV_ID; GROUP_MUL_RID]);;

let LOCAL_ARTIN_IMAGE_HV24_H3E_GOAL =
  let vs,bod =
    strip_forall LOCAL_ARTIN_IMAGE_HV_TEXT in
  let ant,cl = dest_imp bod in
  let c1,c23 = dest_conj cl in
  list_mk_forall(vs,mk_imp(mk_conj(ant,c1),snd(dest_conj c23)));;

let LOCAL_ARTIN_IMAGE_LEMMA1 = prove
 (`!r (P:A->bool).
   dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r})
   ==> {c | ring_unit (fraction_ring(adic_completion_ring r P)) c /\
            dedekind_valuation
             (adic_completion_ring r P,
              fraction_ring(adic_completion_ring r P))
             (ring_fractionate (adic_completion_ring r P)
               {a | ring_regular (adic_completion_ring r P) a})
             (ideal_generated (adic_completion_ring r P)
               (IMAGE (adic_completion_ring_map r P) P))
             c = &0}
       subgroup_of unit_group(fraction_ring(adic_completion_ring r P))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD)
    THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(GEN_REWRITE_RULE I [field_of_fractions]
      (last(CONJUNCTS th)))) THEN
  REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
  ASM_SMT_TAC[RING_UNIT_1; RING_UNIT_INV; RING_UNIT_MUL; DEDEKIND_VALUATION_1;
    FIELD_UNIT; DEDEKIND_VALUATION_INV; DEDEKIND_VALUATION_MUL]);;

let LOCAL_ARTIN_IMAGE_LEMMA2 = prove
 (`!(G:A group) (H:B group) (f:A->B) (u:A->bool) (n:A->bool) (i:B->bool)
    (e:num).
      group_homomorphism(G,H) f /\ u subgroup_of G /\
      (!c. c IN u ==> (f c = group_id H <=> c IN n)) /\
      IMAGE f u SUBSET i /\ FINITE i /\ CARD i = e /\
      group_carrier(quotient_group (subgroup_generated G u) (u INTER n))
      HAS_SIZE e
      ==> IMAGE f u = i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_homomorphism(subgroup_generated G u,H) (f:A->B)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_image(subgroup_generated G u,H) (f:A->B) = IMAGE f u /\
    group_kernel(subgroup_generated G u,H) f = u INTER n`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_image; group_kernel; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      EXTENSION; IN_ELIM_THM; IN_INTER] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[SUBGROUP_GROUP_IMAGE; CARD_SUBSET_EQ;
    FIRST_GROUP_ISOMORPHISM_THEOREM; ISOMORPHIC_GROUP_CARD_EQ;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP; CARD_HAS_SIZE_CONG; HAS_SIZE]);;

let LOCAL_ARTIN_IMAGE_HV24_H3E =
  prove(LOCAL_ARTIN_IMAGE_HV24_H3E_GOAL,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> let a,b = CONJ_PAIR th in
    MAP_EVERY ASSUME_TAC (CONJUNCTS a) THEN LABEL_TAC "c1" b) THEN
  MP_TAC(SPEC_ALL LOCAL_ARTIN_IMAGE_HV23_H3S) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "incl")] THEN
  SUBGOAL_THEN `cyclic_group(decomposition_group(k:A ring,l:B ring) h W)`
  MP_TAC THENL
   [REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC CYCLIC_GROUP_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[cyclic_group; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `t:B->B` THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`; `t:B->B`;
    `kp:adic_number ring`; `lw:adic_number_b ring`;
    `hw:adic_number-> adic_number_b`; `up:adic_number->bool`;
    `{y | ring_unit (lw:adic_number_b ring) y /\
          dedekind_valuation
           (adic_completion_ring (ring_of_integers (l:B ring)) (W:B->bool),
            lw)
           (ring_fractionate
             (adic_completion_ring (ring_of_integers l) W)
             {a | ring_regular (adic_completion_ring (ring_of_integers l) W)
                   a})
           (ideal_generated
             (adic_completion_ring (ring_of_integers l) W)
             (IMAGE (adic_completion_ring_map (ring_of_integers l) W) W))
           y = &0}`]
   DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_INTEGRAL_UNITS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> let b,c = CONJ_PAIR(CONJUNCT2 th) in
    ASSUME_TAC(REWRITE_RULE[GSYM c] b)) THEN
  SUBGOAL_THEN
   `(up:adic_number->bool) subgroup_of unit_group(kp:adic_number ring)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC
    LOCAL_ARTIN_IMAGE_LEMMA1 THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS];
    ALL_TAC] THEN
  FIRST_ASSUM(LABEL_TAC "upsub" o REWRITE_RULE[SUBSET] o CONJUNCT1 o
              GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN
   `group_homomorphism
     (unit_group(kp:adic_number ring),
      galois_group(k:A ring,l:B ring) h)
     ((art:adele->B->B) o
      (jp:adic_number->
          adele))` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOCAL_IDELES_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(inertia_group(k:A ring,l:B ring) h
                          (ring_of_integers l) W))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `group_carrier(galois_group(k:A ring,l:B ring) h)` THEN
    REWRITE_TAC[inertia_group; GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET] THEN
    MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_DECOMPOSITION_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC(ISPECL [`unit_group(kp:adic_number ring)`;
    `galois_group(k:A ring,l:B ring) h`;
    `(art:adele->B->B) o (jp:adic_number-> adele)`; `up:adic_number->bool`;
    `IMAGE (algebra_norm
             (kp:adic_number ring,
              lw:adic_number_b ring)
             (hw:adic_number->
                 adic_number_b))
           (group_carrier(unit_group lw))`;
    `group_carrier(inertia_group(k:A ring,l:B ring) h (ring_of_integers l)
                    W)`;
    `ramification_index (ring_of_integers k,ring_of_integers l) (h:A->B)
      W`]
   LOCAL_ARTIN_IMAGE_LEMMA2) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `c:adic_number` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM] THEN USE_THEN "c1" MATCH_MP_TAC THEN
    USE_THEN "upsub" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
    USE_THEN "incl" ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let LOCAL_ARTIN_IMAGE_HV24_F27VS,LOCAL_ARTIN_IMAGE_HV24_F27ANTS =
  let vs,bod = strip_forall(concl IDELE_CARRY_LOCAL_RECIPROCITY) in
  vs,conjuncts(fst(dest_imp bod));;

let LOCAL_ARTIN_IMAGE_HV25_F27BODY =
  snd(strip_forall(concl IDELE_CARRY_LOCAL_RECIPROCITY));;

let LOCAL_ARTIN_IMAGE_HV25_F27CONCL =
  snd(dest_imp LOCAL_ARTIN_IMAGE_HV25_F27BODY);;

let LOCAL_ARTIN_IMAGE_HV25_PHV =
  mk_var("ph",type_of(el 7 LOCAL_ARTIN_IMAGE_HV24_F27VS));;

let LOCAL_ARTIN_IMAGE_HV25_VS =
  map (fun v -> if v = el 7 LOCAL_ARTIN_IMAGE_HV24_F27VS
                then LOCAL_ARTIN_IMAGE_HV25_PHV else v)
      LOCAL_ARTIN_IMAGE_HV24_F27VS;;

let LOCAL_ARTIN_IMAGE_HV25_ANTS =
  map (vsubst [LOCAL_ARTIN_IMAGE_HV25_PHV,el 7 LOCAL_ARTIN_IMAGE_HV24_F27VS])
      LOCAL_ARTIN_IMAGE_HV24_F27ANTS;;

let LOCAL_ARTIN_IMAGE_HV25_F27X_GOAL =
  let vs,bod = strip_forall LOCAL_ARTIN_IMAGE_HV_TEXT in
  let ant,_ = dest_imp bod in
  let av = el 3 LOCAL_ARTIN_IMAGE_HV25_VS
  and sv = el 5 LOCAL_ARTIN_IMAGE_HV25_VS
  and cv = el 6 LOCAL_ARTIN_IMAGE_HV25_VS
  and uv = el 8 LOCAL_ARTIN_IMAGE_HV25_VS in
  let eqa = mk_eq(mk_comb(av,`P:A->bool`),`W:B->bool`) in
  let f27c = vsubst [LOCAL_ARTIN_IMAGE_HV25_PHV,el 7 LOCAL_ARTIN_IMAGE_HV24_F27VS]
                    LOCAL_ARTIN_IMAGE_HV25_F27CONCL in
  list_mk_forall(vs,mk_imp(ant,
    list_mk_exists([av;sv;cv;LOCAL_ARTIN_IMAGE_HV25_PHV;uv],
      list_mk_conj
       (eqa::map (fun i -> el i LOCAL_ARTIN_IMAGE_HV25_ANTS) [4;5;9;10] @
        [f27c]))));;

let LOCAL_ARTIN_IMAGE_HV25_F27X =
  prove(LOCAL_ARTIN_IMAGE_HV25_F27X_GOAL,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[cyclic_group] o check (fun th ->
    concl th = `cyclic_group (galois_group(k:A ring,l:B ring) (h:A->B))`))
      THEN
  DISCH_THEN(X_CHOOSE_THEN `s:B->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
        ==> ?Q. prime_ideal (ring_of_integers l) Q /\
                IMAGE (h:A->B) p SUBSET Q`
  (LABEL_TAC "above") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`]
      NUMBER_FIELD_PRIME_IDEALS_ABOVE) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM]
    THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_exists(el 3
    LOCAL_ARTIN_IMAGE_HV25_VS,mk_conj(
    mk_eq(mk_comb(el 3
      LOCAL_ARTIN_IMAGE_HV25_VS,`P:A->bool`),`W:B->bool`),el
      9 LOCAL_ARTIN_IMAGE_HV25_ANTS)))
  (X_CHOOSE_THEN (el 3 LOCAL_ARTIN_IMAGE_HV25_VS)
   (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "a15"))) THENL
   [EXISTS_TAC `\p:A->bool. if p = P then W
                 else @Q:B->bool. prime_ideal (ring_of_integers l) Q /\
                                  IMAGE (h:A->B) p SUBSET Q` THEN
    REWRITE_TAC[] THEN X_GEN_TAC `p:A->bool` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    CONV_TAC SELECT_CONV THEN USE_THEN "above" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?(c:(A->bool)->(adic_number_b#num)ring)
     (ph:(A->bool)->adic_number_b->
         adic_number_b#num).
     !p. prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k})
     ==> algebraically_closed_field (c p) /\
         ring_monomorphism
          (fraction_ring(adic_completion_ring (ring_of_integers l)
                          ((a:(A->bool)->B->bool) p)),c p) (ph p) /\
         algebraic_extension
          (fraction_ring(adic_completion_ring (ring_of_integers k) p),c p)
          (ph p o adic_completion_field_hom
                   (ring_of_integers k,ring_of_integers l) (h:A->B) p (a p))`
  (X_CHOOSE_THEN (el 6 LOCAL_ARTIN_IMAGE_HV25_VS)
   (X_CHOOSE_THEN LOCAL_ARTIN_IMAGE_HV25_PHV
    (LABEL_TAC "cph")))
  THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `p:A->bool` THEN
    REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM] THEN STRIP_TAC THEN
    USE_THEN "a15" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
                   `(a:(A->bool)->B->bool) p`] NUMBER_FIELD_COMPLETION_GALOIS)
    THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_IMP_ALGEBRAIC_EXTENSION) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP FINITE_IMP_FIELD_EXTENSION) THEN
    REWRITE_TAC[field_extension] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `fraction_ring(adic_completion_ring (ring_of_integers l)
                                 ((a:(A->bool)->B->bool) p))`
      ALGEBRAIC_CLOSURE_EXISTS_BIGENOUGH) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `om:(adic_number_b#num)ring`
      (X_CHOOSE_THEN `j:adic_number_b-> adic_number_b#num`
       STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`om:(adic_number_b#num)ring`;
      `j:adic_number_b-> adic_number_b#num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION) THEN
      SIMP_TAC[field_extension];
      MATCH_MP_TAC ALGEBRAIC_EXTENSION_TRANS THEN
      EXISTS_TAC `fraction_ring(adic_completion_ring (ring_of_integers l)
                                 ((a:(A->bool)->B->bool) p))` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (mk_exists(el 8
    LOCAL_ARTIN_IMAGE_HV25_VS,el 10
    LOCAL_ARTIN_IMAGE_HV25_ANTS))
   (X_CHOOSE_TAC (el 8 LOCAL_ARTIN_IMAGE_HV25_VS))
     THENL
   [GEN_REWRITE_TAC I [GSYM SKOLEM_THM] THEN X_GEN_TAC `p:A->bool` THEN
    GEN_REWRITE_TAC I [GSYM RIGHT_IMP_EXISTS_THM] THEN STRIP_TAC THEN
    USE_THEN "a15" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "cph" (MP_TAC o SPEC `p:A->bool`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `p:A->bool`;
      mk_comb(el 3
        LOCAL_ARTIN_IMAGE_HV25_VS,`p:A->bool`);
        mk_comb(el 6
        LOCAL_ARTIN_IMAGE_HV25_VS,`p:A->bool`);
      mk_comb(LOCAL_ARTIN_IMAGE_HV25_PHV,`p:A->bool`)]
        LOCAL_FUNDAMENTAL_CLASS_EXISTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL LOCAL_ARTIN_IMAGE_HV25_VS
         IDELE_CARRY_LOCAL_RECIPROCITY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL (replicate (ASM_REWRITE_TAC[]) 11);
    DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC (map (fun i -> el i
    LOCAL_ARTIN_IMAGE_HV25_VS) [3;5;6;7;8]) THEN
  ASM_REWRITE_TAC[]);;

let DECOMPOSITION_GROUP_COMPLETION_UNITS_NORM_IMAGE = prove
 (`!k l (h:A->B) P W b.
     number_field k /\ number_field l /\ ring_homomorphism(k,l) h /\
     galois_extension(k,l) h /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     prime_ideal (ring_of_integers l) W /\ IMAGE h P SUBSET W /\
     b IN ring_carrier k /\ ~(b = ring_0 k)
     ==> ~(W = {ring_0 l}) /\
         FINITE(group_carrier(decomposition_group(k,l) h W)) /\
         group_module integer_ring (decomposition_group(k,l) h W)
          (unit_group(fraction_ring(adic_completion_ring
            (ring_of_integers l) W)),
           \n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
                   (ring_of_integers l) W))) x n)
          (\f y. adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers l) f W W y) /\
         SND(adele_map l (h b)) W IN
         group_invariants (decomposition_group(k,l) h W)
          (unit_group(fraction_ring(adic_completion_ring
            (ring_of_integers l) W)),
           \n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
                   (ring_of_integers l) W))) x n)
          (\f y. adic_completion_field_hom
                  (ring_of_integers l,ring_of_integers l) f W W y) /\
         (SND(adele_map l (h b)) W IN
          group_image
           (unit_group(fraction_ring(adic_completion_ring
             (ring_of_integers l) W)),
            unit_group(fraction_ring(adic_completion_ring
             (ring_of_integers l) W)))
           (group_module_norm (decomposition_group(k,l) h W)
             (unit_group(fraction_ring(adic_completion_ring
               (ring_of_integers l) W)),
              \n x. group_zpow (unit_group(fraction_ring(adic_completion_ring
                      (ring_of_integers l) W))) x n)
             (\f y. adic_completion_field_hom
                     (ring_of_integers l,ring_of_integers l) f W W y)) <=>
          SND(adele_map k b) P IN
          IMAGE (algebra_norm
                  (fraction_ring(adic_completion_ring (ring_of_integers k) P),
                   fraction_ring(adic_completion_ring (ring_of_integers l) W))
                  (adic_completion_field_hom
                    (ring_of_integers k,ring_of_integers l) h P W))
                (group_carrier(unit_group(fraction_ring(adic_completion_ring
                  (ring_of_integers l) W)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    ASSUME_TAC(el 0 cs) THEN ASSUME_TAC(el 2 cs) THEN
    LABEL_TAC "bw" (MP (SPEC `b:A` (last cs))
                       (ASSUME `(b:A) IN ring_carrier k`))) THEN
  REWRITE_TAC[adele_map] THEN REMOVE_THEN "bw" (SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ring_unit (fraction_ring(adic_completion_ring
    (ring_of_integers
    (k:A ring)) (P:A->bool))) (finite_adele_map (ring_of_integers (k:A
      ring),k)
    I (b:A) (P:A->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (P:A->bool))`; `\x:A. finite_adele_map
     (ring_of_integers (k:A ring),k) I x (P:A->bool)`; `b:A`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; FIELD_UNIT;
                 NUMBER_FIELD_IMP_FIELD; FINITE_ADELE_COMPONENT_MONOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (fraction_ring(adic_completion_ring
    (ring_of_integers
    (l:B ring)) (W:B->bool))) (adic_completion_field_hom (ring_of_integers
      (k:A
    ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)
    (finite_adele_map (ring_of_integers (k:A ring),k) I (b:A) (P:A->bool)))`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(decomposition_group(k:A ring,l:B ring)
    (h:A->B) (W:B->bool)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; decomposition_group;
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; FINITE_GALOIS_GROUP;
      NUMBER_FIELD_TOWER_LAW; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_MODULE_DECOMPOSITION_COMPLETION_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `adic_completion_field_hom (ring_of_integers (k:A
    ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)
    (finite_adele_map (ring_of_integers (k:A ring),k) I (b:A) (P:A->bool)) IN
    group_invariants (decomposition_group(k:A ring,l:B ring) (h:A->B)
    (W:B->bool)) (unit_group(fraction_ring(adic_completion_ring
    (ring_of_integers (l:B ring)) (W:B->bool))),\n x. group_zpow
    (unit_group(fraction_ring(adic_completion_ring (ring_of_integers (l:B
      ring))
    (W:B->bool)))) x n) (\f y. adic_completion_field_hom (ring_of_integers
      (l:B
    ring),ring_of_integers l) f (W:B->bool) W y)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[group_invariants; IN_ELIM_THM; UNIT_GROUP] THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
                   `adic_completion_field_hom (ring_of_integers (k:A
                    ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool)
                    (W:B->bool) (finite_adele_map (ring_of_integers (k:A
                    ring),k) I (b:A) (P:A->bool))`]
                    NUMBER_FIELD_COMPLETION_FIXED) THEN
    ASM_SMT_TAC[RING_UNIT_IN_CARRIER; IN_IMAGE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[group_image; group_module_norm; IN_IMAGE] THEN
  SUBGOAL_THEN
   `!y. y IN group_carrier(unit_group(fraction_ring(adic_completion_ring
     (ring_of_integers (l:B ring)) (W:B->bool))))
        ==> group_sum (unit_group(fraction_ring(adic_completion_ring
          (ring_of_integers (l:B ring)) (W:B->bool))))
          (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
          (W:B->bool))) (\g. adic_completion_field_hom (ring_of_integers (l:B
          ring),ring_of_integers l) g W W y) =
            adic_completion_field_hom (ring_of_integers (k:A
              ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool)
              (W:B->bool) (algebra_norm (fraction_ring(adic_completion_ring
              (ring_of_integers (k:A ring))
              (P:A->bool)),fraction_ring(adic_completion_ring
                (ring_of_integers
              (l:B ring)) (W:B->bool))) (adic_completion_field_hom
              (ring_of_integers (k:A ring),ring_of_integers (l:B ring))
                (h:A->B)
              (P:A->bool) (W:B->bool)) y)`
  (LABEL_TAC "np") THENL
   [X_GEN_TAC `y:adic_number_b` THEN
     REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `ring_product (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (W:B->bool)))
      (group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
      (W:B->bool))) (\g. adic_completion_field_hom (ring_of_integers (l:B
      ring),ring_of_integers l) g W W y)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC UNIT_GROUP_SUM THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM];
      ASM_SIMP_TAC[NUMBER_FIELD_COMPLETION_NORM_PRODUCT; RING_UNIT_IN_CARRIER]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ring_monomorphism; RING_UNIT_IN_CARRIER;
    ALGEBRA_TRACE_NORM_IN_CARRIER]);;

let LOCAL_ARTIN_IMAGE_HV27_EX n =
  FIRST_ASSUM(SUBST1_TAC o check (fun th ->
  let l = lhs(concl th) in is_var l && fst(dest_var l) = n)) THEN BETA_TAC;;

let LOCAL_ARTIN_IMAGE_HV27_AR = prove
 (`!n d m. ~(n = 0) /\ (n DIV d) * d = n
           ==> ((&n:int) divides &(n DIV d) * &m <=>
                ((&m:int) == &0) (mod &d))`,
  ASM_SMT_TAC[INT_OF_NUM_MUL; INT_CONG_0_DIVIDES; INT_DIVIDES_LMUL2_EQ;
    MULT_CLAUSES]);;

let LOCAL_ARTIN_IMAGE_HV27_GEN =
  INST_TYPE [`:adic_number_b#num`,`:C`] LOCAL_FUNDAMENTAL_CLASS_GENERATOR;;

let LOCAL_ARTIN_IMAGE_HV27_GOAL =
  (let vs,bod =
     strip_forall LOCAL_ARTIN_IMAGE_HV_TEXT in
   let ant,_ = dest_imp bod in
   list_mk_forall(vs,mk_imp(ant,
   `!b:A. b IN ring_carrier (k:A ring) /\ ~(b = ring_0 k)
          ==> ((art:((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool) ->B->B)
            ((jp:((num->A->bool)#(num->A->bool)->bool) ->
            ((A->complex)->complex)#
            ((A->bool)->(num->A->bool)#(num->A->bool)->bool)) (SND(adele_map k
            b) (P:A->bool))) =
               group_id(galois_group(k:A ring,l:B ring) (h:A->B)) <=>
               SND(adele_map k b) P IN
               IMAGE (algebra_norm (kp:((num->A->bool)#(num->A->bool)->bool)
                 ring, lw:((num->B->bool)#(num->B->bool)->bool) ring)
                 (hw:((num->A->bool)#(num->A->bool)->bool) ->
                 ((num->B->bool)#(num->B->bool)->bool)))
                     (group_carrier(unit_group lw)))`)));;

let LOCAL_ARTIN_IMAGE_HV27_H1A =
  prove(LOCAL_ARTIN_IMAGE_HV27_GOAL,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> LABEL_TAC "f27x" (MP (SPEC_ALL
    LOCAL_ARTIN_IMAGE_HV25_F27X) th) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  X_GEN_TAC `b:A` THEN STRIP_TAC THEN
  MAP_EVERY LOCAL_ARTIN_IMAGE_HV27_EX ["jp"; "kp";
    "lw"; "hw"] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
                 `b:A`] DECOMPOSITION_GROUP_COMPLETION_UNITS_NORM_IMAGE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring)
   (h:A->B)))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  REMOVE_THEN "f27x" (X_CHOOSE_THEN (el 3
   LOCAL_ARTIN_IMAGE_HV25_VS)
    (X_CHOOSE_THEN (el 5 LOCAL_ARTIN_IMAGE_HV25_VS)
     (X_CHOOSE_THEN (el 6
                     LOCAL_ARTIN_IMAGE_HV25_VS)
    (X_CHOOSE_THEN LOCAL_ARTIN_IMAGE_HV25_PHV
     (X_CHOOSE_THEN (el 8
                     LOCAL_ARTIN_IMAGE_HV25_VS)
    (CONJUNCTS_THEN2 (LABEL_TAC "apw") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "a15")
    (CONJUNCTS_THEN2 (LABEL_TAC "a16") (LABEL_TAC "f27"))))))))))) THEN
  SUBGOAL_THEN `group_carrier (decomposition_group(k:A ring,l:B
   ring)
   (h:A->B) (W:B->bool)) subgroup_of (galois_group(k:A ring,l:B ring)
     (h:A->B))`
   ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]; ALL_TAC]
     THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) (h:A->B)`; `s:B->B`;
    `group_carrier (decomposition_group(k:A ring,l:B ring) (h:A->B)
    (W:B->bool))`]
    CYCLIC_SUBGROUP_POWER_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `subgroup_generated (galois_group(k:A ring,l:B ring) (h:A->B))
    (group_carrier (decomposition_group(k:A ring,l:B ring) (h:A->B)
    (W:B->bool))) = decomposition_group(k:A ring,l:B ring) (h:A->B)
      (W:B->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group;
     SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN `subgroup_generated (galois_group(k:A ring,l:B ring) (h:A->B))
    {group_pow (galois_group(k:A ring,l:B ring) (h:A->B)) (s:B->B)
    (CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) DIV
    CARD(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
    (W:B->bool))))} = decomposition_group(k:A ring,l:B ring) (h:A->B)
    (W:B->bool)` (LABEL_TAC "sgst")
  THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
   (s:B->B) (CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) DIV
   CARD(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
   (W:B->bool)))) IN group_carrier(subgroup_generated (galois_group(k:A
     ring,l:B
   ring) (h:A->B)) {group_pow (galois_group(k:A ring,l:B ring) (h:A->B))
   (s:B->B) (CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) DIV
   CARD(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
   (W:B->bool))))})`
  MP_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN
    ASM_SIMP_TAC[SING_SUBSET; IN_SING; GROUP_POW];
    ALL_TAC] THEN
  USE_THEN "sgst" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  SUBGOAL_THEN `subgroup_generated (decomposition_group(k:A ring,l:B ring)
    (h:A->B) (W:B->bool)) {group_pow (galois_group(k:A ring,l:B ring)
      (h:A->B))
    (s:B->B) (CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))
      DIV
    CARD(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
    (W:B->bool))))} = decomposition_group(k:A ring,l:B ring) (h:A->B)
    (W:B->bool)` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `subgroup_generated (galois_group(k:A ring,l:B ring)
     (h:A->B)) {group_pow (galois_group(k:A ring,l:B ring) (h:A->B)) (s:B->B)
     (CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) DIV
     CARD(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
     (W:B->bool))))}` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [decomposition_group] THEN
      MATCH_MP_TAC SUBGROUP_GENERATED_IDEMPOT_GEN THEN
      REWRITE_TAC[GSYM decomposition_group] THEN ASM_REWRITE_TAC[SING_SUBSET];
      USE_THEN "sgst" ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`integer_ring`; `decomposition_group(k:A ring,l:B
   ring) (h:A->B) (W:B->bool)`;
     `(unit_group(fraction_ring(adic_completion_ring
   (ring_of_integers (l:B ring)) (W:B->bool))),\n x. group_zpow
   (unit_group(fraction_ring(adic_completion_ring (ring_of_integers (l:B
     ring))
   (W:B->bool)))) x n)`; `(\f y. adic_completion_field_hom (ring_of_integers
   (l:B ring),ring_of_integers l) f (W:B->bool) W y)`; `group_pow
   (galois_group(k:A ring,l:B ring) (h:A->B)) (s:B->B)
   (CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) DIV
   CARD(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
   (W:B->bool))))`;
                 `SND(adele_map (l:B ring) ((h:A->B) b)) (W:B->bool)`]
                   GROUP_CARRY_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    ASSUME_TAC(CONJUNCT1 th) THEN
    FIRST_ASSUM(fun gm -> LABEL_TAC "cls" (MATCH_MP
     (REWRITE_RULE[GROUP_COHOMOLOGY_CLASS_ALT]
       GROUP_COHOMOLOGY_CLASS_IN_CARRIER) (CONJ gm (CONJUNCT1 th))))) THEN
  USE_THEN "a16" (fun a16 -> USE_THEN "apw" (fun apw ->
    MP_TAC(MATCH_MP LOCAL_ARTIN_IMAGE_HV27_GEN
           (end_itlist CONJ
      (map ASSUME [`number_field (k:A ring)`; `number_field (l:B ring)`;
                   `ring_homomorphism(k:A ring,l:B ring) (h:A->B)`;
                   `galois_extension(k:A ring,l:B ring) (h:A->B)`] @
       [SUBS [apw] (MP (SPEC `P:A->bool` a16)
          (CONJ (ASSUME `prime_ideal (ring_of_integers (k:A ring))
            (P:A->bool)`)
                (ASSUME `~(P = {ring_0 (k:A ring)})`)))]))))) THEN
  DISCH_THEN(fun th -> let cs = CONJUNCTS th in
    LABEL_TAC "gx" (el 3 cs) THEN LABEL_TAC "gij" (el 4 cs)) THEN
  USE_THEN "cls" (fun c -> USE_THEN "gx" (fun th -> MP_TAC(MATCH_MP th c)))
  THEN DISCH_THEN(X_CHOOSE_THEN `m0:num` (LABEL_TAC "zm" o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `W:B->bool`;
   `s:B->B`;
                 `b:A`] IDELE_COHOMOLOGY_CARRY_COORDINATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "c1")] THEN
  USE_THEN "f27" (fun f27 -> USE_THEN "apw" (fun apw ->
    MP_TAC(SUBS [apw] (SPECL [`b:A`; `P:A->bool`; `(&m0:int)`] f27)))) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; GROUP_ZPOW_POW] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(LABEL_TAC "e1")] THEN
  REMOVE_THEN "e1" (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) (h:A->B)`; `s:B->B`;
    `&(CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))) DIV
    CARD(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
    (W:B->bool)))) * (&m0:int)`] GROUP_ZPOW_EQ_ID) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `group_element_order (galois_group(k:A ring,l:B ring) (h:A->B))
    (s:B->B) = CARD(group_carrier(galois_group(k:A ring,l:B ring) (h:A->B)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`galois_group(k:A ring,l:B ring) (h:A->B)`; `s:B->B`]
     CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(CARD(group_carrier(galois_group(k:A ring,l:B ring)
   (h:A->B))) = 0)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`
     CARD_EQ_0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `group_id(galois_group(k:A ring,l:B ring) (h:A->B))` THEN
      REWRITE_TAC[GROUP_ID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`CARD(group_carrier(galois_group(k:A ring,l:B ring)
    (h:A->B)))`;
    `CARD(group_carrier(decomposition_group(k:A ring,l:B ring) (h:A->B)
    (W:B->bool)))`;
                `m0:num`]
                  LOCAL_ARTIN_IMAGE_HV27_AR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "gij" (MP_TAC o SPECL [`(&m0:int)`; `(&0:int)`]) THEN
  REWRITE_TAC[GROUP_ZPOW_0; GROUP_ZPOW_POW; GROUP_POW_0] THEN
  USE_THEN "zm" (SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GROUP_COHOMOLOGY_CLASS_EQ_ID;
               GROUP_CARRY_COCYCLE_COBOUNDARY_EQ; FST]);;

let LOCAL_ARTIN_IMAGE_HV28_CHK n = check (fun th ->
  let c = concl th in
  is_eq c && is_var(lhs c) && fst(dest_var(lhs c)) = n);;

let LOCAL_ARTIN_IMAGE_HV28_GOAL =
  (let vs,bod =
     strip_forall LOCAL_ARTIN_IMAGE_HV_TEXT in
   let ant,cl = dest_imp bod in
   list_mk_forall(vs,mk_imp(ant,fst(dest_conj cl))));;

let LOCAL_ARTIN_IMAGE_HV28B_R1 = RING_RULE
 `!r a c i:A. a IN ring_carrier r /\ c IN ring_carrier r /\
              i IN ring_carrier r /\ ring_mul r a i = ring_1 r
              ==> ring_mul r a (ring_mul r c i) = c`;;

let LOCAL_ARTIN_IMAGE_HV28B_R2 = RING_RULE
 `!r x y i q j:A. x IN ring_carrier r /\ y IN ring_carrier r /\
                  i IN ring_carrier r /\ q IN ring_carrier r /\
                  j IN ring_carrier r /\ ring_mul r y i = ring_1 r /\
                  q = ring_mul r x i /\ ring_mul r q j = ring_1 r
                  ==> ring_mul r x j = y`;;

let LOCAL_ARTIN_IMAGE_HV28B_VF mtm =
  let atm = vsubst [mtm, `mm:A->bool`]
   `idele_adjuster k (mm:A->bool)
     ((jp:((num->A->bool)#(num->A->bool)->bool) ->
     ((A->complex)->complex)#
       ((A->bool)->(num->A->bool)#(num->A->bool)->bool))
     c) (a:A)` in
  FIRST_ASSUM(MP_TAC o SPEC `P:A->bool` o CONJUNCT1 o funpow 3 CONJUNCT2 o
    GEN_REWRITE_RULE I [idele_adjuster] o check (aconv atm o concl)) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "cqx" (fun cq -> DISCH_THEN(MP_TAC o REWRITE_RULE[cq;
    ASSUME `prime_ideal (ring_of_integers k) (P:A->bool)`;
    ASSUME `~(P = {ring_0(k:A ring)})`;
    ASSUME(mk_neg(mk_eq(mtm,`{ring_0(k:A ring)}`)));
    finite_adele_valuation; FINITE_ADELE_RING_SUB; FINITE_ADELE_RING;
    RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS; COND_CLAUSES]));;

let LOCAL_ARTIN_IMAGE_HV28_H1B =
  prove(LOCAL_ARTIN_IMAGE_HV28_GOAL,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> LABEL_TAC "h1a" (MP (SPEC_ALL
    LOCAL_ARTIN_IMAGE_HV27_H1A) th) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `sp0:(A->bool)->bool`
    (X_CHOOSE_THEN `md0:A->bool` (fun th -> EVERY (map2 LABEL_TAC
      ["sfin"; "sprm"; "sinr"; "m0id"; "m0nz"; "m0sp"; "art0"]
      (CONJUNCTS th)))) o check (is_exists o concl)) THEN
  MAP_EVERY LOCAL_ARTIN_IMAGE_HV27_EX ["kp"; "lw";
                                                                      "hw"] THEN
  X_GEN_TAC `c:adic_number` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM] th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `extension_degree(k:A ring,l:B ring)
   h`;
    `{P:A->bool}`] ADMISSIBLE_MODULUS_EXISTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_SING; IN_SING; FORALL_UNWIND_THM2]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `md1:A->bool` (fun th -> EVERY (map2 LABEL_TAC
    ["m1id"; "m1nz"; "m1sp"; "m1dp"] (CONJUNCTS th)))) THEN
  SUBGOAL_THEN `integral_domain(ring_of_integers(k:A ring))`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_RING_OF_INTEGERS; dedekind_domain]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_ideal (ring_of_integers k) (md0 INTER md1:A->bool) /\
                ~(md0 INTER md1 = {ring_0 k})` STRIP_ASSUME_TAC THENL
   [USE_THEN "m0id" (fun t0 -> USE_THEN "m1id" (fun t1 ->
      REWRITE_TAC[MATCH_MP RING_IDEAL_INTER (CONJ t0 t1)])) THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `md0:A->bool`;
                   `md1:A->bool`] RING_IDEAL_INTER_NONZERO) THEN
    USE_THEN "m0nz" MP_TAC THEN USE_THEN "m1nz" MP_TAC THEN
    ASM_SIMP_TAC[RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(unit_group(fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (P:A->bool))),unit_group(adele_ring k))
     (jp:adic_number -> adele)` (LABEL_TAC "jph")
       THENL
   [FIRST_ASSUM(SUBST1_TAC o
     LOCAL_ARTIN_IMAGE_HV28_CHK "jp") THEN
    MATCH_MP_TAC LOCAL_IDELES_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k)
    ((jp:adic_number -> adele) c)` ASSUME_TAC THENL
   [USE_THEN "jph" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `md0 INTER md1:A->bool`;
    `(jp:adic_number -> adele) c`] IDELE_ADJUSTER_EXISTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN(X_CHOOSE_THEN `a:A` (LABEL_TAC "adj"))] THEN
  SUBGOAL_THEN `idele_adjuster k md0
   ((jp:adic_number -> adele) c) (a:A) /\
                idele_adjuster k md1 (jp c) a` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC IDELE_ADJUSTER_SUBSET THEN
    EXISTS_TAC `md0 INTER md1:A->bool` THEN
    REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE REWRITE_TAC[INTER_SUBSET]);
    ALL_TAC] THEN
  USE_THEN "adj" (fun th -> let cs =
    CONJUNCTS(GEN_REWRITE_RULE I [idele_adjuster] th) in
    ASSUME_TAC(el 1 cs) THEN ASSUME_TAC(el 2 cs)) THEN
  MP_TAC(ISPECL [`k:A ring`; `(jp:adic_number -> adele) c`; `a:A`]
    IDELE_DIV_ADELE_MAP_COMPONENTS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `P:A->bool` o CONJUNCT2) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `SND((jp:adic_number -> adele) c) P = c` SUBST1_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o
     LOCAL_ARTIN_IMAGE_HV28_CHK "jp") THEN BETA_TAC
    THEN
    REWRITE_TAC[SND; RESTRICTION; IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "cqx") THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`]
    FINITE_ADELE_COMPONENT_MONOMORPHISM) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`]
    NUMBER_FIELD_ADIC_COMPLETION_EXTENSION) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o el 2 o CONJUNCTS) THEN
  SUBGOAL_THEN `ring_unit (fraction_ring(adic_completion_ring
    (ring_of_integers
    (k:A ring)) (P:A->bool))) (finite_adele_map (ring_of_integers (k:A
      ring),k)
    I (a:A) (P:A->bool))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (P:A->bool))`; `\x:A. finite_adele_map
     (ring_of_integers (k:A ring),k) I x (P:A->bool)`; `a:A`]
     RING_UNIT_HOMOMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; FIELD_UNIT;
                 NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `c IN ring_carrier(fraction_ring(adic_completion_ring
    (ring_of_integers (k:A ring)) (P:A->bool))) /\ finite_adele_map
    (ring_of_integers (k:A ring),k) I (a:A) (P:A->bool) IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (P:A->bool))) /\
                ring_unit (fraction_ring(adic_completion_ring
                  (ring_of_integers
                  (k:A ring)) (P:A->bool))) (ring_div
                  (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                  ring)) (P:A->bool))) c (finite_adele_map (ring_of_integers
                  (k:A ring),k) I (a:A) (P:A->bool)))`
    STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_div (fraction_ring(adic_completion_ring (ring_of_integers
    (k:A ring)) (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A
    ring),k) I (a:A) (P:A->bool)) IN
    ring_carrier(fraction_ring(adic_completion_ring (ring_of_integers (k:A
    ring)) (P:A->bool)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(md1:A->bool) SUBSET P` ASSUME_TAC THENL
   [USE_THEN "m1sp" (MP_TAC o SPEC `P:A->bool`) THEN
    REWRITE_TAC[IN_SING] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  LOCAL_ARTIN_IMAGE_HV28B_VF `md1:A->bool` THEN
  DISCH_THEN(fun th -> LABEL_TAC "v0" (CONJUNCT1 th) THEN
                       LABEL_TAC "v1" (CONJUNCT2 th)) THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
                 `ring_div (fraction_ring(adic_completion_ring
                   (ring_of_integers
                   (k:A ring)) (P:A->bool))) c (finite_adele_map
                   (ring_of_integers (k:A ring),k) I (a:A) (P:A->bool))`;
                 `ideal_valuation (ring_of_integers k) P (md1:A->bool)`]
    NUMBER_FIELD_COMPLETION_NORM_DEPTH) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     USE_THEN "m1dp" (ACCEPT_TAC o REWRITE_RULE[IN_SING] o SPEC `P:A->bool`));
    DISCH_THEN(X_CHOOSE_THEN `y0:adic_number_b` (fun
      th ->
      LABEL_TAC "y0c" (CONJUNCT1 th) THEN LABEL_TAC "ny0" (CONJUNCT2 th)))]
        THEN
  SUBGOAL_THEN `ring_unit (fraction_ring(adic_completion_ring
    (ring_of_integers
    (l:B ring)) (W:B->bool))) (y0:adic_number_b)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`;
                   `y0:adic_number_b`]
                    NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ny0" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z. SND((jp:adic_number ->
     adele)
     z) P = z) /\
    (!z Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
           ~(Q = P)
           ==> SND((jp:adic_number ->
             adele) z) Q =
               ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q))) /\
    (!z. FST((jp:adic_number ->
      adele)
      z) = ring_1(infinite_adele_ring k))`
   (fun th -> let cs = CONJUNCTS th in LABEL_TAC "jpP" (el 0 cs) THEN
     LABEL_TAC "jpQ" (el 1 cs) THEN LABEL_TAC "jpF" (el 2 cs)) THENL
   [FIRST_ASSUM(SUBST1_TAC o
     LOCAL_ARTIN_IMAGE_HV28_CHK "jp") THEN BETA_TAC
    THEN
    REWRITE_TAC[FST; SND; RESTRICTION; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) Q
             (SND((jp:adic_number ->
               adele) (ring_div
               (fraction_ring(adic_completion_ring (ring_of_integers (k:A
                 ring))
               (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A
                 ring),k)
               I (a:A) (P:A->bool))))) = &0`
   (LABEL_TAC "vq") THENL
   [X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
    REWRITE_TAC[finite_adele_valuation] THEN
    ASM_CASES_TAC `Q:A->bool = P` THENL
     [POP_ASSUM SUBST_ALL_TAC THEN
      USE_THEN "jpP" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "v0" ACCEPT_TAC;
      USE_THEN "jpQ" (fun th -> MP_TAC(ISPECL
        [`ring_div (fraction_ring(adic_completion_ring (ring_of_integers (k:A
          ring)) (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A
          ring),k) I (a:A) (P:A->bool))`; `Q:A->bool`] th)) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC]
         THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `Q:A->bool`]
        FINITE_ADELE_VALUATION_1) THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS;
        finite_adele_valuation; FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) ((jp:adic_number ->
     adele)
     (ring_div (fraction_ring(adic_completion_ring (ring_of_integers (k:A
       ring))
     (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A ring),k) I (a:A)
     (P:A->bool))))`
   ASSUME_TAC THENL
   [USE_THEN "jph" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `idele_adjuster k (md0:A->bool)
     ((jp:adic_number -> adele) (ring_div
       (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A ring),k) I
         (a:A)
       (P:A->bool)))) (ring_1 k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `md0:A->bool`;
      `(jp:adic_number -> adele) (ring_div
        (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A ring),k) I
        (a:A) (P:A->bool)))`] IDELE_ADJUSTER_ONE) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN CONJ_TAC THENL
       [USE_THEN "vq" (MP_TAC o SPEC `Q:A->bool`) THEN
        REWRITE_TAC[finite_adele_valuation] THEN
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        ASM_CASES_TAC `Q:A->bool = P` THENL
         [POP_ASSUM SUBST_ALL_TAC THEN
          USE_THEN "jpP" (fun th -> REWRITE_TAC[th]) THEN
          USE_THEN "m0nz" (fun th -> REWRITE_TAC[th]) THEN
          LOCAL_ARTIN_IMAGE_HV28B_VF `md0:A->bool`
            THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
          DISJ1_TAC THEN USE_THEN "jpQ" MATCH_MP_TAC THEN
          REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]];
      X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      USE_THEN "jpF" (fun th -> REWRITE_TAC[th]) THEN
      SUBGOAL_THEN `(g:A->complex) IN complex_embeddings k` ASSUME_TAC THENL
       [UNDISCH_TAC `(g:A->complex) IN real_embeddings k` THEN
        SIMP_TAC[real_embeddings; IN_ELIM_THM];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[INFINITE_ADELE_RING; RESTRICTION; RE_CX] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(art:adele ->B->B)
    ((jp:adic_number -> adele) (ring_div
    (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
    (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A ring),k) I (a:A)
    (P:A->bool)))) =
                group_id(galois_group(k:A ring,l:B ring) (h:A->B))` (LABEL_TAC
                  "artq") THENL
   [USE_THEN "art0" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME
      `idele_adjuster k (md0:A->bool)
        ((jp:adic_number -> adele) (ring_div
          (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
          (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A ring),k) I
          (a:A) (P:A->bool)))) (ring_1 k)`)]) THEN
    REWRITE_TAC[idele_frobenius_outside] THEN MATCH_MP_TAC GROUP_SUM_EQ_ID
      THEN
    X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[IN_ELIM_THM; RING_OF_INTEGERS] THEN
    STRIP_TAC THEN USE_THEN "vq" (MP_TAC o SPEC `Q:A->bool`) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; GROUP_ZPOW_0]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (P:A->bool))) (finite_adele_map (ring_of_integers (k:A ring),k) I (a:A)
     (P:A->bool)) (ring_div (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (P:A->bool))) c (finite_adele_map
     (ring_of_integers (k:A ring),k) I (a:A) (P:A->bool))) = c` (LABEL_TAC
     "cdec")
  THENL
   [REWRITE_TAC[ring_div] THEN MATCH_MP_TAC
    LOCAL_ARTIN_IMAGE_HV28B_R1 THEN
    ASM_SIMP_TAC[RING_INV; RING_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_mul (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (P:A->bool))) c (ring_inv (fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (P:A->bool))) (ring_div
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A ring),k) I (a:A)
     (P:A->bool)))) = finite_adele_map (ring_of_integers (k:A ring),k) I (a:A)
     (P:A->bool)`
   (LABEL_TAC "cinv") THENL
   [MATCH_MP_TAC LOCAL_ARTIN_IMAGE_HV28B_R2 THEN
    MAP_EVERY EXISTS_TAC [`ring_inv (fraction_ring(adic_completion_ring
      (ring_of_integers (k:A ring)) (P:A->bool))) (finite_adele_map
      (ring_of_integers (k:A ring),k) I (a:A) (P:A->bool))`; `ring_div
      (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
      (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A ring),k) I
        (a:A)
      (P:A->bool))`] THEN
    REPEAT CONJ_TAC THEN
    (REWRITE_TAC[ring_div] THEN NO_TAC ORELSE
     ASM_SIMP_TAC[RING_INV; RING_MUL_RINV]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism(unit_group(fraction_ring(adic_completion_ring
     (ring_of_integers (k:A ring)) (P:A->bool))),galois_group(k:A ring,l:B
       ring)
     (h:A->B)) ((art:adele ->B->B) o
     (jp:adic_number -> adele))` (LABEL_TAC "ajh") THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(art:adele ->B->B)
    ((jp:adic_number -> adele) (finite_adele_map
    (ring_of_integers (k:A ring),k) I (a:A) (P:A->bool))) IN
    group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))`
   ASSUME_TAC THENL
   [USE_THEN "ajh" (MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
      [group_homomorphism]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM; o_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(art:adele ->B->B)
    ((jp:adic_number -> adele) c) = art(jp
    (finite_adele_map (ring_of_integers (k:A ring),k) I (a:A) (P:A->bool)))`
    SUBST1_TAC THENL
   [USE_THEN "ajh" (MP_TAC o SPECL [`finite_adele_map (ring_of_integers (k:A
     ring),k) I (a:A) (P:A->bool)`; `ring_div
     (fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
     (P:A->bool))) c (finite_adele_map (ring_of_integers (k:A ring),k) I (a:A)
     (P:A->bool))`] o
      funpow 3 CONJUNCT2 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; o_THM] THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "cdec" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "artq" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC GROUP_MUL_RID THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  USE_THEN "h1a" (MP_TAC o SPEC `a:A`) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MAP_EVERY LOCAL_ARTIN_IMAGE_HV27_EX ["kp"; "lw";
                                                                      "hw"] THEN
  REWRITE_TAC[adele_map; SND] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `y1:adic_number_b`
    (CONJUNCTS_THEN2 (LABEL_TAC "y1e") (LABEL_TAC "y1u"))) THENL
   [EXISTS_TAC `ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
     (l:B ring)) (W:B->bool))) y1 (y0:adic_number_b)`
       THEN
     CONJ_TAC THENL
     [MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
       ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)`;
       `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (P:A->bool))`; `fraction_ring(adic_completion_ring (ring_of_integers
         (l:B
       ring)) (W:B->bool))`; `y1:adic_number_b`; `y0:adic_number_b`]
        ALGEBRA_NORM_MUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM;
         RING_UNIT_IN_CARRIER];
        DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ny0" SUBST1_TAC THEN USE_THEN "y1e" (SUBST1_TAC o SYM) THEN
      USE_THEN "cdec" (ACCEPT_TAC o SYM);
      MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    EXISTS_TAC `ring_mul (fraction_ring(adic_completion_ring (ring_of_integers
      (l:B ring)) (W:B->bool))) y1 (ring_inv
        (fraction_ring(adic_completion_ring
      (ring_of_integers (l:B ring)) (W:B->bool)))
      (y0:adic_number_b))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
       ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)`;
       `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
       (P:A->bool))`; `fraction_ring(adic_completion_ring (ring_of_integers
         (l:B
       ring)) (W:B->bool))`; `y1:adic_number_b`;
                     `ring_inv (fraction_ring(adic_completion_ring
                    (ring_of_integers (l:B ring)) (W:B->bool)))
                    (y0:adic_number_b)`] ALGEBRA_NORM_MUL)
                    THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; RING_UNIT_IN_CARRIER;
                     RING_INV];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`adic_completion_field_hom (ring_of_integers (k:A
        ring),ring_of_integers (l:B ring)) (h:A->B) (P:A->bool) (W:B->bool)`;
        `fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
        (P:A->bool))`; `fraction_ring(adic_completion_ring (ring_of_integers
        (l:B ring)) (W:B->bool))`; `y0:adic_number_b`] ALGEBRA_NORM_INV) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
      USE_THEN "ny0" SUBST1_TAC THEN USE_THEN "y1e" (SUBST1_TAC o SYM) THEN
      USE_THEN "cinv" (ACCEPT_TAC o SYM);
      MATCH_MP_TAC RING_UNIT_MUL THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC RING_UNIT_INV THEN FIRST_ASSUM ACCEPT_TAC]]]);;

let LOCAL_ARTIN_IMAGE_HV29_H2_GOAL =
  let vs,bod =
    strip_forall LOCAL_ARTIN_IMAGE_HV_TEXT in
  let ant,cl = dest_imp bod in
  let c1,c23 = dest_conj cl in
  list_mk_forall(vs,mk_imp(ant,fst(dest_conj c23)));;

let LOCAL_ARTIN_IMAGE_HV29_LEMMA = prove
 (`!(G:A group) (H:B group) (f:A->B) (n:A->bool) (i:B->bool) (e:num).
        group_homomorphism(G,H) f /\ cyclic_group H /\
        FINITE(group_carrier H) /\
        (!c. c IN group_carrier G ==> (f c = group_id H <=> c IN n)) /\
        n SUBSET group_carrier G /\ i subgroup_of H /\ CARD i = e /\
        group_carrier(quotient_group G n) HAS_SIZE e
        ==> IMAGE f (group_carrier G) = i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_kernel(G,H) (f:A->B) = n` ASSUME_TAC THENL
   [REWRITE_TAC[group_kernel; EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `CARD(IMAGE (f:A->B) (group_carrier G)) = e` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIRST_GROUP_ISOMORPHISM_THEOREM; group_image;
     ISOMORPHIC_GROUP_CARD_EQ; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
     CARD_HAS_SIZE_CONG; HAS_SIZE; SUBGROUP_GROUP_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?a:B->bool. {s | s subgroup_of H /\ CARD s = e} SUBSET {a}`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM CARD_LE_1; COUNT_FINITE_CYCLIC_GROUP_SUBGROUPS] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      ASM_SMT_TAC[FINITE_POWERSET; subgroup_of];
      COND_CASES_TAC THEN ARITH_TAC];
    ASM_SMT_TAC[SUBGROUP_GROUP_IMAGE; group_image]]);;

let LOCAL_ARTIN_IMAGE_HV29_H2 =
  prove(LOCAL_ARTIN_IMAGE_HV29_H2_GOAL,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> LABEL_TAC "c1" (MP (SPEC_ALL
    LOCAL_ARTIN_IMAGE_HV28_H1B) th) THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `cyclic_group(decomposition_group(k:A ring,l:B ring) h W)`
  MP_TAC THENL
   [REWRITE_TAC[decomposition_group] THEN
    MATCH_MP_TAC CYCLIC_GROUP_SUBGROUP_GENERATED THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[cyclic_group; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `t:B->B` THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`; `l:B ring`; `h:A->B`; `P:A->bool`; `W:B->bool`; `t:B->B`;
    `kp:adic_number ring`; `lw:adic_number_b ring`;
    `hw:adic_number-> adic_number_b`]
   DECOMPOSITION_GROUP_TATE_COHOMOLOGY_0_UNIT_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (unit_group(kp:adic_number ring),
      galois_group(k:A ring,l:B ring) h)
     ((art:adele->B->B) o
      (jp:adic_number->
          adele))` ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `unit_group(adele_ring(k:A ring))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOCAL_IDELES_HOMOMORPHISM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(galois_group(k:A ring,l:B ring) h))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_GALOIS_GROUP THEN
    MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`]
      NUMBER_FIELD_TOWER_LAW) THEN
    ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (algebra_norm (kp:adic_number ring,
                         lw:adic_number_b ring)
                        (hw:adic_number->
                            adic_number_b))
          (group_carrier(unit_group lw)) SUBSET
    group_carrier(unit_group kp)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM] THEN
    X_GEN_TAC `y:adic_number_b` THEN
    DISCH_THEN(fun th -> MP_TAC th THEN
      MP_TAC(MATCH_MP RING_UNIT_IN_CARRIER th)) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    ASM_SIMP_TAC[NUMBER_FIELD_ADIC_COMPLETION_NORM_UNIT];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`unit_group(kp:adic_number ring)`;
    `galois_group(k:A ring,l:B ring) h`;
    `(art:adele->B->B) o (jp:adic_number-> adele)`;
    `IMAGE (algebra_norm
             (kp:adic_number ring,
              lw:adic_number_b ring)
             (hw:adic_number->
                 adic_number_b))
           (group_carrier(unit_group lw))`;
    `group_carrier(decomposition_group(k:A ring,l:B ring) h W)`;
    `CARD(group_carrier(decomposition_group(k:A ring,l:B ring) h W))`]
   LOCAL_ARTIN_IMAGE_HV29_LEMMA) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY REFL_TAC THEN
  TRY(REWRITE_TAC[o_THM] THEN USE_THEN "c1" ACCEPT_TAC) THEN
  REWRITE_TAC[decomposition_group; SUBGROUP_SUBGROUP_GENERATED]);;

(* For l/k cyclic and art with the interface of local reciprocity for the    *)
(* carry classes (IDELE_CARRY_LOCAL_RECIPROCITY), jp c the idele with c at P *)
(* and 1 elsewhere: (1) the kernel of art o jp on K_P^x is N(L_W^x), (2)     *)
(* the image of K_P^x is D_W and (3) the image of U_P is I_W.                *)
(*                                                                           *)
(* Construction: the statement is written once, as the term                  *)
(* LOCAL_ARTIN_IMAGE_HV_TEXT. The goals of the step lemmas are built from    *)
(* it by term operations (strip_forall, dest_imp, dest_conj, mk_imp,         *)
(* list_mk_forall), with quotations only for each step's own claim:          *)
(* _HV23_H3S and _HV24_H3E give (3) from (1); _HV25_F27X is local            *)
(* reciprocity for the carry classes at this setting;                        *)
(* DECOMPOSITION_GROUP_COMPLETION_UNITS_NORM_IMAGE and _HV27_H1A give (1)    *)
(* at the ideles of k^x, _HV28_H1B (1) in general, _HV29_H2 (2).             *)

let DECOMPOSITION_GROUP_IDELIC_ARTIN_MAP_LOCAL_IMAGE =
  prove(LOCAL_ARTIN_IMAGE_HV_TEXT,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      let hv30_c1 = MP (SPEC_ALL
        LOCAL_ARTIN_IMAGE_HV28_H1B) th in
      ACCEPT_TAC(CONJ hv30_c1
        (CONJ (MP (SPEC_ALL
                   LOCAL_ARTIN_IMAGE_HV29_H2) th)
              (MP (SPEC_ALL
                LOCAL_ARTIN_IMAGE_HV24_H3E) (CONJ
                th hv30_c1))))));;
