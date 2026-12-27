(* ========================================================================= *)
(* Class formations: the vanishing of H^1 from conditions on subgroups. This *)
(* is an abstract step of the cohomology of the idele class group, with no   *)
(* number theory in it.                                                      *)
(*                                                                           *)
(* Let G be a finite group and M a G-module such that H^1(H/N, M^N) is       *)
(* trivial whenever N is a normal subgroup of a subgroup H of G with prime   *)
(* index; M^N is the module of N-invariants, a module over H/N by            *)
(* group_quotient_action, as in Algebra's inflation-restriction              *)
(* sequence. If G is solvable then H^1(G, M) is trivial                      *)
(* (GROUP_COHOMOLOGY_1_TRIVIAL_SOLVABLE): go down a chain of subgroups, each *)
(* normal of prime index in the one before (the Library's                    *)
(* SOLVABLE_GROUP_PRIME_ORDER_CHAIN), using at each step the exact sequence  *)
(* 0 -> H^1(H/N, M^N) -> H^1(H, M) -> H^1(N, M)                              *)
(* (GROUP_COHOMOLOGY_INFLATION_RESTRICTION_1) and the Library's              *)
(* EXTREMELY_SHORT_EXACT_SEQUENCE. In particular H^1(P, M) is trivial for    *)
(* every p-subgroup P (GROUP_COHOMOLOGY_1_TRIVIAL_PGROUP_SUBGROUP, since a   *)
(* finite p-group is solvable by FINITE_PGROUP_IMP_SOLVABLE_GROUP). For any  *)
(* finite G, H^1(S, M) is then trivial for every subgroup S                  *)
(* (GROUP_COHOMOLOGY_1_TRIVIAL_SUBGROUPS): restriction to a Sylow subgroup   *)
(* kills each class x, so by                                                 *)
(* GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION_LEFT_COSETS (cor o res is      *)
(* multiplication by the index) the order of x divides the index of every    *)
(* Sylow subgroup of S, and these indices have no common prime factor.       *)
(* This is the H^1 half of the class formation axiom; for the idele class    *)
(* group it gives the vanishing of H^1 from the case of prime degree.        *)
(*                                                                           *)
(* The file loads FLT/contcohomology.ml, FLT/localfield_solvable.ml and      *)
(* FLT/tate_lattices.ml.                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 3 of the 7 theorems of this file are kept.    *)

needs "FLT/contcohomology.ml";;
needs "FLT/localfield_solvable.ml";;
needs "FLT/tate_lattices.ml";;

(* ------------------------------------------------------------------------- *)
(* The vanishing of H^1. If H^1(H/N, M^N) is trivial whenever N is normal of *)
(* prime index in a subgroup H, then H^1(S, M) is trivial for every subgroup *)
(* S (GROUP_COHOMOLOGY_1_TRIVIAL_SUBGROUPS).                                 *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_1_TRIVIAL_SOLVABLE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ FINITE(group_carrier G) /\
        solvable_group G /\
        (!H N. H subgroup_of G /\
               N normal_subgroup_of subgroup_generated G H /\
               prime(CARD(group_carrier
                 (quotient_group (subgroup_generated G H) N)))
               ==> trivial_group(FST(group_cohomology
                    (quotient_group (subgroup_generated G H) N)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G N) M act),
                     SND M)
                    (group_quotient_action act) 1)))
        ==> trivial_group(FST(group_cohomology G M act 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:K group` SOLVABLE_GROUP_PRIME_ORDER_CHAIN) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i <= n ==> (c:num->K->bool) i subgroup_of G`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[CARRIER_SUBGROUP_OF; NORMAL_SUBGROUP_IMP_SUBGROUP;
     SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= n
        ==> trivial_group(FST(group_cohomology
             (subgroup_generated G ((c:num->K->bool)(n - j)))
             (M:B group#(A->B->B)) (act:K->B->B) 1))`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[SUB_0] THEN
      MATCH_MP_TAC TRIVIAL_GROUP_COHOMOLOGY_TRIVIAL_GROUP THEN
      EXISTS_TAC `r:A ring` THEN
      ASM_SMT_TAC[GROUP_MODULE_SUBGROUP_GENERATED; TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `?i. n - SUC j = i /\ n - j = SUC i /\ i < n`
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC `n - SUC j` THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `trivial_group(FST(group_cohomology
        (subgroup_generated G ((c:num->K->bool)(n - j)))
        (M:B group#(A->B->B)) (act:K->B->B) 1))` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `prime`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G ((c:num->K->bool) i)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`;
                   `(c:num->K->bool)(SUC i)`]
      (PURE_REWRITE_RULE[module_on; group_div] GROUP_COHOMOLOGY_INFLATION_RESTRICTION_1)) THEN
    ASM_SMT_TAC[GROUP_MODULE_SUBGROUP_GENERATED; SUBGROUP_GENERATED_IDEMPOT_GEN;
      EXTREMELY_SHORT_EXACT_SEQUENCE; MODULE_EXACTNESS_IMP_GROUP_EXACTNESS;
        NORMAL_SUBGROUP_IMP_SUBGROUP; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[LE_REFL; SUB_REFL; SUBGROUP_GENERATED_GROUP_CARRIER]);;

let GROUP_COHOMOLOGY_1_TRIVIAL_PGROUP_SUBGROUP = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) P p.
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!H N. H subgroup_of G /\
               N normal_subgroup_of subgroup_generated G H /\
               prime(CARD(group_carrier
                 (quotient_group (subgroup_generated G H) N)))
               ==> trivial_group(FST(group_cohomology
                    (quotient_group (subgroup_generated G H) N)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G N) M act),
                     SND M)
                    (group_quotient_action act) 1))) /\
        P subgroup_of G /\ prime p /\ pgroup {p} (subgroup_generated G P)
        ==> trivial_group(FST(group_cohomology
             (subgroup_generated G P) M act 1))`,
  ASM_SMT_TAC[GROUP_COHOMOLOGY_1_TRIVIAL_SOLVABLE; GROUP_MODULE_SUBGROUP_GENERATED;
    FINITE_SUBGROUP_GENERATED; FINITE_PGROUP_IMP_SOLVABLE_GROUP;
    SUBGROUP_OF_SUBGROUP_GENERATED_EQ; SUBGROUP_GENERATED_IDEMPOT_GEN;
    NORMAL_SUBGROUP_IMP_SUBGROUP]);;

let GROUP_COHOMOLOGY_1_TRIVIAL_SUBGROUPS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ FINITE(group_carrier G) /\
        (!H N. H subgroup_of G /\
               N normal_subgroup_of subgroup_generated G H /\
               prime(CARD(group_carrier
                 (quotient_group (subgroup_generated G H) N)))
               ==> trivial_group(FST(group_cohomology
                    (quotient_group (subgroup_generated G H) N)
                    (subgroup_generated (FST M)
                      (group_invariants (subgroup_generated G N) M act),
                     SND M)
                    (group_quotient_action act) 1)))
        ==> !S. S subgroup_of G
                ==> trivial_group(FST(group_cohomology
                     (subgroup_generated G S) M act 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `S:K->bool` THEN DISCH_TAC THEN
  ABBREV_TAC
   `C = FST(group_cohomology (subgroup_generated G (S:K->bool))
             (M:B group#(A->B->B)) (act:K->B->B) 1)` THEN
  SUBGOAL_THEN
   `!x h. x IN group_carrier C /\ h subgroup_of subgroup_generated G S /\
          trivial_group(FST(group_cohomology (subgroup_generated G h)
                              (M:B group#(A->B->B)) (act:K->B->B) 1))
          ==> group_element_order C (x:((num->K)->B)->bool) divides
              CARD {left_coset (subgroup_generated G S) g h |g|
                    g IN group_carrier(subgroup_generated G (S:K->bool))}`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (S:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`; `1`]
      GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION_LEFT_COSETS) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 SUBGROUP_GENERATED_IDEMPOT_GEN; SUBGROUP_OF_IMP_SUBSET] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SIMPLE_IMAGE; FINITE_IMAGE; FINITE_SUBGROUP_GENERATED];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN
      `cor:(((num->K)->B)->bool)->(((num->K)->B)->bool)`
      (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `x:((num->K)->B)->bool`))) THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (S:K->bool)`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `h:K->bool`; `1`]
      GROUP_COHOMOLOGY_RESTRICTION) THEN
    ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED;
                 SUBGROUP_GENERATED_IDEMPOT_GEN; SUBGROUP_OF_IMP_SUBSET] THEN
    DISCH_THEN(MP_TAC o MATCH_MP
      MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
               CONJUNCT1) THEN
    REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[trivial_group; IN_SING; MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN;
      group_homomorphism; GROUP_POW_EQ_ID; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  REWRITE_TAC[trivial_group] THEN
  MATCH_MP_TAC(SET_RULE
   `(z:A) IN s /\ (!x. x IN s ==> x = z) ==> s = {z}`) THEN
  REWRITE_TAC[GROUP_ID] THEN
  X_GEN_TAC `x:((num->K)->B)->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM GROUP_ELEMENT_ORDER_EQ_1] THEN
  SUBGOAL_THEN `FINITE(S:K->bool) /\ ~(CARD(S:K->bool) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; SUBGROUP_OF_IMP_SUBSET; CARD_EQ_0; SUBGROUP_OF_IMP_NONEMPTY];
    ALL_TAC] THEN
  ASM_CASES_TAC `group_element_order C (x:((num->K)->B)->bool) = 1` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `q:num` STRIP_ASSUME_TAC o
    MATCH_MP PRIME_FACTOR) THEN
  MP_TAC(ISPECL [`subgroup_generated G (S:K->bool)`; `q:num`;
                 `index q (CARD(S:K->bool))`] SYLOW_THEOREM) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP;
               PRIMEPOW_DIVIDES_INDEX; LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:K->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `trivial_group(FST(group_cohomology (subgroup_generated G (P:K->bool))
                   (M:B group#(A->B->B)) (act:K->B->B) 1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_COHOMOLOGY_1_TRIVIAL_PGROUP_SUBGROUP THEN
    ASM_SMT_TAC[FINITE_PGROUP; FINITE_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
      PRIME_DIVEXP; DIVIDES_PRIME_PRIME; SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:((num->K)->B)->bool`; `P:K->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`subgroup_generated G (S:K->bool)`; `P:K->bool`]
    LAGRANGE_THEOREM_LEFT) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP
    (ASSUME `(S:K->bool) subgroup_of G`)]) THEN
  SUBGOAL_THEN
   `q * q EXP index q (CARD(S:K->bool)) divides CARD(S:K->bool)`
  MP_TAC THENL
   [MATCH_MP_TAC(NUMBER_RULE
     `!q d i e n:num. q divides d /\ d divides i /\ i * e = n
                      ==> q * e divides n`) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[EXP; PRIMEPOW_DIVIDES_INDEX; PRIME_1]);;
