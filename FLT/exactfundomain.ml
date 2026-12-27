(* ========================================================================= *)
(* An exact fundamental domain for a discrete subgroup of a second countable *)
(* topological group.                                                        *)
(*                                                                           *)
(* EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP: if G is a topological group   *)
(* whose topology is second countable and h is a subgroup of G with an open  *)
(* set V meeting h exactly in the identity, some set D = UNIONS {U n DIFF W  *)
(* n | n IN (:num)} with all U n and W n open meets each orbit of the left   *)
(* action of h exactly once: for every x in G exactly one g in h has         *)
(* group_mul G g x IN D.                                                     *)
(*                                                                           *)
(* Route: an open neighbourhood N of the identity with b * a^-1 IN h only    *)
(* for a = b in N (continuity of (a,b) |-> b * a^-1,                         *)
(* OPEN_IN_PROD_TOPOLOGY_ALT); countably many right cosets N c cover G       *)
(* (SECOND_COUNTABLE_IMP_LINDELOF_SPACE); D takes the points of the n-th     *)
(* coset that are not in a left translate by h of an earlier coset;          *)
(* existence by the least index (num_WOP), uniqueness by the separation of   *)
(* N.                                                                        *)
(*                                                                           *)
(* No new constants. The file needs Multivariate/profinite_groups.ml only.   *)
(* ========================================================================= *)

needs "Multivariate/profinite_groups.ml";;

let EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_SEPARATING_NBHD = prove
 (`!(G:A group) (top:A topology) (h:A->bool) V.
        topological_group G top /\ h subgroup_of G /\
        open_in top V /\ V INTER h = {group_id G}
        ==> ?W. open_in top W /\ group_id G IN W /\
                !x y. x IN W /\ y IN W /\
                      group_mul G y (group_inv G x) IN h
                      ==> x = y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `continuous_map (prod_topology top top,top)
                  (\z. group_mul G (SND z) (group_inv G (FST z)):A)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_GROUP_MUL; CONTINUOUS_MAP_SND;
     CONTINUOUS_MAP_GROUP_INV; CONTINUOUS_MAP_FST];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `V:A->bool` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] OPEN_IN_CONTINUOUS_MAP_PREIMAGE)) THEN
  ASM_REWRITE_TAC[OPEN_IN_PROD_TOPOLOGY_ALT] THEN
  DISCH_THEN(MP_TAC o SPECL [`group_id G:A`; `group_id G:A`]) THEN
  SUBGOAL_THEN `topspace top = group_carrier (G:A group)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_group]; ALL_TAC] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; TOPSPACE_PROD_TOPOLOGY; IN_CROSS; GROUP_ID;
    GROUP_INV_ID; GROUP_MUL_LID] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `u INTER v:A->bool` THEN ASM_SIMP_TAC[OPEN_IN_INTER; IN_INTER]
    THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `group_mul G y (group_inv G x) = group_id G:A` ASSUME_TAC
    THENL
   [SUBGOAL_THEN `group_mul G y (group_inv G x) IN (V:A->bool)` MP_TAC THENL
     [UNDISCH_TAC `u CROSS v SUBSET
        {z | z IN group_carrier G CROSS group_carrier G /\
             group_mul G (SND z) (group_inv G (FST z)) IN (V:A->bool)}` THEN
      ASM_SIMP_TAC[SUBSET; FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM];
      ASM SET_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL_LINV; GROUP_MUL_LID;
    OPEN_IN_SUBSET]);;

let EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_COUNTABLE_RIGHT_COSET_COVER
  = prove
 (`!(G:A group) (top:A topology) V.
        topological_group G top /\ second_countable top /\
        open_in top V /\ group_id G IN V
        ==> ?U:num->A->bool.
              UNIONS (IMAGE U (:num)) = group_carrier G /\
              !n. ?c. c IN group_carrier G /\ U n = right_coset G V c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(V:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET; topological_group];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SECOND_COUNTABLE_IMP_LINDELOF_SPACE) THEN
  ASM_SIMP_TAC[lindelof_space] THEN
  DISCH_THEN(MP_TAC o SPEC
    `IMAGE (\a. right_coset G V a) (group_carrier (G:A group))`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[FORALL_IN_IMAGE] THEN
     ASM_SMT_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
      REWRITE_TAC[EXTENSION; UNIONS_IMAGE; IN_ELIM_THM; RIGHT_COSET_AS_IMAGE;
                  IN_IMAGE] THEN
      ASM_SMT_TAC[GROUP_MUL; GROUP_MUL_LID; topological_group]];
    ALL_TAC] THEN
  ASM_SMT_TAC[COUNTABLE_AS_IMAGE; UNIONS_0; IN_IMAGE; topological_group]);;

let EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_RDIV = prove
 (`!G h a b:A. h subgroup_of G /\ a IN h /\ b IN h
               ==> group_mul G b (group_inv G a) IN h`,
  SIMP_TAC[IN_SUBGROUP_MUL; IN_SUBGROUP_INV]);;

let EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_REARR = prove
 (`!G x a b:A. x IN group_carrier G /\ a IN group_carrier G /\
               b IN group_carrier G
               ==> group_mul G b x =
                   group_mul G (group_mul G b (group_inv G a))
                               (group_mul G a x)`,
  ASM_SMT_TAC[GROUP_MUL_ASSOC; GROUP_INV; GROUP_MUL; GROUP_MUL_LINV;
    GROUP_MUL_LID]);;

let EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_RINV_CANCEL = prove
 (`!G x a b:A. x IN group_carrier G /\ a IN group_carrier G /\
               b IN group_carrier G
               ==> group_mul G (group_mul G b x)
                               (group_inv G (group_mul G a x)) =
                   group_mul G b (group_inv G a)`,
  ASM_SMT_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL; GROUP_MUL_ASSOC;
    GROUP_MUL_RINV; GROUP_MUL_LID]);;

let
  EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_EXISTS_UNIQUE_OF_SEPARATING_COVER
  =
  prove
   (`!(G:A group) (h:A->bool) (U:num->A->bool) x.
        h subgroup_of G /\ UNIONS (IMAGE U (:num)) = group_carrier G /\
        (!n a b. a IN U n /\ b IN U n /\ group_mul G b (group_inv G a) IN h
                 ==> a = b) /\
        x IN group_carrier G
        ==> ?!g. g IN h /\
                 group_mul G g x IN
                 {y | ?n. y IN U n /\
                          !k. k < n ==> !u w. u IN U k /\ w IN h
                                              ==> ~(y = group_mul G w u)}`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "sep") ASSUME_TAC))) THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. (U:num->A->bool) n SUBSET group_carrier G` ASSUME_TAC
      THENL
     [ASM_SMT_TAC[IN_UNIONS; IN_IMAGE];
      ALL_TAC] THEN
    REWRITE_TAC[EXISTS_UNIQUE_THM; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REMOVE_THEN "sep" (K ALL_TAC) THEN
      SUBGOAL_THEN `?n z. z IN h /\ group_mul G z x IN (U:num->A->bool) n`
      MP_TAC THENL
       [SUBGOAL_THEN `(x:A) IN UNIONS (IMAGE U (:num))` MP_TAC THENL
         [ASM_REWRITE_TAC[]; REWRITE_TAC[UNIONS_IMAGE; IN_ELIM_THM; IN_UNIV]]
           THEN
        ASM_SMT_TAC[GROUP_MUL_LID; subgroup_of];
        ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2
        (X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
      EXISTS_TAC `z:A` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN
      ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `group_mul G (group_inv G w) z:A` THEN
      ASM_SMT_TAC[IN_SUBGROUP_INV; IN_SUBGROUP_MUL; GROUP_MUL_ASSOC;
        GROUP_MUL_LINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`z1:A`; `z2:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `n1:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
         "m1"))))
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `n2:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC
         "m2")))))
         THEN
    SUBGOAL_THEN `n1:num = n2` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `~(m < n) /\ ~(n < m) ==> m:num = n`) THEN
      CONJ_TAC THEN DISCH_TAC THENL
       [REMOVE_THEN "m2" (MP_TAC o SPECL [`group_mul G z1 x:A`;
           `group_mul G z2 (group_inv G z1):A`] o
           (fun th -> MP (SPEC `n1:num` th) (ASSUME `n1:num < n2`))) THEN
        ASM_SMT_TAC[EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_REARR;
          EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_RDIV];
        REMOVE_THEN "m1" (MP_TAC o SPECL [`group_mul G z2 x:A`;
           `group_mul G z1 (group_inv G z2):A`] o
           (fun th -> MP (SPEC `n2:num` th) (ASSUME `n2:num < n1`))) THEN
        ASM_SMT_TAC[EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_REARR;
          EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_RDIV]];
      ALL_TAC] THEN
    ASM_SMT_TAC[EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_RINV_CANCEL;
      EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_RDIV; GROUP_MUL_RCANCEL]);;

let EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP =
  prove
   (`!(G:A group) (top:A topology) (h:A->bool).
          topological_group G top /\ second_countable top /\
          h subgroup_of G /\
          (?V. open_in top V /\ V INTER h = {group_id G})
          ==> ?D. (?U W:num->A->bool.
                     (!n. open_in top (U n)) /\ (!n. open_in top (W n)) /\
                     D = UNIONS {U n DIFF W n | n IN (:num)}) /\
                  !x. x IN group_carrier G
                      ==> ?!g. g IN h /\ group_mul G g x IN D`,
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `V:A->bool`
        STRIP_ASSUME_TAC)))) THEN
    MP_TAC(SPEC_ALL
      EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_SEPARATING_NBHD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `N:A->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`G:A group`; `top:A topology`; `N:A->bool`]
      EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_COUNTABLE_RIGHT_COSET_COVER)
        THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `U:num->A->bool` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(h:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(N:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
     [ASM_MESON_TAC[OPEN_IN_SUBSET; topological_group]; ALL_TAC] THEN
    SUBGOAL_THEN `!n. open_in top ((U:num->A->bool) n)` ASSUME_TAC THENL
     [ASM_MESON_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n a b. a IN (U:num->A->bool) n /\ b IN U n /\
              group_mul G b (group_inv G a) IN h ==> a = b`
    ASSUME_TAC THENL
     [X_GEN_TAC `n:num` THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE] THEN
      ASM_SMT_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_MUL; GROUP_MUL_ASSOC;
        GROUP_MUL_RINV; GROUP_MUL_LID];
      ALL_TAC] THEN
    EXISTS_TAC
     `{y | ?n. y IN (U:num->A->bool) n /\
               !k. k < n ==> !u w. u IN U k /\ w IN h
                                   ==> ~(y = group_mul G w u)}` THEN
    CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`U:num->A->bool`;
        `\n. UNIONS {left_coset G w ((U:num->A->bool) k) | k < n /\ w IN h}`]
        THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[OPEN_IN_UNIONS; OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
        REWRITE_TAC[UNIONS_GSPEC; IN_UNIV; EXTENSION; IN_ELIM_THM; IN_DIFF;
          LEFT_COSET_AS_IMAGE; IN_IMAGE] THEN
        MESON_TAC[]];
      ASM_SMT_TAC[EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP_EXFD_EXISTS_UNIQUE_OF_SEPARATING_COVER]]);;
