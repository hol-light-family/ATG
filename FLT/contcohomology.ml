(* ========================================================================= *)
(* Discrete modules, continuous cochains and continuous cohomology of        *)
(* profinite groups (NSW I.1-2; Serre, Galois Cohomology, I.2;               *)
(* Milne, ADT, I.0). A discrete G-module (discrete_group_module) is a        *)
(* G-module whose stabilizers are open; for G profinite this says that every *)
(* element is fixed by an open normal subgroup                               *)
(* (DISCRETE_GROUP_MODULE_OPEN_INVARIANTS), and each M^U is a discrete       *)
(* G/U-module (DISCRETE_GROUP_MODULE_QUOTIENT_GROUP). Continuous cochains    *)
(* (group_continuous_cochains) are the cochains that are locally constant:   *)
(* near each tuple t there are open sets v_i around the t_i with c constant  *)
(* on the tuples whose entries lie in the v_i. This avoids the product       *)
(* topology, whose points are extensional tuples while group_tuples are not. *)
(* They form a submodule of the cochains                                     *)
(* (SUBMODULE_GROUP_CONTINUOUS_COCHAINS). For G profinite, a continuous      *)
(* cochain is constant on the cosets of U^n for one open normal U            *)
(* (GROUP_CONTINUOUS_COCHAINS_UNIFORM, by compactness of the product         *)
(* topology), and conversely (GROUP_CONTINUOUS_COCHAINS_PROFINITE). For M    *)
(* discrete, the coboundary of a continuous cochain is continuous            *)
(* (GROUP_COBOUNDARY_CONTINUOUS), and the continuous cohomology H^n_cont     *)
(* (group_continuous_cohomology), continuous cocycles modulo coboundaries of *)
(* continuous cochains, is an r-module (MODULE_GROUP_CONTINUOUS_COHOMOLOGY). *)
(* For the discrete topology H^n_cont is H^n in every degree                 *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_DISCRETE_TOPOLOGY). H^1_cont is the module   *)
(* of continuous crossed homomorphisms modulo the principal ones             *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1). Continuous homomorphisms with compatible *)
(* module maps induce maps on H^n_cont                                       *)
(* (GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP), in particular inflation     *)
(* from H^n(G/U,M^U) for U open normal (GROUP_CONTINUOUS_INFLATION). These   *)
(* inflations are compatible and jointly surjective, and a class dies in     *)
(* H^n_cont iff it dies at some smaller V                                    *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_LIMIT). Restriction to open subgroups is     *)
(* r-linear (GROUP_CONTINUOUS_RESTRICTION), and 0 -> H^1(G/U,M^U) ->         *)
(* H^1_cont(G,M) -> H^1_cont(U,M) is exact for U open normal                 *)
(* (GROUP_CONTINUOUS_INFLATION_RESTRICTION), through the comparison map to   *)
(* ordinary cohomology (GROUP_CONTINUOUS_COMPARISON). For abstract groups    *)
(* and N normal with H^1(N,M) = 0 the sequence 0 -> H^2(G/N,M^N) -> H^2(G,M) *)
(* -> H^2(N,M) is exact (GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2_EXPLICIT). *)
(* For U open normal in a profinite G with H^1_cont(U,M) = 0, 0 ->           *)
(* H^2(G/U,M^U) -> H^2_cont(G,M) -> H^2_cont(U,M) is exact                   *)
(* (GROUP_CONTINUOUS_INFLATION_RESTRICTION_2), through the finite levels G/V *)
(* and their transitions. For abstract groups, in every degree some          *)
(* corestriction satisfies cor o res = [G:h], for h of finite index          *)
(* (GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION_LEFT_COSETS).                 *)
(* ========================================================================= *)
(* Pruned for this repository: 82 of the 324 theorems of this file are kept. *)

needs "FLT/profinite.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Algebra/cup_products.ml";;
needs "Algebra/tate_cohomology.ml";;

(* ------------------------------------------------------------------------- *)
(* Discrete G-modules (NSW (1.1.8), p. 7; Serre, Galois Cohomology, I.2.1,   *)
(* p. 10). The stabilizers are the group_stabilizer of grouptheory,          *)
(* subgroups by SUBGROUP_OF_GROUP_STABILIZER; one containing an open         *)
(* neighbourhood of 1 is open (OPEN_IN_SUBGROUP_NEIGHBOURHOOD).              *)
(* submodule (Algebra/modules.ml) is stated for pair-typed modules. For a    *)
(* normal U, GROUP_MODULE_QUOTIENT_GROUP makes M^U a G/U-module, discrete    *)
(* for the discrete topology on G/U, which is finite when U is open          *)
(* (PROFINITE_GROUP_FINITE_QUOTIENT).                                        *)
(* ------------------------------------------------------------------------- *)

let discrete_group_module = new_definition
 `discrete_group_module r (G:K group) (top:K topology)
                        (M:B group#(A->B->B)) (act:K->B->B) <=>
        group_module r G M act /\
        !x. x IN group_carrier(FST M)
            ==> open_in top (group_stabilizer G act x)`;;

let DISCRETE_GROUP_MODULE_OPEN_INVARIANTS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ group_module r G M act
        ==> (discrete_group_module r G top M act <=>
             !x. x IN group_carrier(FST M)
                 ==> ?u. u normal_subgroup_of G /\ open_in top u /\
                         x IN group_invariants (subgroup_generated G u) M act)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[discrete_group_module] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [profinite_group]) THEN
  SUBGOAL_THEN
   `!x. x IN group_carrier(FST(M:B group#(A->B->B)))
        ==> group_stabilizer G (act:K->B->B) x subgroup_of G /\
            group_id G IN group_stabilizer G act x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[SUBGROUP_OF_GROUP_STABILIZER; group_module];
      ASM_SIMP_TAC[group_stabilizer; IN_ELIM_THM; GROUP_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x u. x IN group_carrier(FST(M:B group#(A->B->B))) /\
          u normal_subgroup_of G
          ==> (x IN group_invariants (subgroup_generated G u) M act <=>
               u SUBSET group_stabilizer G (act:K->B->B) x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
    ASM_SIMP_TAC[group_invariants; group_stabilizer; IN_ELIM_THM;
      CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[OPEN_IN_SUBGROUP_NEIGHBOURHOOD; NORMAL_SUBGROUP_IMP_SUBGROUP; subgroup_of]);;

let DISCRETE_GROUP_MODULE_QUOTIENT_GROUP = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) u.
        discrete_group_module r G top M act /\ u normal_subgroup_of G
        ==> discrete_group_module r (quotient_group G u)
             (discrete_topology(group_carrier(quotient_group G u)))
             (subgroup_generated (FST M)
               (group_invariants (subgroup_generated G u) M act),
              SND M)
             (group_quotient_action act)`,
  ASM_SMT_TAC[discrete_group_module; module_on; GROUP_MODULE_QUOTIENT_GROUP;
    OPEN_IN_DISCRETE_TOPOLOGY; GROUP_STABILIZER_SUBSET_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Continuous cochains (NSW I.2, pp. 12-14; Serre, Galois Cohomology, I.2.2, *)
(* p. 10: since the module is discrete, continuous amounts to locally        *)
(* constant). The local definition is closed under the module operations,    *)
(* intersecting the open sets entry by entry. For a profinite G, each tuple  *)
(* t has an open normal W(t) with c constant on the products of the cosets   *)
(* W(t) t_i (GROUP_CONTINUOUS_COCHAINS_COSET, from                           *)
(* PROFINITE_GROUP_COSET_NEIGHBOURHOOD and a finite intersection). The       *)
(* extensional tuples, the points of product_topology {i | i < n} (\i. top), *)
(* are compact, so finitely many of these coset boxes cover all tuples       *)
(* (COMPACT_GROUP_TUPLES_COSET_COVER), and the intersection U of their W(t)  *)
(* works for every tuple (GROUP_CONTINUOUS_COCHAINS_UNIFORM;                 *)
(* IN_RIGHT_COSET_TRANS moves a point along cosets of a smaller subgroup).   *)
(* Conversely a cochain constant on the cosets of an open subgroup is        *)
(* continuous (GROUP_CONTINUOUS_COCHAINS_FROM_UNIFORM).                      *)
(* ------------------------------------------------------------------------- *)

let group_continuous_cochains = new_definition
 `group_continuous_cochains (G:K group) (top:K topology)
                            (M:B group#(A->B->B)) n =
        {c | c IN group_carrier(FST(group_cochains G M n)) /\
             !t. t IN group_tuples G n
                 ==> ?v. (!i:num. i < n ==> open_in top (v i) /\ t i IN v i) /\
                         !t'. t' IN group_tuples G n /\
                              (!i:num. i < n ==> t' i IN v i)
                              ==> c t' = c t}`;;

let IN_GROUP_CONTINUOUS_COCHAINS = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) n c.
        c IN group_continuous_cochains G top M n <=>
        c IN group_carrier(FST(group_cochains G M n)) /\
        !t. t IN group_tuples G n
            ==> ?v. (!i:num. i < n ==> open_in top (v i) /\ t i IN v i) /\
                    !t'. t' IN group_tuples G n /\
                         (!i:num. i < n ==> t' i IN v i)
                         ==> c t' = c t`,
  REWRITE_TAC[group_continuous_cochains; IN_ELIM_THM]);;

let SUBMODULE_GROUP_CONTINUOUS_COCHAINS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) n.
        module r M /\ topological_group G top
        ==> submodule r (group_cochains G M n)
                        (group_continuous_cochains G top M n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN MP_TAC(SPEC_ALL MODULE_GROUP_COCHAINS) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  STRIP_ASSUME_TAC(CONJUNCT2(SPEC_ALL GROUP_COCHAINS)) THEN
  ASM_SIMP_TAC[submodule; subgroup_of; SUBSET; IN_GROUP_CONTINUOUS_COCHAINS; GROUP_ID; GROUP_INV;
    GROUP_MUL; MODULE_SMUL] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    EXISTS_TAC `\i:num. group_carrier G:K->bool` THEN
    ASM_SMT_TAC[RESTRICTION; IN_GROUP_TUPLES; OPEN_IN_TOPSPACE];
    ASM_SMT_TAC[RESTRICTION];
    MAP_EVERY X_GEN_TAC [`c:(num->K)->B`; `d:(num->K)->B`] THEN STRIP_TAC THEN
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K`) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:num->K->bool` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `w:num->K->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:num. (v:num->K->bool) i INTER w i` THEN
    ASM_SMT_TAC[OPEN_IN_INTER; RESTRICTION];
    ASM_SMT_TAC[RESTRICTION]]);;

let COMPACT_GROUP_TUPLES_COSET_COVER = prove
 (`!G (top:K topology) n w.
        topological_group G top /\ compact_space top /\
        (!t. t IN group_tuples G n
             ==> w t subgroup_of G /\ open_in top (w t))
        ==> ?s0. FINITE s0 /\ s0 SUBSET group_tuples G n /\
                 !s. s IN group_tuples G n
                     ==> ?t0. t0 IN s0 /\
                              !i:num. i < n
                                      ==> s i IN right_coset G (w t0) (t0 i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN ABBREV_TAC `C = cartesian_product {i:num | i < n}
                                         (\i. group_carrier(G:K group))` THEN
  SUBGOAL_THEN `!x:num->K. x IN C ==> x IN group_tuples G n` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN_GROUP_TUPLES];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i:num. top:K topology`; `{i:num | i < n}`]
                COMPACT_SPACE_PRODUCT_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[compact_space; compact_in; TOPSPACE_PRODUCT_TOPOLOGY; o_DEF] THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN
  DISCH_THEN(MP_TAC o SPEC
   `IMAGE (\t:num->K. cartesian_product {i:num | i < n}
                       (\i. right_coset G (w t) (t i))) C`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE; SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o SPEC `t:num->K` o check (fun th ->
        is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
        can (find_term ((=) `w:(num->K)->K->bool`)) (concl th))) THEN
      ANTS_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
                      STRIP_TAC] THEN
      SIMP_TAC[OPEN_IN_CARTESIAN_PRODUCT; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; IN_CARTESIAN_PRODUCT];
      ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN_RIGHT_COSET_SELF]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:((num->K)->bool)->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\t:num->K. cartesian_product {i:num | i < n}
                 (\i. right_coset G (w t) (t i))`;
    `C:(num->K)->bool`; `f:((num->K)->bool)->bool`]
   FINITE_SUBSET_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:(num->K)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s0:(num->K)->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:num->K` THEN DISCH_TAC THEN
  UNDISCH_TAC `C SUBSET UNIONS (f:((num->K)->bool)->bool)` THEN
  ASM_REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN
  DISCH_THEN(MP_TAC o SPEC `RESTRICTION {i:num | i < n} (s:num->K)`) THEN
  ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN; RESTRICTION_IN_EXTENSIONAL; RESTRICTION; IN_GROUP_TUPLES]);;

let GROUP_CONTINUOUS_COCHAINS_COSET = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) n c t.
        profinite_group G top /\ c IN group_continuous_cochains G top M n /\
        t IN group_tuples G n
        ==> ?w. w normal_subgroup_of G /\ open_in top w /\
                !t'. t' IN group_tuples G n /\
                     (!i:num. i < n ==> t' i IN right_coset G w (t i))
                     ==> c t' = c t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num->K`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->K->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `?u. !i:num. i < n
                ==> u i normal_subgroup_of G /\ open_in top (u i) /\
                    right_coset G (u i) ((t:num->K) i) SUBSET v i`
  (X_CHOOSE_TAC `u:num->K->bool`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[PROFINITE_GROUP_COSET_NEIGHBOURHOOD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`;
                 `IMAGE (u:num->K->bool) {i:num | i < n}`]
                OPEN_NORMAL_SUBGROUP_INTERS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT; FORALL_IN_IMAGE;
                 IN_ELIM_THM] THEN
    ASM_SMT_TAC[profinite_group];
    STRIP_TAC] THEN
  EXISTS_TAC `group_carrier G INTER INTERS (IMAGE (u:num->K->bool)
                                                  {i:num | i < n})` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t':num->K` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `v:num->K->bool`)) (concl th) &&
    can (find_term ((=) `u:num->K->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT2)) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `t':num->K`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`(t':num->K) i`,`y:K`) THEN
  REWRITE_TAC[GSYM SUBSET; RIGHT_COSET_AS_IMAGE] THEN
  ASM_SIMP_TAC[IMAGE_SUBSET; SUBSET; IN_INTER; INTERS_IMAGE; IN_ELIM_THM]);;

let GROUP_CONTINUOUS_COCHAINS_UNIFORM = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) n c.
        profinite_group G top /\ c IN group_continuous_cochains G top M n
        ==> ?u. u normal_subgroup_of G /\ open_in top u /\
                !s t. s IN group_tuples G n /\ t IN group_tuples G n /\
                      (!i:num. i < n ==> t i IN right_coset G u (s i))
                      ==> c t = c s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [profinite_group]) THEN
  SUBGOAL_THEN
   `?w. !t. t IN group_tuples G n
            ==> w t normal_subgroup_of G /\ open_in top (w t) /\
                !t'. t' IN group_tuples G n /\
                     (!i:num. i < n ==> t' i IN right_coset G (w t) (t i))
                     ==> (c:(num->K)->B) t' = c t`
  (X_CHOOSE_TAC `w:(num->K)->K->bool`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[GROUP_CONTINUOUS_COCHAINS_COSET];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL COMPACT_GROUP_TUPLES_COSET_COVER) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP];
    DISCH_THEN(X_CHOOSE_THEN `s0:(num->K)->bool` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`;
                 `IMAGE (w:(num->K)->K->bool) s0`]
                OPEN_NORMAL_SUBGROUP_INTERS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[];
    STRIP_TAC] THEN
  EXISTS_TAC `group_carrier G INTER INTERS (IMAGE (w:(num->K)->K->bool) s0)`
  THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:num->K` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `s0:(num->K)->bool`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:num->K` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(t0:num->K) IN group_tuples G n` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `t0:num->K`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  TRANS_TAC EQ_TRANS `(c:(num->K)->B) t0` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC IN_RIGHT_COSET_TRANS THEN
  EXISTS_TAC `group_carrier G INTER INTERS (IMAGE (w:(num->K)->K->bool) s0)`
  THEN EXISTS_TAC `(s:num->K) i` THEN
  ASM_SIMP_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; IN_INTER; INTERS_IMAGE; IN_ELIM_THM];
    ASM_SMT_TAC[IN_GROUP_TUPLES];
    ASM_SMT_TAC[IN_GROUP_TUPLES]]);;

let GROUP_CONTINUOUS_COCHAINS_FROM_UNIFORM = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) n c u.
        topological_group G top /\
        c IN group_carrier(FST(group_cochains G M n)) /\
        u subgroup_of G /\ open_in top u /\
        (!s t. s IN group_tuples G n /\ t IN group_tuples G n /\
               (!i:num. i < n ==> t i IN right_coset G u (s i))
               ==> c t = c s)
        ==> c IN group_continuous_cochains G top M n`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  EXISTS_TAC `\i:num. right_coset G u ((t:num->K) i)` THEN
  ASM_SMT_TAC[IN_GROUP_TUPLES; IN_RIGHT_COSET_SELF; OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES]);;

let GROUP_CONTINUOUS_COCHAINS_PROFINITE = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) n c.
        profinite_group G top
        ==> (c IN group_continuous_cochains G top M n <=>
             c IN group_carrier(FST(group_cochains G M n)) /\
             ?u. u normal_subgroup_of G /\ open_in top u /\
                 !s t. s IN group_tuples G n /\ t IN group_tuples G n /\
                       (!i:num. i < n ==> t i IN right_coset G u (s i))
                       ==> c t = c s)`,
  ASM_SMT_TAC[IN_GROUP_CONTINUOUS_COCHAINS; GROUP_CONTINUOUS_COCHAINS_UNIFORM;
    GROUP_CONTINUOUS_COCHAINS_FROM_UNIFORM; profinite_group; NORMAL_SUBGROUP_IMP_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* Continuous cohomology (NSW (1.2.2), p. 13; Serre, Galois Cohomology,      *)
(* I.2.2, p. 10). For G profinite and M discrete, a continuous cochain c is  *)
(* constant on the cosets of U^n and takes finitely many values, since G/U   *)
(* is finite (FINITE_IMAGE_GROUP_CONTINUOUS_COCHAIN); each value is fixed by *)
(* an open normal subgroup, and the intersection V of U with these is open   *)
(* normal: c is constant on the cosets of V^n (RIGHT_COSET_MONO passes from  *)
(* V to U) and has its values in M^V (GROUP_CONTINUOUS_COCHAINS_LEVEL; V can *)
(* be taken inside any given open normal subgroup). Then dc is constant on   *)
(* the cosets of V^(n+1) (GROUP_COBOUNDARY_CONTINUOUS): in the first term g  *)
(* acts on the values through its coset V g (GROUP_QUOTIENT_ACTION), and in  *)
(* the merged terms products of cosets of the normal V are cosets            *)
(* (GROUP_SETMUL_RIGHT_COSET). The continuous cocycles                       *)
(* (group_continuous_cocycles) modulo the coboundaries of continuous         *)
(* cochains (group_continuous_coboundaries) form the r-module H^n_cont       *)
(* (group_continuous_cohomology,                                             *)
(* SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES,                         *)
(* MODULE_GROUP_CONTINUOUS_COHOMOLOGY). Every 0-cochain is continuous        *)
(* (GROUP_CONTINUOUS_COCHAINS_0).                                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_IMAGE_GROUP_CONTINUOUS_COCHAIN = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) n c.
        profinite_group G top /\ c IN group_continuous_cochains G top M n
        ==> FINITE(IMAGE c (group_tuples G n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL GROUP_CONTINUOUS_COCHAINS_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:K->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\X:num->K->bool. (c:(num->K)->B) (\i. @x. x IN X i))
          (cartesian_product {i:num | i < n} (\i. group_cosets G u))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN
    REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN ASM_SMT_TAC[FINITE_SUBSET; FINITE_NUMSEG_LT;
      PROFINITE_GROUP_FINITE_INDEX];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i:num. i < n ==> (t:num->K) i IN group_carrier G`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(t:num->K) IN group_tuples G n` THEN
    SIMP_TAC[IN_GROUP_TUPLES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i < n
            ==> (@x. x IN right_coset G u ((t:num->K) i)) IN
                right_coset G u (t i) /\
                (@x. x IN right_coset G u (t i)) IN group_carrier G`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_RIGHT_COSET_SELF; RIGHT_COSET; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  EXISTS_TAC `RESTRICTION {i:num | i < n} (\i. right_coset G u ((t:num->K) i))`
  THEN REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_GROUP_TUPLES];
    SIMP_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION_IN_EXTENSIONAL;
      MESON[IN] `!s (f:num->K->bool). EXTENSIONAL s f <=> f IN EXTENSIONAL s`; RESTRICTION;
      IN_ELIM_THM; group_cosets] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `(t:num->K) i` THEN ASM_SIMP_TAC[]]);;

let GROUP_CONTINUOUS_COCHAINS_LEVEL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U n c.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U /\
        c IN group_continuous_cochains G top M n
        ==> ?V. V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
                (!s t. s IN group_tuples G n /\ t IN group_tuples G n /\
                       (!i. i < n ==> t i IN right_coset G V (s i))
                       ==> c t = c s) /\
                (!t. t IN group_tuples G n
                     ==> c t IN group_invariants (subgroup_generated G V)
                                                 M act)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
  THEN
  SUBGOAL_THEN
   `!t. t IN group_tuples G n
        ==> (c:(num->K)->B) t IN group_carrier(FST(M:B group#(A->B->B)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GROUP_CONTINUOUS_COCHAINS; IN_GROUP_COCHAINS];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_CONTINUOUS_COCHAINS_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:K->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL DISCRETE_GROUP_MODULE_OPEN_INVARIANTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:B->K->bool` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  MP_TAC(ISPECL [`G:K group`; `top:K topology`;
                 `(U:K->bool) INSERT (u:K->bool) INSERT
                  IMAGE (N:B->K->bool)
                        (IMAGE (c:(num->K)->B) (group_tuples G n))`]
    OPEN_NORMAL_SUBGROUP_INTERS) THEN
  ABBREV_TAC
   `V = group_carrier G INTER
        INTERS ((U:K->bool) INSERT (u:K->bool) INSERT
                IMAGE (N:B->K->bool)
                      (IMAGE (c:(num->K)->B) (group_tuples G n)))` THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FORALL_IN_INSERT;
                 FORALL_IN_IMAGE; FINITE_IMAGE_GROUP_CONTINUOUS_COCHAIN];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `V SUBSET (U:K->bool) /\ V SUBSET (u:K->bool) /\
    (!t. t IN group_tuples (G:K group) n
         ==> V SUBSET (N:B->K->bool) ((c:(num->K)->B) t))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN
    ASM_SIMP_TAC[SUBSET; IN_INTER; IN_INTERS; FORALL_IN_INSERT; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  EXISTS_TAC `V:K->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[RIGHT_COSET_MONO; SUBSET];
    ASM_MESON_TAC[GROUP_INVARIANTS_SUBGROUP_GENERATED_MONO; SUBSET]]);;

let GROUP_COBOUNDARY_CONTINUOUS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n c.
        profinite_group G top /\ discrete_group_module r G top M act /\
        c IN group_continuous_cochains G top M n
        ==> group_coboundary G M act n c IN
            group_continuous_cochains G top M (SUC n)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) IN
      group_carrier(FST(group_cochains G (M:B group#(A->B->B)) n))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GROUP_CONTINUOUS_COCHAINS]; ALL_TAC] THEN
  ASM_SIMP_TAC[GROUP_CONTINUOUS_COCHAINS_PROFINITE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_COBOUNDARY_IN_GROUP_COCHAINS];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in top (group_carrier G:K->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[OPEN_IN_TOPSPACE; profinite_group; topological_group];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `group_carrier G:K->bool`; `n:num`; `c:(num->K)->B`]
    GROUP_CONTINUOUS_COCHAINS_LEVEL) THEN
  ASM_REWRITE_TAC[CARRIER_NORMAL_SUBGROUP_OF] THEN
  DISCH_THEN(X_CHOOSE_THEN `V:K->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  EXISTS_TAC `V:K->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_COBOUNDARY_APPLY] THEN
  SUBGOAL_THEN
   `(s:num->K) o SUC IN group_tuples G n /\
    (t:num->K) o SUC IN group_tuples G n`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GROUP_TUPLES; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:(num->K)->B) (t o SUC) = c (s o SUC)` SUBST1_TAC THENL
   [ASM_SMT_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (c:(num->K)->B) (group_tuple_merge G k t) = c (group_tuple_merge G k s)`
  (fun th -> REWRITE_TAC[th]) THENL
   [X_GEN_TAC `k:num` THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GROUP_TUPLE_MERGE_IN_GROUP_TUPLES] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[group_tuple_merge] THEN
    ASM_SMT_TAC[GROUP_SETMUL_RIGHT_COSET; IN_GROUP_SETMUL; IN_GROUP_TUPLES];
    ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`; `(t:num->K) 0`;
                 `(c:(num->K)->B) (s o SUC)`] GROUP_QUOTIENT_ACTION) THEN
  ASM_SMT_TAC[GROUP_QUOTIENT_ACTION; IN_RIGHT_COSET_EQ; IN_GROUP_TUPLES]);;

let group_continuous_cocycles = new_definition
 `group_continuous_cocycles (G:K group) (top:K topology)
                            (M:B group#(A->B->B)) (act:K->B->B) n =
        group_cocycles G M act n INTER group_continuous_cochains G top M n`;;

let group_continuous_coboundaries = define
 `group_continuous_coboundaries (G:K group) (top:K topology)
                                (M:B group#(A->B->B)) (act:K->B->B) 0 =
        {group_id(FST(group_cochains G M 0))} /\
  group_continuous_coboundaries G top M act (SUC n) =
        IMAGE (group_coboundary G M act n)
              (group_continuous_cochains G top M n)`;;

let group_continuous_cohomology = new_definition
 `group_continuous_cohomology (G:K group) (top:K topology)
                              (M:B group#(A->B->B)) (act:K->B->B) n =
        quotient_module
         (subgroup_generated (FST(group_cochains G M n))
                             (group_continuous_cocycles G top M act n),
          SND(group_cochains G M n))
         (group_continuous_coboundaries G top M act n)`;;

let SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act
        ==> submodule r (group_cochains G M n)
                        (group_continuous_cocycles G top M act n) /\
            module r (subgroup_generated (FST(group_cochains G M n))
                       (group_continuous_cocycles G top M act n),
                      SND(group_cochains G M n)) /\
            submodule r (subgroup_generated (FST(group_cochains G M n))
                          (group_continuous_cocycles G top M act n),
                         SND(group_cochains G M n))
                      (group_continuous_coboundaries G top M act n) /\
            group_continuous_coboundaries G top M act n normal_subgroup_of
            subgroup_generated (FST(group_cochains G M n))
                               (group_continuous_cocycles G top M act n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
  THEN
  SUBGOAL_THEN
   `!n. submodule r (group_cochains G M n)
                    (group_continuous_cocycles G (top:K topology)
                       (M:B group#(A->B->B)) (act:K->B->B) n)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[group_continuous_cocycles; SUBMODULE_INTER; SUBMODULE_GROUP_COCYCLES;
     SUBMODULE_GROUP_CONTINUOUS_COCHAINS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `submodule r (group_cochains G M n)
      (group_continuous_coboundaries G (top:K topology)
         (M:B group#(A->B->B)) (act:K->B->B) n) /\
    group_continuous_coboundaries G top M act n SUBSET
    group_continuous_cocycles G top M act n`
  STRIP_ASSUME_TAC THENL
   [DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
     (SPEC `n:num` num_CASES) THEN
    REWRITE_TAC[group_continuous_coboundaries] THENL
     [ASM_SMT_TAC[SUBMODULE_TRIVIAL; MODULE_GROUP_COCHAINS;
       SUBMODULE_IMP_SUBGROUP; subgroup_of];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_continuous_cochains G top M m subgroup_of
      FST(group_cochains (G:K group) (M:B group#(A->B->B)) m)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_GROUP_CONTINUOUS_COCHAINS; submodule];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[SUBMODULE_GROUP_IMAGE; group_image; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
       MODULE_SUBMODULE; MODULE_GROUP_COCHAINS; SUBMODULE_GROUP_CONTINUOUS_COCHAINS;
       MODULE_HOMOMORPHISM_GROUP_COBOUNDARY; module_on; MODULE_HOMOMORPHISM_FROM_SUBMODULE];
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; group_continuous_cocycles; IN_INTER; group_cocycles;
        group_kernel; IN_ELIM_THM; IN_GROUP_CONTINUOUS_COCHAINS; GROUP_COBOUNDARY_IN_GROUP_COCHAINS;
        GROUP_COBOUNDARY_COBOUNDARY; GROUP_COBOUNDARY_CONTINUOUS]];
    ALL_TAC] THEN
  ASM_SMT_TAC[MODULE_GROUP_COCHAINS; MODULE_SUBMODULE;
    SUBMODULE_OF_SUBGROUP_GENERATED; SUBMODULE_IMP_SUBGROUP; MODULE_IMP_ABELIAN_GROUP;
    ABELIAN_GROUP_NORMAL_SUBGROUP]);;

let MODULE_GROUP_CONTINUOUS_COHOMOLOGY = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act
        ==> module r (group_continuous_cohomology G top M act n)`,
  ASM_SMT_TAC[group_continuous_cohomology; MODULE_QUOTIENT_MODULE;
    SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES]);;

let GROUP_CONTINUOUS_COCHAINS_0 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)).
        module r M
        ==> group_continuous_cochains G top M 0 =
            group_carrier(FST(group_cochains G M 0))`,
  ASM_SMT_TAC[IN_GROUP_CONTINUOUS_COCHAINS; IN_GROUP_COCHAINS]);;

(* ------------------------------------------------------------------------- *)
(* Discrete groups (NSW I.2, p. 14; Serre, Galois Cohomology, I.2.2). For    *)
(* the discrete topology every cochain is continuous, with the boxes {t i}   *)
(* (GROUP_CONTINUOUS_COCHAINS_DISCRETE_TOPOLOGY), so the continuous cocycles *)
(* and coboundaries are the ordinary ones                                    *)
(* (GROUP_CONTINUOUS_COBOUNDARIES_DISCRETE_TOPOLOGY) and H^n_cont is H^n in  *)
(* every degree (GROUP_CONTINUOUS_COHOMOLOGY_DISCRETE_TOPOLOGY).             *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COCHAINS_DISCRETE_TOPOLOGY = prove
 (`!r G (M:B group#(A->B->B)) n.
        module r M
        ==> group_continuous_cochains G (discrete_topology(group_carrier G))
                                      M n =
            group_carrier(FST(group_cochains (G:K group) M n))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_GROUP_CONTINUOUS_COCHAINS] THEN
  X_GEN_TAC `c:(num->K)->B` THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  EXISTS_TAC `\i:num. {(t:num->K) i}` THEN
  ASM_SMT_TAC[OPEN_IN_DISCRETE_TOPOLOGY; IN_GROUP_TUPLES; IN_GROUP_COCHAINS]);;

let GROUP_CONTINUOUS_COBOUNDARIES_DISCRETE_TOPOLOGY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        module r M
        ==> group_continuous_cocycles G (discrete_topology(group_carrier G))
                                      M act n =
            group_cocycles G M act n /\
            group_continuous_coboundaries G
             (discrete_topology(group_carrier G)) M act n =
            group_coboundaries G M act n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[group_continuous_cocycles;
    MATCH_MP GROUP_CONTINUOUS_COCHAINS_DISCRETE_TOPOLOGY th]) THEN
  CONJ_TAC THENL
   [SIMP_TAC[SET_RULE `(s:((num->K)->B)->bool) INTER t = s <=> s SUBSET t`; group_cocycles;
      group_kernel; SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[num_CASES; group_continuous_coboundaries; group_coboundaries; group_image;
    GROUP_CONTINUOUS_COCHAINS_DISCRETE_TOPOLOGY]);;

let GROUP_CONTINUOUS_COHOMOLOGY_DISCRETE_TOPOLOGY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n.
        group_module r G M act
        ==> group_continuous_cohomology G
             (discrete_topology(group_carrier G)) M act n =
            group_cohomology G M act n`,
  ASM_SMT_TAC[GROUP_MODULE_ACTION; group_continuous_cohomology; group_cohomology; module_on;
    GROUP_CONTINUOUS_COBOUNDARIES_DISCRETE_TOPOLOGY]);;

(* ------------------------------------------------------------------------- *)
(* For U normal in G the quotient map G -> G/U and the inclusion M^U -> M    *)
(* form a compatible pair: GROUP_QUOTIENT_INFLATION_COMPATIBLE of            *)
(* Algebra/group_cohomology.ml, here with module_on unfolded, the form in    *)
(* which it is used below.                                                   *)
(* ------------------------------------------------------------------------- *)

let GROUP_QUOTIENT_INFLATION_COMPATIBLE_ALT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) U.
        group_module r G M act /\ U normal_subgroup_of G
        ==> group_module r (quotient_group G U)
             (subgroup_generated (FST M)
               (group_invariants (subgroup_generated G U) M act),
              SND M)
             (group_quotient_action act) /\
            group_homomorphism (G,quotient_group G U) (right_coset G U) /\
            module_homomorphism r
             ((subgroup_generated (FST M)
                (group_invariants (subgroup_generated G U) M act),
               SND M),M)
             (\x:B. x) /\
            (!g x. g IN group_carrier G /\
                   x IN group_carrier
                         (subgroup_generated (FST M)
                           (group_invariants (subgroup_generated G U) M act))
                   ==> group_quotient_action act (right_coset G U g) x =
                       act g x)`,
  REWRITE_TAC[REWRITE_RULE[module_on] GROUP_QUOTIENT_INFLATION_COMPATIBLE]);;

let MODULE_EXACTNESS_COMPARISON = prove
 (`!r (H0:X group#(A->X->X)) (H1:Y group#(A->Y->Y))
    (H2:U group#(A->U->U)) (H3:V group#(A->V->V))
    (K2:W group#(A->W->W)) (K3:Z group#(A->Z->Z))
    fi fr oi orr cq cg cu.
        module_homomorphism r (H0,H2) fi /\
        module_homomorphism r (H2,H3) fr /\
        module_monomorphism r (H1,K2) oi /\
        module_exactness r (H1,K2,K3) (oi,orr) /\
        module_monomorphism r (H0,H1) cq /\
        module_monomorphism r (H2,K2) cg /\
        module_monomorphism r (H3,K3) cu /\
        (!x. x IN group_carrier(FST H0) ==> cg(fi x) = oi(cq x)) /\
        (!y. y IN group_carrier(FST H2) ==> cu(fr y) = orr(cg y)) /\
        (!x y. x IN group_carrier(FST H1) /\ y IN group_carrier(FST H2) /\
               oi x = cg y
               ==> ?x'. x' IN group_carrier(FST H0) /\ cq x' = x)
        ==> module_monomorphism r (H0,H2) fi /\
            module_exactness r (H0,H2,H3) (fi,fr)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MODULE_MONOMORPHISM_INJECTIVE; module_exactness;
              module_homomorphism; group_homomorphism; group_image;
              group_kernel; EXTENSION; SUBSET; FORALL_IN_IMAGE; IN_IMAGE;
              IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y:U` THEN EQ_TAC THENL [ASM_SMT_TAC[GROUP_ID]; ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Classes (NSW I.2, p. 14; Serre, Galois Cohomology, I.2.2). A class in     *)
(* H^n_cont is the coset of a continuous cocycle                             *)
(* (CARRIER_GROUP_CONTINUOUS_COHOMOLOGY), with the operations and the        *)
(* equality criterion of GROUP_COHOMOLOGY_CLASS_CLAUSES                      *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_CLASS). The continuous coboundaries are      *)
(* continuous cocycles (GROUP_CONTINUOUS_COBOUNDARIES_SUBSET_COCYCLES), and  *)
(* in degree 0 they are the ordinary ones (GROUP_CONTINUOUS_COBOUNDARIES_0). *)
(* ------------------------------------------------------------------------- *)

let CARRIER_GROUP_CONTINUOUS_COHOMOLOGY = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act
        ==> group_carrier(FST(group_continuous_cohomology G top M act n)) =
            {right_coset
              (subgroup_generated (FST(group_cochains G M n))
                                  (group_continuous_cocycles G top M act n))
              (group_continuous_coboundaries G top M act n) c |c|
             c IN group_continuous_cocycles G top M act n}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[group_continuous_cohomology; quotient_module] THEN
  MP_TAC(SPEC_ALL SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
    ONCE_REWRITE_RULE[GSYM PAIR] o check ((=) `submodule (r:A ring) (group_cochains (G:K group) (M:B
      group#(A->B->B)) n)` o rator o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIR]) THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let GROUP_CONTINUOUS_COHOMOLOGY_CLASS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
    profinite_group G top /\ discrete_group_module r G top M act
    ==> (!c c'.
          c IN group_continuous_cocycles G top M act n /\
          c' IN group_continuous_cocycles G top M act n
          ==> group_mul (FST(group_continuous_cohomology G top M act n))
               (right_coset
                 (subgroup_generated (FST(group_cochains G M n))
                    (group_continuous_cocycles G top M act n))
                 (group_continuous_coboundaries G top M act n) c)
               (right_coset
                 (subgroup_generated (FST(group_cochains G M n))
                    (group_continuous_cocycles G top M act n))
                 (group_continuous_coboundaries G top M act n) c') =
              right_coset
               (subgroup_generated (FST(group_cochains G M n))
                  (group_continuous_cocycles G top M act n))
               (group_continuous_coboundaries G top M act n)
               (group_mul (FST(group_cochains G M n)) c c')) /\
        (!a c.
          a IN ring_carrier r /\ c IN group_continuous_cocycles G top M act n
          ==> SND(group_continuous_cohomology G top M act n) a
               (right_coset
                 (subgroup_generated (FST(group_cochains G M n))
                    (group_continuous_cocycles G top M act n))
                 (group_continuous_coboundaries G top M act n) c) =
              right_coset
               (subgroup_generated (FST(group_cochains G M n))
                  (group_continuous_cocycles G top M act n))
               (group_continuous_coboundaries G top M act n)
               (SND(group_cochains G M n) a c)) /\
        (!c c'.
          c IN group_continuous_cocycles G top M act n /\
          c' IN group_continuous_cocycles G top M act n
          ==> (right_coset
                (subgroup_generated (FST(group_cochains G M n))
                   (group_continuous_cocycles G top M act n))
                (group_continuous_coboundaries G top M act n) c =
               right_coset
                (subgroup_generated (FST(group_cochains G M n))
                   (group_continuous_cocycles G top M act n))
                (group_continuous_coboundaries G top M act n) c' <=>
               group_mul (FST(group_cochains G M n)) c
                (group_inv (FST(group_cochains G M n)) c') IN
               group_continuous_coboundaries G top M act n)) /\
        group_id(FST(group_continuous_cohomology G top M act n)) =
        group_continuous_coboundaries G top M act n /\
        (!c. c IN group_continuous_cocycles G top M act n
             ==> (right_coset
                   (subgroup_generated (FST(group_cochains G M n))
                      (group_continuous_cocycles G top M act n))
                   (group_continuous_coboundaries G top M act n) c =
                  group_continuous_coboundaries G top M act n <=>
                  c IN group_continuous_coboundaries G top M act n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP o
    ONCE_REWRITE_RULE[GSYM PAIR] o check ((=) `submodule (r:A ring) (group_cochains (G:K group) (M:B
      group#(A->B->B)) n)` o rator o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIR]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBMODULE_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[group_continuous_cohomology; quotient_module; QUOTIENT_GROUP_MUL; QUOTIENT_GROUP_ID;
    RIGHT_COSET_EQ; RIGHT_COSET_EQ_SUBGROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP; group_div;
    CONJUNCT2 SUBGROUP_GENERATED; QUOTIENT_MODULE_SMUL]);;

let GROUP_CONTINUOUS_COBOUNDARIES_SUBSET_COCYCLES = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act
        ==> group_continuous_coboundaries G top M act n SUBSET
            group_continuous_cocycles G top M act n`,
  ASM_SMT_TAC[SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES; SUBMODULE_IMP_SUBGROUP;
    SUBMODULE_IMP_SUBSET; CARRIER_SUBGROUP_GENERATED_SUBGROUP]);;

let GROUP_CONTINUOUS_COBOUNDARIES_0 = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        group_continuous_coboundaries G top M act 0 =
        group_coboundaries G M act 0`,
  REWRITE_TAC[group_continuous_coboundaries; group_coboundaries]);;

(* ------------------------------------------------------------------------- *)
(* Continuous crossed homomorphisms and H^1_cont (NSW I.2, p. 15; Serre,     *)
(* Galois Cohomology, I.2.2). A map into a discrete space is continuous iff  *)
(* it is locally constant (CONTINUOUS_MAP_INTO_DISCRETE_TOPOLOGY). The       *)
(* continuous crossed homomorphisms (continuous_crossed_homomorphisms,       *)
(* IN_CONTINUOUS_CROSSED_HOMOMORPHISMS) form a submodule of the functions G  *)
(* -> M (SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) containing the          *)
(* principal ones, since g |-> g x - x is constant on the left cosets of the *)
(* open stabilizer of x (PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS). A      *)
(* 1-cochain c is a continuous cocycle iff it is a cocycle that is locally   *)
(* constant in its argument (IN_GROUP_CONTINUOUS_COCYCLES_1), that is iff g  *)
(* |-> c(\i. g) is a continuous crossed homomorphism                         *)
(* (GROUP_CONTINUOUS_COCYCLES_1). Every 0-cochain is continuous, so the      *)
(* continuous 1-coboundaries are the ordinary ones                           *)
(* (GROUP_CONTINUOUS_COBOUNDARIES_1). Hence H^1_cont is isomorphic to the    *)
(* continuous crossed homomorphisms modulo the principal ones                *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_1), by the proof of GROUP_COHOMOLOGY_1.      *)
(* ------------------------------------------------------------------------- *)

let continuous_crossed_homomorphisms = new_definition
 `continuous_crossed_homomorphisms (G:K group) (top:K topology)
                                   (M:B group#(A->B->B)) (act:K->B->B) =
        {f | f IN crossed_homomorphisms G M act /\
             continuous_map (top,discrete_topology(group_carrier(FST M))) f}`;;

let IN_CONTINUOUS_CROSSED_HOMOMORPHISMS = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) f.
        topological_group G top
        ==> (f IN continuous_crossed_homomorphisms G top M act <=>
             f IN crossed_homomorphisms G M act /\
             !g. g IN group_carrier G
                 ==> ?v. open_in top v /\ g IN v /\
                         !h. h IN v ==> f h = f g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN ASM_REWRITE_TAC[continuous_crossed_homomorphisms; IN_ELIM_THM;
    CONTINUOUS_MAP_INTO_DISCRETE_TOPOLOGY] THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> (p /\ q /\ r <=> p /\ r)`) THEN
  SIMP_TAC[crossed_homomorphisms; IN_ELIM_THM]);;

let SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        group_module r G M act /\ topological_group G top
        ==> submodule r (product_module (group_carrier G) (\g:K. M))
                        (continuous_crossed_homomorphisms G top M act)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN MP_TAC(SPEC_ALL SUBMODULE_CROSSED_HOMOMORPHISMS) THEN
  ASM_SIMP_TAC[submodule; subgroup_of; SUBSET; IN_CONTINUOUS_CROSSED_HOMOMORPHISMS;
    product_module; PRODUCT_GROUP] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RESTRICTION; OPEN_IN_TOPSPACE];
    ASM_SMT_TAC[RESTRICTION; OPEN_IN_SUBSET];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `g:K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K`) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:K->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:K` o check (can (find_term ((=) `open_in (top:K topology)`)) o
      concl)) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:K->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(v:K->bool) INTER w` THEN ASM_SMT_TAC[OPEN_IN_INTER; RESTRICTION; OPEN_IN_SUBSET];
    ASM_SMT_TAC[RESTRICTION; OPEN_IN_SUBSET]]);;

let PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        topological_group G top /\ discrete_group_module r G top M act
        ==> principal_crossed_homomorphisms G M act SUBSET
            continuous_crossed_homomorphisms G top M act`,
  REPEAT GEN_TAC THEN REWRITE_TAC[discrete_group_module] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `f:K->B` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[PRINCIPAL_CROSSED_HOMOMORPHISMS_SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC
   `(f:K->B) IN principal_crossed_homomorphisms G (M:B group#(A->B->B))
                                                (act:K->B->B)` THEN
  REWRITE_TAC[principal_crossed_homomorphisms; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  X_GEN_TAC `g:K` THEN DISCH_TAC THEN
  EXISTS_TAC `left_coset G (g:K) (group_stabilizer G (act:K->B->B) x)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES];
    REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING;
                group_stabilizer] THEN
    MAP_EVERY EXISTS_TAC [`g:K`; `group_id G:K`] THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_MUL_RID];
    REWRITE_TAC[left_coset; group_setmul; IN_ELIM_THM; IN_SING;
                group_stabilizer] THEN
    ASM_SMT_TAC[RESTRICTION; GROUP_MUL]]);;

let IN_GROUP_CONTINUOUS_COCYCLES_1 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) c.
        group_module r G M act /\ topological_group G top
        ==> (c IN group_continuous_cocycles G top M act 1 <=>
             c IN group_cocycles G M act 1 /\
             !g. g IN group_carrier G
                 ==> ?v. open_in top v /\ g IN v /\
                         !h. h IN v ==> c(\i:num. h) = c(\i. g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN REWRITE_TAC[group_continuous_cocycles; IN_INTER;
                   IN_GROUP_CONTINUOUS_COCHAINS] THEN
  ASM_CASES_TAC `c IN group_cocycles G (M:B group#(A->B->B)) (act:K->B->B) 1`
  THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(c:(num->K)->B) IN
    group_carrier(FST(group_cochains G (M:B group#(A->B->B)) 1)) /\
    (!s t:num->K. s 0 = t 0 ==> c s = c t)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `c IN group_cocycles G (M:B group#(A->B->B)) (act:K->B->B) 1` THEN
    REWRITE_TAC[group_cocycles; group_kernel; IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_GROUP_COCHAINS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_GROUP_TUPLES; ARITH_RULE `i < 1 <=> i = 0`;
                  MESON[] `(!i:num. i = 0 ==> P i) <=> P 0`] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ASM_SMT_TAC[OPEN_IN_SUBSET];
    X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(t:num->K) 0`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:K->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:num. v:K->bool` THEN ASM_SMT_TAC[]]);;

let GROUP_CONTINUOUS_COCYCLES_1 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) c.
        group_module r G M act /\ topological_group G top
        ==> (c IN group_continuous_cocycles G top M act 1 <=>
             c IN group_carrier(FST(group_cochains G M 1)) /\
             RESTRICTION (group_carrier G) (\g. c(\i:num. g)) IN
             continuous_crossed_homomorphisms G top M act)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN ASM_SIMP_TAC[IN_GROUP_CONTINUOUS_COCYCLES_1; IN_CONTINUOUS_CROSSED_HOMOMORPHISMS] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_COCYCLES_1 th]) THEN
  ASM_SMT_TAC[OPEN_IN_SUBSET; RESTRICTION]);;

let GROUP_CONTINUOUS_COBOUNDARIES_1 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        module r M
        ==> group_continuous_coboundaries G top M act 1 =
            group_coboundaries G M act 1`,
  ASM_SMT_TAC[ONE; group_continuous_coboundaries; group_coboundaries; group_image;
    GROUP_CONTINUOUS_COCHAINS_0]);;

let GROUP_CONTINUOUS_COHOMOLOGY_1 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act
        ==> isomorphic_module r
             (group_continuous_cohomology G top M act 1,
              quotient_module
               (subgroup_generated
                 (FST(product_module (group_carrier G) (\g:K. M)))
                 (continuous_crossed_homomorphisms G top M act),
                SND(product_module (group_carrier G) (\g:K. M)))
               (principal_crossed_homomorphisms G M act))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [profinite_group]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_MODULE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
    SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  MP_TAC(SPEC_ALL SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS) THEN
  ASM_SIMP_TAC[group_continuous_cohomology; GROUP_CONTINUOUS_COBOUNDARIES_1; GSYM module_on] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_IMP_ISOMORPHIC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `module_on (group_cochains G (M:B group#(A->B->B)) 1)
               (group_continuous_cocycles G top M (act:K->B->B) 1)`;
    `group_coboundaries G (M:B group#(A->B->B)) (act:K->B->B) 1`;
    `module_on (product_module (group_carrier G) (\g:K. M:B group#(A->B->B)))
               (continuous_crossed_homomorphisms G top M (act:K->B->B))`;
    `principal_crossed_homomorphisms G (M:B group#(A->B->B)) (act:K->B->B)`;
    `\c. RESTRICTION (group_carrier G) (\g:K. (c:(num->K)->B)(\i:num. g))`]
   MODULE_ISOMORPHISM_QUOTIENT_MAP) THEN
  ASM_SIMP_TAC[MODULE_MODULE_ON; MODULE_PRODUCT_MODULE;
               CARRIER_MODULE_ON_SUBMODULE;
               SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS;
               PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS;
               REWRITE_RULE[GSYM module_on]
                (MODULE_VAR_RULE SUBMODULE_OF_SUBGROUP_GENERATED)] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[MODULE_HOMOMORPHISM_INTO_SUBMODULE; MODULE_HOMOMORPHISM_FROM_SUBMODULE;
        MODULE_HOMOMORPHISM_GROUP_COCHAINS_1; CARRIER_MODULE_ON_SUBMODULE; SUBSET; FORALL_IN_IMAGE;
        GROUP_CONTINUOUS_COCYCLES_1];
      ASM_SMT_TAC[GROUP_COCYCLES_1_IMAGE; IN_IMAGE; GROUP_CONTINUOUS_COCYCLES_1;
        IN_GROUP_COCYCLES; IN_CONTINUOUS_CROSSED_HOMOMORPHISMS];
      ASM_SIMP_TAC[GROUP_COBOUNDARIES_1; GROUP_CONTINUOUS_COCYCLES_1]];
    MESON_TAC[]]);;

let TRIVIAL_GROUP_CONTINUOUS_COHOMOLOGY_1 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act
        ==> (trivial_group(FST(group_continuous_cohomology G top M act 1)) <=>
             continuous_crossed_homomorphisms G top M act =
             principal_crossed_homomorphisms G M act)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
    [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
  THEN
  MP_TAC(SPEC_ALL GROUP_CONTINUOUS_COHOMOLOGY_1) THEN
  ASM_SMT_TAC[ISOMORPHIC_MODULE_TRIVIALITY; SUBMODULE_CONTINUOUS_CROSSED_HOMOMORPHISMS;
    SUBMODULE_PRINCIPAL_CROSSED_HOMOMORPHISMS; PRINCIPAL_CROSSED_HOMOMORPHISMS_CONTINUOUS;
    MODULE_PRODUCT_MODULE; TRIVIAL_QUOTIENT_MODULE_EQ; MODULE_SUBMODULE;
    SUBMODULE_OF_SUBGROUP_GENERATED; CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBMODULE_IMP_SUBGROUP]);;

(* ------------------------------------------------------------------------- *)
(* The continuous cochains lie in the cochains                               *)
(* (GROUP_CONTINUOUS_COCHAINS_SUBSET).                                       *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COCHAINS_SUBSET = prove
 (`!G (top:K topology) (M:B group#(A->B->B)) n.
        group_continuous_cochains G top M n SUBSET
        group_carrier(FST(group_cochains G M n))`,
  SIMP_TAC[SUBSET; IN_GROUP_CONTINUOUS_COCHAINS]);;

(* ------------------------------------------------------------------------- *)
(* For G profinite and M discrete the continuous cocycles and coboundaries   *)
(* are a subgroup and a submodule of the cochains                            *)
(* (SUBGROUP_GROUP_CONTINUOUS_COCYCLES,                                      *)
(* SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES).                                 *)
(* ------------------------------------------------------------------------- *)

let SUBGROUP_GROUP_CONTINUOUS_COCYCLES = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act
        ==> group_continuous_cocycles G top M act n subgroup_of
            FST(group_cochains G M n)`,
  ASM_SMT_TAC[SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES; SUBMODULE_IMP_SUBGROUP]);;

let SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act
        ==> submodule r (group_cochains G M n)
                        (group_continuous_coboundaries G top M act n)`,
  ASM_SMT_TAC[SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES; submodule;
    SUBGROUP_OF_SUBGROUP_GENERATED_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Continuous compatible maps and inflation (NSW I.5, pp. 45-47; Serre,      *)
(* Galois Cohomology, I.2.4). A continuous homomorphism p: G' -> G of        *)
(* profinite groups with a compatible module map f: M -> N acts on cochains  *)
(* by group_compatible_cochain_map and keeps them continuous                 *)
(* (GROUP_CONTINUOUS_COCHAINS_COMPATIBLE), so it maps continuous cocycles    *)
(* and coboundaries to continuous ones                                       *)
(* (GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES,                        *)
(* GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COBOUNDARIES) and induces an      *)
(* r-linear map H^n_cont(G,M) -> H^n_cont(G',N)                              *)
(* (group_continuous_compatible_cohomology_map,                              *)
(* GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP), defined like                 *)
(* group_compatible_cohomology_map. For U open normal the quotient map G ->  *)
(* G/U is continuous into the discrete topology                              *)
(* (CONTINUOUS_MAP_RIGHT_COSET), and H^n(G/U,M^U) is the continuous          *)
(* cohomology of G/U for that topology, so inflation is an r-linear map      *)
(* H^n(G/U,M^U) -> H^n_cont(G,M) sending the class of c to the class of t    *)
(* |-> c(U t) (group_continuous_inflation, GROUP_CONTINUOUS_INFLATION), as   *)
(* GROUP_COHOMOLOGY_INFLATION does for H^n(G,M).                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COCHAINS_COMPATIBLE = prove
 (`!r G (top:K topology) G' (top':L topology) (M:B group#(A->B->B))
    (N:C group#(A->C->C)) n (p:L->K) f c.
        module r M /\ module r N /\ topological_group G' top' /\
        group_homomorphism (G',G) p /\ continuous_map (top',top) p /\
        (!x. x IN group_carrier(FST M) ==> f x IN group_carrier(FST N)) /\
        c IN group_continuous_cochains G top M n
        ==> group_compatible_cochain_map G' n p f c IN
            group_continuous_cochains G' top' N n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_CONTINUOUS_COCHAINS] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_COMPATIBLE_COCHAIN_MAP_IN_GROUP_COCHAINS];
    ALL_TAC] THEN
  X_GEN_TAC `t:num->L` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(p:L->K) o (t:num->L)`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GROUP_TUPLES_COMPOSE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->K->bool` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_THM]) THEN
  EXISTS_TAC `\i:num. {x | x IN topspace top' /\ (p:L->K) x IN v i}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[continuous_map; IN_GROUP_TUPLES];
    X_GEN_TAC `s:num->L` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[group_compatible_cochain_map; RESTRICTION] THEN
    ASM_SMT_TAC[o_THM; GROUP_TUPLES_COMPOSE]]);;

let GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES = prove
 (`!r G (top:K topology) G' (top':L topology) (M:B group#(A->B->B))
    (act:K->B->B) (N:C group#(A->C->C)) (act':L->C->C) p f n c.
        group_module r G M act /\ group_module r G' N act' /\
        topological_group G' top' /\
        group_homomorphism (G',G) p /\ continuous_map (top',top) p /\
        module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x)) /\
        c IN group_continuous_cocycles G top M act n
        ==> group_compatible_cochain_map G' n p f c IN
            group_continuous_cocycles G' top' N act' n`,
  ASM_SMT_TAC[group_continuous_cocycles; GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES;
    GROUP_CONTINUOUS_COCHAINS_COMPATIBLE; group_module; MODULE_HOMOMORPHISM_IN_CARRIER]);;

let GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COBOUNDARIES = prove
 (`!r G (top:K topology) G' (top':L topology) (M:B group#(A->B->B))
    (act:K->B->B) (N:C group#(A->C->C)) (act':L->C->C) p f n c.
        group_module r G M act /\ group_module r G' N act' /\
        topological_group G' top' /\
        group_homomorphism (G',G) p /\ continuous_map (top',top) p /\
        module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x)) /\
        c IN group_continuous_coboundaries G top M act n
        ==> group_compatible_cochain_map G' n p f c IN
            group_continuous_coboundaries G' top' N act' n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC
   `c IN group_continuous_coboundaries (G:K group) (top:K topology)
          (M:B group#(A->B->B)) (act:K->B->B) n` THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `m:num` SUBST1_TAC)
   (SPEC `n:num` num_CASES) THENL
   [ASM_SMT_TAC[GROUP_CONTINUOUS_COBOUNDARIES_0; GROUP_COMPATIBLE_COCHAIN_MAP_COBOUNDARIES];
    ASM_SMT_TAC[group_continuous_coboundaries; IN_IMAGE; GROUP_COBOUNDARY_COMPATIBLE_COCHAIN_MAP;
      GROUP_CONTINUOUS_COCHAINS_SUBSET; GROUP_CONTINUOUS_COCHAINS_COMPATIBLE; group_module;
        MODULE_HOMOMORPHISM_IN_CARRIER]]);;

let group_continuous_compatible_cohomology_map = new_definition
 `group_continuous_compatible_cohomology_map (G':L group) (top':L topology)
    (N:C group#(A->C->C)) (act':L->C->C) n (p:L->K) (f:B->C)
    (x:((num->K)->B)->bool) =
        right_coset (subgroup_generated (FST(group_cochains G' N n))
                       (group_continuous_cocycles G' top' N act' n))
                    (group_continuous_coboundaries G' top' N act' n)
                    (group_compatible_cochain_map G' n p f (@c. c IN x))`;;

let GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP = prove
 (`!r G (top:K topology) G' (top':L topology) (M:B group#(A->B->B))
    (act:K->B->B) (N:C group#(A->C->C)) (act':L->C->C) p f n.
        profinite_group G top /\ profinite_group G' top' /\
        discrete_group_module r G top M act /\
        discrete_group_module r G' top' N act' /\
        group_homomorphism (G',G) p /\ continuous_map (top',top) p /\
        module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x))
        ==> module_homomorphism r
             (group_continuous_cohomology G top M act n,
              group_continuous_cohomology G' top' N act' n)
             (group_continuous_compatible_cohomology_map G' top' N act' n
                                                         p f) /\
            !c. c IN group_continuous_cocycles G top M act n
                ==> group_continuous_compatible_cohomology_map G' top' N act'
                      n p f
                     (right_coset
                       (subgroup_generated (FST(group_cochains G M n))
                          (group_continuous_cocycles G top M act n))
                       (group_continuous_coboundaries G top M act n) c) =
                    right_coset
                     (subgroup_generated (FST(group_cochains G' N n))
                        (group_continuous_cocycles G' top' N act' n))
                     (group_continuous_coboundaries G' top' N act' n)
                     (group_compatible_cochain_map G' n p f c)`,
  let cmap_tac th =
    REPEAT STRIP_TAC THEN MATCH_MP_TAC th THEN
    MAP_EVERY EXISTS_TAC
     [`r:A ring`; `G:K group`; `top:K topology`; `M:B group#(A->B->B)`;
      `act:K->B->B`] THEN
    ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_module r G (M:B group#(A->B->B)) (act:K->B->B) /\
    group_module r G' (N:C group#(A->C->C)) (act':L->C->C) /\
    topological_group G' (top':L topology)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[discrete_group_module; profinite_group]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  MP_TAC(ISPECL [`r:A ring`; `G':L group`; `top':L topology`;
                 `N:C group#(A->C->C)`; `act':L->C->C`; `n:num`]
    SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  ASM_REWRITE_TAC[GSYM module_on] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `module_on (group_cochains (G:K group) (M:B group#(A->B->B)) n)
       (group_continuous_cocycles G top M (act:K->B->B) n)`;
    `group_continuous_coboundaries (G:K group) top (M:B group#(A->B->B))
       (act:K->B->B) n`;
    `module_on (group_cochains (G':L group) (N:C group#(A->C->C)) n)
       (group_continuous_cocycles G' top' N (act':L->C->C) n)`;
    `group_continuous_coboundaries (G':L group) top' (N:C group#(A->C->C))
       (act':L->C->C) n`;
    `group_compatible_cochain_map (G':L group) n (p:L->K) (f:B->C)`]
   (MODULE_VAR_RULE MODULE_HOMOMORPHISM_QUOTIENT_MAP)) THEN
  ASM_SIMP_TAC[CARRIER_MODULE_ON_SUBMODULE; MODULE_ON] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC MODULE_HOMOMORPHISM_INTO_SUBMODULE THEN
      ASM_SIMP_TAC[MODULE_HOMOMORPHISM_FROM_SUBMODULE; SUBSET; FORALL_IN_IMAGE;
                   MODULE_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP;
                   CARRIER_MODULE_ON_SUBMODULE] THEN
      cmap_tac GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES;
      cmap_tac GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COBOUNDARIES];
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM ETA_AX] THEN
      REWRITE_TAC[group_continuous_compatible_cohomology_map;
                  group_continuous_cohomology; GSYM module_on; th])]);;

(* The compatible map along the identities is the identity                   *)
(* (GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_ID).                          *)
let GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP_ID = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n x.
        profinite_group G top /\ discrete_group_module r G top M act /\
        x IN group_carrier(FST(group_continuous_cohomology G top M act n))
        ==> group_continuous_compatible_cohomology_map G top M act n
              (\x. x) (\y. y) x = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_module]) THEN
  UNDISCH_TAC
   `x IN group_carrier(FST(group_continuous_cohomology G (top:K topology)
          (M:B group#(A->B->B)) (act:K->B->B) n))` THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `n:num`]
                CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`; `G:K group`;
                 `top:K topology`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `\x:K. x`; `\y:B. y`;
                 `n:num`] GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_REWRITE_TAC[GROUP_HOMOMORPHISM_ID; CONTINUOUS_MAP_ID;
                  MODULE_HOMOMORPHISM_ID] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM GROUP_COCHAIN_MAP_AS_COMPATIBLE] THEN
  MATCH_MP_TAC GROUP_COCHAIN_MAP_ID THEN
  MAP_EVERY EXISTS_TAC [`M:B group#(A->B->B)`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] GROUP_CONTINUOUS_COCHAINS_SUBSET) THEN
  EXISTS_TAC `top:K topology` THEN
  UNDISCH_TAC
   `(c:(num->K)->B) IN group_continuous_cocycles G top (M:B group#(A->B->B))
      (act:K->B->B) n` THEN
  SIMP_TAC[group_continuous_cocycles; IN_INTER]);;

let CONTINUOUS_MAP_RIGHT_COSET = prove
 (`!G (top:K topology) u.
        topological_group G top /\ u normal_subgroup_of G /\ open_in top u
        ==> continuous_map
             (top,discrete_topology(group_carrier(quotient_group G u)))
             (right_coset G u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [topological_group])
  THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_INTO_DISCRETE_TOPOLOGY; QUOTIENT_GROUP] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `x:K` THEN DISCH_TAC THEN
  EXISTS_TAC `right_coset G u (x:K)` THEN
  ASM_SMT_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; IN_RIGHT_COSET_SELF; RIGHT_COSET;
    SUBGROUP_OF_IMP_SUBSET; RIGHT_COSETS_EQ; DISJOINT; NOT_IN_EMPTY]);;

let group_continuous_inflation = new_definition
 `group_continuous_inflation (G:K group) (top:K topology) (U:K->bool)
                             (M:B group#(A->B->B)) (act:K->B->B) n =
        group_continuous_compatible_cohomology_map G top M act n
         (right_coset G U) (\x:B. x)`;;

let GROUP_CONTINUOUS_INFLATION = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U n.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U
        ==> module_homomorphism r
             (group_cohomology (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),
                SND M)
               (group_quotient_action act) n,
              group_continuous_cohomology G top M act n)
             (group_continuous_inflation G top U M act n) /\
            !c. c IN group_cocycles (quotient_group G U)
                       (subgroup_generated (FST M)
                         (group_invariants (subgroup_generated G U) M act),
                        SND M)
                       (group_quotient_action act) n
                ==> group_continuous_inflation G top U M act n
                     (right_coset
                       (subgroup_generated
                         (FST(group_cochains (quotient_group G U)
                               (subgroup_generated (FST M)
                                 (group_invariants (subgroup_generated G U)
                                                   M act),
                                SND M) n))
                         (group_cocycles (quotient_group G U)
                           (subgroup_generated (FST M)
                             (group_invariants (subgroup_generated G U)
                                               M act),
                            SND M)
                           (group_quotient_action act) n))
                       (group_coboundaries (quotient_group G U)
                         (subgroup_generated (FST M)
                           (group_invariants (subgroup_generated G U) M act),
                          SND M)
                         (group_quotient_action act) n) c) =
                    right_coset
                     (subgroup_generated (FST(group_cochains G M n))
                        (group_continuous_cocycles G top M act n))
                     (group_continuous_coboundaries G top M act n)
                     (RESTRICTION (group_tuples G n)
                        (\t. c(right_coset G U o t)))`,
  let fold = REWRITE_RULE[GSYM module_on] in
  REWRITE_TAC[GSYM module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
  THEN MP_TAC(ISPECL
   [`r:A ring`; `quotient_group (G:K group) U`;
    `discrete_topology(group_carrier(quotient_group (G:K group) U))`;
    `G:K group`; `top:K topology`;
    `module_on (M:B group#(A->B->B))
       (group_invariants (subgroup_generated G U) M (act:K->B->B))`;
    `group_quotient_action (act:K->B->B)`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `right_coset (G:K group) U`; `\x:B. x`; `n:num`]
   GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`]
    GROUP_QUOTIENT_INFLATION_COMPATIBLE) THEN
  ASM_REWRITE_TAC[group_continuous_inflation] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    ASSUME_TAC(MATCH_MP GROUP_MODULE_IMP_MODULE (CONJUNCT1 th))) THEN
  ASM_SIMP_TAC[GROUP_CONTINUOUS_COHOMOLOGY_DISCRETE_TOPOLOGY;
    GROUP_CONTINUOUS_COBOUNDARIES_DISCRETE_TOPOLOGY; PROFINITE_GROUP_FINITE_DISCRETE;
    PROFINITE_GROUP_FINITE_QUOTIENT; fold DISCRETE_GROUP_MODULE_QUOTIENT_GROUP;
    CONTINUOUS_MAP_RIGHT_COSET; group_compatible_cochain_map]);;

let GROUP_CONTINUOUS_INFLATION_COCYCLES = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U n z.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U /\
        z IN group_cocycles (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),
                SND M)
               (group_quotient_action act) n
        ==> RESTRICTION (group_tuples G n) (\t. z(right_coset G U o t)) IN
            group_continuous_cocycles G top M act n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [profinite_group])
  THEN MP_TAC(SPEC_ALL GROUP_QUOTIENT_INFLATION_COMPATIBLE_ALT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP GROUP_MODULE_ACTION o
    check ((=) `group_quotient_action (act:K->B->B)` o rand o concl))
  THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group (G:K group) U`;
    `discrete_topology(group_carrier(quotient_group (G:K group) U))`;
    `G:K group`; `top:K topology`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) U) M (act:K->B->B)),
      SND M)`;
    `group_quotient_action (act:K->B->B)`;
    `M:B group#(A->B->B)`; `act:K->B->B`;
    `right_coset (G:K group) U`; `\x:B. x`; `n:num`;
    `z:(num->K->bool)->B`]
   GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
  ASM_SMT_TAC[group_compatible_cochain_map; GROUP_CONTINUOUS_COBOUNDARIES_DISCRETE_TOPOLOGY;
    CONTINUOUS_MAP_RIGHT_COSET]);;

(* ------------------------------------------------------------------------- *)
(* The limit theorem (NSW (1.2.5), p. 21; Serre, Galois Cohomology, I.2.2).  *)
(* For V inside U, both normal, X |-> U(@g. g IN X) is a homomorphism G/V -> *)
(* G/U taking V x to U x (QUOTIENT_GROUP_REPRESENTATIVE,                     *)
(* QUOTIENT_GROUP_TRANSITION); with the inclusion M^U -> M^V                 *)
(* (GROUP_INVARIANTS_SUBGROUP_GENERATED_MONO) it is a compatible pair        *)
(* (GROUP_QUOTIENT_TRANSITION_COMPATIBLE), whose map H^n(G/U,M^U) ->         *)
(* H^n(G/V,M^V) (group_inflation_transition, GROUP_INFLATION_TRANSITION)     *)
(* makes the inflations compatible (GROUP_CONTINUOUS_INFLATION_TRANSITION):  *)
(* inflating through G/V or directly gives the same cochain                  *)
(* (GROUP_COMPATIBLE_COCHAIN_MAP_TRANSITION). The quotient map and the       *)
(* inclusion M^U -> M form a compatible pair                                 *)
(* (GROUP_QUOTIENT_INFLATION_COMPATIBLE_ALT), and inflating cochains from    *)
(* G/U is injective (GROUP_COMPATIBLE_COCHAIN_MAP_QUOTIENT_INJECTIVE). A     *)
(* continuous cochain is the inflation of a cochain of some G/V with values  *)
(* in M^V, with V inside any given open normal U                             *)
(* (GROUP_CONTINUOUS_COCHAINS_DESCENT): it is constant on the cosets of such *)
(* a V and takes its values in M^V (GROUP_CONTINUOUS_COCHAINS_LEVEL), and a  *)
(* cochain that is constant on the cosets of V descends to G/V               *)
(* (GROUP_COCHAINS_DESCENT_QUOTIENT). So the inflations are jointly          *)
(* surjective (GROUP_CONTINUOUS_INFLATION_SURJECTIVE; the descended cochain  *)
(* is a cocycle by injectivity in degree n + 1), and a class dies in         *)
(* H^n_cont iff it dies at some smaller V                                    *)
(* (GROUP_CONTINUOUS_INFLATION_KERNEL; descend the cochain whose coboundary  *)
(* is the inflated cocycle). GROUP_CONTINUOUS_COHOMOLOGY_LIMIT collects the  *)
(* three statements; the direct limit over U is not built as an object.      *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_INFLATION_TRANSITION = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U V n x.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U /\
        V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
        x IN group_carrier(FST(group_cohomology (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),
                SND M)
               (group_quotient_action act) n))
        ==> group_continuous_inflation G top V M act n
             (group_inflation_transition G U V M act n x) =
            group_continuous_inflation G top U M act n x`,
  let fold = REWRITE_RULE[GSYM module_on; GSYM GROUP_COHOMOLOGY_CLASS_ALT] in
  REWRITE_TAC[GSYM module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `n:num`]
    (fold GROUP_CONTINUOUS_INFLATION)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`; `n:num`]
    (fold GROUP_CONTINUOUS_INFLATION)) THEN
  MP_TAC(SPEC_ALL GROUP_INFLATION_TRANSITION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`]
    (REWRITE_RULE[GSYM(CONJUNCT1(SPEC_ALL MODULE_ON))]
      GROUP_QUOTIENT_TRANSITION_COMPATIBLE)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `MU = module_on (M:B group#(A->B->B))
                    (group_invariants (subgroup_generated G U) M
                       (act:K->B->B))` THEN
  ABBREV_TAC `MV = module_on (M:B group#(A->B->B))
                    (group_invariants (subgroup_generated G V) M
                       (act:K->B->B))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group (G:K group) U`;
                 `MU:B group#(A->B->B)`; `group_quotient_action (act:K->B->B)`;
                 `n:num`] CARRIER_GROUP_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [th])) THEN
  ASM_SMT_TAC[GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES;
    GROUP_COMPATIBLE_COCHAIN_MAP_TRANSITION; IN_GROUP_COCYCLES; group_compatible_cochain_map]);;

let GROUP_COCHAINS_DESCENT_QUOTIENT = prove
 (`!r G (M:B group#(A->B->B)) U n c.
        module r M /\ U normal_subgroup_of G /\
        c IN group_carrier(FST(group_cochains G M n)) /\
        (!s t. s IN group_tuples G n /\ t IN group_tuples G n /\
               (!i. i < n ==> t i IN right_coset G U (s i))
               ==> (c:(num->K)->B) t = c s)
        ==> RESTRICTION (group_tuples (quotient_group G U) n)
              (\w. c(\i. @g. g IN w i)) IN
            group_carrier(FST(group_cochains (quotient_group G U) M n)) /\
            group_compatible_cochain_map G n (right_coset G U) (\x:B. x)
             (RESTRICTION (group_tuples (quotient_group G U) n)
                (\w. c(\i. @g. g IN w i))) = c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_COCHAINS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "agree"))) (LABEL_TAC "unif")))) THEN
  SUBGOAL_THEN
   `!w. w IN group_tuples (quotient_group G U) n
        ==> (\i:num. @g:K. g IN w i) IN group_tuples G n /\
            (!i. i < n ==> right_coset G U (@g:K. g IN w i) = w i)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_GROUP_TUPLES] THEN
    MP_TAC(ISPECL [`G:K group`; `U:K->bool`] QUOTIENT_GROUP_REPRESENTATIVE) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[RESTRICTION_IN_EXTENSIONAL] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[RESTRICTION] THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[RESTRICTION] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GROUP_TUPLES_AGREE th]) THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    USE_THEN "agree" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[group_compatible_cochain_map; FUN_EQ_THM; RESTRICTION] THEN
    X_GEN_TAC `t:num->K` THEN COND_CASES_TAC THENL
     [ALL_TAC; ASM_MESON_TAC[IN_EXTENSIONAL]] THEN
    SUBGOAL_THEN
     `right_coset G U o (t:num->K) IN group_tuples (quotient_group G U) n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC GROUP_TUPLES_COMPOSE THEN EXISTS_TAC `G:K group` THEN
      ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "unif" MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `right_coset G U o (t:num->K)`) THEN
    ASM_REWRITE_TAC[IN_GROUP_TUPLES; o_THM] THEN
    ASM_MESON_TAC[IN_RIGHT_COSET_SELF; NORMAL_SUBGROUP_IMP_SUBGROUP]]);;

let GROUP_CONTINUOUS_COCHAINS_DESCENT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U n b.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U /\
        b IN group_continuous_cochains G top M n
        ==> ?V b'. V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
                   b' IN group_carrier(FST(group_cochains (quotient_group G V)
                          (subgroup_generated (FST M)
                            (group_invariants (subgroup_generated G V) M act),
                           SND M) n)) /\
                   group_compatible_cochain_map G n (right_coset G V)
                     (\x:B. x) b' = b`,
  REWRITE_TAC[GSYM module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `n:num`;
                 `b:(num->K)->B`] GROUP_CONTINUOUS_COCHAINS_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `V:K->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `G:K group`;
    `module_on (M:B group#(A->B->B))
       (group_invariants (subgroup_generated G V) M (act:K->B->B))`;
    `V:K->bool`; `n:num`; `b:(num->K)->B`]
   GROUP_COCHAINS_DESCENT_QUOTIENT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_QUOTIENT_GROUP; GROUP_MODULE_IMP_MODULE;
      IN_GROUP_COCHAINS; MODULE_ON;
      GROUP_INVARIANTS_SUBGROUP_GENERATED_CARRIER;
      NORMAL_SUBGROUP_IMP_SUBGROUP; IN_GROUP_CONTINUOUS_COCHAINS];
    MESON_TAC[]]);;

let GROUP_CONTINUOUS_INFLATION_SURJECTIVE = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n y.
        profinite_group G top /\ discrete_group_module r G top M act /\
        y IN group_carrier(FST(group_continuous_cohomology G top M act n))
        ==> ?U x. U normal_subgroup_of G /\ open_in top U /\
                  x IN group_carrier(FST(group_cohomology (quotient_group G U)
                         (subgroup_generated (FST M)
                           (group_invariants (subgroup_generated G U) M act),
                          SND M)
                         (group_quotient_action act) n)) /\
                  group_continuous_inflation G top U M act n x = y`,
  let fold = REWRITE_RULE[GSYM module_on; GSYM GROUP_COHOMOLOGY_CLASS_ALT] in
  REWRITE_TAC[GSYM module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  SUBGOAL_THEN `open_in top (group_carrier G:K->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[OPEN_IN_TOPSPACE; profinite_group; topological_group];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL CARRIER_GROUP_CONTINUOUS_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [th])) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B` (CONJUNCTS_THEN2
   (STRIP_ASSUME_TAC o REWRITE_RULE[group_continuous_cocycles; IN_INTER;
                                    IN_GROUP_COCYCLES])
   SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `group_carrier G:K->bool`; `n:num`; `c:(num->K)->B`]
    (fold GROUP_CONTINUOUS_COCHAINS_DESCENT)) THEN
  ASM_REWRITE_TAC[CARRIER_NORMAL_SUBGROUP_OF; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`V:K->bool`; `c':(num->K->bool)->B`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`; `n:num`]
    (fold GROUP_CONTINUOUS_INFLATION)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`]
    GROUP_QUOTIENT_INFLATION_COMPATIBLE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `MV = module_on (M:B group#(A->B->B))
                    (group_invariants (subgroup_generated G V) M
                       (act:K->B->B))` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `c' IN group_cocycles (quotient_group G V) (MV:B group#(A->B->B))
            (group_quotient_action (act:K->B->B)) n`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_GROUP_COCYCLES] THEN
    MATCH_MP_TAC GROUP_COMPATIBLE_COCHAIN_MAP_QUOTIENT_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`G:K group`; `MV:B group#(A->B->B)`; `V:K->bool`; `SUC n`] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `quotient_group (G:K group) V`;
      `MV:B group#(A->B->B)`; `group_quotient_action (act:K->B->B)`;
      `M:B group#(A->B->B)`; `act:K->B->B`; `right_coset (G:K group) V`;
      `\x:B. x`; `n:num`; `c':(num->K->bool)->B`]
     GROUP_COBOUNDARY_COMPATIBLE_COCHAIN_MAP) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `G:K group`; `quotient_group (G:K group) V`;
      `MV:B group#(A->B->B)`; `M:B group#(A->B->B)`; `SUC n`;
      `right_coset (G:K group) V`; `\x:B. x`]
     MODULE_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP) THEN
    ASM_SIMP_TAC[GROUP_ID; GROUP_COBOUNDARY_IN_GROUP_COCHAINS; module_homomorphism;
      group_homomorphism];
    ALL_TAC] THEN
  ASM_SMT_TAC[GROUP_COHOMOLOGY_CLASS_IN_CARRIER; group_compatible_cochain_map]);;

let GROUP_CONTINUOUS_INFLATION_KERNEL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U n x.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U /\
        x IN group_carrier(FST(group_cohomology (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),
                SND M)
               (group_quotient_action act) n))
        ==> (group_continuous_inflation G top U M act n x =
             group_id(FST(group_continuous_cohomology G top M act n)) <=>
             ?V. V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
                 group_inflation_transition G U V M act n x =
                 group_id(FST(group_cohomology (quotient_group G V)
                   (subgroup_generated (FST M)
                     (group_invariants (subgroup_generated G V) M act),
                    SND M)
                   (group_quotient_action act) n)))`,
  let fold = REWRITE_RULE[GSYM module_on; GSYM GROUP_COHOMOLOGY_CLASS_ALT] in
  REWRITE_TAC[GSYM module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(X_CHOOSE_THEN `V:K->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`;
                   `V:K->bool`; `n:num`; `x:((num->K->bool)->B)->bool`]
      (fold GROUP_CONTINUOUS_INFLATION_TRANSITION)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`;
                   `n:num`] (fold GROUP_CONTINUOUS_INFLATION)) THEN
    ASM_SMT_TAC[module_homomorphism; group_homomorphism]] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`]
    GROUP_QUOTIENT_INFLATION_COMPATIBLE) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `n:num`]
    (fold GROUP_CONTINUOUS_INFLATION)) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `MU = module_on (M:B group#(A->B->B))
                    (group_invariants (subgroup_generated G U) M
                       (act:K->B->B))` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group (G:K group) U`;
                 `MU:B group#(A->B->B)`; `group_quotient_action (act:K->B->B)`;
                 `n:num`] CARRIER_GROUP_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [th])) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(num->K->bool)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `n:num`;
                 `z:(num->K->bool)->B`]
    (fold GROUP_CONTINUOUS_INFLATION_COCYCLES)) THEN
  MP_TAC(SPEC_ALL GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> SIMP_TAC[th]) THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN
   `RESTRICTION (group_tuples G n)
      (\t. (z:(num->K->bool)->B) (right_coset (G:K group) U o t)) =
    group_compatible_cochain_map G n (right_coset G U) (\x:B. x) z`
  SUBST1_TAC THENL [REWRITE_TAC[group_compatible_cochain_map]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    SUBGOAL_THEN
     `?V w. V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
            w IN group_coboundaries (quotient_group G V)
                  (module_on (M:B group#(A->B->B))
                    (group_invariants (subgroup_generated G V) M act))
                  (group_quotient_action act) n /\
            w IN group_carrier(FST(group_cochains (quotient_group G V)
                  (module_on M
                    (group_invariants (subgroup_generated G V) M act)) n)) /\
            group_compatible_cochain_map G n (right_coset G V) (\x:B. x) w =
            group_compatible_cochain_map G n (right_coset G U) (\x:B. x)
              (z:(num->K->bool)->B)`
    STRIP_ASSUME_TAC THENL
     [MP_TAC th THEN
      DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)
       (SPEC `n:num` num_CASES) THEN
      REWRITE_TAC[group_continuous_coboundaries; IN_SING; IN_IMAGE] THENL
       [DISCH_THEN SUBST1_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`U:K->bool`;
          `group_id(FST(group_cochains (quotient_group (G:K group) U)
                          (MU:B group#(A->B->B)) 0))`] THEN
        ASM_REWRITE_TAC[SUBSET_REFL; group_coboundaries; IN_SING; GROUP_ID] THEN
        MP_TAC(ISPECL
         [`r:A ring`; `G:K group`; `quotient_group (G:K group) U`;
          `MU:B group#(A->B->B)`; `M:B group#(A->B->B)`; `0`;
          `right_coset (G:K group) U`; `\x:B. x`]
         MODULE_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP) THEN
        ASM_SIMP_TAC[module_homomorphism; group_homomorphism];
        DISCH_THEN(X_CHOOSE_THEN `b:(num->K)->B`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
        MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                       `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`;
                       `m:num`; `b:(num->K)->B`]
          (fold GROUP_CONTINUOUS_COCHAINS_DESCENT)) THEN
        ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
        REPEAT GEN_TAC THEN
        STRIP_TAC THEN
        MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                       `act:K->B->B`; `V:K->bool`]
          GROUP_QUOTIENT_INFLATION_COMPATIBLE) THEN
        ASM_REWRITE_TAC[] THEN
        ABBREV_TAC `MV = module_on (M:B group#(A->B->B))
                          (group_invariants (subgroup_generated G V) M
                             (act:K->B->B))` THEN
        STRIP_TAC THEN
        MAP_EVERY EXISTS_TAC
         [`V:K->bool`;
          `group_coboundary (quotient_group G V) (MV:B group#(A->B->B))
             (group_quotient_action (act:K->B->B)) m
             (b':(num->K->bool)->B)`] THEN
        ASM_SMT_TAC[GROUP_COBOUNDARY_COMPATIBLE_COCHAIN_MAP; GROUP_COBOUNDARY_IN_GROUP_COCHAINS;
          group_coboundaries; group_image; FUN_IN_IMAGE]];
      ALL_TAC]) THEN
  EXISTS_TAC `V:K->bool` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`]
    (REWRITE_RULE[GSYM(CONJUNCT1(SPEC_ALL MODULE_ON))]
      GROUP_QUOTIENT_TRANSITION_COMPATIBLE)) THEN
  MP_TAC(SPEC_ALL GROUP_INFLATION_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `MV = module_on (M:B group#(A->B->B))
                    (group_invariants (subgroup_generated G V) M
                       (act:K->B->B))` THEN
  DISCH_THEN(MP_TAC o SPEC `z:(num->K->bool)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_compatible_cochain_map (quotient_group G V) n
      (\X. right_coset G U (@g:K. g IN X)) (\x:B. x)
      (z:(num->K->bool)->B) = w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_COMPATIBLE_COCHAIN_MAP_QUOTIENT_INJECTIVE THEN
    MAP_EVERY EXISTS_TAC
     [`G:K group`; `MV:B group#(A->B->B)`; `V:K->bool`; `n:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`r:A ring`; `quotient_group (G:K group) V`;
        `quotient_group (G:K group) U`; `MU:B group#(A->B->B)`;
        `MV:B group#(A->B->B)`; `n:num`;
        `\X. right_coset G U (@g:K. g IN X)`; `\x:B. x`]
       MODULE_HOMOMORPHISM_GROUP_COMPATIBLE_COCHAIN_MAP) THEN
      ASM_SMT_TAC[MODULE_HOMOMORPHISM_IN_CARRIER; IN_GROUP_COCYCLES];
      ASM_SMT_TAC[GROUP_COMPATIBLE_COCHAIN_MAP_TRANSITION; IN_GROUP_COCYCLES]];
    ASM_MESON_TAC[GROUP_COHOMOLOGY_CLASS_CLAUSES;
                  GROUP_COBOUNDARIES_SUBSET_COCYCLES; SUBSET]]);;

let GROUP_CONTINUOUS_COHOMOLOGY_LIMIT = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act
        ==> (!U V x.
               U normal_subgroup_of G /\ open_in top U /\
               V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
               x IN group_carrier(FST(group_cohomology (quotient_group G U)
                      (subgroup_generated (FST M)
                        (group_invariants (subgroup_generated G U) M act),
                       SND M)
                      (group_quotient_action act) n))
               ==> group_continuous_inflation G top V M act n
                    (group_inflation_transition G U V M act n x) =
                   group_continuous_inflation G top U M act n x) /\
            (!y. y IN group_carrier(FST(group_continuous_cohomology G top M
                                          act n))
                 ==> ?U x. U normal_subgroup_of G /\ open_in top U /\
                           x IN group_carrier(FST(group_cohomology
                                  (quotient_group G U)
                                  (subgroup_generated (FST M)
                                    (group_invariants (subgroup_generated G U)
                                                      M act),
                                   SND M)
                                  (group_quotient_action act) n)) /\
                           group_continuous_inflation G top U M act n x = y) /\
            (!U x.
               U normal_subgroup_of G /\ open_in top U /\
               x IN group_carrier(FST(group_cohomology (quotient_group G U)
                      (subgroup_generated (FST M)
                        (group_invariants (subgroup_generated G U) M act),
                       SND M)
                      (group_quotient_action act) n))
               ==> (group_continuous_inflation G top U M act n x =
                    group_id(FST(group_continuous_cohomology G top M act n)) <=>
                    ?V. V normal_subgroup_of G /\ open_in top V /\
                        V SUBSET U /\
                        group_inflation_transition G U V M act n x =
                        group_id(FST(group_cohomology (quotient_group G V)
                          (subgroup_generated (FST M)
                            (group_invariants (subgroup_generated G V) M act),
                           SND M)
                          (group_quotient_action act) n))))`,
  ASM_SMT_TAC[GROUP_CONTINUOUS_INFLATION_TRANSITION; GROUP_CONTINUOUS_INFLATION_SURJECTIVE;
    GROUP_CONTINUOUS_INFLATION_KERNEL]);;

(* ------------------------------------------------------------------------- *)
(* Restriction and inflation-restriction in degree 1 (NSW I.5, pp. 45-47,    *)
(* and (1.6.7), p. 67; Serre, Galois Cohomology, I.2.6). A discrete module   *)
(* is discrete for any subgroup with the subspace topology                   *)
(* (DISCRETE_GROUP_MODULE_SUBGROUP), so restriction to an open subgroup H,   *)
(* the compatible map of the inclusion, is r-linear H^n_cont(G,M) ->         *)
(* H^n_cont(H,M) and restricts cocycles (group_continuous_restriction,       *)
(* GROUP_CONTINUOUS_RESTRICTION, GROUP_CONTINUOUS_RESTRICTION_COCYCLES).     *)
(* Continuous coboundaries are coboundaries                                  *)
(* (GROUP_CONTINUOUS_COBOUNDARIES_SUBSET), so taking the class in H^n of a   *)
(* continuous cocycle is an r-linear comparison map H^n_cont(G,M) ->         *)
(* H^n(G,M) (group_continuous_comparison, GROUP_CONTINUOUS_COMPARISON),      *)
(* injective in degree 1, where the coboundaries agree                       *)
(* (GROUP_CONTINUOUS_COMPARISON_1). It carries continuous inflation and      *)
(* restriction to the ordinary ones (GROUP_CONTINUOUS_COMPARISON_INFLATION,  *)
(* GROUP_CONTINUOUS_COMPARISON_RESTRICTION; inflated cocycles are            *)
(* continuous, GROUP_CONTINUOUS_INFLATION_COCYCLES), so the exactness of 0   *)
(* -> H^1(G/U,M^U) -> H^1_cont(G,M) -> H^1_cont(U,M) for U open normal       *)
(* (GROUP_CONTINUOUS_INFLATION_RESTRICTION) follows from                     *)
(* GROUP_COHOMOLOGY_INFLATION_RESTRICTION_1.                                 *)
(* ------------------------------------------------------------------------- *)

let DISCRETE_GROUP_MODULE_SUBGROUP = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) h.
        discrete_group_module r G top M act /\ h subgroup_of G
        ==> discrete_group_module r (subgroup_generated G h)
                                  (subtopology top h) M act`,
  ASM_SMT_TAC[discrete_group_module; GROUP_MODULE_SUBGROUP_GENERATED; GROUP_STABILIZER_ON_SUBGROUP;
    OPEN_IN_SUBTOPOLOGY_INTER_OPEN]);;

let group_continuous_restriction = new_definition
 `group_continuous_restriction (G:K group) (top:K topology) h
                               (M:B group#(A->B->B)) (act:K->B->B) n =
        group_continuous_compatible_cohomology_map (subgroup_generated G h)
         (subtopology top h) M act n (\x:K. x) (\x:B. x)`;;

let GROUP_CONTINUOUS_RESTRICTION_CLOSED = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) h n.
        profinite_group G top /\ discrete_group_module r G top M act /\
        h subgroup_of G /\ closed_in top h
        ==> module_homomorphism r
             (group_continuous_cohomology G top M act n,
              group_continuous_cohomology (subgroup_generated G h)
               (subtopology top h) M act n)
             (group_continuous_restriction G top h M act n) /\
            !c. c IN group_continuous_cocycles G top M act n
                ==> group_continuous_restriction G top h M act n
                     (right_coset
                       (subgroup_generated (FST(group_cochains G M n))
                          (group_continuous_cocycles G top M act n))
                       (group_continuous_coboundaries G top M act n) c) =
                    right_coset
                     (subgroup_generated
                       (FST(group_cochains (subgroup_generated G h) M n))
                       (group_continuous_cocycles (subgroup_generated G h)
                          (subtopology top h) M act n))
                     (group_continuous_coboundaries (subgroup_generated G h)
                        (subtopology top h) M act n)
                     (RESTRICTION (group_tuples (subgroup_generated G h) n)
                        c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[group_continuous_restriction] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `subgroup_generated (G:K group) h`;
                 `subtopology (top:K topology) h`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `\x:K. x`; `\x:B. x`; `n:num`]
         GROUP_CONTINUOUS_COMPATIBLE_COHOMOLOGY_MAP) THEN
  ASM_SIMP_TAC[PROFINITE_GROUP_CLOSED_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
    GROUP_HOMOMORPHISM_INCLUSION; MODULE_HOMOMORPHISM_ID; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
    CONTINUOUS_MAP_ID; group_compatible_cochain_map; o_DEF; ETA_AX]);;

let GROUP_CONTINUOUS_RESTRICTION = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) h n.
        profinite_group G top /\ discrete_group_module r G top M act /\
        h subgroup_of G /\ open_in top h
        ==> module_homomorphism r
             (group_continuous_cohomology G top M act n,
              group_continuous_cohomology (subgroup_generated G h)
               (subtopology top h) M act n)
             (group_continuous_restriction G top h M act n) /\
            !c. c IN group_continuous_cocycles G top M act n
                ==> group_continuous_restriction G top h M act n
                     (right_coset
                       (subgroup_generated (FST(group_cochains G M n))
                          (group_continuous_cocycles G top M act n))
                       (group_continuous_coboundaries G top M act n) c) =
                    right_coset
                     (subgroup_generated
                       (FST(group_cochains (subgroup_generated G h) M n))
                       (group_continuous_cocycles (subgroup_generated G h)
                          (subtopology top h) M act n))
                     (group_continuous_coboundaries (subgroup_generated G h)
                        (subtopology top h) M act n)
                     (RESTRICTION (group_tuples (subgroup_generated G h) n)
                        c)`,
  ASM_SMT_TAC[GROUP_CONTINUOUS_RESTRICTION_CLOSED; CLOSED_IN_OPEN_SUBGROUP; profinite_group]);;

let GROUP_CONTINUOUS_COBOUNDARIES_SUBSET = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        module r M
        ==> group_continuous_coboundaries G top M act n SUBSET
            group_coboundaries G M act n`,
  ASM_SMT_TAC[num_CASES; group_continuous_coboundaries; group_coboundaries; group_image;
    IMAGE_SUBSET;
    GROUP_CONTINUOUS_COCHAINS_SUBSET]);;

let group_continuous_comparison = new_definition
 `group_continuous_comparison (G:K group) (M:B group#(A->B->B))
                              (act:K->B->B) n (y:((num->K)->B)->bool) =
        right_coset (subgroup_generated (FST(group_cochains G M n))
                       (group_cocycles G M act n))
                    (group_coboundaries G M act n) (@c. c IN y)`;;

let GROUP_CONTINUOUS_COMPARISON = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n.
        profinite_group G top /\ discrete_group_module r G top M act
        ==> module_homomorphism r
             (group_continuous_cohomology G top M act n,
              group_cohomology G M act n)
             (group_continuous_comparison G M act n) /\
            !c. c IN group_continuous_cocycles G top M act n
                ==> group_continuous_comparison G M act n
                     (right_coset
                       (subgroup_generated (FST(group_cochains G M n))
                          (group_continuous_cocycles G top M act n))
                       (group_continuous_coboundaries G top M act n) c) =
                    right_coset
                     (subgroup_generated (FST(group_cochains G M n))
                        (group_cocycles G M act n))
                     (group_coboundaries G M act n) c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(SPEC_ALL SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES_COCYCLES) THEN
  ASM_REWRITE_TAC[GSYM module_on] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`;
    `module_on (group_cochains (G:K group) (M:B group#(A->B->B)) n)
       (group_continuous_cocycles G top M (act:K->B->B) n)`;
    `group_continuous_coboundaries (G:K group) top (M:B group#(A->B->B))
       (act:K->B->B) n`;
    `module_on (group_cochains (G:K group) (M:B group#(A->B->B)) n)
       (group_cocycles G M (act:K->B->B) n)`;
    `group_coboundaries (G:K group) (M:B group#(A->B->B)) (act:K->B->B) n`;
    `\c:(num->K)->B. c`]
   (MODULE_VAR_RULE MODULE_HOMOMORPHISM_QUOTIENT_MAP)) THEN
  ASM_SIMP_TAC[CARRIER_MODULE_ON_SUBMODULE; MODULE_ON; SUBMODULE_GROUP_COBOUNDARIES_COCYCLES] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MODULE_HOMOMORPHISM_INTO_SUBMODULE; MODULE_HOMOMORPHISM_FROM_SUBMODULE;
     MODULE_HOMOMORPHISM_ID; CARRIER_MODULE_ON_SUBMODULE; IMAGE_ID; group_continuous_cocycles;
     GROUP_CONTINUOUS_COBOUNDARIES_SUBSET; GROUP_MODULE_IMP_MODULE];
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM ETA_AX] THEN
      REWRITE_TAC[group_continuous_comparison; group_continuous_cohomology;
                  group_cohomology; GSYM module_on; th])]);;

let GROUP_CONTINUOUS_COMPARISON_1 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B).
        profinite_group G top /\ discrete_group_module r G top M act
        ==> module_monomorphism r
             (group_continuous_cohomology G top M act 1,
              group_cohomology G M act 1)
             (group_continuous_comparison G M act 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
    GROUP_CONTINUOUS_COMPARISON) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `1`]
    GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `1`] GROUP_COHOMOLOGY_CLASS_CLAUSES) THEN
  ASM_REWRITE_TAC[GROUP_COHOMOLOGY_CLASS_ALT; MODULE_MONOMORPHISM_ALT] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GROUP_MODULE_IMP_MODULE) THEN
  ASM_SIMP_TAC[CARRIER_GROUP_CONTINUOUS_COHOMOLOGY; IMP_CONJ; FORALL_IN_GSPEC]
  THEN ASM_SMT_TAC[group_continuous_cocycles; GROUP_CONTINUOUS_COBOUNDARIES_1]);;

let GROUP_CONTINUOUS_RESTRICTION_COCYCLES = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) h n c.
        profinite_group G top /\ discrete_group_module r G top M act /\
        h subgroup_of G /\ open_in top h /\
        c IN group_continuous_cocycles G top M act n
        ==> RESTRICTION (group_tuples (subgroup_generated G h) n) c IN
            group_continuous_cocycles (subgroup_generated G h)
              (subtopology top h) M act n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `subgroup_generated (G:K group) h`;
                 `subtopology (top:K topology) h`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `M:B group#(A->B->B)`; `act:K->B->B`;
                 `\x:K. x`; `\x:B. x`; `n:num`; `c:(num->K)->B`]
         GROUP_CONTINUOUS_COMPATIBLE_COCHAIN_MAP_COCYCLES) THEN
  REWRITE_TAC[group_compatible_cochain_map; o_DEF; ETA_AX] THEN
  ASM_SMT_TAC[GROUP_MODULE_SUBGROUP_GENERATED; GROUP_HOMOMORPHISM_INCLUSION;
    MODULE_HOMOMORPHISM_ID; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
    CONTINUOUS_MAP_ID; TOPOLOGICAL_GROUP_SUBGROUP; profinite_group]);;

let GROUP_CONTINUOUS_COMPARISON_INFLATION = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U n x.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U /\
        x IN group_carrier(FST(group_cohomology (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),
                SND M)
               (group_quotient_action act) n))
        ==> group_continuous_comparison G M act n
             (group_continuous_inflation G top U M act n x) =
            group_cohomology_inflation G U M act n x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`] (PURE_REWRITE_RULE[module_on; group_div] GROUP_MODULE_QUOTIENT_GROUP)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC
   `x IN group_carrier(FST(group_cohomology (quotient_group (G:K group) U)
          (subgroup_generated (FST(M:B group#(A->B->B)))
            (group_invariants (subgroup_generated G U) M (act:K->B->B)),
           SND M)
          (group_quotient_action act) n))` THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group (G:K group) U`;
    `(subgroup_generated (FST(M:B group#(A->B->B)))
       (group_invariants (subgroup_generated (G:K group) U) M (act:K->B->B)),
      SND M)`;
    `group_quotient_action (act:K->B->B)`; `n:num`]
   (REWRITE_RULE[GROUP_COHOMOLOGY_CLASS_ALT] CARRIER_GROUP_COHOMOLOGY)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:(num->K->bool)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `n:num`]
                (REWRITE_RULE[GROUP_COHOMOLOGY_CLASS_ALT; module_on] GROUP_COHOMOLOGY_INFLATION)) THEN
  ASM_SMT_TAC[GROUP_CONTINUOUS_INFLATION; GROUP_CONTINUOUS_COMPARISON;
    GROUP_CONTINUOUS_INFLATION_COCYCLES]);;

let GROUP_CONTINUOUS_COMPARISON_RESTRICTION = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) h n y.
        profinite_group G top /\ discrete_group_module r G top M act /\
        h subgroup_of G /\ open_in top h /\
        y IN group_carrier(FST(group_continuous_cohomology G top M act n))
        ==> group_continuous_comparison (subgroup_generated G h) M act n
             (group_continuous_restriction G top h M act n y) =
            group_cohomology_restriction G h M act n
             (group_continuous_comparison G M act n y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  UNDISCH_TAC
   `y IN group_carrier(FST(group_continuous_cohomology G (top:K topology)
          (M:B group#(A->B->B)) (act:K->B->B) n))` THEN
  REWRITE_TAC[MATCH_MP CARRIER_GROUP_CONTINUOUS_COHOMOLOGY (CONJ (ASSUME `profinite_group (G:K
    group) (top:K topology)`) (ASSUME `discrete_group_module (r:A ring) (G:K group) (top:K topology)
    (M:B group#(A->B->B)) (act:K->B->B)`)); IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  MP_TAC(SPEC_ALL GROUP_CONTINUOUS_COMPARISON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPEC_ALL GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_REWRITE_TAC[GROUP_COHOMOLOGY_CLASS_ALT] THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K)->B` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[group_continuous_cocycles];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_CONTINUOUS_RESTRICTION) THEN
  ASM_SMT_TAC[GROUP_CONTINUOUS_COMPARISON; PROFINITE_GROUP_OPEN_SUBGROUP;
    DISCRETE_GROUP_MODULE_SUBGROUP; GROUP_CONTINUOUS_RESTRICTION_COCYCLES]);;

let GROUP_CONTINUOUS_INFLATION_RESTRICTION = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U
        ==> module_monomorphism r
             (group_cohomology (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),
                SND M)
               (group_quotient_action act) 1,
              group_continuous_cohomology G top M act 1)
             (group_continuous_inflation G top U M act 1) /\
            module_exactness r
             (group_cohomology (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),
                SND M)
               (group_quotient_action act) 1,
              group_continuous_cohomology G top M act 1,
              group_continuous_cohomology (subgroup_generated G U)
               (subtopology top U) M act 1)
             (group_continuous_inflation G top U M act 1,
              group_continuous_restriction G top U M act 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MATCH_MP_TAC(INST_TYPE
   [`:((num->K->bool)->B)->bool`,`:Y`; `:((num->K)->B)->bool`,`:W`;
    `:((num->K)->B)->bool`,`:Z`] MODULE_EXACTNESS_COMPARISON) THEN
  MAP_EVERY EXISTS_TAC
   [`group_cohomology (quotient_group (G:K group) U)
      (subgroup_generated (FST(M:B group#(A->B->B)))
        (group_invariants (subgroup_generated G U) M (act:K->B->B)),SND M)
      (group_quotient_action act) 1`;
    `group_cohomology (G:K group) (M:B group#(A->B->B)) (act:K->B->B) 1`;
    `group_cohomology (subgroup_generated (G:K group) U)
      (M:B group#(A->B->B)) (act:K->B->B) 1`;
    `group_cohomology_inflation (G:K group) U (M:B group#(A->B->B))
      (act:K->B->B) 1`;
    `group_cohomology_restriction (G:K group) U (M:B group#(A->B->B))
      (act:K->B->B) 1`;
    `\x:((num->K->bool)->B)->bool. x`;
    `group_continuous_comparison (G:K group) (M:B group#(A->B->B))
      (act:K->B->B) 1`;
    `group_continuous_comparison (subgroup_generated (G:K group) U)
      (M:B group#(A->B->B)) (act:K->B->B) 1`] THEN
  ASM_SIMP_TAC[GROUP_CONTINUOUS_INFLATION; GROUP_CONTINUOUS_RESTRICTION;
    MODULE_MONOMORPHISM_ID;
    PURE_REWRITE_RULE[module_on] GROUP_COHOMOLOGY_INFLATION_RESTRICTION_1] THEN
  ASM_SMT_TAC[GROUP_CONTINUOUS_COMPARISON_1; PROFINITE_GROUP_OPEN_SUBGROUP;
    DISCRETE_GROUP_MODULE_SUBGROUP; GROUP_CONTINUOUS_COMPARISON_INFLATION;
    GROUP_CONTINUOUS_COMPARISON_RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* Compatible maps depend only on the group map and the module map on the    *)
(* carriers (GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ_WEAK, from                   *)
(* GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ of Algebra/group_cohomology.ml).       *)
(* ------------------------------------------------------------------------- *)

let GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ_WEAK = prove
 (`!r G' G (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) p' f f' n x.
        group_module r G M act /\ group_module r G' N act' /\
        group_homomorphism (G',G) p /\ module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x)) /\
        (!g. g IN group_carrier G' ==> p' g = p g) /\
        (!y. y IN group_carrier(FST M) ==> f' y = f y) /\
        x IN group_carrier(FST(group_cohomology G M act n))
        ==> group_compatible_cohomology_map G' N act' n p' f' x =
            group_compatible_cohomology_map G' N act' n p f x`,
  ASM_SMT_TAC[GROUP_COMPATIBLE_COHOMOLOGY_MAP_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Inflation-restriction in degree 2 (Serre, Local Fields, VII.6, Prop. 5    *)
(* with q = 2; NSW (1.6.7), p. 67; abstract). Module homomorphisms of        *)
(* G-modules are module homomorphisms for every subgroup                     *)
(* (GROUP_MODULE_HOMOMORPHISM_SUBGROUP_GENERATED), and a module homomorphism *)
(* is injective if its kernel is trivial (MODULE_MONOMORPHISM_ALT of         *)
(* Algebra/modules.ml).                                                      *)
(* For N normal in G with H^1(N,M) = 0 the sequence 0 -> H^2(G/N,M^N) ->     *)
(* H^2(G,M) -> H^2(N,M) of inflation and restriction is exact                *)
(* (GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2_EXPLICIT; it restates           *)
(* GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2 of Algebra/group_cohomology.ml). *)
(* The proof there shifts dimension with 0 -> M -> Coind_1^G M -> M_1 -> 0   *)
(* (GROUP_DIMENSION_SHIFT).                                                  *)
(* Coind_1^G M has trivial H^1 for N and its N-invariants have trivial H^2   *)
(* for G/N, and the N-invariants of the sequence stay exact since H^1(N,M) = *)
(* 0 (GROUP_INVARIANTS_SHORT_EXACT). So the connecting maps are              *)
(* injective on H^1(N,M_1), onto H^2(G/N,M^N) and bijective H^1(G,M_1) ->    *)
(* H^2(G,M). They commute with inflation and restriction                     *)
(* (NATURALITY_GROUP_CONNECTING_MAP), and carry the degree-1 sequence for    *)
(* M_1 (GROUP_COHOMOLOGY_INFLATION_RESTRICTION_1) to degree 2.               *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2_EXPLICIT = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) N.
        group_module r G M act /\ N normal_subgroup_of G /\
        trivial_group(FST(group_cohomology (subgroup_generated G N) M act 1))
        ==> module_monomorphism r
             (group_cohomology (quotient_group G N)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G N) M act),SND M)
               (group_quotient_action act) 2,
              group_cohomology G M act 2)
             (group_cohomology_inflation G N M act 2) /\
            module_exactness r
             (group_cohomology (quotient_group G N)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G N) M act),SND M)
               (group_quotient_action act) 2,
              group_cohomology G M act 2,
              group_cohomology (subgroup_generated G N) M act 2)
             (group_cohomology_inflation G N M act 2,
              group_cohomology_restriction G N M act 2)`,
  ACCEPT_TAC(PURE_REWRITE_RULE[module_on]
    GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2));;

(* ------------------------------------------------------------------------- *)
(* Finite solvable groups and carry cocycles (abstract). An exact sequence X *)
(* -> Y -> Z with X and Z finite has |Y| <= |X| |Z|                          *)
(* (CARD_GROUP_EXACTNESS_LE). Let G be a finite solvable group and M a       *)
(* G-module with H^1(H,M) = 0 for every subgroup H. If H^2(H/N,M^N) is       *)
(* finite of order at most |H/N| whenever N is normal of prime index in a    *)
(* subgroup H, then H^2(G,M) is finite of order at most |G|                  *)
(* (GROUP_COHOMOLOGY_2_SOLVABLE_CARD_LE): the proof runs down a composition  *)
(* series with factors of prime order (SOLVABLE_GROUP_PRIME_ORDER_CHAIN),    *)
(* each step by inflation-restriction in degree 2                            *)
(* (GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2_EXPLICIT) and the count. For    *)
(* finite cyclic groups G and H, generated by s and t, a homomorphism j from *)
(* H to G and a compatible module map f, the pullback along j of the carry   *)
(* cocycle of an invariant m is a coboundary when f m is an H-norm           *)
(* (GROUP_CARRY_COCYCLE_PULLBACK_COBOUNDARY).                                *)
(* ------------------------------------------------------------------------- *)

let CARD_GROUP_EXACTNESS_LE = prove
 (`!X Y Z (f:A->B) (g:B->C).
        group_exactness (X,Y,Z) (f,g) /\
        FINITE(group_carrier X) /\ FINITE(group_carrier Z)
        ==> FINITE(group_carrier Y) /\
            CARD(group_carrier Y) <=
            CARD(group_carrier X) * CARD(group_carrier Z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`X:A group`; `Y:B group`; `Z:C group`; `f:A->B`; `g:B->C`]
    FINITE_GROUP_EXACTNESS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [group_exactness]) THEN
  MP_TAC(ISPECL
   [`Y:B group`; `Z:C group`; `g:B->C`; `group_carrier(Y:B group)`]
   CARD_IMAGE_SUBGROUP_KERNEL) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; GROUP_KERNEL_SUBSET_CARRIER;
               SET_RULE `(t:B->bool) SUBSET s ==> s INTER t = t`] THEN
  ASM_SMT_TAC[LE_MULT2; group_image; CARD_IMAGE_LE; CARD_SUBSET; group_homomorphism]);;

let GROUP_COHOMOLOGY_2_SOLVABLE_CARD_LE = prove
 (`!r (G:K group) (M:B group#(A->B->B)) (act:K->B->B).
        FINITE(group_carrier G) /\ solvable_group G /\
        group_module r G M act /\
        (!H. H subgroup_of G
             ==> trivial_group
                  (FST(group_cohomology (subgroup_generated G H) M act 1))) /\
        (!H N. H subgroup_of G /\
               N normal_subgroup_of subgroup_generated G H /\
               prime(CARD(group_carrier
                      (quotient_group (subgroup_generated G H) N)))
               ==> FINITE(group_carrier(FST(group_cohomology
                     (quotient_group (subgroup_generated G H) N)
                     (subgroup_generated (FST M)
                       (group_invariants
                         (subgroup_generated (subgroup_generated G H) N)
                         M act),SND M)
                     (group_quotient_action act) 2))) /\
                   CARD(group_carrier(FST(group_cohomology
                     (quotient_group (subgroup_generated G H) N)
                     (subgroup_generated (FST M)
                       (group_invariants
                         (subgroup_generated (subgroup_generated G H) N)
                         M act),SND M)
                     (group_quotient_action act) 2))) <=
                   CARD(group_carrier
                     (quotient_group (subgroup_generated G H) N)))
        ==> FINITE(group_carrier(FST(group_cohomology G M act 2))) /\
            CARD(group_carrier(FST(group_cohomology G M act 2))) <=
            CARD(group_carrier G)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "h90")
     (LABEL_TAC "hcyc"))))) THEN
  MP_TAC(ISPEC `G:K group` SOLVABLE_GROUP_PRIME_ORDER_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `c:num->K->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "ch"))))) THEN
  SUBGOAL_THEN `!i. i <= n ==> (c:num->K->bool) i subgroup_of G`
  (LABEL_TAC "sg") THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[CARRIER_SUBGROUP_OF];
      ASM_SMT_TAC[NORMAL_SUBGROUP_IMP_SUBGROUP; SUBGROUP_OF_SUBGROUP_GENERATED_REV]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. d <= n
        ==> FINITE(group_carrier(FST(group_cohomology
              (subgroup_generated G ((c:num->K->bool) (n - d)))
              (M:B group#(A->B->B)) (act:K->B->B) 2))) /\
            CARD(group_carrier(FST(group_cohomology
              (subgroup_generated G (c (n - d))) M act 2))) <=
            CARD(group_carrier(subgroup_generated G (c (n - d))))`
  (MP_TAC o SPEC `n:num`) THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[LE_REFL; SUB_REFL; SUBGROUP_GENERATED_GROUP_CARRIER]] THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[SUB_0] THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G {group_id(G:K group)}`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `2`]
      TRIVIAL_GROUP_COHOMOLOGY_UNIT_CARD) THEN
    ASM_SMT_TAC[trivial_group; FINITE_SING; CARD_SING; RING_OF_NUM_1; RING_UNIT_1;
      GROUP_MODULE_SUBGROUP_GENERATED; TRIVIAL_GROUP_SUBGROUP_GENERATED_TRIVIAL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ARITH_RULE
   `SUC d <= n ==> n - SUC d < n /\ n - d = SUC(n - SUC d)`) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`n - SUC d`,`i:num`) THEN X_GEN_TAC `i:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  STRIP_TAC THEN
  USE_THEN "ch" (MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(quotient_group
      (subgroup_generated G ((c:num->K->bool) i)) (c(SUC i)))) *
    CARD(group_carrier(subgroup_generated G (c(SUC i)))) =
    CARD(group_carrier(subgroup_generated G (c i)))`
  (SUBST1_TAC o SYM) THENL
   [ASM_SMT_TAC[LAGRANGE_THEOREM_RIGHT; FINITE_SUBGROUP_GENERATED; NORMAL_SUBGROUP_IMP_SUBGROUP;
     QUOTIENT_GROUP; CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G ((c:num->K->bool) i)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`;
                 `(c:num->K->bool)(SUC i)`]
    GROUP_COHOMOLOGY_INFLATION_RESTRICTION_2_EXPLICIT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_SUBGROUP_GENERATED; SUBGROUP_GENERATED_IDEMPOT_GEN;
      SUBGROUP_OF_IMP_SUBSET; NORMAL_SUBGROUP_IMP_SUBGROUP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] CARD_GROUP_EXACTNESS_LE) o
    MATCH_MP MODULE_EXACTNESS_IMP_GROUP_EXACTNESS o CONJUNCT2) THEN
  ASM_SMT_TAC[LE_TRANS; LE_MULT2; SUBGROUP_GENERATED_IDEMPOT_GEN; SUBGROUP_OF_IMP_SUBSET;
    NORMAL_SUBGROUP_IMP_SUBGROUP]);;

let GROUP_CARRY_COCYCLE_PULLBACK_COBOUNDARY = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) H (N:C group#(A->C->C))
    (act':L->C->C) (j:L->K) (f:B->C) s t m.
        group_module r G M act /\ group_module r H N act' /\
        group_homomorphism(H,G) j /\ module_homomorphism r (M,N) f /\
        (!g x. g IN group_carrier H /\ x IN group_carrier(FST M)
               ==> f(act (j g) x) = act' g (f x)) /\
        FINITE(group_carrier G) /\ s IN group_carrier G /\
        subgroup_generated G {s} = G /\
        FINITE(group_carrier H) /\ t IN group_carrier H /\
        subgroup_generated H {t} = H /\
        m IN group_invariants G M act /\
        f m IN group_image (FST N,FST N) (group_module_norm H N act')
        ==> group_compatible_cochain_map H 2 j f (group_carry_cocycle G M s m)
            IN group_coboundaries H N act' 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `module (r:A ring) (N:C group#(A->C->C))` ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_ACTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:B->C)(group_id(FST(M:B group#(A->B->B)))) =
    group_id(FST(N:C group#(A->C->C)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_ID THEN
    ASM_SIMP_TAC[MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_CARRY_COCYCLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `group_compatible_cochain_map H 2 (j:L->K) (f:B->C)
      (group_carry_cocycle G (M:B group#(A->B->B)) s m) IN
    group_cocycles H (N:C group#(A->C->C)) act' 2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_COMPATIBLE_COCHAIN_MAP_COCYCLES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_compatible_cochain_map H 2 (j:L->K) (f:B->C)
      (group_carry_cocycle G (M:B group#(A->B->B)) s m) IN
    group_carrier(FST(group_cochains H (N:C group#(A->C->C)) 2))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_GROUP_COCYCLES; SUBGROUP_OF_IMP_SUBSET];
    ALL_TAC] THEN
  MATCH_MP_TAC GROUP_COCYCLES_2_CYCLIC_COBOUNDARY THEN
  MAP_EVERY EXISTS_TAC [`r:A ring`; `t:L`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `H:L group`; `N:C group#(A->C->C)`;
                 `act':L->C->C`] GROUP_MODULE_NORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MODULE_HOMOMORPHISM_IMP_GROUP_HOMOMORPHISM_GEN o
             CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP SUBGROUP_GROUP_IMAGE) THEN
  SUBGOAL_THEN
   `!x. x IN group_tuples H 2
        ==> group_compatible_cochain_map H 2 (j:L->K) (f:B->C)
              (group_carry_cocycle G (M:B group#(A->B->B)) s m) x IN
            group_image (FST N,FST N)
              (group_module_norm H (N:C group#(A->C->C)) act')`
  (LABEL_TAC "term") THENL
   [X_GEN_TAC `x:num->L` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[group_compatible_cochain_map; group_carry_cocycle;
                    RESTRICTION; GROUP_TUPLES_COMPOSE] THEN
    ASM_SMT_TAC[IN_SUBGROUP_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:L group`; `N:C group#(A->C->C)`; `t:L`;
                 `group_compatible_cochain_map H 2 (j:L->K) (f:B->C)
                    (group_carry_cocycle G (M:B group#(A->B->B)) s m)`]
                GROUP_PERIODICITY_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[MODULE_IMP_ABELIAN_GROUP_GEN]; STRIP_TAC] THEN
  SPEC_TAC(`CARD(group_carrier(H:L group))`,`k:num`) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC IN_SUBGROUP_ID THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IN_SUBGROUP_MUL THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "term" MATCH_MP_TAC THEN
    ASM_SMT_TAC[IN_GROUP_TUPLES; GROUP_POW]]);;

(* ------------------------------------------------------------------------- *)
(* Isomorphism transport (abstract).                                         *)
(* Mutually inverse group homomorphisms with mutually inverse compatible     *)
(* module maps induce mutually inverse r-linear isomorphisms of H^n          *)
(* (GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM; it unfolds                  *)
(* MODULE_ISOMORPHISMS_GROUP_COMPATIBLE_COHOMOLOGY_MAP of                    *)
(* Algebra/group_cohomology.ml).                                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_COMPATIBLE_COHOMOLOGY_MAP_ISOMORPHISM = prove
 (`!r G G' (M:B group#(A->B->B)) (act:K->B->B) (N:C group#(A->C->C))
    (act':L->C->C) (p:L->K) p' f f' n.
        group_module r G M act /\ group_module r G' N act' /\
        group_homomorphism (G',G) p /\ group_homomorphism (G,G') p' /\
        (!x. x IN group_carrier G ==> p(p' x) = x) /\
        (!y. y IN group_carrier G' ==> p'(p y) = y) /\
        module_homomorphism r (M,N) f /\ module_homomorphism r (N,M) f' /\
        (!x. x IN group_carrier(FST M) ==> f'(f x) = x) /\
        (!y. y IN group_carrier(FST N) ==> f(f' y) = y) /\
        (!g x. g IN group_carrier G' /\ x IN group_carrier(FST M)
               ==> f(act (p g) x) = act' g (f x))
        ==> module_isomorphism r
             (group_cohomology G M act n,group_cohomology G' N act' n)
             (group_compatible_cohomology_map G' N act' n p f) /\
            module_isomorphism r
             (group_cohomology G' N act' n,group_cohomology G M act n)
             (group_compatible_cohomology_map G M act n p' f') /\
            (!x. x IN group_carrier(FST(group_cohomology G M act n))
                 ==> group_compatible_cohomology_map G M act n p' f'
                      (group_compatible_cohomology_map G' N act' n p f x) =
                     x) /\
            (!y. y IN group_carrier(FST(group_cohomology G' N act' n))
                 ==> group_compatible_cohomology_map G' N act' n p f
                      (group_compatible_cohomology_map G M act n p' f' y) =
                     y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `n:num` o MATCH_MP
    MODULE_ISOMORPHISMS_GROUP_COMPATIBLE_COHOMOLOGY_MAP) THEN
  REWRITE_TAC[MODULE_ISOMORPHISMS_ISOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The class of a cocycle is zero iff the cocycle is a coboundary            *)
(* (GROUP_COHOMOLOGY_CLASS_EQ_ID).                                           *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_CLASS_EQ_ID = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) n c.
        group_module r G M act /\ c IN group_cocycles G M act n
        ==> (right_coset (subgroup_generated (FST(group_cochains G M n))
                                             (group_cocycles G M act n))
                         (group_coboundaries G M act n) c =
             group_id(FST(group_cohomology G M act n)) <=>
             c IN group_coboundaries G M act n)`,
  ASM_SMT_TAC[GROUP_COHOMOLOGY_CLASS_CLAUSES; GROUP_COHOMOLOGY_CLASS_ALT]);;

(* ------------------------------------------------------------------------- *)
(* Inflation-restriction in degree 2 for an open normal subgroup (NSW        *)
(* (1.6.7), p. 67; Serre, Local Fields, VII.6, Prop. 5 with q = 2, in the    *)
(* limit). For U open in a profinite G and V open normal inside U,           *)
(* H^1(U/V,M^V) embeds in H^1_cont(U,M) by                                   *)
(* GROUP_CONTINUOUS_INFLATION_RESTRICTION for U                              *)
(* (TRIVIAL_GROUP_COHOMOLOGY_1_QUOTIENT_OPEN_SUBGROUP), and restriction to U *)
(* after inflation from G/V is inflation for U after restriction to U/V      *)
(* (GROUP_CONTINUOUS_RESTRICTION_INFLATION_LEVEL). With                      *)
(* GROUP_CONTINUOUS_COHOMOLOGY_LIMIT this gives, for U open normal with      *)
(* H^1_cont(U,M) = 0, the exactness of 0 -> H^2(G/U,M^U) -> H^2_cont(G,M) -> *)
(* H^2_cont(U,M) (GROUP_CONTINUOUS_INFLATION_RESTRICTION_2): a class killed  *)
(* by inflation dies at a finite level V, where the transition is injective; *)
(* a class killed by restriction is inflated from a level V, is killed by    *)
(* restriction at a smaller level V2 normal in G, and so comes from          *)
(* H^2(G/U,M^U) by the exactness at level V2.                                *)
(* ------------------------------------------------------------------------- *)

let TRIVIAL_GROUP_COHOMOLOGY_1_QUOTIENT_OPEN_SUBGROUP = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U V.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U subgroup_of G /\ open_in top U /\
        V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
        trivial_group(FST(group_continuous_cohomology (subgroup_generated G U)
                            (subtopology top U) M act 1))
        ==> trivial_group(FST(group_cohomology
              (quotient_group (subgroup_generated G U) V)
              (subgroup_generated (FST M)
                (group_invariants (subgroup_generated G V) M act),SND M)
              (group_quotient_action act) 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                 `subtopology top (U:K->bool)`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`]
    GROUP_CONTINUOUS_INFLATION_RESTRICTION) THEN
  ASM_SMT_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
    NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED; SUBGROUP_GENERATED_IDEMPOT; OPEN_IN_OPEN_SUBTOPOLOGY;
    MODULE_MONOMORPHISM_IMP_GROUP_MONOMORPHISM; GROUP_MONOMORPHISM_TO_TRIVIAL_GROUP]);;

let GROUP_CONTINUOUS_RESTRICTION_INFLATION_LEVEL = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U V n z.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U subgroup_of G /\ open_in top U /\
        V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
        z IN group_carrier(FST(group_cohomology (quotient_group G V)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G V) M act),SND M)
               (group_quotient_action act) n))
        ==> group_continuous_restriction G top U M act n
              (group_continuous_inflation G top V M act n z) =
            group_continuous_inflation (subgroup_generated G U)
              (subtopology top U) V M act n
              (group_cohomology_restriction (quotient_group G V)
                 {right_coset G V x | x IN U}
                 (subgroup_generated (FST M)
                   (group_invariants (subgroup_generated G V) M act),SND M)
                 (group_quotient_action act) n z)`,
  let fold = REWRITE_RULE[GSYM module_on; GSYM GROUP_COHOMOLOGY_CLASS_ALT] in
  REWRITE_TAC[GSYM module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                 `subtopology top (U:K->bool)`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`; `n:num`]
    (fold GROUP_CONTINUOUS_INFLATION)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `n:num`]
    GROUP_CONTINUOUS_RESTRICTION) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`; `n:num`]
    (fold GROUP_CONTINUOUS_INFLATION)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
               SUBGROUP_GENERATED_IDEMPOT; OPEN_IN_OPEN_SUBTOPOLOGY;
               NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED] THEN
  ABBREV_TAC `MV = module_on (M:B group#(A->B->B))
                    (group_invariants (subgroup_generated G V) M
                       (act:K->B->B))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `quotient_group (G:K group) V`;
                 `MV:B group#(A->B->B)`; `group_quotient_action (act:K->B->B)`;
                 `n:num`] CARRIER_GROUP_COHOMOLOGY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [th])) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(num->K->bool)->B`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  DISCH_THEN(MP_TAC o SPEC `c:(num->K->bool)->B` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SPEC
   `RESTRICTION (group_tuples G n)
      (\t. (c:(num->K->bool)->B) (right_coset (G:K group) V o t))` o
   CONJUNCT2) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC(fold GROUP_CONTINUOUS_INFLATION_COCYCLES) THEN
    EXISTS_TAC `r:A ring` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group (G:K group) V`; `MV:B group#(A->B->B)`;
    `group_quotient_action (act:K->B->B)`;
    `{right_coset G V x | x IN U}:(K->bool)->bool`; `n:num`]
   GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_SIMP_TAC[GSYM QUOTIENT_GROUP_SUBGROUP_GENERATED] THEN
  DISCH_THEN(K ALL_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC
   `RESTRICTION (group_tuples (quotient_group (subgroup_generated G U) V) n)
      (c:(num->K->bool)->B)` o CONJUNCT2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[QUOTIENT_GROUP_SUBGROUP_GENERATED;
                 GROUP_COCYCLES_RESTRICTION];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[RESTRICTION_EXTENSION] THEN
  X_GEN_TAC `t:num->K` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(t:num->K) IN group_tuples G n` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_GROUP_TUPLES; CARRIER_SUBGROUP_GENERATED_SUBGROUP;
                  SUBGROUP_OF_IMP_SUBSET; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset (subgroup_generated G U) (V:K->bool) o (t:num->K) IN
    group_tuples (quotient_group (subgroup_generated G U) V) n`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_TUPLES_COMPOSE; GROUP_HOMOMORPHISM_RIGHT_COSET;
      NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RESTRICTION; RIGHT_COSET_SUBGROUP_GENERATED; o_DEF]);;

let GROUP_CONTINUOUS_INFLATION_RESTRICTION_2 = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) U.
        profinite_group G top /\ discrete_group_module r G top M act /\
        U normal_subgroup_of G /\ open_in top U /\
        trivial_group(FST(group_continuous_cohomology (subgroup_generated G U)
                            (subtopology top U) M act 1))
        ==> module_monomorphism r
             (group_cohomology (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),
                SND M)
               (group_quotient_action act) 2,
              group_continuous_cohomology G top M act 2)
             (group_continuous_inflation G top U M act 2) /\
            module_exactness r
             (group_cohomology (quotient_group G U)
               (subgroup_generated (FST M)
                 (group_invariants (subgroup_generated G U) M act),
                SND M)
               (group_quotient_action act) 2,
              group_continuous_cohomology G top M act 2,
              group_continuous_cohomology (subgroup_generated G U)
               (subtopology top U) M act 2)
             (group_continuous_inflation G top U M act 2,
              group_continuous_restriction G top U M act 2)`,
  let fold = REWRITE_RULE[GSYM module_on; GSYM GROUP_COHOMOLOGY_CLASS_ALT] in
  REWRITE_TAC[GSYM module_on] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [discrete_group_module]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NORMAL_SUBGROUP_IMP_SUBGROUP) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `2`]
    (fold GROUP_CONTINUOUS_INFLATION)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `2`]
    GROUP_CONTINUOUS_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[MODULE_MONOMORPHISM_ALT; module_exactness] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:((num->K->bool)->B)->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`; `2`;
                   `x:((num->K->bool)->B)->bool`]
      (fold GROUP_CONTINUOUS_INFLATION_KERNEL)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:K->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL GROUP_INFLATION_TRANSITION_RESTRICTION_2) THEN
    ASM_SIMP_TAC[fold TRIVIAL_GROUP_COHOMOLOGY_1_QUOTIENT_OPEN_SUBGROUP;
                 MODULE_MONOMORPHISM_ALT];
    ALL_TAC] THEN
  REWRITE_TAC[group_image; group_kernel] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:((num->K->bool)->B)->bool` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`;
                   `U:K->bool`; `2`; `x:((num->K->bool)->B)->bool`]
      (fold GROUP_CONTINUOUS_RESTRICTION_INFLATION_LEVEL)) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `U:K->bool`]
      GROUP_MODULE_QUOTIENT_GROUP) THEN
    ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `MU = module_on (M:B group#(A->B->B))
                      (group_invariants (subgroup_generated G U) M
                         (act:K->B->B))` THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:K group`; `U:K->bool`; `U:K->bool`]
      QUOTIENT_GROUP_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_group (G:K group) U`; `MU:B group#(A->B->B)`;
      `group_quotient_action (act:K->B->B)`;
      `{right_coset G U x |x| x IN U}:(K->bool)->bool`; `2`]
     GROUP_COHOMOLOGY_RESTRICTION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `x:((num->K->bool)->B)->bool` o
      MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`r:A ring`; `quotient_group (subgroup_generated G U) (U:K->bool)`;
      `MU:B group#(A->B->B)`; `group_quotient_action (act:K->B->B)`; `2`]
     TRIVIAL_GROUP_COHOMOLOGY_TRIVIAL_GROUP) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[GROUP_MODULE_SUBGROUP_GENERATED; TRIVIAL_QUOTIENT_GROUP_SELF;
        CARRIER_SUBGROUP_GENERATED_SUBGROUP; ARITH_EQ]; ALL_TAC] THEN
    REWRITE_TAC[trivial_group] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                   `subtopology top (U:K->bool)`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `U:K->bool`; `2`]
      (fold GROUP_CONTINUOUS_INFLATION)) THEN
    ASM_SMT_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
      SUBGROUP_GENERATED_IDEMPOT; NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED;
      OPEN_IN_SUBTOPOLOGY_REFL; OPEN_IN_SUBSET; module_homomorphism; group_homomorphism];
    ALL_TAC] THEN
  X_GEN_TAC `y:((num->K)->B)->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?V z. V normal_subgroup_of G /\ open_in top V /\ V SUBSET U /\
          z IN group_carrier(FST(group_cohomology (quotient_group G V)
                (module_on (M:B group#(A->B->B))
                  (group_invariants (subgroup_generated G V) M act))
                (group_quotient_action act) 2)) /\
          group_continuous_inflation G top V M act 2 z =
          (y:((num->K)->B)->bool)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                   `M:B group#(A->B->B)`; `act:K->B->B`; `2`;
                   `y:((num->K)->B)->bool`]
      (fold GROUP_CONTINUOUS_INFLATION_SURJECTIVE)) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`W:K->bool`; `xw:((num->K->bool)->B)->bool`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`U INTER W:K->bool`;
      `group_inflation_transition G W (U INTER W) (M:B group#(A->B->B))
         (act:K->B->B) 2 xw`] THEN
    MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                   `act:K->B->B`; `W:K->bool`; `U INTER W:K->bool`; `2`]
      GROUP_INFLATION_TRANSITION) THEN
    ASM_SIMP_TAC[NORMAL_SUBGROUP_OF_INTER; OPEN_IN_INTER; INTER_SUBSET;
                 fold GROUP_CONTINUOUS_INFLATION_TRANSITION] THEN
    ASM_MESON_TAC[MODULE_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`;
                 `V:K->bool`; `2`; `z:((num->K->bool)->B)->bool`]
    (fold GROUP_CONTINUOUS_RESTRICTION_INFLATION_LEVEL)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`] GROUP_MODULE_QUOTIENT_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `MV = module_on (M:B group#(A->B->B))
                    (group_invariants (subgroup_generated G V) M
                       (act:K->B->B))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `quotient_group (G:K group) V`; `MV:B group#(A->B->B)`;
    `group_quotient_action (act:K->B->B)`;
    `{right_coset G V x | x IN U}:(K->bool)->bool`; `2`]
   GROUP_COHOMOLOGY_RESTRICTION) THEN
  ASM_SIMP_TAC[GSYM QUOTIENT_GROUP_SUBGROUP_GENERATED] THEN
  DISCH_THEN(MP_TAC o SPEC `z:((num->K->bool)->B)->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `w = group_cohomology_restriction (quotient_group G V)
          {right_coset G V x | x IN U} (MV:B group#(A->B->B))
          (group_quotient_action (act:K->B->B)) 2 z` THEN
  DISCH_TAC THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                 `subtopology top (U:K->bool)`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`; `2`;
                 `w:((num->K->bool)->B)->bool`]
    (fold GROUP_CONTINUOUS_INFLATION_KERNEL)) THEN
  ASM_SIMP_TAC[PROFINITE_GROUP_OPEN_SUBGROUP; DISCRETE_GROUP_MODULE_SUBGROUP;
               SUBGROUP_GENERATED_IDEMPOT; OPEN_IN_OPEN_SUBTOPOLOGY;
               NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED] THEN
  DISCH_THEN(X_CHOOSE_THEN `V1:K->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `V1:K->bool` o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2 o GEN_REWRITE_RULE I [profinite_group]) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[IN_SUBGROUP_ID; NORMAL_SUBGROUP_IMP_SUBGROUP;
                  SUBGROUP_GENERATED];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V2:K->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(V2:K->bool) SUBSET V /\ V2 SUBSET U` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`;
                 `V1:K->bool`; `V2:K->bool`; `2`;
                 `w:((num->K->bool)->B)->bool`]
    GROUP_INFLATION_TRANSITION_COMPOSE) THEN
  MP_TAC(ISPECL [`r:A ring`; `subgroup_generated G (U:K->bool)`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `V1:K->bool`;
                 `V2:K->bool`; `2`] GROUP_INFLATION_TRANSITION) THEN
  ASM_SIMP_TAC[GROUP_MODULE_SUBGROUP_GENERATED; SUBGROUP_GENERATED_IDEMPOT;
               NORMAL_SUBGROUP_OF_SUBGROUP_GENERATED] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  SIMP_TAC[module_homomorphism; group_homomorphism] THEN
  DISCH_THEN(K ALL_TAC) THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V:K->bool`; `V2:K->bool`; `2`;
                 `z:((num->K->bool)->B)->bool`]
    GROUP_INFLATION_TRANSITION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `V:K->bool`; `V2:K->bool`; `2`]
    GROUP_INFLATION_TRANSITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `z:((num->K->bool)->B)->bool` o
    MATCH_MP MODULE_HOMOMORPHISM_IN_CARRIER o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `M:B group#(A->B->B)`;
                 `act:K->B->B`; `U:K->bool`; `V2:K->bool`]
    GROUP_INFLATION_TRANSITION_RESTRICTION_2) THEN
  ASM_SIMP_TAC[fold TRIVIAL_GROUP_COHOMOLOGY_1_QUOTIENT_OPEN_SUBGROUP;
               module_exactness] THEN
  DISCH_THEN(MP_TAC o SPEC
    `group_inflation_transition G V V2 (M:B group#(A->B->B)) (act:K->B->B) 2
       z` o
    GEN_REWRITE_RULE I [EXTENSION] o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[group_image; group_kernel; IN_IMAGE; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:((num->K->bool)->B)->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `U:K->bool`;
                 `V2:K->bool`; `2`; `x:((num->K->bool)->B)->bool`]
    (fold GROUP_CONTINUOUS_INFLATION_TRANSITION)) THEN
  MP_TAC(ISPECL [`r:A ring`; `G:K group`; `top:K topology`;
                 `M:B group#(A->B->B)`; `act:K->B->B`; `V:K->bool`;
                 `V2:K->bool`; `2`; `z:((num->K->bool)->B)->bool`]
    (fold GROUP_CONTINUOUS_INFLATION_TRANSITION)) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* MODULE_ISOMORPHISM_EQ_GEN is the pair-free MODULE_ISOMORPHISM_EQ.         *)
(* ------------------------------------------------------------------------- *)

let MODULE_ISOMORPHISM_EQ_GEN = prove
 (`!r (M:B group#(A->B->B)) (N:C group#(A->C->C)) f f'.
        module r M /\ module_isomorphism r (M,N) f /\
        (!x. x IN group_carrier(FST M) ==> f' x = f x)
        ==> module_isomorphism r (M,N) f'`,
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MODULE_ISOMORPHISM_EQ THEN
  EXISTS_TAC `f:B->C` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Corestriction in all degrees (NSW (1.5.1), p. 47; Brown III.9; abstract). *)
(* For h of finite index in G some corestriction satisfies cor o res = [G:h] *)
(* in every degree (GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION_LEFT_COSETS). *)
(* The theorem restates GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION           *)
(* (Algebra/group_cohomology.ml) with the set of left cosets for             *)
(* group_cosets (CARD_LEFT_COSETS_GROUP_COSETS).                             *)
(* ------------------------------------------------------------------------- *)

let GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION_LEFT_COSETS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) h n.
        group_module r G M act /\ h subgroup_of G /\
        FINITE {left_coset G g h |g| g IN group_carrier G}
        ==> ?cor. module_homomorphism r
                   (group_cohomology (subgroup_generated G h) M act n,
                    group_cohomology G M act n) cor /\
                  !x. x IN group_carrier(FST(group_cohomology G M act n))
                      ==> cor(group_cohomology_restriction G h M act n x) =
                          group_pow (FST(group_cohomology G M act n)) x
                           (CARD {left_coset G g h |g| g IN group_carrier G})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(group_cosets G (h:K->bool))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_LEFT_COSETS_GROUP_COSETS]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_LEFT_COSETS_GROUP_COSETS] THEN
  MP_TAC(SPEC_ALL GROUP_COHOMOLOGY_CORESTRICTION_RESTRICTION) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The k-th power of a continuous cocycle is a continuous cocycle, and its   *)
(* class is the k-th power of the class                                      *)
(* (GROUP_CONTINUOUS_COHOMOLOGY_CLASS_POW).                                  *)
(* ------------------------------------------------------------------------- *)

let GROUP_CONTINUOUS_COHOMOLOGY_CLASS_POW = prove
 (`!r G (top:K topology) (M:B group#(A->B->B)) (act:K->B->B) n c k.
        profinite_group G top /\ discrete_group_module r G top M act /\
        c IN group_continuous_cocycles G top M act n
        ==> group_pow (FST(group_cochains G M n)) c k IN
            group_continuous_cocycles G top M act n /\
            group_pow (FST(group_continuous_cohomology G top M act n))
             (right_coset (subgroup_generated (FST(group_cochains G M n))
                             (group_continuous_cocycles G top M act n))
                          (group_continuous_coboundaries G top M act n) c) k =
            right_coset (subgroup_generated (FST(group_cochains G M n))
                           (group_continuous_cocycles G top M act n))
                        (group_continuous_coboundaries G top M act n)
                        (group_pow (FST(group_cochains G M n)) c k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SUBGROUP_GROUP_CONTINUOUS_COCYCLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GROUP_CONTINUOUS_COHOMOLOGY_CLASS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THEN REWRITE_TAC[group_pow] THENL
   [CONJ_TAC THENL [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(fun th ->
      W(fun (asl,w) -> if can (PART_MATCH (lhand o rand) th) w
                       then MP_TAC(PART_MATCH (lhand o rand) th w)
                       else failwith "")) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[subgroup_of]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPEC_ALL SUBMODULE_GROUP_CONTINUOUS_COBOUNDARIES) THEN
    ASM_SMT_TAC[SUBMODULE_IMP_SUBGROUP; subgroup_of];
    ASM_SMT_TAC[subgroup_of]]);;
