(* ========================================================================= *)
(* Local fields, the class field theory local side: the cohomology of local  *)
(* units, for the abstract setting of a complete DVR r with finite residue   *)
(* field and a finite Galois extension l of K = fraction_ring r with cyclic  *)
(* group G. Section 1 has general facts on the Tate cohomology of finite     *)
(* cyclic groups: the triviality criteria                                    *)
(* (TRIVIAL_GROUP_TATE_COHOMOLOGY_CYCLIC) and successive approximation along *)
(* a complete filtration (GROUP_FILTRATION_LIFT,                             *)
(* TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION, and                             *)
(* TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION_COARSE with limits in a coarser  *)
(* filtration), whose steps come from graded quotients                       *)
(* (TATE_FILTRATION_STEPS_FROM_QUOTIENTS);                                   *)
(* TRIVIAL_GROUP_TATE_COHOMOLOGY_CYCLIC is in Algebra/tate_cohomology.ml,    *)
(* TRIVIAL_GROUP_PERIODIC_HOMOLOGY in Algebra/cochain_complexes.ml.          *)
(* Section 2 has the Galois modules l^x and O^x, for O the integral closure  *)
(* of r in l: Hilbert's Theorem 90 in Tate form                              *)
(* (GROUP_TATE_COHOMOLOGY_MINUS1_GALOIS_UNIT_GROUP) and the units of O as a  *)
(* G-submodule of l^x (GROUP_SUBMODULE_INTEGRAL_UNITS). Section 3 has the    *)
(* Tate cohomology of a finite field extension with cyclic group             *)
(* (FINITE_FIELD_CYCLIC_GALOIS_TATE), Section 4 the unit filtration          *)
(* 1 + t^n O of a complete DVR and its graded pieces (DVR_UNIT_FILTRATION,   *)
(* DVR_UNIT_FILTRATION_GRADED), the units of a subring complete for a        *)
(* principal ideal and its congruence subgroups of finite index, Section 5   *)
(* the unramified case: when the inertia group is trivial, both Tate groups  *)
(* of O^x are trivial (GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED),     *)
(* Section 6 the general cyclic case: O^x has a G-submodule of finite index  *)
(* with both Tate groups trivial                                             *)
(* (GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_FINITE_INDEX), from a normal basis  *)
(* lattice, and Section 7 the Herbrand quotients: h(O^x) = 1 and h(l^x) =    *)
(* |G|, so that H^0(G, l^x) and H^2(G, l^x) have |G| elements                *)
(* (GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP,                               *)
(* GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_CYCLIC), and are cyclic when l/K is  *)
(* unramified (GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_UNRAMIFIED).             *)
(* ========================================================================= *)

needs "FLT/localfield_normalbasis.ml";;
needs "FLT/kummer.ml";;
needs "FLT/tate_lattices.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;

(* ------------------------------------------------------------------------- *)
(* A ring identity, also one that follows from equations stated as its       *)
(* antecedents, by RING_RULE applied to the goal itself: the carrier         *)
(* conditions of its atoms are left as the new goal.                         *)
(* ------------------------------------------------------------------------- *)

let UNITCOH_RING_TAC = W(MATCH_MP_TAC o RING_RULE o snd);;

(* ------------------------------------------------------------------------- *)
(* Successive approximation along a complete filtration:                     *)
(* GROUP_FILTRATION_LIFT, and TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION,      *)
(* which stands below as the case w = v of its coarse form (they are         *)
(* described with the next section).                                         *)
(* ------------------------------------------------------------------------- *)

let GROUP_FILTRATION_LIFT = prove
 (`!G (v:num->A->bool) w (ff:A->A) gg x.
        abelian_group G /\
        group_homomorphism(G,G) ff /\ group_homomorphism(G,G) gg /\
        (!k. v k subgroup_of G /\ w k subgroup_of G /\
             v k SUBSET v 0 /\ v k SUBSET w k /\
             (!y. y IN w k ==> ff y IN w k)) /\
        (!z. (!k. z k IN group_carrier G /\
                  group_div G (z(SUC k)) (z k) IN v k)
             ==> ?y. y IN group_carrier G /\
                     !k. group_div G y (z k) IN w k) /\
        (!y. y IN group_carrier G /\ (!k. y IN w k) ==> y = group_id G) /\
        (?k0. w k0 SUBSET v 0) /\
        (!y. y IN group_carrier G ==> gg(ff y) = group_id G) /\
        (!k u. u IN v k /\ gg u = group_id G
               ==> ?z. z IN v k /\ group_div G u (ff z) IN v(SUC k)) /\
        x IN v 0 /\ gg x = group_id G
        ==> ?y. y IN v 0 /\ ff y = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "lim") (CONJUNCTS_THEN2 (LABEL_TAC "sep")
       (CONJUNCTS_THEN2 (X_CHOOSE_TAC `k0:num`)
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "step")
           STRIP_ASSUME_TAC))))))))) THEN
  REMOVE_THEN "sep" (fun sep ->
  SUBGOAL_THEN
   `(!k y. y IN (v:num->A->bool) k ==> y IN group_carrier G) /\
    (!k y. y IN (w:num->A->bool) k ==> y IN group_carrier G) /\
    (!k. group_id G IN v k) /\
    (!k y z. y IN v k /\ z IN v k ==> group_mul G y z IN v k) /\
    (!k y z. y IN v k /\ z IN v k ==> group_div G y z IN v k) /\
    (!k y z. y IN w k /\ z IN w k ==> group_mul G y z IN w k) /\
    (!k y z. y IN w k /\ z IN w k ==> group_div G y z IN w k) /\
    (!k y. y IN w k ==> group_inv G y IN w k)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[subgroup_of; SUBSET]) THEN
    REWRITE_TAC[group_div] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. y IN group_carrier G
         ==> (ff:A->A) y IN group_carrier G /\
             (gg:A->A) y IN group_carrier G) /\
    (!y z. y IN group_carrier G /\ z IN group_carrier G
           ==> (ff:A->A)(group_mul G y z) = group_mul G (ff y) (ff z) /\
               ff(group_div G y z) = group_div G (ff y) (ff z) /\
               (gg:A->A)(group_div G y z) = group_div G (gg y) (gg z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[group_homomorphism; SUBSET;
                                FORALL_IN_IMAGE]) THEN
    ASM_SMT_TAC[group_div; GROUP_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k w0:A. w0 IN v 0 /\ group_div G x ((ff:A->A) w0) IN v k
             ==> ?w1. w1 IN v 0 /\ group_div G x (ff w1) IN v(SUC k) /\
                      group_div G w1 w0 IN v k`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN group_carrier G /\ (w0:A) IN group_carrier G`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(ff:A->A) w0 IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(gg:A->A)(group_div G x ((ff:A->A) w0)) = group_id G`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    USE_THEN "step" (MP_TAC o SPECL
     [`k:num`; `group_div G (x:A) ((ff:A->A) w0)`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(z:A) IN group_carrier G /\ (z:A) IN v 0`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `(ff:A->A) z IN group_carrier G` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `group_mul G (w0:A) z` THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      SUBGOAL_THEN
       `group_div G (x:A) ((ff:A->A)(group_mul G w0 z)) =
        group_div G (group_div G x (ff w0)) (ff z)`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SIMP_TAC[] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [MATCH_MP (REWRITE_RULE[abelian_group]
                   (ASSUME `abelian_group(G:A group)`))
         (CONJ (ASSUME `(ff:A->A) w0 IN group_carrier G`)
               (ASSUME `(ff:A->A) z IN group_carrier G`))] THEN
      MP_TAC(GROUP_RULE
       `!G a b c:A.
          a IN group_carrier G /\ b IN group_carrier G /\
          c IN group_carrier G
          ==> group_div G c (group_mul G b a) =
              group_div G (group_div G c a) b`) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
       [MATCH_MP (REWRITE_RULE[abelian_group]
                   (ASSUME `abelian_group(G:A group)`))
         (CONJ (ASSUME `(w0:A) IN group_carrier G`)
               (ASSUME `(z:A) IN group_carrier G`))] THEN
      SUBGOAL_THEN `group_div G (group_mul G (z:A) w0) w0 = z`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
      MP_TAC(GROUP_RULE
       `!G a b:A.
          a IN group_carrier G /\ b IN group_carrier G
          ==> group_div G (group_mul G b a) a = b`) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `nxt:num->A->A` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])] THEN
  MP_TAC(ISPECL [`group_id G:A`; `\(w0:A) (k:num). (nxt:num->A->A) k w0`]
    num_RECURSION) THEN
  REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `z:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. (z:num->A) k IN v 0 /\ group_div G x ((ff:A->A)(z k)) IN v k`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. group_div G ((z:num->A)(SUC k)) (z k) IN v k`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "lim" (MP_TAC o SPEC `z:num->A`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `y:A` THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `y = group_mul G (group_div G y ((z:num->A) k0)) (z k0)`
    SUBST1_TAC THENL
     [MP_TAC(GROUP_RULE
       `!G a b:A.
          a IN group_carrier G /\ b IN group_carrier G
          ==> a = group_mul G (group_div G a b) b`) THEN
      ASM_MESON_TAC[];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_div G (x:A) ((ff:A->A) y) = group_id G` MP_TAC THENL
   [MATCH_MP_TAC sep THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[GROUP_DIV]; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN
    SUBGOAL_THEN
     `group_div G (x:A) ((ff:A->A) y) =
      group_div G (group_div G x (ff((z:num->A) k)))
                  (ff(group_div G y (z k)))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[] THEN
      MP_TAC(GROUP_RULE
       `!G a b c:A.
          a IN group_carrier G /\ b IN group_carrier G /\
          c IN group_carrier G
          ==> group_div G c b =
              group_div G (group_div G c a) (group_div G b a)`) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[]];
    ASM_SIMP_TAC[GROUP_DIV_EQ_ID] THEN MESON_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* Tate cohomology of finite cyclic groups. For G finite with generator s    *)
(* and a G-module M, H^0 is the group of s-fixed elements modulo the norms   *)
(* and H^-1 the group of norm-one elements modulo the s(y) - y               *)
(* (GROUP_TATE_COHOMOLOGY_PERIODIC of Algebra/tate_cohomology.ml); a         *)
(* quotient of this kind is trivial exactly when the kernel lies in the      *)
(* image (TRIVIAL_GROUP_PERIODIC_HOMOLOGY), so H^0 is trivial when every     *)
(* fixed element is a norm and H^-1 when every norm-one element is some s(y) *)
(* - y (TRIVIAL_GROUP_TATE_COHOMOLOGY_CYCLIC). These conditions pass from    *)
(* the graded steps of a complete separated filtration by G-submodules to M  *)
(* itself (TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION), by successive          *)
(* approximation in an abelian group (GROUP_FILTRATION_LIFT; Serre, Local    *)
(* Fields, V), also when the limits and the separation are only for a        *)
(* coarser G-stable filtration w k with v k SUBSET w k                       *)
(* (TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION_COARSE).                        *)
(* The step conditions follow from the same conditions for quotient groups q *)
(* k of the steps v k / v(SUC k), given by equivariant surjective            *)
(* homomorphisms p k on v k with kernel v(SUC k)                             *)
(* (TATE_FILTRATION_STEPS_FROM_QUOTIENTS).                                   *)
(* ------------------------------------------------------------------------- *)

let TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION_COARSE = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s (v:num->B->bool) w.
        group_module r G M act /\ FINITE(group_carrier G) /\
        s IN group_carrier G /\ subgroup_generated G {s} = G /\
        v 0 = group_carrier(FST M) /\
        (!k. v k subgroup_of (FST M) /\ v k SUBSET v 0 /\
             (!g x. g IN group_carrier G /\ x IN v k ==> act g x IN v k)) /\
        (!k. w k subgroup_of (FST M) /\ v k SUBSET w k /\
             (!g x. g IN group_carrier G /\ x IN w k ==> act g x IN w k)) /\
        (!z. (!k. z k IN group_carrier(FST M) /\
                  group_div (FST M) (z(SUC k)) (z k) IN v k)
             ==> ?y. y IN group_carrier(FST M) /\
                     !k. group_div (FST M) y (z k) IN w k) /\
        (!y. y IN group_carrier(FST M) /\ (!k. y IN w k)
             ==> y = group_id(FST M)) /\
        (!k u. u IN v k /\ act s u = u
               ==> ?z. z IN v k /\
                       group_div (FST M) u (group_module_norm G M act z) IN
                       v(SUC k)) /\
        (!k u. u IN v k /\ group_module_norm G M act u = group_id(FST M)
               ==> ?z. z IN v k /\
                       group_div (FST M) u (group_div (FST M) (act s z) z) IN
                       v(SUC k))
        ==> trivial_group(FST(group_tate_cohomology_0 G M act)) /\
            trivial_group(FST(group_tate_cohomology_minus1 G M act))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  POP_ASSUM(fun th1 -> POP_ASSUM(fun th0 ->
    LABEL_TAC "g0" th0 THEN LABEL_TAC "gm1" th1)) THEN
  MP_TAC(SPEC_ALL TRIVIAL_GROUP_TATE_COHOMOLOGY_CYCLIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPEC_ALL GROUP_TATE_COHOMOLOGY_PERIODIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[group_periodic_pair] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN
   `!u:num->B->bool.
      (!k. u k subgroup_of FST(M:B group#(A->B->B)) /\
           (!g x. g IN group_carrier G /\ x IN u k
                  ==> (act:K->B->B) g x IN u k))
      ==> !k z. z IN u k
                ==> group_module_norm G (M:B group#(A->B->B)) act z IN u k /\
                    group_div (FST M) (act (s:K) z) z IN u k`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:num->B->bool` THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [REWRITE_TAC[group_module_norm] THEN
      MP_TAC(ISPECL
       [`\x:B. x IN (u:num->B->bool) k`; `FST(M:B group#(A->B->B))`;
        `group_carrier(G:K group)`; `\g:K. (act:K->B->B) g z`]
       GROUP_SUM_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[subgroup_of]) THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[subgroup_of; group_div]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `v:num->B->bool`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:num->B->bool`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!x:B. x IN group_carrier(FST(M:B group#(A->B->B)))
          ==> (group_div (FST M) ((act:K->B->B) s x) x = group_id(FST M) <=>
               act s x = x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC GROUP_DIV_EQ_ID THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (w:num->B->bool) k SUBSET (v:num->B->bool) 0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `x:B` THEN STRIP_TAC THENL
   [MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`; `v:num->B->bool`; `w:num->B->bool`;
      `group_module_norm G (M:B group#(A->B->B)) (act:K->B->B)`;
      `\x:B. group_div (FST(M:B group#(A->B->B))) ((act:K->B->B) s x) x`;
      `x:B`] GROUP_FILTRATION_LIFT);
    MP_TAC(ISPECL
     [`FST(M:B group#(A->B->B))`; `v:num->B->bool`; `w:num->B->bool`;
      `\x:B. group_div (FST(M:B group#(A->B->B))) ((act:K->B->B) s x) x`;
      `group_module_norm G (M:B group#(A->B->B)) (act:K->B->B)`;
      `x:B`] GROUP_FILTRATION_LIFT)] THEN
  (REWRITE_TAC[] THEN ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
      [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
       ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ASM_SIMP_TAC[];
       EXISTS_TAC `0` THEN ASM_REWRITE_TAC[];
       ASM_SIMP_TAC[]; ASM_SMT_TAC[]; ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]];
     ASM_REWRITE_TAC[]]));;

let TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s (v:num->B->bool).
        group_module r G M act /\ FINITE(group_carrier G) /\
        s IN group_carrier G /\ subgroup_generated G {s} = G /\
        v 0 = group_carrier(FST M) /\
        (!k. v k subgroup_of (FST M) /\ v k SUBSET v 0 /\
             (!g x. g IN group_carrier G /\ x IN v k ==> act g x IN v k)) /\
        (!z. (!k. z k IN group_carrier(FST M) /\
                  group_div (FST M) (z(SUC k)) (z k) IN v k)
             ==> ?y. y IN group_carrier(FST M) /\
                     !k. group_div (FST M) y (z k) IN v k) /\
        (!y. y IN group_carrier(FST M) /\ (!k. y IN v k)
             ==> y = group_id(FST M)) /\
        (!k u. u IN v k /\ act s u = u
               ==> ?z. z IN v k /\
                       group_div (FST M) u (group_module_norm G M act z) IN
                       v(SUC k)) /\
        (!k u. u IN v k /\ group_module_norm G M act u = group_id(FST M)
               ==> ?z. z IN v k /\
                       group_div (FST M) u (group_div (FST M) (act s z) z) IN
                       v(SUC k))
        ==> trivial_group(FST(group_tate_cohomology_0 G M act)) /\
            trivial_group(FST(group_tate_cohomology_minus1 G M act))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION_COARSE THEN
  ASM_SMT_TAC[]);;

let TATE_FILTRATION_STEPS_FROM_QUOTIENTS = prove
 (`!r G (M:B group#(A->B->B)) (act:K->B->B) s (v:num->B->bool)
    (q:num->C group) (actq:num->K->C->C) (p:num->B->C).
        group_module r G M act /\ FINITE(group_carrier G) /\
        s IN group_carrier G /\
        (!k. v k subgroup_of (FST M) /\
             (!g x. g IN group_carrier G /\ x IN v k ==> act g x IN v k)) /\
        (!k. abelian_group(q k) /\
             (!x. x IN v k ==> p k x IN group_carrier(q k)) /\
             (!x y. x IN v k /\ y IN v k
                    ==> p k (group_mul (FST M) x y) =
                        group_mul (q k) (p k x) (p k y)) /\
             (!y. y IN group_carrier(q k) ==> ?x. x IN v k /\ p k x = y) /\
             (!x. x IN v k ==> (p k x = group_id(q k) <=> x IN v(SUC k))) /\
             (!g x. g IN group_carrier G /\ x IN v k
                    ==> p k (act g x) = actq k g (p k x))) /\
        (!k y. y IN group_carrier(q k) /\ actq k s y = y
               ==> ?z. z IN group_carrier(q k) /\
                       group_sum (q k) (group_carrier G) (\g. actq k g z) =
                       y) /\
        (!k y. y IN group_carrier(q k) /\
               group_sum (q k) (group_carrier G) (\g. actq k g y) =
               group_id(q k)
               ==> ?z. z IN group_carrier(q k) /\
                       group_div (q k) (actq k s z) z = y)
        ==> (!k u. u IN v k /\ act s u = u
                   ==> ?z. z IN v k /\
                           group_div (FST M) u (group_module_norm G M act z) IN
                           v(SUC k)) /\
            (!k u. u IN v k /\
                   group_module_norm G M act u = group_id(FST M)
                   ==> ?z. z IN v k /\
                           group_div (FST M) u
                            (group_div (FST M) (act s z) z) IN v(SUC k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  POP_ASSUM(fun th1 -> POP_ASSUM(fun th0 ->
    LABEL_TAC "q0" th0 THEN LABEL_TAC "qm1" th1)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GROUP_MODULE_ACTION) THEN
  SUBGOAL_THEN `abelian_group(FST(M:B group#(A->B->B)))` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULE_IMP_ABELIAN_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!k x. x IN (v:num->B->bool) k
           ==> x IN group_carrier(FST(M:B group#(A->B->B)))) /\
    (!k. group_id(FST M) IN v k) /\
    (!k x. x IN v k ==> group_inv (FST M) x IN v k) /\
    (!k x y. x IN v k /\ y IN v k ==> group_mul (FST M) x y IN v k) /\
    (!k x y. x IN v k /\ y IN v k ==> group_div (FST M) x y IN v k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of; group_div];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (p:num->B->C) k (group_id(FST(M:B group#(A->B->B)))) =
        group_id(q k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x y. x IN (v:num->B->bool) k /\ y IN v k
            ==> (p:num->B->C) k (group_div (FST(M:B group#(A->B->B))) x y) =
                group_div (q k) (p k x) (p k y)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_LINV_UNIQUE; GROUP_MUL_RINV; group_div];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k z. z IN (v:num->B->bool) k
          ==> group_module_norm G (M:B group#(A->B->B)) (act:K->B->B) z IN
              v k /\
              (p:num->B->C) k (group_module_norm G M act z) =
              group_sum (q k) (group_carrier G)
               (\g. (actq:num->K->C->C) k g (p k z))`
  (LABEL_TAC "nm") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[group_module_norm] THEN
    SUBGOAL_THEN
     `!S. FINITE S
          ==> S SUBSET group_carrier G
              ==> group_sum (FST(M:B group#(A->B->B))) S
                    (\g. (act:K->B->B) g z) IN (v:num->B->bool) k /\
                  (p:num->B->C) k
                    (group_sum (FST M) S (\g. act g z)) =
                  group_sum (q k) S (\g. (actq:num->K->C->C) k g (p k z))`
    (fun th -> ASM_SIMP_TAC[th; SUBSET_REFL]) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    ASM_REWRITE_TAC[GROUP_SUM_CLAUSES_EXISTS] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `S:K->bool`] THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(act:K->B->B) a z IN group_carrier(FST(M:B group#(A->B->B))) /\
      (actq:num->K->C->C) k a ((p:num->B->C) k z) IN group_carrier(q k)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[ABELIAN_GROUP_SUM_CLAUSES; FINITE_RESTRICT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x y. x IN (v:num->B->bool) k /\
            (p:num->B->C) k x = group_div (q k) y y /\
            y IN group_carrier(q k)
            ==> x IN v(SUC k)`
  (LABEL_TAC "kd") THENL
   [ASM_SMT_TAC[GROUP_DIV_REFL];
    ALL_TAC] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [USE_THEN "q0" (MP_TAC o SPECL [`k:num`; `(p:num->B->C) k u`]) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?z:B. z IN (v:num->B->bool) k /\ (p:num->B->C) k z = y`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "nm" (MP_TAC o SPECL [`k:num`; `z:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    USE_THEN "kd" MATCH_MP_TAC THEN EXISTS_TAC `(p:num->B->C) k u` THEN
    ASM_SIMP_TAC[];
    USE_THEN "qm1" (MP_TAC o SPECL [`k:num`; `(p:num->B->C) k u`]) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:C` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `?z:B. z IN (v:num->B->bool) k /\ (p:num->B->C) k z = y`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `z:B` THEN ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The Galois modules l^x and O^x. If l is a finite Galois extension of k    *)
(* with cyclic group G, Hilbert's Theorem 90                                 *)
(* (GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP of FLT/kummer.ml) and H^1 = H^-1    *)
(* for cyclic G (GROUP_COHOMOLOGY_1_TATE_CYCLIC) make H^-1(G, l^x) trivial   *)
(* (GROUP_TATE_COHOMOLOGY_MINUS1_GALOIS_UNIT_GROUP).                         *)
(* For k = fraction_ring r, the units u of l with u and 1/u integral over r  *)
(* form a G-submodule O^x of l^x (GROUP_SUBMODULE_INTEGRAL_UNITS), since the *)
(* Galois group maps integral elements to integral elements                  *)
(* (INTEGRAL_ELEMENT_AUTOMORPHISM of FLT/localfield_qbarp.ml); by            *)
(* GROUP_ZPOW_SUBGROUP_GENERATED its module (subgroup_generated (unit_group  *)
(* l) O,zpow) is the library's submodule module. The elements of a Galois    *)
(* group are ring homomorphisms of l: the clauses that the later proofs use  *)
(* are collected in GALOIS_GROUP_RING_HOMOMORPHISM_CLAUSES; that they fix    *)
(* the image of r and map integral elements to integral elements is          *)
(* GALOIS_GROUP_INTEGRAL_ELEMENT.                                            *)
(* ------------------------------------------------------------------------- *)

let GROUP_TATE_COHOMOLOGY_MINUS1_GALOIS_UNIT_GROUP = prove
 (`!(h:A->B) k l s.
        finite_extension(k,l) h /\
        s IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {s} = galois_group(k,l) h
        ==> trivial_group
             (FST(group_tate_cohomology_minus1
                   (galois_group(k,l) h)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x)))`,
  ASM_SMT_TAC[GROUP_COHOMOLOGY_1_TATE_CYCLIC; GROUP_MODULE_GALOIS_UNIT_GROUP; FINITE_GALOIS_GROUP;
    MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM; ISOMORPHIC_GROUP_TRIVIALITY; isomorphic_group;
    GROUP_COHOMOLOGY_1_GALOIS_UNIT_GROUP]);;

let GROUP_SUBMODULE_INTEGRAL_UNITS = prove
 (`!(r:A ring) (l:B ring) h.
        field_extension(fraction_ring r,l) h
        ==> group_submodule integer_ring (galois_group(fraction_ring r,l) h)
             (unit_group l,\n x. group_zpow (unit_group l) x n) (\f x. f x)
             {x | ring_unit l x /\
                  integral_element (r,l)
                   (h o ring_fractionate r {a:A | ring_regular r a}) x /\
                  integral_element (r,l)
                   (h o ring_fractionate r {a | ring_regular r a})
                   (ring_inv l x)}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC
   `j = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN `ring_homomorphism(r:A ring,l:B ring) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_MONOMORPHISM_FRACTIONATE;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM; FIELD_EXTENSION_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. ring_unit l x
          ==> x IN ring_carrier l /\ ring_inv l x IN ring_carrier l`
  ASSUME_TAC THENL
   [MESON_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | ring_unit l x /\ integral_element (r,l) (j:A->B) x /\
         integral_element (r,l) j (ring_inv l x)} subgroup_of unit_group l`
  ASSUME_TAC THENL
   [REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[RING_UNIT_1; RING_INV_1; INTEGRAL_ELEMENT_1; RING_UNIT_INV; RING_INV_INV;
      RING_UNIT_MUL; RING_INV_MUL; INTEGRAL_ELEMENT_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[group_submodule; submodule; IN_SUBGROUP_ZPOW] THEN
  MAP_EVERY X_GEN_TAC [`f:B->B`; `x:B`] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_GALOIS_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier r ==> (f:B->B)(j a) = j a`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[o_THM; RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_FRACTIONATE;
     RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_INV; RING_UNIT_HOMOMORPHIC_IMAGE; INTEGRAL_ELEMENT_AUTOMORPHISM;
    ring_automorphism; RING_ISOMORPHISM]);;

let GALOIS_GROUP_RING_HOMOMORPHISM_CLAUSES = prove
 (`!(k:A ring) (l:B ring) (h:A->B).
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> ring_homomorphism(l,l) f) /\
        (!f x. f IN group_carrier(galois_group(k,l) h) /\ x IN ring_carrier l
               ==> f x IN ring_carrier l) /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> f(ring_0 l) = ring_0 l) /\
        (!f. f IN group_carrier(galois_group(k,l) h)
             ==> f(ring_1 l) = ring_1 l) /\
        (!f x y. f IN group_carrier(galois_group(k,l) h) /\
                 x IN ring_carrier l /\ y IN ring_carrier l
                 ==> f(ring_add l x y) = ring_add l (f x) (f y)) /\
        (!f x y. f IN group_carrier(galois_group(k,l) h) /\
                 x IN ring_carrier l /\ y IN ring_carrier l
                 ==> f(ring_sub l x y) = ring_sub l (f x) (f y)) /\
        (!f x y. f IN group_carrier(galois_group(k,l) h) /\
                 x IN ring_carrier l /\ y IN ring_carrier l
                 ==> f(ring_mul l x y) = ring_mul l (f x) (f y)) /\
        (!f x n. f IN group_carrier(galois_group(k,l) h) /\ x IN ring_carrier l
                 ==> f(ring_pow l x n) = ring_pow l (f x) n)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `!f:B->B. f IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))
             ==> ring_homomorphism(l,l) f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1;
      RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
        RING_HOMOMORPHISM_POW]]);;

let GALOIS_GROUP_INTEGRAL_ELEMENT = prove
 (`!(r:A ring) (l:B ring) h f.
        field_extension(fraction_ring r,l) h /\
        f IN group_carrier(galois_group(fraction_ring r,l) h)
        ==> (!a. a IN ring_carrier r
                 ==> f((h o ring_fractionate r {a | ring_regular r a}) a) =
                     (h o ring_fractionate r {a | ring_regular r a}) a) /\
            (!x. integral_element (r,l)
                  (h o ring_fractionate r {a | ring_regular r a}) x
                 ==> integral_element (r,l)
                      (h o ring_fractionate r {a | ring_regular r a}) (f x))`,
  ASM_SMT_TAC[IN_GALOIS_GROUP; RING_HOMOMORPHISM_COMPOSE; RING_MONOMORPHISM_FRACTIONATE;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; FIELD_EXTENSION_IMP_HOMOMORPHISM; o_THM;
    RING_HOMOMORPHISM_IN_CARRIER; INTEGRAL_ELEMENT_AUTOMORPHISM; INTEGRAL_ELEMENT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Finite fields. If l is a finite field and a finite Galois extension of k, *)
(* every Galois-fixed element of l is a trace and every nonzero one a norm   *)
(* (FINITE_FIELD_GALOIS_NORM_TRACE_SURJECTIVE, from                          *)
(* ALGEBRA_TRACE_SURJECTIVE_FINITE and ALGEBRA_NORM_SURJECTIVE_FINITE of     *)
(* Library/finite_fields.ml). For a group G mapped isomorphically onto the   *)
(* Galois group by rho, with generator s, the conditions of                  *)
(* TRIVIAL_GROUP_TATE_COHOMOLOGY_CYCLIC then hold for the additive and the   *)
(* multiplicative group of l (FINITE_FIELD_CYCLIC_GALOIS_TATE), with         *)
(* Hilbert's Theorem 90 in both forms (HILBERT_90_ADDITIVE_CYCLIC,           *)
(* HILBERT_90_CYCLIC of Library/galois.ml).                                  *)
(* ------------------------------------------------------------------------- *)

let FINITE_FIELD_GALOIS_NORM_TRACE_SURJECTIVE = prove
 (`!(h:A->B) k l y.
        finite_extension(k,l) h /\ galois_extension(k,l) h /\
        FINITE(ring_carrier l) /\ y IN ring_carrier l /\
        (!f. f IN group_carrier(galois_group(k,l) h) ==> f y = y)
        ==> (?z. z IN ring_carrier l /\
                 ring_sum l (group_carrier(galois_group(k,l) h)) (\f. f z) =
                 y) /\
            (~(y = ring_0 l)
             ==> ?z. z IN ring_carrier l /\ ~(z = ring_0 l) /\
                     ring_product l (group_carrier(galois_group(k,l) h))
                       (\f. f z) = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `field_extension(k:A ring,l:B ring) (h:A->B) /\
    ring_monomorphism(k,l) h /\ ring_homomorphism(k,l) h`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension;
                  RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL FIXED_FIELD_GALOIS_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\t:B->bool. (y:B) IN t`) THEN
  ASM_SMT_TAC[IN_FIXED_FIELD; IN_IMAGE; ALGEBRA_TRACE_SURJECTIVE_FINITE; ALGEBRA_TRACE_NORM_GALOIS;
    RING_HOMOMORPHISM_0; ALGEBRA_NORM_SURJECTIVE_FINITE]);;

let FINITE_FIELD_CYCLIC_GALOIS_TATE = prove
 (`!(G:K group) (k0:A ring) (kf:B ring) (h0:A->B) (rho:K->B->B) s.
        field_extension(k0,kf) h0 /\ FINITE(ring_carrier kf) /\
        group_isomorphism(G,galois_group(k0,kf) h0) rho /\
        s IN group_carrier G /\ subgroup_generated G {s} = G
        ==> (!y. y IN ring_carrier kf /\ rho s y = y
                 ==> ?z. z IN ring_carrier kf /\
                         ring_sum kf (group_carrier G) (\g. rho g z) = y) /\
            (!y. y IN ring_carrier kf /\
                 ring_sum kf (group_carrier G) (\g. rho g y) = ring_0 kf
                 ==> ?z. z IN ring_carrier kf /\
                         ring_sub kf (rho s z) z = y) /\
            (!y. y IN ring_carrier kf /\ ~(y = ring_0 kf) /\ rho s y = y
                 ==> ?z. z IN ring_carrier kf /\ ~(z = ring_0 kf) /\
                         ring_product kf (group_carrier G) (\g. rho g z) =
                         y) /\
            (!y. y IN ring_carrier kf /\
                 ring_product kf (group_carrier G) (\g. rho g y) = ring_1 kf
                 ==> ?z. z IN ring_carrier kf /\ ~(z = ring_0 kf) /\
                         ring_div kf (rho s z) z = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h0:A->B`; `k0:A ring`; `kf:B ring`]
    FINITE_FIELD_GALOIS_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `field(kf:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[field_extension]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [GROUP_ISOMORPHISM]) THEN
  SUBGOAL_THEN
   `(rho:K->B->B) s IN group_carrier(galois_group(k0,kf) (h0:A->B))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FUN_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated (galois_group(k0:A ring,kf:B ring) (h0:A->B))
      {(rho:K->B->B) s} = galois_group(k0,kf) h0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_GENERATED_BY_EPIMORPHIC_IMAGE; group_epimorphism; IMAGE_CLAUSES;
     SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->B. f IN group_carrier(galois_group(k0,kf) (h0:A->B))
             ==> ring_homomorphism(kf,kf) f /\
                 (!x. x IN ring_carrier kf ==> f x IN ring_carrier kf)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_GALOIS_GROUP; ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM;
     RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:B. y IN ring_carrier kf /\ (rho:K->B->B) s y = y
          ==> !f. f IN group_carrier(galois_group(k0,kf) (h0:A->B))
                  ==> f y = y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h0:A->B`; `k0:A ring`; `kf:B ring`; `{(rho:K->B->B) s}`]
      FIXED_FIELD_SUBGROUP_GENERATED) THEN
    ASM_REWRITE_TAC[SING_SUBSET; EXTENSION; IN_FIXED_FIELD; IN_SING] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!z:B. ring_sum kf (group_carrier G) (\g. (rho:K->B->B) g z) =
           ring_sum kf (group_carrier(galois_group(k0,kf) (h0:A->B)))
             (\f. f z)) /\
    (!z:B. ring_product kf (group_carrier G) (\g. (rho:K->B->B) g z) =
           ring_product kf (group_carrier(galois_group(k0,kf) (h0:A->B)))
             (\f. f z))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUM_IMAGE; RING_PRODUCT_IMAGE; o_DEF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `y:B` THEN
  STRIP_TAC THENL
   [ASM_SMT_TAC[FINITE_FIELD_GALOIS_NORM_TRACE_SURJECTIVE];
    MP_TAC(ISPECL [`h0:A->B`; `k0:A ring`; `kf:B ring`;
                   `(rho:K->B->B) s`; `y:B`] HILBERT_90_ADDITIVE_CYCLIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ring_neg kf (w:B)` THEN ASM_SIMP_TAC[RING_NEG] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(rho:K->B->B) s`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_NEG (ASSUME
     `ring_homomorphism(kf,kf) ((rho:K->B->B) s)`)] THEN
    UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[FINITE_FIELD_GALOIS_NORM_TRACE_SURJECTIVE];
    MP_TAC(ISPECL [`h0:A->B`; `k0:A ring`; `kf:B ring`;
                   `(rho:K->B->B) s`; `y:B`] HILBERT_90_CYCLIC) THEN
    ASM_SMT_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_UNIT; RING_HOMOMORPHISM_INV; ring_div; RING_INV_INV;
      RING_MUL_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* The unit filtration of a DVR. Three lemmas collect what every proof about *)
(* a subring s of l needs: its closure properties (SUBRING_OF_CLOSED), the   *)
(* operations of subring_generated l s (SUBRING_GENERATED_SUBRING_CLAUSES)   *)
(* and the standing facts of its group of units {u | u and 1/u IN s}         *)
(* (SUBRING_UNITS_CLOSED). Let s be a subring of a field l with              *)
(* subring_generated l s a DVR whose maximal ideal is generated by t. Then t *)
(* is nonzero, the ideal powers are the sets t^n s, and the units of s are   *)
(* the elements outside t s (DVR_SUBRING_UNIFORMIZER). The units U of s and  *)
(* the subgroups v n = {u IN U | u = 1 + t^n a for some a IN s} form a       *)
(* filtration with v 0 = U, complete and separated when s is                 *)
(* (DVR_UNIT_FILTRATION; Serre, Local Fields, IV.2). Its graded pieces are   *)
(* the units of the residue field s / t s for n = 0, by the residue map, and *)
(* the additive group of s / t s for n >= 1, by u |-> (u - 1) / t^n          *)
(* (DVR_UNIT_FILTRATION_GRADED). For a subring s complete for the ideal      *)
(* generated by any t IN s, the elements divisible by every t^n are 0,       *)
(* sequences with z(SUC n) - z n IN t^n s have limits in s, and the elements *)
(* 1 + t a are units of s (ADICALLY_COMPLETE_SUBRING_PRINCIPAL, by           *)
(* ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL of Algebra/ring_completion.ml); *)
(* so the filtration v n of U is complete and separated for any such s and t *)
(* (ADICALLY_COMPLETE_SUBRING_UNIT_FILTRATION), of which DVR_UNIT_FILTRATION *)
(* is the case of a DVR. A subgroup of the units of s that contains the      *)
(* units 1 + q a has finite index when s / q s is finite                     *)
(* (FINITE_INDEX_UNIT_CONGRUENCE_SUBGROUP).                                  *)
(* ------------------------------------------------------------------------- *)

let SUBRING_GENERATED_SUBRING_CLAUSES = prove
 (`!(l:B ring) s.
        s subring_of l
        ==> ring_carrier(subring_generated l s) = s /\
            ring_0(subring_generated l s) = ring_0 l /\
            ring_1(subring_generated l s) = ring_1 l /\
            ring_add(subring_generated l s) = ring_add l /\
            ring_mul(subring_generated l s) = ring_mul l /\
            ring_neg(subring_generated l s) = ring_neg l /\
            ring_sub(subring_generated l s) = ring_sub l /\
            ring_pow(subring_generated l s) = ring_pow l`,
  SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING; CONJUNCT2 SUBRING_GENERATED;
           RING_SUB_SUBRING_GENERATED; RING_POW_SUBRING_GENERATED]);;

let SUBRING_OF_CLOSED = prove
 (`!(l:B ring) s.
        s subring_of l
        ==> ring_0 l IN s /\ ring_1 l IN s /\
            (!x. x IN s ==> x IN ring_carrier l) /\
            (!x y. x IN s /\ y IN s ==> ring_add l x y IN s) /\
            (!x y. x IN s /\ y IN s ==> ring_mul l x y IN s) /\
            (!x. x IN s ==> ring_neg l x IN s) /\
            (!x y. x IN s /\ y IN s ==> ring_sub l x y IN s) /\
            (!x n. x IN s ==> ring_pow l x n IN s)`,
  ASM_SMT_TAC[IN_SUBRING_0; IN_SUBRING_1; IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_NEG;
    IN_SUBRING_SUB; IN_SUBRING_POW; SUBRING_OF_IMP_SUBSET]);;

let SUBRING_UNITS_CLOSED = prove
 (`!(l:B ring) os ou.
        os subring_of l /\
        ou = {u | ring_unit l u /\ u IN os /\ ring_inv l u IN os}
        ==> (!u. u IN ou
                 ==> u IN os /\ u IN ring_carrier l /\ ring_unit l u /\
                     ring_inv l u IN os /\ ring_inv l u IN ring_carrier l /\
                     ring_mul l u (ring_inv l u) = ring_1 l) /\
            ring_1 l IN ou /\
            (!x. x IN ou ==> ring_inv l x IN ou) /\
            (!x y. x IN ou /\ y IN ou ==> ring_mul l x y IN ou) /\
            (!x y. x IN ou /\ y IN ou ==> ring_div l x y IN ou) /\
            ou subgroup_of unit_group l`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  ASM_SIMP_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM; ring_div; RING_MUL_RINV; RING_UNIT_1;
    RING_INV_1; RING_UNIT_INV; RING_INV_INV; RING_UNIT_MUL; RING_INV_MUL]);;

let DVR_SUBRING_UNIFORMIZER = prove
 (`!(l:B ring) s t.
        field l /\ s subring_of l /\ DVR(subring_generated l s) /\ t IN s /\
        maximal_ideal (subring_generated l s)
          (ideal_generated (subring_generated l s) {t})
        ==> ~(t = ring_0 l) /\
            (!n x. x IN ideal_pow (subring_generated l s)
                          (ideal_generated (subring_generated l s) {t}) n <=>
                   ?a. a IN s /\ x = ring_mul l (ring_pow l t n) a) /\
            (!x. x IN ideal_generated (subring_generated l s) {t} <=>
                 ?a. a IN s /\ x = ring_mul l t a) /\
            (!x. x IN s
                 ==> (ring_unit (subring_generated l s) x <=>
                      ring_unit l x /\ ring_inv l x IN s) /\
                     (ring_unit (subring_generated l s) x <=>
                      ~(?a. a IN s /\ x = ring_mul l t a)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_GENERATED_SUBRING_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  SUBGOAL_THEN
   `!n x:B. x IN ideal_pow (subring_generated l s)
                   (ideal_generated (subring_generated l s) {t}) n <=>
            ?a. a IN s /\ x = ring_mul l (ring_pow l t n) a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IDEAL_GENERATED_SING_ALT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ideal_generated (subring_generated l s) {t} <=>
          ?a. a IN s /\ x = ring_mul l t a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_GENERATED_SING_ALT; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `bs = subring_generated (l:B ring) s` THEN
  ABBREV_TAC `Q = ideal_generated (bs:B ring) {t}` THEN
  SUBGOAL_THEN `local_ring(bs:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[DVR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:B. x IN s ==> (ring_unit bs x <=> ~(x IN Q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`bs:B ring`; `Q:B->bool`]
      LOCAL_RING_MAXIMAL_IDEAL_NONUNITS) THEN
    REWRITE_TAC[ASSUME `local_ring(bs:B ring)`;
                ASSUME `maximal_ideal (bs:B ring) Q`] THEN
    DISCH_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `Q:B->bool`)) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SMT_TAC[DVR_MAXIMAL_IDEAL_NONZERO; IDEAL_GENERATED_0; RING_UNIT_SUBRING_GENERATED]);;

let DVR_UNIT_FILTRATION_GRADED = prove
 (`!(l:B ring) s t b Q U (v:num->B->bool).
        field l /\ s subring_of l /\ b = subring_generated l s /\ DVR b /\
        t IN s /\ Q = ideal_generated b {t} /\ maximal_ideal b Q /\
        U = {u | ring_unit l u /\ u IN s /\ ring_inv l u IN s} /\
        (!n. v n = {u | u IN U /\
                        ?a. a IN s /\
                            u = ring_add l (ring_1 l)
                                 (ring_mul l (ring_pow l t n) a)})
        ==> (!n a. 1 <= n /\ a IN s
                   ==> ring_div l
                        (ring_sub l (ring_add l (ring_1 l)
                                      (ring_mul l (ring_pow l t n) a))
                                    (ring_1 l))
                        (ring_pow l t n) = a) /\
            (!x. x IN U ==> ring_unit (quotient_ring b Q) (ring_coset b Q x)) /\
            (!x y. x IN U /\ y IN U
                   ==> ring_coset b Q (ring_mul l x y) =
                       ring_mul (quotient_ring b Q) (ring_coset b Q x)
                        (ring_coset b Q y)) /\
            (!y. ring_unit (quotient_ring b Q) y
                 ==> ?x. x IN U /\ ring_coset b Q x = y) /\
            (!x. x IN U
                 ==> (ring_coset b Q x = ring_1(quotient_ring b Q) <=>
                      x IN v 1)) /\
            (!n x. 1 <= n /\ x IN v n
                   ==> ring_coset b Q
                        (ring_div l (ring_sub l x (ring_1 l))
                                    (ring_pow l t n)) IN
                       ring_carrier(quotient_ring b Q)) /\
            (!n x y. 1 <= n /\ x IN v n /\ y IN v n
                     ==> ring_coset b Q
                          (ring_div l (ring_sub l (ring_mul l x y) (ring_1 l))
                                      (ring_pow l t n)) =
                         ring_add (quotient_ring b Q)
                          (ring_coset b Q
                            (ring_div l (ring_sub l x (ring_1 l))
                                        (ring_pow l t n)))
                          (ring_coset b Q
                            (ring_div l (ring_sub l y (ring_1 l))
                                        (ring_pow l t n)))) /\
            (!n y. 1 <= n /\ y IN ring_carrier(quotient_ring b Q)
                   ==> ?x. x IN v n /\
                           ring_coset b Q
                            (ring_div l (ring_sub l x (ring_1 l))
                                        (ring_pow l t n)) = y) /\
            (!n x. 1 <= n /\ x IN v n
                   ==> (ring_coset b Q
                         (ring_div l (ring_sub l x (ring_1 l))
                                     (ring_pow l t n)) =
                        ring_0(quotient_ring b Q) <=>
                        x IN v(SUC n)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `Q:B->bool`)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `b:B ring`)) THEN
  MP_TAC(SPEC_ALL DVR_SUBRING_UNIFORMIZER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    let nz,rest = CONJ_PAIR th in
    ASSUME_TAC nz THEN ASSUME_TAC(CONJUNCT1(CONJUNCT2 rest))) THEN
  SUBGOAL_THEN
   `(!x:B. x IN ideal_generated (subring_generated l s) {t}
           ==> ?a. a IN s /\ x = ring_mul l t a) /\
    (!a:B. a IN s
           ==> ring_mul l t a IN ideal_generated (subring_generated l s) {t})`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_iff(snd(dest_forall(concl th))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_GENERATED_SUBRING_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  SUBGOAL_THEN
   `!x:B. x IN U <=>
          x IN s /\ ~(x IN ideal_generated (subring_generated l s) {t})`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL DVR_SUBRING_UNIFORMIZER) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SMT_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `bs = subring_generated (l:B ring) s` THEN
  ABBREV_TAC `Qs = ideal_generated (bs:B ring) {t}` THEN
  SUBGOAL_THEN
   `(!x:B. x IN U ==> x IN s /\ ~(x IN Qs)) /\
    (!x:B. x IN s /\ ~(x IN Qs) ==> x IN U)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x:B. x IN v n <=>
            x IN U /\
            ?a. a IN s /\
                x = ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) a)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_iff(snd(dest_forall(concl th))) &&
    lhand(snd(dest_forall(concl th))) = `(x:B) IN U`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `U:B->bool`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_eq(snd(dest_forall(concl th))) &&
    lhs(snd(dest_forall(concl th))) = `(v:num->B->bool) n`)) THEN
  SUBGOAL_THEN
   `ring_ideal (bs:B ring) Qs /\ field(quotient_ring bs Qs) /\
    ~(ring_1 l IN Qs) /\
    ring_carrier(quotient_ring bs Qs) = {ring_coset bs Qs x | x IN s} /\
    ring_0(quotient_ring bs Qs) = Qs /\
    ring_1(quotient_ring bs Qs) = ring_coset bs Qs (ring_1 l) /\
    (!x y. x IN s /\ y IN s
           ==> ring_mul (quotient_ring bs Qs) (ring_coset bs Qs x)
                 (ring_coset bs Qs y) = ring_coset bs Qs (ring_mul l x y) /\
               ring_add (quotient_ring bs Qs) (ring_coset bs Qs x)
                 (ring_coset bs Qs y) = ring_coset bs Qs (ring_add l x y)) /\
    (!x y. x IN s /\ y IN s /\ ring_sub l x y IN Qs
           ==> ring_coset bs Qs x = ring_coset bs Qs y) /\
    (!x y. x IN s /\ y IN s /\ ring_coset bs Qs x = ring_coset bs Qs y
           ==> ring_sub l x y IN Qs) /\
    (!x. x IN s ==> (ring_coset bs Qs x = Qs <=> x IN Qs))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_QUOTIENT_RING; QUOTIENT_RING_CARRIER; QUOTIENT_RING_0;
                 QUOTIENT_RING_1; MAXIMAL_IMP_RING_IDEAL] THEN
    ASM_SMT_TAC[QUOTIENT_RING_MUL; QUOTIENT_RING_ADD; RING_COSET_EQ;
      RING_COSET_EQ_IDEAL; MAXIMAL_IMP_PROPER_IDEAL; PROPER_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. 1 <= n
        ==> (!a:B. a IN s
                   ==> ring_div l
                        (ring_sub l
                          (ring_add l (ring_1 l)
                            (ring_mul l (ring_pow l t n) a)) (ring_1 l))
                        (ring_pow l t n) = a) /\
            (!a:B. a IN s ==> ring_mul l (ring_pow l t n) a IN Qs) /\
            ring_mul l (ring_pow l t n) (ring_inv l (ring_pow l t n)) =
            ring_1 l /\
            ring_pow l t n IN ring_carrier l /\
            ring_inv l (ring_pow l t n) IN ring_carrier l`
  (LABEL_TAC "hn") THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul l (ring_pow l t n) (ring_inv l (ring_pow l t n)) =
      ring_1 l:B`
    ASSUME_TAC THENL [ASM_SIMP_TAC[FIELD_MUL_RINV; FIELD_POW_EQ_0]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_INV] THEN CONJ_TAC THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THENL
     [REWRITE_TAC[ring_div] THEN
      UNDISCH_TAC
       `ring_mul l (ring_pow l t n) (ring_inv l (ring_pow l t n)) =
        ring_1 l:B` THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[RING_INV];
      SUBGOAL_THEN `n = SUC(n - 1)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ring_pow] THEN
      SUBGOAL_THEN
       `ring_mul l (ring_mul l t (ring_pow l t (n - 1))) a =
        ring_mul l t (ring_mul l (ring_pow l t (n - 1)) a):B`
      SUBST1_TAC THENL
       [UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(x:B) IN s /\ ~(x IN Qs)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[FIELD_UNIT; IN_ELIM_THM] THEN
    EXISTS_TAC `x:B` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `y:B->bool` THEN ASM_SIMP_TAC[FIELD_UNIT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RING_POW_1] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       `?a:B. a IN s /\ ring_sub l x (ring_1 l) = ring_mul l t a`
      (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ring_sub l x (ring_1 l) = ring_mul l t (a:B)` THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) && is_imp(snd(strip_forall(concl th))) &&
        is_eq(rand(snd(strip_forall(concl th)))) &&
        can (find_term ((=) `ring_coset (bs:B ring) Qs`))
            (rand(snd(strip_forall(concl th)))))) THEN
      SUBGOAL_THEN `ring_sub l x (ring_1 l) = ring_mul l t (a:B)`
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "hn" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    UNDISCH_TAC `(x:B) IN v(n:num)` THEN ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "hn" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    UNDISCH_TAC `(y:B) IN v(n:num)` THEN UNDISCH_TAC `(x:B) IN v(n:num)` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN
     `ring_mul l (x:B) y =
      ring_add l (ring_1 l)
       (ring_mul l (ring_pow l t n)
         (ring_add l (ring_add l a c)
           (ring_mul l (ring_pow l t n) (ring_mul l a c))))`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l
       (ring_add l (ring_add l a c)
         (ring_mul l (ring_pow l t n) (ring_mul l a c))) (ring_add l a c) =
      ring_mul l (ring_pow l t n) (ring_mul l a c):B`
    ASSUME_TAC THENL
     [UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "hn" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    UNDISCH_TAC `(y:B->bool) IN ring_carrier(quotient_ring bs Qs)` THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC
     `ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) a):B` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    CONJ_TAC THENL [ALL_TAC; EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
      rand(snd(dest_forall(concl th))) = `(x:B) IN U`)) THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    UNDISCH_TAC `~(ring_1 l:B IN Qs)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_1 l:B =
      ring_sub l (ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) a))
                 (ring_mul l (ring_pow l t n) a)`
    SUBST1_TAC THENL
     [UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "hn" (MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    UNDISCH_TAC `(x:B) IN v(n:num)` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
    SUBGOAL_THEN
     `ring_div l (ring_sub l x (ring_1 l)) (ring_pow l t n) = (a:B)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ring_coset bs Qs (a:B) = Qs <=> a IN Qs`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ring_pow] THEN EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `?d:B. d IN s /\ a = ring_mul l t d`
      (X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      EXISTS_TAC `d:B` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC
       `ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) a) = (x:B)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      AP_TERM_TAC THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `d:B` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `(a:B) = ring_mul l t d` SUBST1_TAC THENL
       [ALL_TAC; ASM_SIMP_TAC[]] THEN
      UNDISCH_TAC
       `ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) a) = (x:B)` THEN
      UNDISCH_TAC
       `ring_mul l (ring_pow l t n) (ring_inv l (ring_pow l t n)) =
        ring_1 l:B` THEN
      ASM_REWRITE_TAC[] THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[]]]);;

let ADICALLY_COMPLETE_SUBRING_PRINCIPAL = prove
 (`!(l:B ring) s t.
        s subring_of l /\ t IN s /\
        adically_complete (subring_generated l s)
                          (ideal_generated (subring_generated l s) {t})
        ==> (!x. x IN s /\
                 (!n. ?a. a IN s /\ x = ring_mul l (ring_pow l t n) a)
                 ==> x = ring_0 l) /\
            (!z. (!n. z n IN s /\
                      ?a. a IN s /\
                          ring_sub l (z(SUC n)) (z n) =
                          ring_mul l (ring_pow l t n) a)
                 ==> ?y. y IN s /\
                         !n. ?a. a IN s /\
                                 ring_sub l y (z n) =
                                 ring_mul l (ring_pow l t n) a) /\
            (!a. a IN s
                 ==> ring_unit l (ring_add l (ring_1 l) (ring_mul l t a)) /\
                     ring_inv l (ring_add l (ring_1 l) (ring_mul l t a))
                     IN s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_GENERATED_SUBRING_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  ABBREV_TAC `bs = subring_generated (l:B ring) s` THEN
  SUBGOAL_THEN
   `!n x:B. x IN ideal_pow bs (ideal_generated bs {t}) n <=>
            ?a. a IN s /\ x = ring_mul l (ring_pow l t n) a`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDEAL_POW_PRINCIPAL; IDEAL_GENERATED_SING_ALT; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bs:B ring`; `ideal_generated (bs:B ring) {t}`]
    ADICALLY_COMPLETE) THEN
  ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep") (LABEL_TAC "lim")) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "sep" ACCEPT_TAC;
    REWRITE_TAC[FORALL_AND_THM] THEN USE_THEN "lim" ACCEPT_TAC;
    REMOVE_THEN "sep" (K ALL_TAC) THEN
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`bs:B ring`; `ideal_generated (bs:B ring) {t}`]
      ADICALLY_COMPLETE_SUBSET_JACOBSON_RADICAL) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN
    DISCH_THEN(MP_TAC o SPEC `t:B` o REWRITE_RULE[SUBSET]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_IDEAL_GENERATED_SELF];
      ALL_TAC] THEN
    REWRITE_TAC[IN_JACOBSON_RADICAL] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_neg l (a:B)` o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_1 l) (ring_mul l t (ring_neg l a)) =
      ring_add l (ring_1 l) (ring_mul l t a):B`
    SUBST1_TAC THENL
     [UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[ring_unit; RING_RINV_UNIQUE]]);;

let ADICALLY_COMPLETE_SUBRING_UNIT_FILTRATION = prove
 (`!(l:B ring) s t U (v:num->B->bool).
        s subring_of l /\ t IN s /\
        adically_complete (subring_generated l s)
          (ideal_generated (subring_generated l s) {t}) /\
        U = {u | ring_unit l u /\ u IN s /\ ring_inv l u IN s} /\
        (!n. v n = {u | u IN U /\
                        ?a. a IN s /\
                            u = ring_add l (ring_1 l)
                                 (ring_mul l (ring_pow l t n) a)})
        ==> U subgroup_of unit_group l /\ v 0 = U /\
            (!n. v n subgroup_of unit_group l /\ v n SUBSET U) /\
            (!z. (!n. z n IN U /\ ring_div l (z(SUC n)) (z n) IN v n)
                 ==> ?y. y IN U /\ !n. ring_div l y (z n) IN v n) /\
            (!y. y IN U /\ (!n. y IN v n) ==> y = ring_1 l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "U")
     ASSUME_TAC)))) THEN
  MP_TAC(SPEC_ALL ADICALLY_COMPLETE_SUBRING_PRINCIPAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sep")
   (CONJUNCTS_THEN2 (LABEL_TAC "lim") ASSUME_TAC)) THEN
  REMOVE_THEN "sep" (fun sep -> REMOVE_THEN "lim" (fun lim ->
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  SUBGOAL_THEN
   `(!u:B. u IN U
           ==> u IN ring_carrier l /\ u IN s /\ ring_unit l u /\
               ring_inv l u IN s /\
               ring_mul l u (ring_inv l u) = ring_1 l) /\
    (!u:B. ring_unit l u /\ u IN s /\ ring_inv l u IN s ==> u IN U) /\
    ring_1 l IN U /\
    (!x:B. x IN U ==> ring_inv l x IN U) /\
    (!x y:B. x IN U /\ y IN U ==> ring_mul l x y IN U)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_RINV; RING_UNIT_1; RING_INV_1; RING_UNIT_INV;
                 RING_INV_INV; RING_UNIT_MUL; RING_INV_MUL];
    REMOVE_THEN "U" (K ALL_TAC)] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM];
    X_GEN_TAC `u:B` THEN
    ASM_REWRITE_TAC[ring_pow] THEN EQ_TAC THENL [MESON_TAC[]; DISCH_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `ring_sub l (u:B) (ring_1 l)` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `n:num` THEN
    ASM_REWRITE_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      EXISTS_TAC `ring_0 l:B` THEN
      ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO];
      X_GEN_TAC `x:B` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:B`
       (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN
      ASM_SIMP_TAC[] THEN
      EXISTS_TAC `ring_neg l (ring_mul l (a:B) (ring_inv l x))` THEN
      SUBGOAL_THEN
       `ring_mul l (x:B) (ring_inv l x) = ring_1 l /\
        x IN ring_carrier l /\ ring_inv l x IN s /\
        ring_inv l x IN ring_carrier l /\ a IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) a) = (x:B)` THEN
      UNDISCH_TAC `ring_mul l (x:B) (ring_inv l x) = ring_1 l` THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:B`
          (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))
        (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `b:B`
          (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM))))) THEN
      ASM_SIMP_TAC[] THEN
      EXISTS_TAC
       `ring_add l (ring_add l a b)
         (ring_mul l (ring_pow l t n) (ring_mul l a b)):B` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) b) = (y:B)` THEN
      UNDISCH_TAC
       `ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) a) = (x:B)` THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      MESON_TAC[]];
    X_GEN_TAC `z:num->B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!n. (z:num->B) n IN U /\
          ?a. a IN s /\
              ring_mul l (z(SUC n)) (ring_inv l (z n)) =
              ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) a)`
    (LABEL_TAC "zs") THENL
     [REWRITE_TAC[GSYM ring_div] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!n. ring_mul l ((z:num->B) n) (ring_inv l (z n)) = ring_1 l /\
          z n IN s /\ z n IN ring_carrier l /\
          ring_inv l (z n) IN s /\ ring_inv l (z n) IN ring_carrier l`
    (LABEL_TAC "zi") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `z:num->B` lim) THEN ANTS_TAC THENL
     [X_GEN_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "zs" (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC o CONJUNCT2 o
        SPEC `n:num`) THEN
      EXISTS_TAC `ring_mul l (a:B) ((z:num->B) n)` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC
       `ring_mul l ((z:num->B)(SUC n)) (ring_inv l (z n)) =
        ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) a)` THEN
      USE_THEN "zi" (MP_TAC o CONJUNCT1 o SPEC `n:num`) THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "yl"))) THEN
    EXISTS_TAC `y:B` THEN
    SUBGOAL_THEN `(y:B) IN U` ASSUME_TAC THENL
     [USE_THEN "yl" (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC o SPEC `1`) THEN
      SUBGOAL_THEN
       `y = ring_mul l ((z:num->B) 1)
             (ring_add l (ring_1 l)
               (ring_mul l t (ring_mul l c (ring_inv l (z 1))))):B`
      SUBST1_TAC THENL
       [UNDISCH_TAC
         `ring_sub l y ((z:num->B) 1) = ring_mul l (ring_pow l t 1) c` THEN
        USE_THEN "zi" (MP_TAC o CONJUNCT1 o SPEC `1`) THEN
        UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[ring_div]; ALL_TAC] THEN
    USE_THEN "yl" (X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    EXISTS_TAC `ring_mul l (c:B) (ring_inv l ((z:num->B) n))` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ring_div] THEN
    UNDISCH_TAC
     `ring_sub l (y:B) (z n) = ring_mul l (ring_pow l t n) c` THEN
    USE_THEN "zi" (MP_TAC o CONJUNCT1 o SPEC `n:num`) THEN
    UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    MP_TAC(SPEC `ring_sub l (y:B) (ring_1 l)` sep) THEN
    ASM_SIMP_TAC[RING_SUB_EQ_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `n:num` THEN
    UNDISCH_TAC `!n. (y:B) IN (v:num->B->bool) n` THEN
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `a:B` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNITCOH_RING_TAC THEN ASM_SIMP_TAC[]])));;

let DVR_UNIT_FILTRATION = prove
 (`!(l:B ring) s t U (v:num->B->bool).
        field l /\ s subring_of l /\ DVR(subring_generated l s) /\ t IN s /\
        maximal_ideal (subring_generated l s)
          (ideal_generated (subring_generated l s) {t}) /\
        adically_complete (subring_generated l s)
          (ideal_generated (subring_generated l s) {t}) /\
        U = {u | ring_unit l u /\ u IN s /\ ring_inv l u IN s} /\
        (!n. v n = {u | u IN U /\
                        ?a. a IN s /\
                            u = ring_add l (ring_1 l)
                                 (ring_mul l (ring_pow l t n) a)})
        ==> U subgroup_of unit_group l /\ v 0 = U /\
            (!n. v n subgroup_of unit_group l /\ v n SUBSET U) /\
            (!z. (!n. z n IN U /\ ring_div l (z(SUC n)) (z n) IN v n)
                 ==> ?y. y IN U /\ !n. ring_div l y (z n) IN v n) /\
            (!y. y IN U /\ (!n. y IN v n) ==> y = ring_1 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC ADICALLY_COMPLETE_SUBRING_UNIT_FILTRATION THEN
  MAP_EVERY EXISTS_TAC [`s:B->bool`; `t:B`] THEN ASM_REWRITE_TAC[]);;

let FINITE_INDEX_UNIT_CONGRUENCE_SUBGROUP = prove
 (`!(l:B ring) os ou q (v:B->bool).
        os subring_of l /\ q IN os /\
        FINITE(ring_carrier
          (quotient_ring (subring_generated l os)
            (ideal_generated (subring_generated l os) {q}))) /\
        ou = {u | ring_unit l u /\ u IN os /\ ring_inv l u IN os} /\
        v subgroup_of subgroup_generated (unit_group l) ou /\
        (!a. a IN os /\ ring_add l (ring_1 l) (ring_mul l q a) IN ou
             ==> ring_add l (ring_1 l) (ring_mul l q a) IN v)
        ==> FINITE(group_carrier
             (quotient_group (subgroup_generated (unit_group l) ou) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_GENERATED_SUBRING_CLAUSES) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_UNITS_CLOSED o
    CONJ (ASSUME `(os:B->bool) subring_of l`)) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group l) ou) = (ou:B->bool) /\
    group_div(subgroup_generated (unit_group l) ou) = ring_div (l:B ring) /\
    (v:B->bool) normal_subgroup_of subgroup_generated (unit_group l) ou`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; FUN_EQ_THM; group_div; SUBGROUP_GENERATED;
     UNIT_GROUP; ring_div; ABELIAN_GROUP_NORMAL_SUBGROUP; ABELIAN_SUBGROUP_GENERATED;
     ABELIAN_UNIT_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `gu = subgroup_generated (unit_group l) (ou:B->bool)` THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; SIMPLE_IMAGE] THEN
  ABBREV_TAC `bs = subring_generated (l:B ring) os` THEN
  SUBGOAL_THEN
   `ring_ideal (bs:B ring) (ideal_generated bs {q}) /\
    !z:B. z IN ideal_generated bs {q} <=> ?c. c IN os /\ z = ring_mul l q c`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_IDEAL_IDEAL_GENERATED; IDEAL_GENERATED_SING_ALT; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `jq = ideal_generated (bs:B ring) {q}` THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC
   `IMAGE (\c. right_coset gu v (@x:B. x IN ou /\ ring_coset bs jq x = c))
          (ring_carrier(quotient_ring bs jq))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ring_coset bs jq (x:B)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; IN_ELIM_THM] THEN
    EXISTS_TAC `x:B` THEN ASM_SMT_TAC[]] THEN
  ABBREV_TAC
   `y = @x':B. x' IN ou /\ ring_coset bs jq x' = ring_coset bs jq x` THEN
  SUBGOAL_THEN
   `(y:B) IN ou /\ ring_coset bs jq y = ring_coset bs jq x`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(x:B) IN os /\ x IN ring_carrier l /\ (y:B) IN os /\
    y IN ring_carrier l /\ ring_inv l y IN os /\
    ring_inv l y IN ring_carrier l /\ ring_mul l y (ring_inv l y) = ring_1 l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`bs:B ring`; `jq:B->bool`; `y:B`; `x:B`] RING_COSET_EQ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`gu:B group`; `v:B->bool`; `x:B`; `y:B`] RIGHT_COSET_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[ring_div] THEN
  SUBGOAL_THEN
   `ring_mul l x (ring_inv l y) =
    ring_add l (ring_1 l)
     (ring_mul l q (ring_neg l (ring_mul l c (ring_inv l y)))):B`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_sub l y x = ring_mul l q (c:B)` THEN
    UNDISCH_TAC `ring_mul l y (ring_inv l y) = ring_1 l:B` THEN
    UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_1 l)
     (ring_mul l q (ring_neg l (ring_mul l c (ring_inv l y)))) =
    ring_mul l x (ring_inv l y):B`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_sub l y x = ring_mul l q (c:B)` THEN
    UNDISCH_TAC `ring_mul l y (ring_inv l y) = ring_1 l:B` THEN
    UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Unramified extensions. For r a complete DVR with finite residue field and *)
(* characteristic 0, and l a finite Galois extension of K with trivial       *)
(* inertia group at the maximal ideal Q of the integral closure O, the ring  *)
(* O is a complete DVR in which Q is generated by the image of a uniformizer *)
(* t of r (the ramification index is 1, by CARD_DECOMPOSITION_GROUP of       *)
(* ANT/decomposition.ml), the Galois group fixes O, Q and t, and the residue *)
(* map is an isomorphism onto the Galois group of the residue field          *)
(* extension (COMPLETE_DVR_UNRAMIFIED_GALOIS). Conversely, if Q is generated *)
(* by the image of a uniformizer of r, the inertia group is trivial, since   *)
(* CARD_DECOMPOSITION_GROUP gives |I| f = e f with e = 1                     *)
(* (COMPLETE_DVR_UNRAMIFIED_INERTIA). Both rest on the standing facts for a  *)
(* maximal ideal Q of O: O is a complete DVR with finite residue field, the  *)
(* image of t generates Q^e with e f = [l:K], the Galois group maps O into   *)
(* itself and fixes Q and t, and the decomposition group of Q is the whole   *)
(* Galois group (COMPLETE_DVR_GALOIS_INTEGRAL_CLOSURE); the standing facts   *)
(* of l over K alone are in DVR_FRACTION_FIELD_FINITE_EXTENSION. In the      *)
(* unramified case the unit filtration of O is G-stable, its graded pieces   *)
(* are the multiplicative and additive groups of the residue field with the  *)
(* residue Galois action, and Section 3 with                                 *)
(* TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION makes both Tate groups of O^x    *)
(* trivial (GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED, in the form     *)
(* with the inertia group {I}).                                              *)
(* ------------------------------------------------------------------------- *)

let COMPLETE_DVR_GALOIS_INTEGRAL_CLOSURE = prove
 (`!r (l:B ring) h m t s b Q.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        t IN ring_carrier r /\ ideal_generated r {t} = m /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s = {x | integral_element (r,l)
                  (h o ring_fractionate r {a:A | ring_regular r a}) x} /\
        b = subring_generated l s /\ maximal_ideal b Q
        ==> (?ed fd.
               adically_complete b Q /\
               ed = ramification_index (r,b)
                     (h o ring_fractionate r {a | ring_regular r a}) Q /\
               fd = residue_degree (r,b)
                     (h o ring_fractionate r {a | ring_regular r a}) Q /\
               0 < fd /\
               ideal_generated b
                {h(ring_fractionate r {a | ring_regular r a} t)} =
               ideal_pow b Q ed /\
               FINITE(ring_carrier(quotient_ring b Q)) /\
               ed * fd = extension_degree(fraction_ring r,l) h) /\
            s subring_of l /\ ring_carrier b = s /\ DVR b /\
            (!f. f IN group_carrier(galois_group(fraction_ring r,l) h)
                 ==> IMAGE f s SUBSET s /\
                     f(h(ring_fractionate r {a | ring_regular r a} t)) =
                     h(ring_fractionate r {a | ring_regular r a} t)) /\
            (!f. f IN group_carrier(galois_group(fraction_ring r,l) h)
                 ==> IMAGE f Q = Q) /\
            decomposition_group(fraction_ring r,l) h Q =
            galois_group(fraction_ring r,l) h /\
            (!f. f IN group_carrier(galois_group(fraction_ring r,l) h)
                 ==> IMAGE f (ring_carrier b) SUBSET ring_carrier b) /\
            {a | a IN ring_carrier(fraction_ring r) /\
                 h a IN ring_carrier b} =
            IMAGE (ring_fractionate r {a | ring_regular r a})
                  (ring_carrier r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `b:B ring`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `s:B->bool`)) THEN
  ABBREV_TAC
   `j = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN
   `field(fraction_ring(r:A ring)) /\ field(l:B ring) /\
    ring_monomorphism(fraction_ring r,l) (h:(A#A->bool)->B) /\
    ring_homomorphism(fraction_ring r,l) h /\
    integral_domain r /\ integrally_closed r /\ local_ring r /\
    ring_homomorphism(r,fraction_ring r)
      (ring_fractionate r {a:A | ring_regular r a}) /\
    ring_homomorphism(r,l) (j:A->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[finite_extension; field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
      RING_MONOMORPHISM_FRACTIONATE; DVR_IMP_DEDEKIND; dedekind_domain; DVR;
        RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(s:B->bool) subring_of l` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_CLOSURE_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier b = (s:B->bool) /\
    subring_generated l (ring_carrier b) = (b:B ring)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CARRIER_SUBRING_GENERATED_SUBRING];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  SUBGOAL_THEN
   `~(ring_of_num (fraction_ring r)
       (extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)) =
      ring_0(fraction_ring r))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; RING_MONOMORPHISM_FRACTIONATE; RING_CHAR_EQ_0;
     EXTENSION_DEGREE_EQ_0; finite_extension];
    ALL_TAC] THEN
  SUBGOAL_THEN `DVR(b:B ring)` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`;
      `extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
      `g:num->B`; `m:A->bool`] COMPLETE_DVR_INTEGRAL_CLOSURE) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`;
    `extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
    `g:num->B`; `m:A->bool`; `t:A`]
    COMPLETE_DVR_INTEGRAL_CLOSURE_RAMIFICATION_INERTIA) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE
   [ASSUME `(h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a} =
            j`;
    ASSUME `{x | integral_element (r,l) (j:A->B) x} = s`;
    ASSUME `subring_generated l s = (b:B ring)`]) THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:B->bool` (X_CHOOSE_THEN `ed:num`
    (X_CHOOSE_THEN `fd:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `M0:B->bool = Q` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[DVR; local_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->B.
      f IN group_carrier(galois_group(fraction_ring r,l) (h:(A#A->bool)->B))
      ==> IMAGE f s SUBSET s /\
          f(h(ring_fractionate r {a:A | ring_regular r a} t)) =
          h(ring_fractionate r {a | ring_regular r a} t)`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL GALOIS_GROUP_INTEGRAL_ELEMENT) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `t:A`) MP_TAC) THEN
    ASM_REWRITE_TAC[o_THM] THEN SUBST1_TAC(SYM(ASSUME
     `{x | integral_element (r,l) (j:A->B) x} = s`)) THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->B.
      f IN group_carrier(galois_group(fraction_ring r,l) (h:(A#A->bool)->B))
      ==> IMAGE f Q = Q`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`; `l:B ring`;
                   `b:B ring`; `f:B->B`; `Q:B->bool`]
      GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
    ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL; RING_IDEAL_IMP_SUBSET; DVR; local_ring];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `decomposition_group(fraction_ring r,l) (h:(A#A->bool)->B) Q =
    galois_group(fraction_ring r,l) h`
  ASSUME_TAC THENL
   [REWRITE_TAC[decomposition_group] THEN
    SUBGOAL_THEN
     `{f | f IN group_carrier(galois_group(fraction_ring r,l)
                              (h:(A#A->bool)->B)) /\
           IMAGE f Q = Q} =
      group_carrier(galois_group(fraction_ring r,l) h)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{a | a IN ring_carrier(fraction_ring r) /\
         (h:(A#A->bool)->B) a IN ring_carrier b} =
    IMAGE (ring_fractionate r {a:A | ring_regular r a}) (ring_carrier r)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `s:B->bool` &&
      can (find_term (fun t -> is_const t &&
                               fst(dest_const t) = "integral_element"))
          (lhs(concl th)))) THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `a:A#A->bool` THEN EQ_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_ELEMENT_MONOMORPHIC_PREIMAGE; integrally_closed; IN_IMAGE];
      DISCH_THEN(X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(h:(A#A->bool)->B) (ring_fractionate r {a:A | ring_regular r a} x) =
        j x`
      SUBST1_TAC THENL
       [EXPAND_TAC "j" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let COMPLETE_DVR_UNRAMIFIED_GALOIS = prove
 (`!r (l:B ring) h m t s b Q.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        t IN ring_carrier r /\ ideal_generated r {t} = m /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s = {x | integral_element (r,l)
                  (h o ring_fractionate r {a:A | ring_regular r a}) x} /\
        b = subring_generated l s /\ maximal_ideal b Q /\
        group_carrier(inertia_group(fraction_ring r,l) h b Q) = {I}
        ==> s subring_of l /\ DVR b /\ adically_complete b Q /\
            FINITE(ring_carrier(quotient_ring b Q)) /\
            ideal_generated b
             {h(ring_fractionate r {a | ring_regular r a} t)} = Q /\
            (!f. f IN group_carrier(galois_group(fraction_ring r,l) h)
                 ==> IMAGE f s SUBSET s /\ IMAGE f Q = Q /\
                     f(h(ring_fractionate r {a | ring_regular r a} t)) =
                     h(ring_fractionate r {a | ring_regular r a} t)) /\
            field_extension
             (subring_generated (quotient_ring b Q)
               (IMAGE (ring_coset b Q o h)
                 {a | a IN ring_carrier(fraction_ring r) /\
                      h a IN ring_carrier b}),
              quotient_ring b Q) I /\
            group_isomorphism
             (galois_group(fraction_ring r,l) h,
              galois_group
               (subring_generated (quotient_ring b Q)
                 (IMAGE (ring_coset b Q o h)
                   {a | a IN ring_carrier(fraction_ring r) /\
                        h a IN ring_carrier b}),
                quotient_ring b Q) I)
             (\f X. if X IN ring_carrier(quotient_ring b Q)
                    then IMAGE f X else X) /\
            (!f x. f IN group_carrier(galois_group(fraction_ring r,l) h) /\
                   x IN s
                   ==> (if ring_coset b Q x IN ring_carrier(quotient_ring b Q)
                        then IMAGE f (ring_coset b Q x)
                        else ring_coset b Q x) =
                       ring_coset b Q (f x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `b:B ring`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `s:B->bool`)) THEN
  ABBREV_TAC
   `j = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  MP_TAC(SPEC_ALL COMPLETE_DVR_GALOIS_INTEGRAL_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `ed:num` (X_CHOOSE_THEN `fd:num` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ideal_generated b
     {(h:(A#A->bool)->B)(ring_fractionate r {a:A | ring_regular r a} t)} =
    Q`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL; GALOIS_EXTENSION_EQ_CARD;
      CARD_DECOMPOSITION_GROUP; CARD_SING; IMAGE_o; residue_degree; EQ_MULT_RCANCEL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `ed:num` &&
    not(is_numeral(rhs(concl th))))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    can (find_term ((=) `ideal_pow (b:B ring)`)) (rhs(concl th)))) THEN
  SUBGOAL_THEN `ring_ideal (b:B ring) Q` ASSUME_TAC THENL
   [ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`;
                 `l:B ring`; `b:B ring`; `Q:B->bool`]
    DECOMPOSITION_GROUP_RESIDUE_EPIMORPHISM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `decomposition_group(fraction_ring r,l) (h:(A#A->bool)->B) Q =
    galois_group(fraction_ring r,l) h`; GROUP_EPIMORPHISM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`;
                 `l:B ring`; `b:B ring`; `Q:B->bool`]
    DECOMPOSITION_GROUP_RESIDUE_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `decomposition_group(fraction_ring r,l) (h:(A#A->bool)->B) Q =
    galois_group(fraction_ring r,l) h`; ASSUME `group_carrier(inertia_group(fraction_ring r,l)
    (h:(A#A->bool)->B) b Q) = {I}`] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[field_extension; FIELD_QUOTIENT_RING; I_DEF; RING_MONOMORPHISM_INCLUSION;
      FINITE_INTEGRAL_DOMAIN_IMP_FIELD; FINITE_SUBSET; RING_CARRIER_SUBRING_GENERATED_SUBSET;
      INTEGRAL_DOMAIN_SUBRING_GENERATED; FIELD_IMP_INTEGRAL_DOMAIN];
    ASM_SIMP_TAC[GROUP_ISOMORPHISM_GROUP_KERNEL_GROUP_IMAGE; GALOIS_GROUP];
    ASM_SMT_TAC[DECOMPOSITION_GROUP_RESIDUE_AUTOMORPHISM]]);;

let COMPLETE_DVR_UNRAMIFIED_INERTIA = prove
 (`!r (l:B ring) h m t s b Q.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        t IN ring_carrier r /\ ideal_generated r {t} = m /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s = {x | integral_element (r,l)
                  (h o ring_fractionate r {a:A | ring_regular r a}) x} /\
        b = subring_generated l s /\ maximal_ideal b Q /\
        ideal_generated b
         {h(ring_fractionate r {a | ring_regular r a} t)} = Q
        ==> group_carrier(inertia_group(fraction_ring r,l) h b Q) = {I}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `b:B ring`)) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `s:B->bool`)) THEN
  ABBREV_TAC
   `j = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  MP_TAC(SPEC_ALL COMPLETE_DVR_GALOIS_INTEGRAL_CLOSURE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `ed:num` (X_CHOOSE_THEN `fd:num` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ed = 1` ASSUME_TAC THENL
   [ASM_SMT_TAC[DEDEKIND_IDEAL_POW_EQ; DVR_IMP_DEDEKIND; MAXIMAL_IDEAL_0;
     DVR; maximal_ideal; proper_ideal; IDEAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `CARD(group_carrier(galois_group(fraction_ring r,l)
                        (h:(A#A->bool)->B))) =
    extension_degree(fraction_ring(r:A ring),l) h`
  ASSUME_TAC THENL [ASM_SMT_TAC[GALOIS_EXTENSION_EQ_CARD]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:(A#A->bool)->B`; `fraction_ring(r:A ring)`;
                 `l:B ring`; `b:B ring`; `Q:B->bool`]
    CARD_DECOMPOSITION_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `IMAGE (ring_coset b Q o (h:(A#A->bool)->B))
      (IMAGE (ring_fractionate r {a:A | ring_regular r a})
             (ring_carrier r)) =
    IMAGE (ring_coset b Q o j) (ring_carrier r)`
  SUBST1_TAC THENL
   [EXPAND_TAC "j" THEN REWRITE_TAC[IMAGE_o]; ALL_TAC] THEN
  REWRITE_TAC[GSYM residue_degree] THEN
  UNDISCH_TAC `fd = residue_degree (r,b) (j:A->B) Q` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B) = fd`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. fd = c * fd <=> c = 1` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [ARITH_RULE `fd = 1 * fd`] THEN
    REWRITE_TAC[EQ_MULT_RCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `group_carrier(inertia_group(fraction_ring r,l) (h:(A#A->bool)->B) b Q) =
    {f | f IN group_carrier(galois_group(fraction_ring r,l) h) /\
         IMAGE f Q = Q /\
         !x. x IN ring_carrier b ==> ring_sub l (f x) x IN Q}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INERTIA_GROUP; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[CARD_SING] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; FINITE_GALOIS_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SING_SUBSET; IN_ELIM_THM; IMAGE_I; I_THM] THEN
  ASM_SMT_TAC[GROUP_ID; GALOIS_GROUP; subring_of; RING_SUB_REFL; SUBRING_GENERATED;
    IN_RING_IDEAL_0; MAXIMAL_IMP_RING_IDEAL]);;

let DVR_FRACTION_FIELD_FINITE_EXTENSION = prove
 (`!(r:A ring) (l:B ring) h.
        DVR r /\ finite_extension(fraction_ring r,l) h
        ==> field l /\ ring_homomorphism(fraction_ring r,l) h /\
            field_extension(fraction_ring r,l) h /\
            ring_homomorphism(r,l)
             (h o ring_fractionate r {a | ring_regular r a}) /\
            PID r /\ integral_domain r /\
            FINITE(group_carrier(galois_group(fraction_ring r,l) h))`,
  ASM_SMT_TAC[finite_extension; field_extension; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    FINITE_GALOIS_GROUP; RING_HOMOMORPHISM_COMPOSE; RING_MONOMORPHISM_FRACTIONATE; DVR;
    PID_IMP_INTEGRAL_DOMAIN]);;

let GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED = prove
 (`!r (l:B ring) h m s Q.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s IN group_carrier(galois_group(fraction_ring r,l) h) /\
        subgroup_generated (galois_group(fraction_ring r,l) h) {s} =
        galois_group(fraction_ring r,l) h /\
        maximal_ideal
         (subring_generated l
           {x | integral_element (r,l)
                 (h o ring_fractionate r {a:A | ring_regular r a}) x}) Q /\
        group_carrier
         (inertia_group(fraction_ring r,l) h
           (subring_generated l
             {x | integral_element (r,l)
                   (h o ring_fractionate r {a | ring_regular r a}) x}) Q) =
        {I}
        ==> trivial_group
             (FST(group_tate_cohomology_0 (galois_group(fraction_ring r,l) h)
                   (subgroup_generated (unit_group l)
                     {u | ring_unit l u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a}) u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a})
                           (ring_inv l u)},
                    \n x. group_zpow
                           (subgroup_generated (unit_group l)
                             {u | ring_unit l u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a}) u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a})
                                   (ring_inv l u)}) x n)
                   (\f x. f x))) /\
            trivial_group
             (FST(group_tate_cohomology_minus1
                   (galois_group(fraction_ring r,l) h)
                   (subgroup_generated (unit_group l)
                     {u | ring_unit l u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a}) u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a})
                           (ring_inv l u)},
                    \n x. group_zpow
                           (subgroup_generated (unit_group l)
                             {u | ring_unit l u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a}) u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a})
                                   (ring_inv l u)}) x n)
                   (\f x. f x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID; principal_ideal; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_SUBMODULE_INTEGRAL_UNITS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT2(REWRITE_RULE[group_submodule] th))) THEN
  ABBREV_TAC
   `os = {x | integral_element (r,l)
               ((h:(A#A->bool)->B) o
                ring_fractionate r {a:A | ring_regular r a}) x}` THEN
  SUBGOAL_THEN
   `{u | ring_unit l u /\
         integral_element (r,l)
          ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})
          u /\
         integral_element (r,l)
          (h o ring_fractionate r {a | ring_regular r a}) (ring_inv l u)} =
    {u | ring_unit l u /\ u IN os /\ ring_inv l u IN os}`
  ASSUME_TAC THENL
   [EXPAND_TAC "os" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
    ASSUME_TAC th) THEN
  ABBREV_TAC `bs = subring_generated (l:B ring) os` THEN
  MP_TAC(ISPECL [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `m:A->bool`;
                 `t:A`; `os:B->bool`; `bs:B ring`; `Q:B->bool`]
    COMPLETE_DVR_UNRAMIFIED_GALOIS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `tu = (h:(A#A->bool)->B)
          (ring_fractionate r {a:A | ring_regular r a} t)` THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL DVR_FRACTION_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(tu:B) IN os` ASSUME_TAC THENL
   [EXPAND_TAC "os" THEN EXPAND_TAC "tu" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `(h:(A#A->bool)->B) (ring_fractionate r {a:A | ring_regular r a} t) =
      (h o ring_fractionate r {a | ring_regular r a}) t`
    SUBST1_TAC THENL [REWRITE_TAC[o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `ou = {u | ring_unit l u /\ (u:B) IN os /\ ring_inv l u IN os}` THEN
  ABBREV_TAC
   `uf = \n. {u:B | u IN ou /\
                    ?a. a IN os /\
                        u = ring_add l (ring_1 l)
                             (ring_mul l (ring_pow l tu n) a)}` THEN
  SUBGOAL_THEN
   `!n. uf n = {u:B | u IN ou /\
                      ?a. a IN os /\
                          u = ring_add l (ring_1 l)
                               (ring_mul l (ring_pow l tu n) a)}`
  ASSUME_TAC THENL [EXPAND_TAC "uf" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `os:B->bool`; `tu:B`; `ou:B->bool`;
                 `uf:num->B->bool`] DVR_UNIT_FILTRATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (fun comp ->
  MP_TAC(ISPECL [`l:B ring`; `os:B->bool`; `tu:B`; `bs:B ring`; `Q:B->bool`;
                 `ou:B->bool`; `uf:num->B->bool`]
    DVR_UNIT_FILTRATION_GRADED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `kq = quotient_ring (bs:B ring) Q` THEN
  ABBREV_TAC
   `f0 = subring_generated (kq:(B->bool)ring)
          (IMAGE (ring_coset bs Q o (h:(A#A->bool)->B))
            {a | a IN ring_carrier(fraction_ring r) /\
                 h a IN ring_carrier bs})` THEN
  SUBGOAL_THEN
   `group_module integer_ring
     (galois_group(fraction_ring r,l) (h:(A#A->bool)->B))
     (subgroup_generated (unit_group l) ou,
      \n x. group_zpow (unit_group l) x n)
     (\f x:B. f x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `galois_group(fraction_ring r,l) (h:(A#A->bool)->B)`;
      `(unit_group l,\n x. group_zpow (unit_group l) x n):
       B group#(int->B->B)`;
      `\f x. (f:B->B) x`; `ou:B->bool`] (PURE_REWRITE_RULE[module_on; group_div] GROUP_SUBMODULE_IMP_GROUP_MODULE)) THEN
    ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FST; SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group l) ou) = (ou:B->bool) /\
    group_mul (subgroup_generated (unit_group l) ou) = ring_mul l /\
    group_div (subgroup_generated (unit_group l) ou) = ring_div l /\
    group_id (subgroup_generated (unit_group l) ou) = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP];
      REWRITE_TAC[FUN_EQ_THM; group_div; SUBGROUP_GENERATED; UNIT_GROUP;
                  ring_div]];
    ALL_TAC] THEN
  ASSUME_TAC(CONJUNCT1(ISPECL
   [`fraction_ring(r:A ring)`; `l:B ring`; `h:(A#A->bool)->B`]
   GALOIS_GROUP_RING_HOMOMORPHISM_CLAUSES)) THEN
  SUBGOAL_THEN
   `!x:B. x IN os ==> x IN ring_carrier l`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(os:B->bool) subring_of l` THEN
    SIMP_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k f x. f IN group_carrier(galois_group(fraction_ring r,l)
                                 (h:(A#A->bool)->B)) /\
            x IN (uf:num->B->bool) k
            ==> ?a. a IN os /\
                    x = ring_add l (ring_1 l)
                         (ring_mul l (ring_pow l tu k) a) /\
                    f x = ring_add l (ring_1 l)
                           (ring_mul l (ring_pow l tu k) (f a)) /\
                    f a IN os /\ f x IN uf k`
  (LABEL_TAC "kf") THENL
   [REPEAT GEN_TAC THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC))) THEN
    SUBGOAL_THEN
     `ring_homomorphism(l,l) (f:B->B) /\ f a IN os /\ f tu = tu /\ f x IN ou`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[] THEN MATCH_MP_TAC(SET_RULE
       `IMAGE f s SUBSET s /\ x IN s ==> (f:B->B) x IN s`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_1;
      RING_HOMOMORPHISM_POW; RING_1; RING_MUL; RING_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier(galois_group(fraction_ring r,l)
                               (h:(A#A->bool)->B)) /\
          z IN ring_carrier kq
          ==> IMAGE (g:B->B) z IN ring_carrier kq /\
              (~(z = ring_0 kq) ==> ~(IMAGE g z = ring_0 kq))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\X. if X IN ring_carrier kq then IMAGE (g:B->B) X else X) IN
      group_carrier(galois_group(f0,kq) I)`
    MP_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [GROUP_ISOMORPHISM] o
          check (can (find_term ((=) `group_isomorphism:
            ((B->B)group#((B->bool)->(B->bool))group)->
            ((B->B)->((B->bool)->(B->bool)))->bool`)) o concl)) THEN
      ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    REWRITE_TAC[IN_GALOIS_GROUP; ring_automorphism] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `z:B->bool` o
        MATCH_MP PERMUTES_IN_IMAGE) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM) THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP RING_HOMOMORPHISM_0) THEN
    UNDISCH_TAC
     `(\X. if X IN ring_carrier kq then IMAGE (g:B->B) X else X)
      permutes ring_carrier kq` THEN
    REWRITE_TAC[permutes] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    DISCH_THEN(MP_TAC o SPEC `ring_0 kq:B->bool`) THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN STRIP_TAC THEN
    ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN ou ==> x IN os /\ ring_inv l x IN os /\ ring_unit l x`
  ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME
     `{u | ring_unit l u /\ (u:B) IN os /\ ring_inv l u IN os} = ou`)) THEN
    SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `field(kq:(B->bool)ring)` ASSUME_TAC THENL
   [UNDISCH_TAC `field_extension(f0,kq) (I:(B->bool)->(B->bool))` THEN
    SIMP_TAC[field_extension];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`galois_group(fraction_ring r,l) (h:(A#A->bool)->B)`;
    `f0:(B->bool)ring`; `kq:(B->bool)ring`; `I:(B->bool)->(B->bool)`;
    `\f X. if X IN ring_carrier kq then IMAGE (f:B->B) X else X`; `s:B->B`]
   FINITE_FIELD_CYCLIC_GALOIS_TATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ftr") (CONJUNCTS_THEN2
   (LABEL_TAC "fadd") (CONJUNCTS_THEN2 (LABEL_TAC "fnm")
     (LABEL_TAC "fmul"))) o SIMP_RULE[]) THEN
  SUBGOAL_THEN
   `!n f x. 1 <= n /\
            f IN group_carrier(galois_group(fraction_ring r,l)
                                 (h:(A#A->bool)->B)) /\
            x IN (uf:num->B->bool) n
            ==> ring_coset bs Q
                 (ring_div l (ring_sub l ((f:B->B) x) (ring_1 l))
                             (ring_pow l tu n)) =
                (if ring_coset bs Q
                     (ring_div l (ring_sub l x (ring_1 l)) (ring_pow l tu n))
                    IN ring_carrier kq
                 then IMAGE f
                       (ring_coset bs Q
                         (ring_div l (ring_sub l x (ring_1 l))
                                     (ring_pow l tu n)))
                 else ring_coset bs Q
                       (ring_div l (ring_sub l x (ring_1 l))
                                   (ring_pow l tu n)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "kf" (MP_TAC o SPECL [`n:num`; `f:B->B`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "xeq") (CONJUNCTS_THEN2 SUBST1_TAC
       STRIP_ASSUME_TAC)))) THEN
    REMOVE_THEN "xeq" SUBST1_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_eq(snd(dest_forall(concl th))) &&
    lhs(snd(dest_forall(concl th))) = `(uf:num->B->bool) n`)) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `galois_group(fraction_ring r,l) (h:(A#A->bool)->B)`;
    `(subgroup_generated (unit_group l) ou,
      \n x. group_zpow (unit_group l) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`; `s:B->B`; `uf:num->B->bool`;
    `\k. if k = 0 then unit_group kq
         else ring_additive_group(kq:(B->bool)ring)`;
    `\k:num f X. if X IN ring_carrier kq then IMAGE (f:B->B) X else X`;
    `\k (x:B). if k = 0 then ring_coset (bs:B ring) Q x
               else ring_coset bs Q
                     (ring_div l (ring_sub l x (ring_1 l))
                                 (ring_pow l (tu:B) k))`]
   TATE_FILTRATION_STEPS_FROM_QUOTIENTS) THEN
  REWRITE_TAC[FST; ASSUME
   `group_carrier(subgroup_generated (unit_group l) ou) = (ou:B->bool)`;
   ASSUME `group_mul (subgroup_generated (unit_group (l:B ring)) ou) =
           ring_mul l`;
   ASSUME `group_div (subgroup_generated (unit_group (l:B ring)) ou) =
           ring_div l`;
   ASSUME `group_id (subgroup_generated (unit_group (l:B ring)) ou) =
           ring_1 l`] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `k:num` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
        REPEAT STRIP_TAC THEN
        USE_THEN "kf" (MP_TAC o SPECL [`k:num`; `g:B->B`; `x:B`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]];
      X_GEN_TAC `k:num` THEN ASM_CASES_TAC `k = 0` THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; ABELIAN_UNIT_GROUP; ONE];
        SUBGOAL_THEN `1 <= k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; ABELIAN_RING_ADDITIVE_GROUP] THEN
        REPEAT CONJ_TAC THENL
         [ASM_SIMP_TAC[];
          REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[];
          ASM_SIMP_TAC[];
          ASM_SIMP_TAC[];
          REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[]]];
      X_GEN_TAC `k:num` THEN ASM_CASES_TAC `k = 0` THEN
      ASM_REWRITE_TAC[UNIT_GROUP; RING_ADDITIVE_GROUP; IN_ELIM_THM] THENL
       [X_GEN_TAC `y:B->bool` THEN ASM_SIMP_TAC[FIELD_UNIT] THEN STRIP_TAC THEN
        USE_THEN "fnm" (MP_TAC o SPEC `y:B->bool`) THEN
        ASM_SMT_TAC[UNIT_GROUP_SUM; FIELD_UNIT];
        ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP]];
      X_GEN_TAC `k:num` THEN ASM_CASES_TAC `k = 0` THEN
      ASM_REWRITE_TAC[UNIT_GROUP; RING_ADDITIVE_GROUP; IN_ELIM_THM;
                      group_div] THENL
       [ASM_SMT_TAC[FIELD_UNIT; UNIT_GROUP_SUM; ring_div];
        ASM_SMT_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; ring_sub]]];
    STRIP_TAC] THEN
  MATCH_MP_TAC TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION THEN
  MAP_EVERY EXISTS_TAC [`integer_ring`; `s:B->B`; `uf:num->B->bool`] THEN
  ASM_REWRITE_TAC[FST; ASSUME `group_carrier(subgroup_generated (unit_group l) ou) = (ou:B->bool)`;
    ASSUME `group_div (subgroup_generated (unit_group (l:B ring)) ou) = ring_div l`;
    ASSUME `group_id (subgroup_generated (unit_group (l:B ring)) ou) = ring_1 l`; comp] THEN
  X_GEN_TAC `k:num` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ];
    REPEAT STRIP_TAC THEN
    USE_THEN "kf" (MP_TAC o SPECL [`k:num`; `g:B->B`; `x:B`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]])))));;

(* ------------------------------------------------------------------------- *)
(* Integral units of cyclic extensions. Let G be the Galois group of l over  *)
(* k, finite with generator s. For a lattice with a normal basis, given by   *)
(* coefficient sets cf j and levels lv j = {sum_f f(y f) | y f IN cf j for   *)
(* all f} with unique coefficients, the conditions of                        *)
(* TRIVIAL_GROUP_TATE_COHOMOLOGY_CYCLIC hold on the steps lv j / lv(SUC j),  *)
(* which are induced modules: s-fixed elements of lv j are traces of         *)
(* elements of lv j, and elements of lv j with trace in lv(SUC j) are s z -  *)
(* z modulo lv(SUC j) (GALOIS_LATTICE_TATE_STEPS). For q in a subring O      *)
(* fixed by G and such a lattice lat with q^n O SUBSET lat SUBSET O, the     *)
(* levels lv j = q^(j+n+1) lat satisfy lv i lv j O SUBSET lv(i+j+1)          *)
(* (GALOIS_LATTICE_LEVELS). Then the sets V j = {u IN O^x | u - 1 IN lv j}   *)
(* are G-stable subgroups with the multiplicative step conditions, since     *)
(* prod(1 + c f) - 1 - sum c f IN lv(SUC j) for c f IN lv j                  *)
(* (GALOIS_LATTICE_UNIT_STEPS), and a filtration of this kind with V j       *)
(* SUBSET 1 + q^j O and 1 + q^n O SUBSET V 0 has trivial Tate cohomology on  *)
(* V 0 when O is complete for (q), by the coarse filtration of V 0 by the    *)
(* sets 1 + q^k O, which ADICALLY_COMPLETE_SUBRING_UNIT_FILTRATION makes     *)
(* complete and separated (GALOIS_UNIT_FILTRATION_TATE_TRIVIAL). For r a     *)
(* complete DVR with finite residue field and ring_char r = 0, and l a       *)
(* finite Galois extension of K with cyclic G, the lattice of                *)
(* DVR_INTEGRAL_CLOSURE_NORMAL_BASIS_LATTICE gives a G-submodule V 0 of O^x  *)
(* of finite index with both Tate groups trivial                             *)
(* (GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_FINITE_INDEX, with                  *)
(* DVR_INTEGRAL_CLOSURE_NORMAL_BASIS_LATTICE for the lattice).               *)
(* ------------------------------------------------------------------------- *)

let GALOIS_LATTICE_TATE_STEPS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s (cf:num->B->bool) (lv:num->B->bool).
        FINITE(group_carrier(galois_group(k,l) h)) /\
        s IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {s} = galois_group(k,l) h /\
        (!j. cf j SUBSET ring_carrier l /\ ring_0 l IN cf j /\
             (!x y. x IN cf j /\ y IN cf j ==> ring_add l x y IN cf j) /\
             cf(SUC j) SUBSET cf j) /\
        (!j y. (!f. f IN group_carrier(galois_group(k,l) h) ==> y f IN cf j)
               ==> ring_sum l (group_carrier(galois_group(k,l) h))
                    (\f. f(y f)) IN lv j) /\
        (!j x. x IN lv j
               ==> ?y. (!f. f IN group_carrier(galois_group(k,l) h)
                            ==> y f IN cf j) /\
                       ring_sum l (group_carrier(galois_group(k,l) h))
                        (\f. f(y f)) = x) /\
        (!y y'. (!f. f IN group_carrier(galois_group(k,l) h)
                     ==> y f IN cf 0 /\ y' f IN cf 0) /\
                ring_sum l (group_carrier(galois_group(k,l) h)) (\f. f(y f)) =
                ring_sum l (group_carrier(galois_group(k,l) h)) (\f. f(y' f))
                ==> !f. f IN group_carrier(galois_group(k,l) h)
                        ==> y f = y' f)
        ==> (!j x. x IN lv j /\ s x = x
                   ==> ?c. c IN lv j /\
                           ring_sum l (group_carrier(galois_group(k,l) h))
                            (\f. f c) = x) /\
            (!j x. x IN lv j /\
                   ring_sum l (group_carrier(galois_group(k,l) h)) (\f. f x)
                   IN lv(SUC j)
                   ==> ?z. z IN lv j /\
                           ring_sub l x (ring_sub l (s z) z) IN lv(SUC j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!f:B->B. f IN group_carrier(galois_group(k:A ring,l:B ring) (h:A->B))
              ==> ring_homomorphism(l,l) f) /\
    (!f g x:B. group_mul(galois_group(k,l) h) f g x = f(g x)) /\
    (!x:B. group_id(galois_group(k,l) h) x = x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GALOIS_GROUP; IN_ELIM_THM; ring_automorphism; o_THM; I_THM;
      RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ABBREV_TAC `gg = galois_group(k:A ring,l:B ring) (h:A->B)` THEN
  UNDISCH_THEN
   `!y y'. (!f. f IN group_carrier (gg:(B->B)group)
                ==> y f IN (cf:num->B->bool) 0 /\ y' f IN cf 0) /\
           ring_sum (l:B ring) (group_carrier gg) (\f. f(y f)) =
           ring_sum l (group_carrier gg) (\f. f(y' f))
           ==> !f. f IN group_carrier gg ==> y f = y' f`
   (fun uniq ->
  SUBGOAL_THEN
   `(!f x:B. f IN group_carrier gg /\ x IN ring_carrier l
             ==> f x IN ring_carrier l) /\
    (!f. f IN group_carrier gg ==> f(ring_0 l) = ring_0 l) /\
    (!f x y:B. f IN group_carrier gg /\ x IN ring_carrier l /\
               y IN ring_carrier l
               ==> f(ring_add l x y) = ring_add l (f x) (f y)) /\
    (!f x y:B. f IN group_carrier gg /\ x IN ring_carrier l /\
               y IN ring_carrier l
               ==> f(ring_sub l x y) = ring_sub l (f x) (f y))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL GALOIS_GROUP_RING_HOMOMORPHISM_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!j x:B. x IN (cf:num->B->bool) j ==> x IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f (y:(B->B)->B).
        f IN group_carrier gg /\
        (!g. g IN group_carrier gg ==> y g IN ring_carrier l)
        ==> f(ring_sum l (group_carrier gg) y) =
            ring_sum l (group_carrier gg) (\g. f(y g))`
  (LABEL_TAC "hs") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(l:B ring,l) f` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o ISPECL
      [`y:(B->B)->B`; `group_carrier gg:(B->B)->bool`] o
      MATCH_MP RING_HOMOMORPHISM_SUM) THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (cf:num->B->bool) j SUBSET cf 0` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUBSET_REFL] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:B->B. g IN group_carrier gg ==> ?i. g = group_pow gg s i`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`gg:(B->B)group`; `s:B->B`]
      FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_id gg IN group_carrier(gg:(B->B)group)` ASSUME_TAC
  THENL [REWRITE_TAC[GROUP_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j f c. f IN group_carrier gg /\ c IN (cf:num->B->bool) j
            ==> (f:B->B) c IN (lv:num->B->bool) j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(f:B->B) c =
      ring_sum l (group_carrier gg)
       (\g:B->B. g(if g = f then c else ring_0 l))`
    SUBST1_TAC THENL
     [TRANS_TAC EQ_TRANS
       `ring_sum l (group_carrier gg)
         (\g:B->B. if g = f then f c else ring_0 l)` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_SUM_DELTA];
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:B->B` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_SIMP_TAC[]];
      FIRST_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j c. c IN (cf:num->B->bool) j ==> c IN (lv:num->B->bool) j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `group_id gg:B->B`; `c:B`]) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j x:B. x IN (lv:num->B->bool) j ==> x IN ring_carrier l`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `x:B`] o check (fun th ->
      is_forall(concl th) && is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `yz:(B->B)->B` (SUBST1_TAC o SYM o CONJUNCT2)) THEN
    REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_0 l IN (lv:num->B->bool) j /\
        (!x y. x IN lv j /\ y IN lv j ==> ring_add l x y IN lv j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `x:B`] o check (fun th ->
      is_forall(concl th) && is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ya:(B->B)->B` STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `y:B`] o check (fun th ->
      is_forall(concl th) && is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `yb:(B->B)->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!f. f IN group_carrier gg
          ==> (ya:(B->B)->B) f IN ring_carrier l /\
              (yb:(B->B)->B) f IN ring_carrier l`
    ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_add l x y =
      ring_sum l (group_carrier gg)
       (\f:B->B. f(ring_add l (ya f) (yb f)))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_SUM_ADD; RING_SUM_EQ];
      FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
        is_forall(concl th) &&
        can (find_term (fun t -> is_const t &&
                                 fst(dest_const t) = "ring_sum"))
            (concl th))) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `x:B`] o check (fun th ->
      is_forall(concl th) && is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `ya:(B->B)->B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!f:B->B. f IN group_carrier gg
              ==> (ya:(B->B)->B)(group_mul gg s f) = ya f`
    ASSUME_TAC THENL
     [MP_TAC(SPECL
        [`\g:B->B. (ya:(B->B)->B)(group_mul gg (group_inv gg s) g)`;
         `ya:(B->B)->B`] uniq) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[] THEN CONJ_TAC THENL
         [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
          SUBGOAL_THEN `(cf:num->B->bool) j SUBSET cf 0` MP_TAC THENL
           [ASM_REWRITE_TAC[]; REWRITE_TAC[SUBSET]] THEN
          DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN
          ASM_SIMP_TAC[GROUP_MUL; GROUP_INV];
          ALL_TAC] THEN
        TRANS_TAC EQ_TRANS
         `ring_sum l (group_carrier gg) (\f:B->B. (s:B->B)(f(ya f)))` THEN
        CONJ_TAC THENL
         [MP_TAC(ISPECL [`gg:(B->B)group`; `l:B ring`;
            `\g:B->B. g((ya:(B->B)->B)(group_mul gg (group_inv gg s) g))`;
            `s:B->B`] RING_SUM_GROUP_TRANSLATION) THEN
          ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
          MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN
          DISCH_TAC THEN ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_INV; GROUP_MUL_LID];
          ALL_TAC] THEN
        ASM_SMT_TAC[];
        DISCH_TAC THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
        SUBGOAL_THEN
         `group_mul gg (group_inv gg s) (group_mul gg s f) = (f:B->B)`
        ASSUME_TAC THENL
         [ASM_SIMP_TAC[GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_INV;
                       GROUP_MUL_LID];
          ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `group_mul gg s f:B->B` o check (fun th ->
          is_forall(concl th) &&
          can (find_term ((=) `group_inv (gg:(B->B)group) s`)) (concl th))) THEN
        ASM_SIMP_TAC[GROUP_MUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. (ya:(B->B)->B)(group_pow gg s i) = ya(group_id gg)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_SIMP_TAC[group_pow; GROUP_POW];
      ALL_TAC] THEN
    EXISTS_TAC `(ya:(B->B)->B)(group_id gg)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `x:B` &&
      can (find_term ((=) `ya:(B->B)->B`)) (lhs(concl th)))) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `group_pow (gg:(B->B)group) s`)) (concl th) &&
      is_exists(rand(snd(dest_forall(concl th)))))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST1_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `x:B`] o check (fun th ->
    is_forall(concl th) && is_exists(rand(snd(strip_forall(concl th)))))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ya:(B->B)->B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!f. f IN group_carrier gg ==> (ya:(B->B)->B) f IN ring_carrier l`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `yt = ring_sum l (group_carrier gg) (ya:(B->B)->B)` THEN
  SUBGOAL_THEN `(yt:B) IN (cf:num->B->bool) j /\ yt IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "yt" THEN REWRITE_TAC[RING_SUM] THEN
    MP_TAC(ISPECL [`l:B ring`; `\z:B. z IN cf(j:num)`; `ya:(B->B)->B`;
                   `group_carrier gg:(B->B)->bool`] RING_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l (group_carrier gg) (\f:B->B. f x) =
    ring_sum l (group_carrier gg) (\f:B->B. f yt)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `x:B`)) THEN
    EXPAND_TAC "yt" THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l (group_carrier gg)
       (\g:B->B. ring_sum l (group_carrier gg) (\f:B->B. g(f(ya f))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN USE_THEN "hs" (MP_TAC o ISPECL
       [`g:B->B`; `\f:B->B. f((ya:(B->B)->B) f)`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l (group_carrier gg)
       (\f:B->B. ring_sum l (group_carrier gg) (\g:B->B. g(f(ya f))))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`l:B ring`; `\(g:B->B) (f:B->B). g(f((ya:(B->B)->B) f))`;
        `group_carrier gg:(B->B)->bool`; `group_carrier gg:(B->B)->bool`]
       RING_SUM_SWAP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l (group_carrier gg)
       (\f:B->B. ring_sum l (group_carrier gg) (\g:B->B. g(ya f)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`gg:(B->B)group`; `l:B ring`;
                     `\g:B->B. g((ya:(B->B)->B) f)`; `f:B->B`]
        RING_SUM_GROUP_TRANSLATION) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT2);
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum l (group_carrier gg)
       (\g:B->B. ring_sum l (group_carrier gg) (\f:B->B. g(ya f)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`l:B ring`; `\f g:B->B. g((ya:(B->B)->B) f)`;
        `group_carrier gg:(B->B)->bool`; `group_carrier gg:(B->B)->bool`]
       RING_SUM_SWAP) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `g:B->B` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN USE_THEN "hs" (MP_TAC o ISPECL
     [`g:B->B`; `ya:(B->B)->B`]) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(yt:B) IN cf(SUC j)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL
     [`SUC j`; `ring_sum l (group_carrier gg) (\f:B->B. f yt)`] o
     check (fun th -> is_forall(concl th) &&
                      is_exists(rand(snd(strip_forall(concl th)))))) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `yb:(B->B)->B` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`\f:B->B. (yt:B)`; `yb:(B->B)->B`] uniq) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_MESON_TAC[SUBSET]; ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPEC `group_id gg:B->B`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i c. c IN (cf:num->B->bool) j
          ==> ?z. z IN (lv:num->B->bool) j /\
                  ring_sub l (group_pow gg s i c) c = ring_sub l (s z) z`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(c:B) IN ring_carrier l` ASSUME_TAC THENL
      [ASM_SMT_TAC[]; ALL_TAC]) THENL
     [EXISTS_TAC `ring_0 l:B` THEN ASM_SIMP_TAC[group_pow; RING_SUB_REFL];
      FIRST_X_ASSUM(MP_TAC o SPEC `c:B` o check (fun th ->
        is_forall(concl th) &&
        can (find_term ((=) `group_pow (gg:(B->B)group) s i`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ring_add l (group_pow gg s i (c:B)) (z:B)` THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[GROUP_POW]; ALL_TAC] THEN
      ASM_SIMP_TAC[group_pow; GROUP_POW] THEN
      UNDISCH_TAC
       `ring_sub l (group_pow gg s i c) (c:B) = ring_sub l (s z) z` THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[GROUP_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f c. f IN group_carrier gg /\ c IN (cf:num->B->bool) j
          ==> ?z. z IN (lv:num->B->bool) j /\
                  ring_sub l (f c) c = ring_sub l (s z) z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?i. (f:B->B) = group_pow gg s i`
     (X_CHOOSE_THEN `i:num` SUBST1_TAC)
    THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?z. z IN (lv:num->B->bool) j /\ ring_sub l x yt = ring_sub l (s z) z`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ring_sub l x yt =
      ring_sum l (group_carrier gg)
       (\f:B->B. ring_sub l (f(ya f)) (ya f))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_SUB];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:B ring`;
      `\v:B. ?z. z IN (lv:num->B->bool) j /\ v = ring_sub l ((s:B->B) z) z`;
      `\f:B->B. ring_sub l (f((ya:(B->B)->B) f)) (ya f)`;
      `group_carrier gg:(B->B)->bool`] RING_SUM_CLOSED) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `ring_0 l:B` THEN
      ASM_SIMP_TAC[RING_SUB_REFL];
      MAP_EVERY X_GEN_TAC [`a:B`; `b:B`] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 (X_CHOOSE_THEN `za:B` STRIP_ASSUME_TAC)
                         (X_CHOOSE_THEN `zb:B` STRIP_ASSUME_TAC)))) THEN
      EXISTS_TAC `ring_add l za zb:B` THEN
      SUBGOAL_THEN
       `(za:B) IN ring_carrier l /\ (zb:B) IN ring_carrier l /\
        (s:B->B) za IN ring_carrier l /\ (s:B->B) zb IN ring_carrier l`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      UNITCOH_RING_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`f:B->B`; `(ya:(B->B)->B) f`]) THEN
      ASM_SIMP_TAC[] THEN MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `ring_sub l ((s:B->B) z) z`)) THEN
  SUBGOAL_THEN `ring_sub l x (ring_sub l x yt) = (yt:B)` SUBST1_TAC THENL
   [UNITCOH_RING_TAC THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]));;

let GALOIS_LATTICE_LEVELS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s os q lat0 (lat:B->bool) n.
        os subring_of l /\ q IN os /\
        FINITE(group_carrier(galois_group(k,l) h)) /\
        s IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {s} = galois_group(k,l) h /\
        (!f. f IN group_carrier(galois_group(k,l) h) ==> f q = q) /\
        lat0 SUBSET ring_carrier l /\ ring_0 l IN lat0 /\
        (!x y. x IN lat0 /\ y IN lat0 ==> ring_add l x y IN lat0) /\
        (!x. x IN lat0 ==> ring_mul l q x IN lat0) /\
        lat SUBSET os /\ ring_0 l IN lat /\
        (!x y. x IN lat /\ y IN lat ==> ring_add l x y IN lat) /\
        (!x. x IN lat ==> ring_neg l x IN lat) /\
        (!x. x IN lat ==> ring_mul l q x IN lat) /\
        (!f x. f IN group_carrier(galois_group(k,l) h) /\ x IN lat
               ==> f x IN lat) /\
        (!y. (!f. f IN group_carrier(galois_group(k,l) h) ==> y f IN lat0)
             ==> ring_sum l (group_carrier(galois_group(k,l) h)) (\f. f(y f))
                 IN lat) /\
        (!x. x IN lat
             ==> ?y. (!f. f IN group_carrier(galois_group(k,l) h)
                          ==> y f IN lat0) /\
                     ring_sum l (group_carrier(galois_group(k,l) h))
                      (\f. f(y f)) = x) /\
        (!y y'. (!f. f IN group_carrier(galois_group(k,l) h)
                     ==> y f IN lat0 /\ y' f IN lat0) /\
                ring_sum l (group_carrier(galois_group(k,l) h)) (\f. f(y f)) =
                ring_sum l (group_carrier(galois_group(k,l) h)) (\f. f(y' f))
                ==> !f. f IN group_carrier(galois_group(k,l) h)
                        ==> y f = y' f) /\
        (!x. x IN os ==> ring_mul l (ring_pow l q n) x IN lat)
        ==> ?lv:num->B->bool.
              (!j. lv j SUBSET os /\ ring_0 l IN lv j /\
                   (!x y. x IN lv j /\ y IN lv j ==> ring_add l x y IN lv j) /\
                   (!x. x IN lv j ==> ring_neg l x IN lv j) /\
                   lv(SUC j) SUBSET lv j /\
                   (!f x. f IN group_carrier(galois_group(k,l) h) /\
                          x IN lv j
                          ==> f x IN lv j)) /\
              (!i j x y z. x IN lv i /\ y IN lv j /\ z IN os
                           ==> ring_mul l (ring_mul l x y) z
                               IN lv(i + j + 1)) /\
              (!j x. x IN lv j /\ s x = x
                     ==> ?c. c IN lv j /\
                             ring_sum l (group_carrier(galois_group(k,l) h))
                              (\f. f c) = x) /\
              (!j x. x IN lv j /\
                     ring_sum l (group_carrier(galois_group(k,l) h)) (\f. f x)
                     IN lv(SUC j)
                     ==> ?z. z IN lv j /\
                             ring_sub l x (ring_sub l (s z) z) IN lv(SUC j)) /\
              (!j x. x IN lv j
                     ==> ?a. a IN os /\ x = ring_mul l (ring_pow l q j) a) /\
              (!x. x IN lv 0 ==> ?a. a IN os /\ x = ring_mul l q a) /\
              (!a. a IN os
                   ==> ring_mul l (ring_pow l q (2 * n + 1)) a IN lv 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(SPEC_ALL GALOIS_GROUP_RING_HOMOMORPHISM_CLAUSES)) THEN
  ABBREV_TAC `gg = galois_group(k:A ring,l:B ring) (h:A->B)` THEN
  UNDISCH_THEN
   `!y y'. (!f. f IN group_carrier (gg:(B->B)group)
                ==> y f IN (lat0:B->bool) /\ y' f IN lat0) /\
           ring_sum (l:B ring) (group_carrier gg) (\f. f(y f)) =
           ring_sum l (group_carrier gg) (\f. f(y' f))
           ==> !f. f IN group_carrier gg ==> y f = y' f`
   (fun uniq ->
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  SUBGOAL_THEN
   `(q:B) IN ring_carrier l /\ (!m. ring_pow l (q:B) m IN ring_carrier l) /\
    (!x:B. x IN lat0 ==> x IN ring_carrier l) /\
    (!x:B. x IN lat ==> x IN os /\ x IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f x:B. f IN group_carrier gg /\ x IN ring_carrier l
             ==> f x IN ring_carrier l) /\
    (!f m x:B. f IN group_carrier gg /\ x IN ring_carrier l
               ==> f(ring_mul l (ring_pow l q m) x) =
                   ring_mul l (ring_pow l q m) (f x))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    (SUBGOAL_THEN `ring_homomorphism(l:B ring,l) f` ASSUME_TAC THENL
      [ASM_SIMP_TAC[]; ALL_TAC]) THENL
     [UNDISCH_TAC `ring_homomorphism(l:B ring,l) f` THEN
      REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SIMP_TAC[];
      FIRST_ASSUM((fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                     MATCH_MP RING_HOMOMORPHISM_POW th]) o
        check (fun th -> concl th = `ring_homomorphism(l:B ring,l) f`))];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!f. f IN group_carrier (gg:(B->B)group) ==> f (q:B) = q`
   (K ALL_TAC) THEN
  SUBGOAL_THEN
   `(!m x:B. x IN lat0 ==> ring_mul l (ring_pow l q m) x IN lat0) /\
    (!m x:B. x IN lat ==> ring_mul l (ring_pow l q m) x IN lat)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN INDUCT_TAC THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
      [ASM_SMT_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[ring_pow; RING_MUL_LID; GSYM RING_MUL_ASSOC; RING_POW];
    ALL_TAC] THEN
  ABBREV_TAC
   `cf = \j. {ring_mul l (ring_pow l q (j + n + 1)) y | y | (y:B) IN lat0}` THEN
  ABBREV_TAC
   `lv = \j. {ring_mul l (ring_pow l q (j + n + 1)) x | x | (x:B) IN lat}` THEN
  SUBGOAL_THEN
   `(!j y:B. y IN lat0
             ==> ring_mul l (ring_pow l q (j + n + 1)) y
                 IN (cf:num->B->bool) j) /\
    (!j z:B. z IN cf j
             ==> ?y. y IN lat0 /\
                     z = ring_mul l (ring_pow l q (j + n + 1)) y) /\
    (!j x:B. x IN lat
             ==> ring_mul l (ring_pow l q (j + n + 1)) x
                 IN (lv:num->B->bool) j) /\
    (!j z:B. z IN lv j
             ==> ?x. x IN lat /\
                     z = ring_mul l (ring_pow l q (j + n + 1)) x)`
  (CONJUNCTS_THEN2 (LABEL_TAC "cfi") (CONJUNCTS_THEN2 (LABEL_TAC "cfe")
    (CONJUNCTS_THEN2 (LABEL_TAC "lvi") (LABEL_TAC "lve")))) THENL
   [MAP_EVERY EXPAND_TAC ["cf"; "lv"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j z:B. z IN (cf:num->B->bool) j ==> z IN lat0 /\ z IN ring_carrier l) /\
    (!j z:B. z IN (lv:num->B->bool) j ==> z IN os /\ z IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THENL
     [DISCH_THEN(fun th -> USE_THEN "cfe" (MP_TAC o C MATCH_MP th));
      DISCH_THEN(fun th -> USE_THEN "lve" (MP_TAC o C MATCH_MP th))] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    ASM_SIMP_TAC[RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (cf:num->B->bool) j SUBSET ring_carrier l /\
        (lv:num->B->bool) j SUBSET os`
  ASSUME_TAC THENL [REWRITE_TAC[SUBSET] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ring_0 l IN (cf:num->B->bool) j /\ ring_0 l IN (lv:num->B->bool) j`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `ring_0 l = ring_mul l (ring_pow l q (j + n + 1)) (ring_0 l):B`
    SUBST1_TAC THENL [ASM_SIMP_TAC[RING_MUL_RZERO]; ALL_TAC] THEN
    CONJ_TAC THENL
     [USE_THEN "cfi" MATCH_MP_TAC; USE_THEN "lvi" MATCH_MP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j x y:B. x IN (cf:num->B->bool) j /\ y IN cf j
               ==> ring_add l x y IN cf j) /\
    (!j x y:B. x IN (lv:num->B->bool) j /\ y IN lv j
               ==> ring_add l x y IN lv j)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`j:num`; `x:B`; `y:B`] THENL
     [DISCH_THEN(CONJUNCTS_THEN2
       (fun th -> USE_THEN "cfe" (X_CHOOSE_THEN `a:B`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o C MATCH_MP th))
       (fun th -> USE_THEN "cfe" (X_CHOOSE_THEN `b:B`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o C MATCH_MP th)));
      DISCH_THEN(CONJUNCTS_THEN2
       (fun th -> USE_THEN "lve" (X_CHOOSE_THEN `a:B`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o C MATCH_MP th))
       (fun th -> USE_THEN "lve" (X_CHOOSE_THEN `b:B`
          (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) o C MATCH_MP th)))] THEN
    (SUBGOAL_THEN `(a:B) IN ring_carrier l /\ (b:B) IN ring_carrier l`
     STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[GSYM RING_ADD_LDISTRIB; RING_POW] THEN
    TRY(FIRST [USE_THEN "cfi" MATCH_MP_TAC; USE_THEN "lvi" MATCH_MP_TAC] THEN
        ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j x:B. x IN (lv:num->B->bool) j ==> ring_neg l x IN lv j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `z:B`] THEN
    DISCH_THEN(fun th -> USE_THEN "lve" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    ASM_SIMP_TAC[GSYM RING_MUL_RNEG] THEN USE_THEN "lvi" MATCH_MP_TAC THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. (cf:num->B->bool)(SUC j) SUBSET cf j /\
        (lv:num->B->bool)(SUC j) SUBSET lv j`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SUBSET] THEN CONJ_TAC THEN X_GEN_TAC `z:B` THENL
     [DISCH_THEN(fun th -> USE_THEN "cfe" (MP_TAC o C MATCH_MP th));
      DISCH_THEN(fun th -> USE_THEN "lve" (MP_TAC o C MATCH_MP th))] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    (SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
      [ASM_SMT_TAC[]; ALL_TAC]) THEN
    (SUBGOAL_THEN
      `ring_mul l (ring_pow l q (SUC j + n + 1)) x =
       ring_mul l (ring_pow l q (j + n + 1)) (ring_mul l q x):B`
     SUBST1_TAC THENL
      [REWRITE_TAC[ARITH_RULE `SUC j + n + 1 = (j + n + 1) + 1`] THEN
       ASM_SIMP_TAC[RING_POW_ADD; GSYM RING_MUL_ASSOC; RING_POW; RING_POW_1;
                    RING_MUL];
       ALL_TAC]) THEN
    ASM_SIMP_TAC[] THEN
    TRY(FIRST [USE_THEN "cfi" MATCH_MP_TAC; USE_THEN "lvi" MATCH_MP_TAC] THEN
        ASM_SIMP_TAC[]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j f x:B. f IN group_carrier gg /\ x IN (lv:num->B->bool) j ==> f x IN lv j`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `f:B->B`; `z:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (fun th -> USE_THEN "lve" (MP_TAC o C MATCH_MP th))) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN USE_THEN "lvi" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `l:B ring`; `h:A->B`; `s:B->B`;
                 `cf:num->B->bool`; `lv:num->B->bool`]
    GALOIS_LATTICE_TATE_STEPS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`j:num`; `y:(B->B)->B`] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `!f:B->B. ?y0:B. f IN group_carrier gg
                   ==> y0 IN lat0 /\
                       (y:(B->B)->B) f =
                       ring_mul l (ring_pow l q (j + n + 1)) y0`
      MP_TAC THENL
       [X_GEN_TAC `f:B->B` THEN
        ASM_CASES_TAC `(f:B->B) IN group_carrier gg` THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "cfe" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[];
        REWRITE_TAC[SKOLEM_THM]] THEN
      DISCH_THEN(X_CHOOSE_TAC `y0:(B->B)->B`) THEN
      SUBGOAL_THEN
       `ring_sum l (group_carrier gg) (\f:B->B. f((y:(B->B)->B) f)) =
        ring_mul l (ring_pow l q (j + n + 1))
         (ring_sum l (group_carrier gg) (\f. f((y0:(B->B)->B) f)))`
      SUBST1_TAC THENL
       [TRANS_TAC EQ_TRANS
         `ring_sum l (group_carrier gg)
           (\f:B->B. ring_mul l (ring_pow l q (j + n + 1))
                      (f((y0:(B->B)->B) f)))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN
          DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B`) THEN ASM_SIMP_TAC[];
          MP_TAC(ISPECL [`l:B ring`; `\f:B->B. f((y0:(B->B)->B) f)`;
                         `ring_pow l q (j + n + 1):B`;
                         `group_carrier gg:(B->B)->bool`] RING_SUM_LMUL) THEN
          ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
          REWRITE_TAC[]];
        USE_THEN "lvi" MATCH_MP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SMT_TAC[]];
      MAP_EVERY X_GEN_TAC [`j:num`; `z:B`] THEN
      DISCH_THEN(fun th -> USE_THEN "lve" (MP_TAC o C MATCH_MP th)) THEN
      DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
        SUBST1_TAC)) THEN
      FIRST_ASSUM(MP_TAC o SPEC `x:B` o check (fun th ->
        is_forall(concl th) &&
        is_exists(rand(snd(dest_forall(concl th)))))) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:(B->B)->B` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       `\f:B->B. ring_mul l (ring_pow l q (j + n + 1)) ((y:(B->B)->B) f)` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN USE_THEN "cfi" MATCH_MP_TAC THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
        [SYM th]) o check (fun th -> is_eq(concl th) &&
                                     rhs(concl th) = `x:B`)) THEN
      TRANS_TAC EQ_TRANS
       `ring_sum l (group_carrier gg)
         (\f:B->B. ring_mul l (ring_pow l q (j + n + 1))
                    (f((y:(B->B)->B) f)))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `f:B->B` THEN
        DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
        ASM_MESON_TAC[];
        MP_TAC(ISPECL [`l:B ring`; `\f:B->B. f((y:(B->B)->B) f)`;
                       `ring_pow l q (j + n + 1):B`;
                       `group_carrier gg:(B->B)->bool`] RING_SUM_LMUL) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC uniq THEN ASM_SMT_TAC[SUBSET]];
    STRIP_TAC] THEN
  EXISTS_TAC `lv:num->B->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `x1:B`; `x2:B`; `z:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> USE_THEN "lve" (MP_TAC o C MATCH_MP th))
     (CONJUNCTS_THEN2
       (fun th -> USE_THEN "lve" (MP_TAC o C MATCH_MP th)) ASSUME_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    SUBGOAL_THEN
     `(a:B) IN ring_carrier l /\ (b:B) IN ring_carrier l /\
      (z:B) IN ring_carrier l /\ ring_mul l (ring_mul l a b) z IN os`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_mul l (ring_mul l (ring_pow l q (i + n + 1)) a)
                             (ring_mul l (ring_pow l q (j + n + 1)) b)) z =
      ring_mul l (ring_pow l q ((i + j + 1) + n + 1))
       (ring_mul l (ring_pow l q n) (ring_mul l (ring_mul l a b) z)):B`
    SUBST1_TAC THENL
     [SUBGOAL_THEN
       `ring_mul l (ring_pow l q (i + n + 1)) (ring_pow l q (j + n + 1)) =
        ring_mul l (ring_pow l q ((i + j + 1) + n + 1)) (ring_pow l q n):B`
      MP_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
        ALL_TAC] THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      USE_THEN "lvi" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`j:num`; `z:B`] THEN
    DISCH_THEN(fun th -> USE_THEN "lve" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    EXISTS_TAC `ring_mul l (ring_pow l q (n + 1)) x:B` THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ x IN os` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_POW_ADD; GSYM RING_MUL_ASSOC; RING_POW; RING_MUL];
    X_GEN_TAC `z:B` THEN
    DISCH_THEN(fun th -> USE_THEN "lve" (MP_TAC o C MATCH_MP th)) THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    EXISTS_TAC `ring_mul l (ring_pow l q n) x:B` THEN
    SUBGOAL_THEN `(x:B) IN ring_carrier l /\ x IN os` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `0 + n + 1 = 1 + n`] THEN
    ASM_SIMP_TAC[RING_POW_ADD; GSYM RING_MUL_ASSOC; RING_POW; RING_POW_1;
                    RING_MUL];
    X_GEN_TAC `a:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:B) IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l (ring_pow l q (2 * n + 1)) a =
      ring_mul l (ring_pow l q (0 + n + 1)) (ring_mul l (ring_pow l q n) a):B`
    SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `2 * n + 1 = (0 + n + 1) + n`] THEN
      ASM_SIMP_TAC[RING_POW_ADD; GSYM RING_MUL_ASSOC; RING_POW; RING_MUL];
      USE_THEN "lvi" MATCH_MP_TAC THEN ASM_SIMP_TAC[]]]));;

let GALOIS_LATTICE_UNIT_STEPS = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s os (lv:num->B->bool) ou
    (v:num->B->bool).
        os subring_of l /\
        FINITE(group_carrier(galois_group(k,l) h)) /\
        s IN group_carrier(galois_group(k,l) h) /\
        ou = {u | ring_unit l u /\ u IN os /\ ring_inv l u IN os} /\
        (!f u. f IN group_carrier(galois_group(k,l) h) /\ u IN ou
               ==> f u IN ou) /\
        (!j. lv j SUBSET os /\ ring_0 l IN lv j /\
             (!x y. x IN lv j /\ y IN lv j ==> ring_add l x y IN lv j) /\
             (!x. x IN lv j ==> ring_neg l x IN lv j) /\
             lv(SUC j) SUBSET lv j /\
             (!f x. f IN group_carrier(galois_group(k,l) h) /\ x IN lv j
                    ==> f x IN lv j)) /\
        (!i j x y z. x IN lv i /\ y IN lv j /\ z IN os
                     ==> ring_mul l (ring_mul l x y) z IN lv(i + j + 1)) /\
        (!x. x IN lv 0 ==> ring_add l (ring_1 l) x IN ou) /\
        (!j x. x IN lv j /\ s x = x
               ==> ?c. c IN lv j /\
                       ring_sum l (group_carrier(galois_group(k,l) h))
                        (\f. f c) = x) /\
        (!j x. x IN lv j /\
               ring_sum l (group_carrier(galois_group(k,l) h)) (\f. f x)
               IN lv(SUC j)
               ==> ?z. z IN lv j /\
                       ring_sub l x (ring_sub l (s z) z) IN lv(SUC j)) /\
        (!j. v j = {u | u IN ou /\ ring_sub l u (ring_1 l) IN lv j})
        ==> (!j. v j subgroup_of unit_group l /\ v j SUBSET ou /\
                 v(SUC j) SUBSET v j /\
                 (!f u. f IN group_carrier(galois_group(k,l) h) /\ u IN v j
                        ==> f u IN v j)) /\
            (!j u. u IN v j /\ s u = u
                   ==> ?z. z IN v j /\
                           ring_div l u
                            (ring_product l
                              (group_carrier(galois_group(k,l) h)) (\f. f z))
                           IN v(SUC j)) /\
            (!j u. u IN v j /\
                   ring_product l (group_carrier(galois_group(k,l) h))
                    (\f. f u) = ring_1 l
                   ==> ?z. z IN v j /\
                           ring_div l u (ring_div l (s z) z) IN v(SUC j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(SPEC_ALL GALOIS_GROUP_RING_HOMOMORPHISM_CLAUSES)) THEN
  ABBREV_TAC `gg = galois_group(k:A ring,l:B ring) (h:A->B)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_UNITS_CLOSED o
    CONJ (ASSUME `(os:B->bool) subring_of l`)) THEN
  SUBGOAL_THEN
   `(!j u:B. u IN (v:num->B->bool) j ==> u IN ou /\
    ring_sub l u (ring_1 l) IN (lv:num->B->bool) j) /\
    (!j u:B. u IN ou /\ ring_sub l u (ring_1 l) IN lv j ==> u IN v j)`
  (CONJUNCTS_THEN2 (LABEL_TAC "vel") (LABEL_TAC "vin")) THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_forall(concl th) && is_eq(snd(dest_forall(concl th))) &&
    lhand(snd(dest_forall(concl th))) = `(v:num->B->bool) j`)) THEN
  SUBGOAL_THEN `!j x:B. x IN (lv:num->B->bool) j ==> x IN os /\
  x IN ring_carrier l`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i <= j ==> (lv:num->B->bool) j SUBSET lv i`
  ASSUME_TAC THENL
   [GEN_TAC THEN INDUCT_TAC THENL
     [SIMP_TAC[LE; SUBSET_REFL];
      REWRITE_TAC[LE] THEN STRIP_TAC THENL
       [ASM_REWRITE_TAC[SUBSET_REFL]; ASM_SMT_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j x:B. x IN (lv:num->B->bool) j ==> x IN lv 0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SUBSET; LE_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j x y z:B. x IN (lv:num->B->bool) j /\ y IN lv j /\ z IN os
                 ==> ring_mul l (ring_mul l x y) z IN lv j) /\
    (!j x y z:B. x IN lv j /\ y IN lv j /\ z IN os
                 ==> ring_mul l (ring_mul l x y) z IN lv(SUC j)) /\
    (!j x y z:B. x IN lv j /\ y IN lv(SUC j) /\ z IN os
                 ==> ring_mul l (ring_mul l x y) z IN lv(SUC j)) /\
    (!j x y z:B. x IN lv(SUC j) /\ y IN lv 0 /\ z IN os
                 ==> ring_mul l (ring_mul l x y) z IN lv(SUC j))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `(lv:num->B->bool)(j + j + 1) SUBSET lv j` MP_TAC THENL
       [ASM_SIMP_TAC[ARITH_RULE `j <= j + j + 1`]; ALL_TAC];
      SUBGOAL_THEN `(lv:num->B->bool)(j + j + 1) SUBSET lv(SUC j)` MP_TAC
      THENL [ASM_SIMP_TAC[ARITH_RULE `SUC j <= j + j + 1`]; ALL_TAC];
      SUBGOAL_THEN `(lv:num->B->bool)(j + SUC j + 1) SUBSET lv(SUC j)` MP_TAC
      THENL [ASM_SIMP_TAC[ARITH_RULE `SUC j <= j + SUC j + 1`]; ALL_TAC];
      SUBGOAL_THEN `(lv:num->B->bool)(SUC j + 0 + 1) SUBSET lv(SUC j)` MP_TAC
      THENL [ASM_SIMP_TAC[ARITH_RULE `SUC j <= SUC j + 0 + 1`]; ALL_TAC]] THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ring_1 l IN (v:num->B->bool) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j x y:B. x IN (v:num->B->bool) j /\ y IN v j ==> ring_mul l x y IN v j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:B) IN ou /\ ring_sub l x (ring_1 l) IN (lv:num->B->bool) j /\
      x IN ring_carrier l /\
      (y:B) IN ou /\ ring_sub l y (ring_1 l) IN lv j /\ y IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "vin" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_mul l x y) (ring_1 l) =
      ring_add l (ring_add l (ring_sub l x (ring_1 l))
                             (ring_sub l y (ring_1 l)))
       (ring_mul l (ring_mul l (ring_sub l x (ring_1 l))
                               (ring_sub l y (ring_1 l))) (ring_1 l)):B`
    SUBST1_TAC THENL
     [UNITCOH_RING_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j x:B. x IN (v:num->B->bool) j ==> ring_inv l x IN v j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(x:B) IN ou /\ ring_sub l x (ring_1 l) IN (lv:num->B->bool) j /\
      x IN ring_carrier l /\
      ring_inv l x IN os /\ ring_mul l x (ring_inv l x) = ring_1 l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    USE_THEN "vin" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_inv l x) (ring_1 l) =
      ring_add l (ring_neg l (ring_sub l x (ring_1 l)))
       (ring_mul l (ring_mul l (ring_sub l x (ring_1 l))
                               (ring_sub l x (ring_1 l))) (ring_inv l x)):B`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `ring_inv l x IN ring_carrier(l:B ring)` ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `ring_mul l x (ring_inv l x) = ring_1 l:B` THEN
      UNITCOH_RING_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!f x:B. f IN group_carrier gg /\ x IN ring_carrier l
             ==> f x IN ring_carrier l) /\
    (!f. f IN group_carrier gg ==> f(ring_1 l) = ring_1 l) /\
    (!f x y:B. f IN group_carrier gg /\ x IN ring_carrier l /\
               y IN ring_carrier l
               ==> f(ring_add l x y) = ring_add l (f x) (f y)) /\
    (!f x y:B. f IN group_carrier gg /\ x IN ring_carrier l /\
               y IN ring_carrier l
               ==> f(ring_sub l x y) = ring_sub l (f x) (f y))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL GALOIS_GROUP_RING_HOMOMORPHISM_CLAUSES) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j f u:B. f IN group_carrier gg /\ u IN (v:num->B->bool) j ==> f u IN v j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j (c:(B->B)->B) t.
        FINITE t /\ (!f. f IN t ==> c f IN (lv:num->B->bool) j)
        ==> ring_sub l (ring_sub l
             (ring_product l t (\f. ring_add l (ring_1 l) (c f))) (ring_1 l))
             (ring_sum l t c) IN lv(SUC j)`
  (LABEL_TAC "pe") THENL
   [GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES; NOT_IN_EMPTY] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUB_RZERO];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:B->B`; `t:(B->B)->bool`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:(B->B)->B) a IN ring_carrier l` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SIMP_TAC[RING_PRODUCT_CLAUSES; RING_SUM_CLAUSES; RING_ADD; RING_1;
             ASSUME `FINITE (t:(B->B)->bool)`; ASSUME `~((a:B->B) IN t)`;
             ASSUME `(c:(B->B)->B) a IN ring_carrier l`] THEN
    ABBREV_TAC
     `pt = ring_product l t (\f:B->B. ring_add l (ring_1 l)
                                        ((c:(B->B)->B) f))` THEN
    ABBREV_TAC `st = ring_sum l t (c:(B->B)->B)` THEN
    SUBGOAL_THEN
     `(pt:B) IN ring_carrier l /\ (st:B) IN ring_carrier l /\
      st IN (lv:num->B->bool) j`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "pt" THEN EXPAND_TAC "st" THEN
      REWRITE_TAC[RING_PRODUCT; RING_SUM] THEN
      MP_TAC(ISPECL [`l:B ring`; `\z:B. z IN (lv:num->B->bool) j`;
                     `c:(B->B)->B`; `t:(B->B)->bool`] RING_SUM_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_sub l (ring_mul l (ring_add l (ring_1 l) (c a)) pt)
                             (ring_1 l))
                 (ring_add l (c a) st) =
      ring_add l
       (ring_add l (ring_sub l (ring_sub l pt (ring_1 l)) st)
        (ring_mul l (ring_mul l ((c:(B->B)->B) a)
                       (ring_sub l (ring_sub l pt (ring_1 l)) st))
                    (ring_1 l)))
       (ring_mul l (ring_mul l (c a) st) (ring_1 l)):B`
    SUBST1_TAC THENL
     [UNITCOH_RING_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM];
      REWRITE_TAC[SUBSET] THEN USE_THEN "vel" (fun th -> SIMP_TAC[th]);
      REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[SUBSET];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:num`; `u:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(u:B) IN ou /\ ring_sub l u (ring_1 l) IN (lv:num->B->bool) j /\
      u IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:B->B)(ring_sub l u (ring_1 l)) = ring_sub l u (ring_1 l)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `ring_sub l u (ring_1 l):B`] o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `(s:B->B) x`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:B` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(c:B) IN ring_carrier l /\ c IN (lv:num->B->bool) 0`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_add l (ring_1 l) c IN (v:num->B->bool) j`
    ASSUME_TAC THENL
     [USE_THEN "vin" MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `ring_sub l (ring_add l (ring_1 l) c) (ring_1 l) = c:B`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      UNITCOH_RING_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXISTS_TAC `ring_add l (ring_1 l) c:B` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ABBREV_TAC
     `nz = ring_product l (group_carrier gg)
            (\f:B->B. f(ring_add l (ring_1 l) c))` THEN
    SUBGOAL_THEN `(nz:B) IN (v:num->B->bool) j` ASSUME_TAC THENL
     [EXPAND_TAC "nz" THEN
      MP_TAC(ISPECL [`l:B ring`; `\w:B. w IN (v:num->B->bool) j`;
                     `\f:B->B. f(ring_add l (ring_1 l) c):B`;
                     `group_carrier gg:(B->B)->bool`] RING_PRODUCT_CLOSED) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_sub l nz (ring_1 l)) (ring_sub l u (ring_1 l))
      IN (lv:num->B->bool)(SUC j)`
    ASSUME_TAC THENL
     [USE_THEN "pe" (MP_TAC o SPECL
       [`j:num`; `\f:B->B. f(c:B):B`; `group_carrier gg:(B->B)->bool`]) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      BINOP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "nz" THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(nz:B) IN ou /\ ring_mul l nz (ring_inv l nz) = ring_1 l /\
      ring_inv l nz IN (v:num->B->bool) j /\ nz IN ring_carrier l /\
      ring_inv l nz IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l (ring_inv l nz) (ring_1 l) IN (lv:num->B->bool) 0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SPEC `j:num`
        (ASSUME `!j x:B. x IN (lv:num->B->bool) j ==> x IN lv 0`)) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    USE_THEN "vin" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[ring_div]] THEN
    SUBGOAL_THEN
     `ring_sub l (ring_mul l u (ring_inv l nz)) (ring_1 l) =
      ring_neg l
       (ring_add l (ring_sub l (ring_sub l nz (ring_1 l))
                               (ring_sub l u (ring_1 l)))
        (ring_mul l (ring_mul l (ring_sub l (ring_sub l nz (ring_1 l))
                                            (ring_sub l u (ring_1 l)))
                                (ring_sub l (ring_inv l nz) (ring_1 l)))
                    (ring_1 l))):B`
    SUBST1_TAC THENL
     [UNDISCH_TAC `ring_mul l nz (ring_inv l nz) = ring_1 l:B` THEN
      UNITCOH_RING_TAC THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `u:B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(u:B) IN ou /\ ring_sub l u (ring_1 l) IN (lv:num->B->bool) j /\
    u IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sum l (group_carrier gg) (\f:B->B. f(ring_sub l u (ring_1 l)))
    IN (lv:num->B->bool)(SUC j)`
  ASSUME_TAC THENL
   [USE_THEN "pe" (MP_TAC o SPECL
     [`j:num`; `\f:B->B. f(ring_sub l u (ring_1 l)):B`;
      `group_carrier gg:(B->B)->bool`]) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_product l (group_carrier gg)
       (\f:B->B. ring_add l (ring_1 l) (f(ring_sub l u (ring_1 l)))) =
      ring_1 l`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM((fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) o
        check (fun th -> is_eq(concl th) && rhs(concl th) = `ring_1 l:B`)) THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC `f:B->B` THEN
      DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[RING_SUB_REFL; RING_1; RING_SUB_LZERO; RING_SUM] THEN
    ASM_SMT_TAC[RING_NEG_NEG; RING_SUM];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `ring_sub l u (ring_1 l):B`] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term ((=) `(s:B->B) z`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `zp:B` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(zp:B) IN ring_carrier l /\ zp IN (lv:num->B->bool) 0 /\
    (s:B->B) zp IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_add l (ring_1 l) zp IN (v:num->B->bool) j`
  ASSUME_TAC THENL
   [USE_THEN "vin" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_sub l (ring_add l (ring_1 l) zp) (ring_1 l) = zp:B`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    UNITCOH_RING_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `ring_add l (ring_1 l) zp:B` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_1 l) ((s:B->B) zp) = s(ring_add l (ring_1 l) zp)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `z1 = ring_add l (ring_1 l) zp:B` THEN
  SUBGOAL_THEN
   `(z1:B) IN ou /\ (s:B->B) z1 IN ou /\ ring_div l (s z1) z1 IN ou /\
    ring_inv l (s z1) IN (v:num->B->bool) j /\
    ring_mul l (ring_div l (s z1) z1) z1 = s z1 /\
    ring_mul l (ring_div l u (ring_div l (s z1) z1))
               (ring_div l (s z1) z1) = u /\
    ring_mul l (s z1) (ring_inv l (s z1)) = ring_1 l /\
    z1 IN ring_carrier l /\ s z1 IN ring_carrier l /\
    ring_div l (s z1) z1 IN ring_carrier l /\
    ring_div l u (ring_div l (s z1) z1) IN ring_carrier l /\
    ring_inv l (s z1) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(z1:B) IN ou /\ (s:B->B) z1 IN ou` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ring_div l ((s:B->B) z1) z1 IN ou` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[ring_div] THEN
      ASM_SIMP_TAC[GSYM RING_MUL_ASSOC; RING_MUL_LINV;
                   RING_MUL_RID];
      REWRITE_TAC[ring_div] THEN
      SUBGOAL_THEN `ring_unit l (ring_mul l ((s:B->B) z1) (ring_inv l z1))`
      ASSUME_TAC THENL
       [ASM_SMT_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP RING_MUL_LINV) THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub l (ring_inv l ((s:B->B) z1)) (ring_1 l) IN (lv:num->B->bool) 0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SPEC `j:num`
      (ASSUME `!j x:B. x IN (lv:num->B->bool) j ==> x IN lv 0`)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "vin" MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `qd = ring_div l ((s:B->B) z1) z1` THEN
  ABBREV_TAC `wd = ring_div l u (qd:B)` THEN
  SUBGOAL_THEN
   `ring_sub l wd (ring_1 l) =
    ring_add l
     (ring_add l (ring_sub l (ring_sub l u (ring_1 l))
                             (ring_sub l ((s:B->B) zp) zp))
                 (ring_mul l (ring_mul l (ring_sub l u (ring_1 l)) zp)
                             (ring_1 l)))
     (ring_mul l
       (ring_mul l
         (ring_add l (ring_sub l (ring_sub l u (ring_1 l))
                                 (ring_sub l (s zp) zp))
                     (ring_mul l (ring_mul l (ring_sub l u (ring_1 l)) zp)
                                 (ring_1 l)))
         (ring_sub l (ring_inv l (s z1)) (ring_1 l)))
       (ring_1 l)):B`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ring_mul l (wd:B) qd = u` THEN
    UNDISCH_TAC `ring_mul l (qd:B) z1 = (s:B->B) z1` THEN
    UNDISCH_TAC `ring_mul l ((s:B->B) z1) (ring_inv l (s z1)) = ring_1 l` THEN
    UNDISCH_TAC `ring_add l (ring_1 l) ((s:B->B) zp) = s z1` THEN
    UNDISCH_TAC `ring_add l (ring_1 l) zp = z1:B` THEN
    UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add l (ring_sub l (ring_sub l u (ring_1 l))
                           (ring_sub l ((s:B->B) zp) zp))
               (ring_mul l (ring_mul l (ring_sub l u (ring_1 l)) zp)
                           (ring_1 l)) IN (lv:num->B->bool)(SUC j)`
  ASSUME_TAC THEN ASM_SIMP_TAC[]);;

let GALOIS_UNIT_FILTRATION_TATE_TRIVIAL = prove
 (`!(k:A ring) (l:B ring) (h:A->B) s os t ou (v:num->B->bool).
        os subring_of l /\ t IN os /\
        adically_complete (subring_generated l os)
                          (ideal_generated (subring_generated l os) {t}) /\
        FINITE(group_carrier(galois_group(k,l) h)) /\
        s IN group_carrier(galois_group(k,l) h) /\
        subgroup_generated (galois_group(k,l) h) {s} = galois_group(k,l) h /\
        ou = {u | ring_unit l u /\ u IN os /\ ring_inv l u IN os} /\
        (!f x. f IN group_carrier(galois_group(k,l) h) /\ x IN os
               ==> f x IN os) /\
        (!f. f IN group_carrier(galois_group(k,l) h) ==> f t = t) /\
        (!j. v j subgroup_of unit_group l /\ v j SUBSET ou /\
             v(SUC j) SUBSET v j /\
             (!f u. f IN group_carrier(galois_group(k,l) h) /\ u IN v j
                    ==> f u IN v j)) /\
        (!j u. u IN v j
               ==> ?a. a IN os /\
                       ring_sub l u (ring_1 l) =
                       ring_mul l (ring_pow l t j) a) /\
        (?n. !a. a IN os
                 ==> ring_add l (ring_1 l) (ring_mul l (ring_pow l t n) a)
                     IN v 0) /\
        (!j u. u IN v j /\ s u = u
               ==> ?z. z IN v j /\
                       ring_div l u
                        (ring_product l (group_carrier(galois_group(k,l) h))
                          (\f. f z))
                       IN v(SUC j)) /\
        (!j u. u IN v j /\
               ring_product l (group_carrier(galois_group(k,l) h)) (\f. f u) =
               ring_1 l
               ==> ?z. z IN v j /\
                       ring_div l u (ring_div l (s z) z) IN v(SUC j))
        ==> trivial_group
             (FST(group_tate_cohomology_0 (galois_group(k,l) h)
                   (subgroup_generated (unit_group l) (v 0),
                    \n x. group_zpow (unit_group l) x n)
                   (\f x. f x))) /\
            trivial_group
             (FST(group_tate_cohomology_minus1
                   (galois_group(k,l) h)
                   (subgroup_generated (unit_group l) (v 0),
                    \n x. group_zpow (unit_group l) x n)
                   (\f x. f x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  ASSUME_TAC(CONJUNCT1(SPEC_ALL GALOIS_GROUP_RING_HOMOMORPHISM_CLAUSES)) THEN
  MP_TAC(SPEC_ALL GROUP_MODULE_GALOIS_UNIT_GROUP) THEN DISCH_TAC THEN
  ABBREV_TAC `gg = galois_group(k:A ring,l:B ring) (h:A->B)` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  SUBGOAL_THEN
   `(!f x:B. f IN group_carrier gg /\ x IN ring_carrier l
             ==> f x IN ring_carrier l) /\
    (!f. f IN group_carrier gg ==> f(ring_1 l) = ring_1 l) /\
    (!f x y:B. f IN group_carrier gg /\ x IN ring_carrier l /\
               y IN ring_carrier l
               ==> f(ring_add l x y) = ring_add l (f x) (f y)) /\
    (!f x y:B. f IN group_carrier gg /\ x IN ring_carrier l /\
               y IN ring_carrier l
               ==> f(ring_sub l x y) = ring_sub l (f x) (f y)) /\
    (!f x y:B. f IN group_carrier gg /\ x IN ring_carrier l /\
               y IN ring_carrier l
               ==> f(ring_mul l x y) = ring_mul l (f x) (f y)) /\
    (!f n. f IN group_carrier gg ==> f(ring_pow l t n) = ring_pow l t n)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM_CLAUSES];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!f. f IN group_carrier (gg:(B->B)group) ==> f (t:B) = t`
   (K ALL_TAC) THEN
  SUBGOAL_THEN
   `!f x:B. f IN group_carrier gg /\ x IN ring_carrier l
            ==> f(ring_sub l x (ring_1 l)) = ring_sub l (f x) (ring_1 l)`
  (LABEL_TAC "fsub1") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!f (a:B) k. f IN group_carrier gg /\ a IN ring_carrier l
                ==> f(ring_mul l (ring_pow l t k) a) =
                    ring_mul l (ring_pow l t k) (f a)`
  (LABEL_TAC "fpow") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?wc. !k. wc k =
             {u:B | u IN ou /\
                    ?a. a IN os /\
                        u = ring_add l (ring_1 l)
                             (ring_mul l (ring_pow l t k) a)}`
  (X_CHOOSE_THEN `wc:num->B->bool` (LABEL_TAC "wc")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `os:B->bool`; `t:B`; `ou:B->bool`;
                 `wc:num->B->bool`]
    ADICALLY_COMPLETE_SUBRING_UNIT_FILTRATION) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun gl ->
  REMOVE_THEN "wc" (LABEL_TAC "wc" o REWRITE_RULE[EXTENSION; IN_ELIM_THM]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_UNITS_CLOSED o
    CONJ (ASSUME `(os:B->bool) subring_of l`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[subgroup_of; UNIT_GROUP; SUBSET; IN_ELIM_THM;
                 FORALL_AND_THM] o
    check (fun th -> is_forall(concl th) &&
                     can (find_term (fun t -> is_const t &&
                                      fst(dest_const t) = "subgroup_of"))
                         (concl th))) THEN
  SUBGOAL_THEN `!j. (v:num->B->bool) j SUBSET v 0` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[SUBSET_REFL] THEN
    ASM_MESON_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B. x IN v 0
          ==> x IN ou /\ x IN os /\ x IN ring_carrier l /\ ring_unit l x /\
              ring_inv l x IN os /\ ring_inv l x IN ring_carrier l /\
              ring_mul l x (ring_inv l x) = ring_1 l`
  ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "vo" o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "ring_add"))
        (concl th) &&
    can (find_term ((=) `(v:num->B->bool) 0`)) (concl th))) THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated (unit_group l) ((v:num->B->bool) 0)) =
    v 0 /\
    group_id(subgroup_generated (unit_group l) (v 0)) = ring_1 l /\
    group_div(subgroup_generated (unit_group l) (v 0)) = ring_div l`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FUN_EQ_THM; group_div; SUBGROUP_GENERATED; UNIT_GROUP;
                  ring_div]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring gg
     (subgroup_generated (unit_group l) ((v:num->B->bool) 0),
      \n x. group_zpow (unit_group l) x n) (\f x:B. f x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`integer_ring`; `gg:(B->B)group`;
      `(unit_group l,\n x. group_zpow (unit_group l) x n):
       B group#(int->B->B)`;
      `\f x. (f:B->B) x`; `(v:num->B->bool) 0`]
     (PURE_REWRITE_RULE[module_on; group_div] GROUP_SUBMODULE_IMP_GROUP_MODULE)) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[group_submodule; submodule] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN v 0
          ==> group_module_norm gg
               (subgroup_generated (unit_group l) (v 0),
                \n x. group_zpow (unit_group l) x n) (\f x. f x) z =
              ring_product l (group_carrier gg) (\f. f z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[group_module_norm] THEN
    ASM_SMT_TAC[GROUP_SUM_SUBGROUP_GENERATED; UNIT_GROUP_SUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. (v:num->B->bool) k SUBSET (wc:num->B->bool) k`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN MAP_EVERY X_GEN_TAC [`k:num`; `u:B`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `?a:B. a IN os /\
            ring_sub l u (ring_1 l) = ring_mul l (ring_pow l t k) a`
    MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:B` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    UNITCOH_RING_TAC THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `gg:(B->B)group`;
    `(subgroup_generated (unit_group l) ((v:num->B->bool) 0),
      \n x. group_zpow (unit_group l) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`; `s:B->B`; `v:num->B->bool`;
    `\k. (v:num->B->bool) 0 INTER (wc:num->B->bool) k`]
   TRIVIAL_GROUP_TATE_COHOMOLOGY_FILTRATION_COARSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ];
    X_GEN_TAC `j:num` THEN
    REWRITE_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INTER_SUBSET; SUBSET_INTER; IN_INTER] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUBGROUP_OF_INTER THEN
      ASM_REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 gl))];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`g:B->B`; `x:B`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC)))) THEN
    SUBGOAL_THEN
     `(g:B->B) x IN v 0 /\
      ring_mul l (ring_pow l t j) (a:B) IN ring_carrier l`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN EXISTS_TAC `(g:B->B) a` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `z:num->B` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `z:num->B`
     (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 gl))))) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:B` (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "yl"))) THEN
    SUBGOAL_THEN `(y:B) IN v 0` ASSUME_TAC THENL
     [USE_THEN "wc" (fun th ->
        USE_THEN "yl" (MP_TAC o REWRITE_RULE[th] o SPEC `n:num`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC o CONJUNCT2) THEN
      SUBGOAL_THEN
       `y = ring_mul l (ring_div l y ((z:num->B) n)) (z n)`
      SUBST1_TAC THENL
       [REWRITE_TAC[ring_div] THEN
        SUBGOAL_THEN
         `ring_mul l ((z:num->B) n) (ring_inv l (z n)) = ring_1 l`
        MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
        UNITCOH_RING_TAC THEN ASM_SMT_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `y:B` THEN ASM_SMT_TAC[ring_div];
    X_GEN_TAC `y:B` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_INTER; FORALL_AND_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 gl)))) THEN
    CONJ_TAC THENL [ASM_SMT_TAC[]; FIRST_ASSUM ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`j:num`; `u:B`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `u:B`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(s:B->B) u`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:B` THEN ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num`; `u:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(u:B) IN v 0` ASSUME_TAC THENL
     [ASM_SMT_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `u:B`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `(s:B->B) z`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `z:B` THEN ASM_REWRITE_TAC[]]));;

let GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_FINITE_INDEX = prove
 (`!r (l:B ring) h m s.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s IN group_carrier(galois_group(fraction_ring r,l) h) /\
        subgroup_generated (galois_group(fraction_ring r,l) h) {s} =
        galois_group(fraction_ring r,l) h
        ==> ?v. group_submodule integer_ring
                 (galois_group(fraction_ring r,l) h)
                 (subgroup_generated (unit_group l)
                   {u | ring_unit l u /\
                        integral_element (r,l)
                         (h o ring_fractionate r {a:A | ring_regular r a}) u /\
                        integral_element (r,l)
                         (h o ring_fractionate r {a | ring_regular r a})
                         (ring_inv l u)},
                  \n x. group_zpow
                         (subgroup_generated (unit_group l)
                           {u | ring_unit l u /\
                                integral_element (r,l)
                                 (h o ring_fractionate r
                                        {a | ring_regular r a}) u /\
                                integral_element (r,l)
                                 (h o ring_fractionate r
                                        {a | ring_regular r a})
                                 (ring_inv l u)}) x n)
                 (\f x. f x) v /\
                FINITE(group_carrier
                 (quotient_group
                   (subgroup_generated (unit_group l)
                     {u | ring_unit l u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a}) u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a})
                           (ring_inv l u)}) v)) /\
                trivial_group
                 (FST(group_tate_cohomology_0
                   (galois_group(fraction_ring r,l) h)
                   (subgroup_generated
                     (subgroup_generated (unit_group l)
                       {u | ring_unit l u /\
                            integral_element (r,l)
                             (h o ring_fractionate r {a | ring_regular r a})
                             u /\
                            integral_element (r,l)
                             (h o ring_fractionate r {a | ring_regular r a})
                             (ring_inv l u)}) v,
                    \n x. group_zpow
                           (subgroup_generated (unit_group l)
                             {u | ring_unit l u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a}) u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a})
                                   (ring_inv l u)}) x n)
                   (\f x. f x))) /\
                trivial_group
                 (FST(group_tate_cohomology_minus1
                   (galois_group(fraction_ring r,l) h)
                   (subgroup_generated
                     (subgroup_generated (unit_group l)
                       {u | ring_unit l u /\
                            integral_element (r,l)
                             (h o ring_fractionate r {a | ring_regular r a})
                             u /\
                            integral_element (r,l)
                             (h o ring_fractionate r {a | ring_regular r a})
                             (ring_inv l u)}) v,
                    \n x. group_zpow
                           (subgroup_generated (unit_group l)
                             {u | ring_unit l u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a}) u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a})
                                   (ring_inv l u)}) x n)
                   (\f x. f x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID; principal_ideal; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_SUBMODULE_INTEGRAL_UNITS) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[finite_extension]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    ASSUME_TAC(CONJUNCT2(REWRITE_RULE[group_submodule] th))) THEN
  MP_TAC(SPEC_ALL DVR_FRACTION_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DVR_INTEGRAL_CLOSURE_NORMAL_BASIS_LATTICE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:B` (X_CHOOSE_THEN `lat0:B->bool`
   (X_CHOOSE_THEN `lat:B->bool` (X_CHOOSE_THEN `n:num`
     STRIP_ASSUME_TAC)))) THEN
  ABBREV_TAC
   `j = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN
   `(w:B) IN ring_carrier l /\
    (!a:A. a IN ring_carrier r ==> (j:A->B) a IN ring_carrier l)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_ELEMENT_IN_CARRIER; RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lat0 SUBSET ring_carrier l /\ ring_0 l IN lat0 /\
    (!x y:B. x IN lat0 /\ y IN lat0 ==> ring_add l x y IN lat0) /\
    (!a x:B. a IN ring_carrier r /\ x IN lat0
             ==> ring_mul l ((j:A->B) a) x IN lat0) /\
    lat SUBSET ring_carrier l /\ ring_0 l IN lat /\
    (!x y:B. x IN lat /\ y IN lat ==> ring_add l x y IN lat) /\
    (!x:B. x IN lat ==> ring_neg l x IN lat) /\
    (!a x:B. a IN ring_carrier r /\ x IN lat
             ==> ring_mul l ((j:A->B) a) x IN lat)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SPAN_SUBSET; RING_SPAN_0; RING_SPAN_ADD; RING_SPAN_NEG; RING_SPAN_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `lat0:B->bool`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `lat:B->bool`)) THEN
  ABBREV_TAC `os = {x | integral_element (r,l) (j:A->B) x}` THEN
  SUBGOAL_THEN
   `{u | ring_unit l u /\ integral_element (r,l) (j:A->B) u /\
         integral_element (r,l) j (ring_inv l u)} =
    {u | ring_unit l u /\ u IN os /\ ring_inv l u IN os}`
  ASSUME_TAC THENL
   [EXPAND_TAC "os" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
    ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `(os:B->bool) subring_of l /\ (j:A->B) t IN os /\
    (!a:A. a IN ring_carrier r ==> j a IN os) /\
    lat SUBSET os /\
    (!x:B. x IN os
           ==> ring_mul l (ring_pow l (j t) n) x IN lat) /\
    (!k. (h:(A#A->bool)->B)
           (ring_fractionate r {a:A | ring_regular r a} (ring_pow r t k)) =
         ring_pow l (j t) k)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!k. (h:(A#A->bool)->B)
            (ring_fractionate r {a:A | ring_regular r a} (ring_pow r t k)) =
          ring_pow l ((j:A->B) t) k`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN
       `(h:(A#A->bool)->B)
          (ring_fractionate r {a:A | ring_regular r a} (ring_pow r t k)) =
        (j:A->B)(ring_pow r t k)`
      SUBST1_TAC THENL [EXPAND_TAC "j" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
      FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_POW th]) o
        check ((=) `ring_homomorphism(r:A ring,l:B ring) j` o concl));
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "os" THEN REWRITE_TAC[IN_ELIM_THM; SUBSET] THEN
    ASM_SMT_TAC[INTEGRAL_CLOSURE_SUBRING; INTEGRAL_ELEMENT_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f:B->B. f IN group_carrier(galois_group(fraction_ring r,l)
                                  (h:(A#A->bool)->B))
             ==> ring_homomorphism(l,l) f /\
                 (!x. x IN os ==> f x IN os) /\ f((j:A->B) t) = j t`
  ASSUME_TAC THENL
   [X_GEN_TAC `f:B->B` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL GALOIS_GROUP_INTEGRAL_ELEMENT) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "os" THEN ASM_SMT_TAC[GALOIS_GROUP_RING_HOMOMORPHISM_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC `tu = (j:A->B) t` THEN
  ABBREV_TAC `gg = galois_group(fraction_ring r,l) (h:(A#A->bool)->B)` THEN
  ABBREV_TAC
   `ou = {u | ring_unit l u /\ (u:B) IN os /\ ring_inv l u IN os}` THEN
  SUBGOAL_THEN
   `(tu:B) IN os /\ tu IN ring_carrier l /\
    (!x:B. x IN lat0 ==> ring_mul l tu x IN lat0) /\
    (!x:B. x IN lat ==> ring_mul l tu x IN lat) /\
    (!f:B->B. f IN group_carrier gg ==> f tu = tu)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "tu" THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[subring_of; SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fraction_ring r:(A#A->bool)ring`; `l:B ring`; `h:(A#A->bool)->B`;
    `s:B->B`; `os:B->bool`; `tu:B`; `lat0:B->bool`; `lat:B->bool`; `n:num`]
   GALOIS_LATTICE_LEVELS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lv:num->B->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  SUBGOAL_THEN
   `~(ring_of_num (fraction_ring r)
       (extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)) =
      ring_0(fraction_ring r))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; RING_MONOMORPHISM_FRACTIONATE; RING_CHAR_EQ_0;
     EXTENSION_DEGREE_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`;
    `extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
    `g:num->B`] INTEGRAL_CLOSURE_FREE_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `wb:num->B` (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL
   [`r:A ring`; `subring_generated l (os:B->bool)`; `j:A->B`;
    `extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
    `wb:num->B`; `t:A`] ADICALLY_COMPLETE_FREE_BASIS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_HOMOMORPHISM_INTO_SUBRING THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
    ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL [`l:B ring`; `os:B->bool`; `tu:B`]
    ADICALLY_COMPLETE_SUBRING_PRINCIPAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  SUBGOAL_THEN `!x:B. x IN lv 0 ==> ring_add l (ring_1 l) x IN ou`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?a:B. a IN os /\ x = ring_mul l tu a`
     (X_CHOOSE_THEN `a:B` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))
    THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "ou" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `vu = \j. {u:B | u IN ou /\ ring_sub l u (ring_1 l) IN
                    (lv:num->B->bool) j}` THEN
  MP_TAC(ISPECL
   [`fraction_ring r:(A#A->bool)ring`; `l:B ring`; `h:(A#A->bool)->B`;
    `s:B->B`; `os:B->bool`; `lv:num->B->bool`; `ou:B->bool`;
    `vu:num->B->bool`] GALOIS_LATTICE_UNIT_STEPS) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN
     `!j. (vu:num->B->bool) j =
          {u | u IN ou /\ ring_sub l u (ring_1 l) IN lv j}`
    ASSUME_TAC THENL [EXPAND_TAC "vu" THEN REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(!j u:B. u IN (vu:num->B->bool) j
             ==> u IN ou /\ ring_sub l u (ring_1 l) IN (lv:num->B->bool) j) /\
    (!j u:B. u IN ou /\ ring_sub l u (ring_1 l) IN lv j ==> u IN vu j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "vu" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B. a IN os
          ==> ring_add l (ring_1 l) (ring_mul l (ring_pow l tu (2 * n + 1)) a)
              IN vu 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN
     `ring_mul l (ring_pow l tu (2 * n + 1)) a IN lv 0 /\
      ring_mul l (ring_pow l tu (2 * n + 1)) a IN ring_carrier (l:B ring)`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[RING_RULE
     `x IN ring_carrier l
      ==> ring_sub l (ring_add l (ring_1 l) x) (ring_1 l) = x:B`];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`fraction_ring r:(A#A->bool)ring`; `l:B ring`; `h:(A#A->bool)->B`;
    `s:B->B`; `os:B->bool`; `tu:B`; `ou:B->bool`; `vu:num->B->bool`]
   GALOIS_UNIT_FILTRATION_TATE_TRIVIAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[];
      EXISTS_TAC `2 * n + 1` THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  SUBGOAL_THEN
   `(h:(A#A->bool)->B)(ring_fractionate r {a:A | ring_regular r a} t) = tu`
  ASSUME_TAC THENL
   [EXPAND_TAC "tu" THEN EXPAND_TAC "j" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(ring_carrier(quotient_ring (subring_generated l os)
     (ideal_generated (subring_generated l os)
       {ring_pow l (tu:B) (2 * n + 1)})))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`;
      `extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
      `g:num->B`; `m:A->bool`; `t:A`]
      COMPLETE_DVR_INTEGRAL_CLOSURE_RAMIFICATION_INERTIA) THEN
    ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `M0:B->bool` (X_CHOOSE_THEN `ed:num`
      (X_CHOOSE_THEN `fd:num` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `ed:num`)) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `fd:num`)) THEN
    SUBGOAL_THEN
     `noetherian_ring(subring_generated l (os:B->bool)) /\
      ring_ideal (subring_generated l os) M0`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC PID_IMP_NOETHERIAN_RING THEN
        MP_TAC(ISPECL
         [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`;
          `extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
          `g:num->B`; `m:A->bool`] COMPLETE_DVR_INTEGRAL_CLOSURE) THEN
        ANTS_TAC THEN ASM_REWRITE_TAC[] THEN
        SIMP_TAC[DVR];
        ASM_SMT_TAC[MAXIMAL_IMP_RING_IDEAL]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ideal_generated (subring_generated l os)
        {ring_pow l (tu:B) (2 * n + 1)} =
      ideal_pow (subring_generated l os) M0 (ed * (2 * n + 1))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[CARRIER_SUBRING_GENERATED_SUBRING; IDEAL_POW_MUL; RING_IDEAL_IMP_SUBSET;
       IDEAL_POW_PRINCIPAL; RING_POW_SUBRING_GENERATED];
      ASM_SIMP_TAC[FINITE_QUOTIENT_RING_IDEAL_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ou:B->bool) subgroup_of unit_group l /\
    (vu:num->B->bool) 0 SUBSET ou /\ vu 0 subgroup_of unit_group l /\
    vu 0 subgroup_of subgroup_generated (unit_group l) ou`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP; FST; SUBGROUP_OF_SUBGROUP_GENERATED_EQ;
     CARRIER_SUBGROUP_GENERATED_SUBGROUP];
    ALL_TAC] THEN
  EXISTS_TAC `(vu:num->B->bool) 0` THEN
  ASM_SIMP_TAC[SUBGROUP_GENERATED_IDEMPOT] THEN CONJ_TAC THENL
   [REWRITE_TAC[group_submodule; submodule] THEN
    ASM_SIMP_TAC[IN_SUBGROUP_ZPOW];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_INDEX_UNIT_CONGRUENCE_SUBGROUP THEN
  MAP_EVERY EXISTS_TAC [`os:B->bool`; `ring_pow l (tu:B) (2 * n + 1)`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Herbrand quotients of local units. Let O be the integral closure of a     *)
(* complete DVR r with finite residue field and ring_char r = 0 in a finite  *)
(* Galois extension l of K with cyclic group G. The normalized valuation v   *)
(* of the DVR O, ANT's dedekind_valuation at its maximal ideal, is           *)
(* G-invariant on l^x, with kernel O^x and v(p) = 1 for some p IN O          *)
(* (GALOIS_DVR_VALUATION). By the submodule of finite index of Section 6,    *)
(* the Herbrand quotient of O^x is 1                                         *)
(* (GROUP_HERBRAND_QUOTIENT_INTEGRAL_UNITS).                                 *)
(* The exact sequence 1 -> O^x -> l^x -> Z -> 0 given by v, with G acting    *)
(* trivially on Z (GROUP_TATE_COHOMOLOGY_TRIVIAL_INTEGERS of                 *)
(* Algebra/tate_cohomology.ml), then gives h(l^x) = |G|, as finite Tate      *)
(* groups with CARD H^0 = |G| CARD H^-1                                      *)
(* (GROUP_HERBRAND_QUOTIENT_GALOIS_UNIT_GROUP), and with Hilbert's Theorem   *)
(* 90 in Tate form H^0(G, l^x) has |G| elements                              *)
(* (GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP).                              *)
(* So does H^2(G, l^x), which is isomorphic to H^0 for cyclic G by the       *)
(* periodicity map (GROUP_COHOMOLOGY_2_CYCLIC of                             *)
(* Algebra/tate_cohomology.ml), and this is                                  *)
(* GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_CYCLIC.                              *)
(* For unramified l/K, H^0(G, l^x) is cyclic, generated by the class of a    *)
(* uniformizer t of r: for an invariant unit y, y / t^v(y) is an invariant   *)
(* unit of O, so a norm by GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED   *)
(* (GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP_UNRAMIFIED, with the generic   *)
(* CYCLIC_QUOTIENT_GROUP_GENERATOR: G / n is cyclic when every element is a  *)
(* power of x modulo n). Hence H^2(G, l^x) is cyclic of order |G|            *)
(* (GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_UNRAMIFIED).                        *)
(* ------------------------------------------------------------------------- *)

let GALOIS_DVR_VALUATION = prove
 (`!(k:A ring) (l:B ring) (h:A->B) os M.
        os subring_of l /\ DVR(subring_generated l os) /\
        field_of_fractions (subring_generated l os,l) I /\
        maximal_ideal (subring_generated l os) M /\
        (!f x. f IN group_carrier(galois_group(k,l) h) /\ x IN os
               ==> f x IN os)
        ==> (!x y. x IN ring_carrier l /\ ~(x = ring_0 l) /\
                   y IN ring_carrier l /\ ~(y = ring_0 l)
                   ==> dedekind_valuation (subring_generated l os,l) I M
                        (ring_mul l x y) =
                       dedekind_valuation (subring_generated l os,l) I M x +
                       dedekind_valuation (subring_generated l os,l) I M y) /\
            (!x. x IN ring_carrier l /\ ~(x = ring_0 l)
                 ==> (dedekind_valuation (subring_generated l os,l) I M x =
                      &0 <=>
                      ring_unit l x /\ x IN os /\ ring_inv l x IN os)) /\
            (?p. p IN os /\ ~(p = ring_0 l) /\
                 dedekind_valuation (subring_generated l os,l) I M p = &1) /\
            (!f x. f IN group_carrier(galois_group(k,l) h) /\
                   x IN ring_carrier l /\ ~(x = ring_0 l)
                   ==> dedekind_valuation (subring_generated l os,l) I M
                        (f x) =
                       dedekind_valuation (subring_generated l os,l) I M x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_GENERATED_SUBRING_CLAUSES) THEN
  ABBREV_TAC `bs = subring_generated (l:B ring) os` THEN
  SUBGOAL_THEN
   `dedekind_domain(bs:B ring) /\ prime_ideal bs M /\ ~(M = {ring_0 bs}) /\
    ring_ideal bs M /\ M SUBSET os /\ field(l:B ring) /\
    ring_monomorphism(bs,l) (I:B->B)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IMP_RING_IDEAL; MAXIMAL_IDEAL_0;
     DVR; RING_IDEAL_IMP_SUBSET; field_of_fractions];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SUBRING_OF_CLOSED) THEN
  MP_TAC(ISPECL [`bs:B ring`; `l:B ring`; `I:B->B`; `M:B->bool`]
    DVR_DEDEKIND_VALUATION) THEN
  ASM_REWRITE_TAC[IMAGE_I] THEN
  DISCH_THEN(LABEL_TAC "vunit" o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!x:B. x IN ring_carrier l /\ ~(x = ring_0 l)
          ==> (dedekind_valuation (bs,l) I M x = &0 <=>
               ring_unit l x /\ x IN os /\ ring_inv l x IN os)`
  (LABEL_TAC "v0") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "vunit" (MP_TAC o SPEC `x:B` o REWRITE_RULE[EXTENSION;
      IN_ELIM_THM]) THEN
    ASM_SMT_TAC[RING_UNIT_SUBRING_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:B. x IN ring_carrier l /\ ~(x = ring_0 l) /\
            y IN ring_carrier l /\ ~(y = ring_0 l)
            ==> dedekind_valuation (bs,l) I M (ring_mul l x y) =
                dedekind_valuation (bs,l) I M x +
                dedekind_valuation (bs,l) I M y`
  (LABEL_TAC "vmul") THENL
   [ASM_SMT_TAC[DEDEKIND_VALUATION_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?p:B. p IN os /\ ~(p = ring_0 l) /\ ideal_generated bs {p} = M`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID; principal_ideal; IDEAL_GENERATED_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:B. z IN M <=> ?c. c IN os /\ z = ring_mul l p c`
  (LABEL_TAC "Mm") THENL
   [MP_TAC(ISPECL [`bs:B ring`; `p:B`] IDEAL_GENERATED_SING_ALT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:B. q IN os /\ ~(q = ring_0 l) /\ ideal_generated bs {q} = M
          ==> dedekind_valuation (bs,l) I M q = &1`
  (LABEL_TAC "vp") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`bs:B ring`; `l:B ring`; `I:B->B`; `M:B->bool`; `q:B`]
      DEDEKIND_VALUATION_IMAGE) THEN
    ASM_REWRITE_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IDEAL_VALUATION_PRIME];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "vmul" ACCEPT_TAC;
    USE_THEN "v0" ACCEPT_TAC;
    EXISTS_TAC `p:B` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_automorphism l (f:B->B) /\ ring_homomorphism(l,l) f /\
    (!y:B. y IN ring_carrier l ==> f y IN ring_carrier l) /\
    (!y:B. y IN ring_carrier l /\ ~(y = ring_0 l) ==> ~(f y = ring_0 l)) /\
    IMAGE f os = os /\ ring_isomorphism(bs,bs) f`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME
     `(f:B->B) IN group_carrier(galois_group(k,l) (h:A->B))`) THEN
    REWRITE_TAC[IN_GALOIS_GROUP] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_homomorphism(l:B ring,l) f` ASSUME_TAC THENL
     [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `ring_monomorphism(l:B ring,l) f` ASSUME_TAC THENL
       [ASM_SMT_TAC[ring_automorphism; RING_ISOMORPHISM_IMP_MONOMORPHISM];
        ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `bs:B ring`; `f:B->B`]
      GALOIS_GROUP_SUBRING_IMAGE) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!u:B. ring_unit l u /\ u IN os /\ ring_inv l u IN os
          ==> ring_unit l (f u) /\ f u IN os /\ ring_inv l (f u) IN os`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_HOMOMORPHIC_IMAGE; RING_HOMOMORPHISM_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `dedekind_valuation (bs,l) I M ((f:B->B) p) = &1`
  ASSUME_TAC THENL
   [USE_THEN "vp" MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `IMAGE (f:B->B) M = M` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`h:A->B`; `k:A ring`; `l:B ring`; `bs:B ring`;
                     `f:B->B`; `M:B->bool`] GALOIS_GROUP_PRIME_IDEAL_IMAGE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_SIMP_TAC[];
        ALL_TAC] THEN
      ASM_SMT_TAC[DVR; local_ring];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`bs:B ring`; `bs:B ring`; `f:B->B`; `{p:B}`]
      IDEAL_GENERATED_BY_EPIMORPHIC_IMAGE) THEN
    ASM_SIMP_TAC[RING_ISOMORPHISM_IMP_EPIMORPHISM; IMAGE_CLAUSES;
                 SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p:B) IN ring_carrier l /\ ring_inv l p IN ring_carrier l /\
    ~(ring_inv l p = ring_0 l) /\ ring_mul l (ring_inv l p) p = ring_1 l`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; FIELD_INV_EQ_0; FIELD_MUL_LINV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a:B. a IN os /\ ~(a = ring_0 l)
          ==> dedekind_valuation (bs,l) I M ((f:B->B) a) =
              dedekind_valuation (bs,l) I M a`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?n. dedekind_valuation (bs,l) (I:B->B) M a = &n`
    (X_CHOOSE_TAC `n:num`) THENL
     [MP_TAC(ISPECL [`bs:B ring`; `l:B ring`; `I:B->B`; `M:B->bool`; `a:B`]
        DEDEKIND_VALUATION_IMAGE) THEN
      ASM_REWRITE_TAC[I_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul l a (ring_pow l (ring_inv l p) n) IN ring_carrier l /\
      ~(ring_mul l a (ring_pow l (ring_inv l p) n) = ring_0 l) /\
      ring_pow l (ring_inv l p) n IN ring_carrier l /\
      ~(ring_pow l (ring_inv l p) n = ring_0 l) /\
      a = ring_mul l (ring_mul l a (ring_pow l (ring_inv l p) n))
                     (ring_pow l p n):B`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_MUL; RING_POW; FIELD_MUL_EQ_0; FIELD_POW_EQ_0] THEN
      SUBGOAL_THEN
       `ring_mul l (ring_pow l (ring_inv l p) n) (ring_pow l p n) =
        ring_1 l:B`
      MP_TAC THENL
       [ASM_SIMP_TAC[GSYM RING_MUL_POW; RING_POW_ONE]; ALL_TAC] THEN
      UNITCOH_RING_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `u = ring_mul l a (ring_pow l (ring_inv l p) n):B` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `a:B`)) THEN
    SUBGOAL_THEN
     `(f:B->B)(ring_mul l u (ring_pow l p n)) =
      ring_mul l (f u) (ring_pow l (f p) n)`
    SUBST1_TAC THENL
     [FIRST_ASSUM((fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
                                          MATCH_MP RING_HOMOMORPHISM_POW th]) o
        check (fun th -> concl th = `ring_homomorphism(l:B ring,l) f`));
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_POW; FIELD_POW_EQ_0; DEDEKIND_VALUATION_POW; DEDEKIND_VALUATION_INV];
    ALL_TAC] THEN
  MP_TAC(ASSUME `field_of_fractions (bs,l) (I:B->B)`) THEN
  REWRITE_TAC[field_of_fractions; I_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `x:B` o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SMT_TAC[FIELD_MUL_EQ_0; RING_HOMOMORPHISM_MUL]);;

let GROUP_HERBRAND_QUOTIENT_INTEGRAL_UNITS = prove
 (`!r (l:B ring) h m s.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s IN group_carrier(galois_group(fraction_ring r,l) h) /\
        subgroup_generated (galois_group(fraction_ring r,l) h) {s} =
        galois_group(fraction_ring r,l) h
        ==> FINITE(group_carrier
             (FST(group_tate_cohomology_0 (galois_group(fraction_ring r,l) h)
                   (subgroup_generated (unit_group l)
                     {u | ring_unit l u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a:A | ring_regular r a})
                           u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a})
                           (ring_inv l u)},
                    \n x. group_zpow
                           (subgroup_generated (unit_group l)
                             {u | ring_unit l u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a}) u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a})
                                   (ring_inv l u)}) x n)
                   (\f x. f x)))) /\
            FINITE(group_carrier
             (FST(group_tate_cohomology_minus1
                   (galois_group(fraction_ring r,l) h)
                   (subgroup_generated (unit_group l)
                     {u | ring_unit l u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a}) u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a})
                           (ring_inv l u)},
                    \n x. group_zpow
                           (subgroup_generated (unit_group l)
                             {u | ring_unit l u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a}) u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a})
                                   (ring_inv l u)}) x n)
                   (\f x. f x)))) /\
            CARD(group_carrier
             (FST(group_tate_cohomology_0 (galois_group(fraction_ring r,l) h)
                   (subgroup_generated (unit_group l)
                     {u | ring_unit l u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a}) u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a})
                           (ring_inv l u)},
                    \n x. group_zpow
                           (subgroup_generated (unit_group l)
                             {u | ring_unit l u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a}) u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a})
                                   (ring_inv l u)}) x n)
                   (\f x. f x)))) =
            CARD(group_carrier
             (FST(group_tate_cohomology_minus1
                   (galois_group(fraction_ring r,l) h)
                   (subgroup_generated (unit_group l)
                     {u | ring_unit l u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a}) u /\
                          integral_element (r,l)
                           (h o ring_fractionate r {a | ring_regular r a})
                           (ring_inv l u)},
                    \n x. group_zpow
                           (subgroup_generated (unit_group l)
                             {u | ring_unit l u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a}) u /\
                                  integral_element (r,l)
                                   (h o ring_fractionate r
                                          {a | ring_regular r a})
                                   (ring_inv l u)}) x n)
                   (\f x. f x))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_FINITE_INDEX) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  ASM_SMT_TAC[GROUP_SUBMODULE_INTEGRAL_UNITS; finite_extension; module_on;
    GROUP_SUBMODULE_IMP_GROUP_MODULE; GROUP_MODULE_GALOIS_UNIT_GROUP; TRIVIAL_GROUP_HAS_SIZE_1;
    HAS_SIZE; cyclic_group; GROUP_HERBRAND_QUOTIENT_SUBMODULE; FINITE_GALOIS_GROUP]);;

let GROUP_HERBRAND_QUOTIENT_GALOIS_UNIT_GROUP = prove
 (`!(r:A ring) (l:B ring) h m s.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s IN group_carrier(galois_group(fraction_ring r,l) h) /\
        subgroup_generated (galois_group(fraction_ring r,l) h) {s} =
        galois_group(fraction_ring r,l) h
        ==> FINITE(group_carrier
             (FST(group_tate_cohomology_0 (galois_group(fraction_ring r,l) h)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x)))) /\
            FINITE(group_carrier
             (FST(group_tate_cohomology_minus1
                   (galois_group(fraction_ring r,l) h)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x)))) /\
            CARD(group_carrier
             (FST(group_tate_cohomology_0 (galois_group(fraction_ring r,l) h)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x)))) =
            CARD(group_carrier(galois_group(fraction_ring r,l) h)) *
            CARD(group_carrier
             (FST(group_tate_cohomology_minus1
                   (galois_group(fraction_ring r,l) h)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_HERBRAND_QUOTIENT_INTEGRAL_UNITS) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  MP_TAC(SPEC_ALL GROUP_SUBMODULE_INTEGRAL_UNITS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[finite_extension]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL DVR_FRACTION_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `g:num->B` o
    MATCH_MP FINITE_EXTENSION_FREE_BASIS) THEN
  SUBGOAL_THEN
   `~(ring_of_num (fraction_ring r)
       (extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)) =
      ring_0(fraction_ring r))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; RING_MONOMORPHISM_FRACTIONATE; RING_CHAR_EQ_0;
     EXTENSION_DEGREE_EQ_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`;
    `extension_degree(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
    `g:num->B`; `m:A->bool`] COMPLETE_DVR_INTEGRAL_CLOSURE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `M:B->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC)) o CONJUNCT2)) THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; DISCH_TAC] THEN
  ABBREV_TAC
   `j = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  SUBGOAL_THEN `{x | integral_element (r,l) (j:A->B) x} subring_of l`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INTEGRAL_CLOSURE_SUBRING]; ALL_TAC] THEN
  ABBREV_TAC `os = {x | integral_element (r,l) (j:A->B) x}` THEN
  SUBGOAL_THEN
   `!f x:B. f IN group_carrier(galois_group(fraction_ring(r:A ring),l)
                                 (h:(A#A->bool)->B)) /\
            x IN os ==> f x IN os`
  ASSUME_TAC THENL
   [EXPAND_TAC "os" THEN ASM_SMT_TAC[GALOIS_GROUP_INTEGRAL_ELEMENT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{u | ring_unit l u /\ integral_element (r,l) (j:A->B) u /\
         integral_element (r,l) j (ring_inv l u)} =
    {u | ring_unit l u /\ u IN os /\ ring_inv l u IN os}`
  ASSUME_TAC THENL
   [EXPAND_TAC "os" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
    ASSUME_TAC th) THEN
  ABBREV_TAC
   `ou = {u | ring_unit l u /\ (u:B) IN os /\ ring_inv l u IN os}` THEN
  ABBREV_TAC `gg = galois_group(fraction_ring r,l) (h:(A#A->bool)->B)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "h1"))) THEN
  MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                 `h:(A#A->bool)->B`; `os:B->bool`; `M:B->bool`]
    GALOIS_DVR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `vl = dedekind_valuation (subring_generated l os,l) (I:B->B) M` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vmul") (CONJUNCTS_THEN2
    (LABEL_TAC "v0") (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `p:B` STRIP_ASSUME_TAC) (LABEL_TAC "vg")))) THEN
  SUBGOAL_THEN `(ou:B->bool) subgroup_of unit_group l` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_SUBMODULE_IMP_SUBGROUP) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring gg
     (subgroup_generated (unit_group l) ou,
      \n x. group_zpow (unit_group l) x n)
     (\f x:B. f x) /\
    group_module integer_ring gg
     (unit_group l,\n x. group_zpow (unit_group l) x n) (\f x:B. f x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; module_on; GROUP_SUBMODULE_IMP_GROUP_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `gg:(B->B)group` (REWRITE_RULE[module_on; zmodule; group_div] GROUP_TATE_COHOMOLOGY_TRIVIAL_INTEGERS)) THEN
  ASM_REWRITE_TAC[TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group l,integer_group) (vl:B->int)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; INTEGER_GROUP; SUBSET; IN_UNIV; IN_ELIM_THM;
      FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:B n. ring_unit l x
            ==> vl(group_zpow (unit_group l) x n) = n * vl x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`unit_group(l:B ring)`; `integer_group`; `vl:B->int`]
      GROUP_HOMOMORPHISM_ZPOW) THEN
    ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; GROUP_ZPOW_INTEGER_GROUP] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module_homomorphism integer_ring gg
     ((subgroup_generated (unit_group l) ou,
       \n x. group_zpow (unit_group l) x n),
      (unit_group l,\n x. group_zpow (unit_group l) x n))
     ((\f x:B. f x),(\f x:B. f x)) (\x. x) /\
    group_module_homomorphism integer_ring gg
     ((unit_group l,\n x. group_zpow (unit_group l) x n),
      (integer_group,\n x. group_zpow integer_group x n))
     ((\f x:B. f x),(\g x:int. x)) vl`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[group_module_homomorphism; module_homomorphism; GROUP_HOMOMORPHISM_INCLUSION;
      UNIT_GROUP; IN_ELIM_THM; GROUP_ZPOW_INTEGER_GROUP; FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `short_exact_module_sequence integer_ring
     ((subgroup_generated (unit_group l) ou,
       \n x. group_zpow (unit_group l) x n),
      (unit_group l,\n x. group_zpow (unit_group l) x n),
      (integer_group,\n x. group_zpow integer_group x n))
     ((\x:B. x),vl)`
  ASSUME_TAC THENL
   [REWRITE_TAC[SHORT_EXACT_MODULE_SEQUENCE] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_module_homomorphism]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[group_module_homomorphism]; ALL_TAC] THEN
    ASM_SIMP_TAC[SHORT_EXACT_SEQUENCE; GROUP_MONOMORPHISM_INCLUSION; group_epimorphism; group_image;
      group_kernel; CARRIER_SUBGROUP_GENERATED_SUBGROUP; IMAGE_ID; UNIT_GROUP; INTEGER_GROUP;
      EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `n:int` THEN
      SUBGOAL_THEN `ring_unit l (p:B)` ASSUME_TAC THENL
       [ASM_SMT_TAC[FIELD_UNIT; subring_of]; ALL_TAC] THEN
      EXISTS_TAC `group_zpow (unit_group l) (p:B) n` THEN
      ASM_SIMP_TAC[INT_MUL_RID] THEN
      MP_TAC(ISPECL [`unit_group(l:B ring)`; `p:B`; `n:int`] GROUP_ZPOW) THEN
      ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM];
      X_GEN_TAC `x:B` THEN EXPAND_TAC "ou" THEN ASM_SMT_TAC[FIELD_UNIT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `cyclic_group(gg:(B->B)group)` ASSUME_TAC THENL
   [ASM_SMT_TAC[cyclic_group];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `gg:(B->B)group`;
    `(subgroup_generated (unit_group l) ou,
      \n x. group_zpow (unit_group l) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`;
    `(unit_group l,\n x. group_zpow (unit_group l) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`;
    `(integer_group,\n x. group_zpow integer_group x n):
     int group#(int->int->int)`;
    `\g:B->B x:int. x`; `\x:B. x`; `vl:B->int`]
   GROUP_HERBRAND_QUOTIENT_MULTIPLICATIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `c = CARD(group_carrier(FST(group_tate_cohomology_minus1 gg
              (subgroup_generated (unit_group l) ou,
               \n x. group_zpow (unit_group l) x n) (\f x:B. f x))))` THEN
  SUBGOAL_THEN `~(c = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && is_binary "*" (lhs(concl th)))) THEN
  REWRITE_TAC[MULT_CLAUSES] THEN
  ONCE_REWRITE_TAC[ARITH_RULE `b * c * d:num = (d * b) * c`] THEN
  ASM_REWRITE_TAC[EQ_MULT_RCANCEL]);;

let GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP = prove
 (`!(r:A ring) (l:B ring) h m s.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s IN group_carrier(galois_group(fraction_ring r,l) h) /\
        subgroup_generated (galois_group(fraction_ring r,l) h) {s} =
        galois_group(fraction_ring r,l) h
        ==> group_carrier
             (FST(group_tate_cohomology_0 (galois_group(fraction_ring r,l) h)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x)))
            HAS_SIZE CARD(group_carrier(galois_group(fraction_ring r,l) h))`,
  ASM_SMT_TAC[GROUP_HERBRAND_QUOTIENT_GALOIS_UNIT_GROUP;
    GROUP_TATE_COHOMOLOGY_MINUS1_GALOIS_UNIT_GROUP; TRIVIAL_GROUP_HAS_SIZE_1; HAS_SIZE]);;

let GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_CYCLIC = prove
 (`!(r:A ring) (l:B ring) h m s.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s IN group_carrier(galois_group(fraction_ring r,l) h) /\
        subgroup_generated (galois_group(fraction_ring r,l) h) {s} =
        galois_group(fraction_ring r,l) h
        ==> group_carrier
             (FST(group_cohomology (galois_group(fraction_ring r,l) h)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x) 2))
            HAS_SIZE CARD(group_carrier(galois_group(fraction_ring r,l) h))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP) THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC CARD_HAS_SIZE_CONG THEN
  MATCH_MP_TAC ISOMORPHIC_GROUP_CARD_EQ THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC
   `group_periodicity_map
     (galois_group(fraction_ring(r:A ring),l) (h:(A#A->bool)->B))
     (unit_group l,\n x. group_zpow (unit_group l) x n) (\f x:B. f x)
     (s:B->B)` THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `galois_group(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
    `(unit_group l,\n x. group_zpow (unit_group l) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`; `s:B->B`] GROUP_COHOMOLOGY_2_CYCLIC) THEN
  ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FINITE_GALOIS_GROUP] THEN
  MESON_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM; FST]);;

let CYCLIC_QUOTIENT_GROUP_GENERATOR = prove
 (`!G n (x:A).
        n normal_subgroup_of G /\ x IN group_carrier G /\
        (!y. y IN group_carrier G
             ==> ?k. group_div G y (group_zpow G x k) IN n)
        ==> cyclic_group(quotient_group G n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CYCLIC_GROUP] THEN
  EXISTS_TAC `right_coset G n (x:A)` THEN
  ASM_SIMP_TAC[QUOTIENT_GROUP; QUOTIENT_GROUP_ZPOW] THEN
  ASM_SMT_TAC[RIGHT_COSET_EQ; GROUP_ZPOW; NORMAL_SUBGROUP_IMP_SUBGROUP]);;

let GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP_UNRAMIFIED = prove
 (`!(r:A ring) (l:B ring) h m s Q.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s IN group_carrier(galois_group(fraction_ring r,l) h) /\
        subgroup_generated (galois_group(fraction_ring r,l) h) {s} =
        galois_group(fraction_ring r,l) h /\
        maximal_ideal
         (subring_generated l
           {x | integral_element (r,l)
                 (h o ring_fractionate r {a:A | ring_regular r a}) x}) Q /\
        group_carrier
         (inertia_group(fraction_ring r,l) h
           (subring_generated l
             {x | integral_element (r,l)
                   (h o ring_fractionate r {a | ring_regular r a}) x}) Q) =
        {I}
        ==> cyclic_group
             (FST(group_tate_cohomology_0 (galois_group(fraction_ring r,l) h)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o
    MATCH_MP GROUP_TATE_COHOMOLOGY_INTEGRAL_UNITS_UNRAMIFIED) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  REWRITE_TAC[GROUP_ZPOW_SUBGROUP_GENERATED] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?t:A. t IN ring_carrier r /\ ideal_generated r {t} = m`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[DVR; PID; principal_ideal; MAXIMAL_IMP_RING_IDEAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`r:A ring`; `l:B ring`; `h:(A#A->bool)->B`; `m:A->bool`; `t:A`;
    `{x | integral_element (r,l)
           ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})
           x}`;
    `subring_generated l
      {x | integral_element (r,l)
            ((h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a})
            x}`;
    `Q:B->bool`] COMPLETE_DVR_UNRAMIFIED_GALOIS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL DVR_FRACTION_FIELD_FINITE_EXTENSION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL INTEGRAL_CLOSURE_FIELD_OF_FRACTIONS) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_ALGEBRAIC_EXTENSION]; DISCH_TAC] THEN
  MP_TAC(SPEC_ALL GROUP_SUBMODULE_INTEGRAL_UNITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC
   `j = (h:(A#A->bool)->B) o ring_fractionate r {a:A | ring_regular r a}` THEN
  ABBREV_TAC `os = {x | integral_element (r,l) (j:A->B) x}` THEN
  SUBGOAL_THEN
   `{u | ring_unit l u /\ integral_element (r,l) (j:A->B) u /\
         integral_element (r,l) j (ring_inv l u)} =
    {u | ring_unit l u /\ u IN os /\ ring_inv l u IN os}`
  ASSUME_TAC THENL
   [EXPAND_TAC "os" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
    ASSUME_TAC th) THEN
  ABBREV_TAC
   `ou = {u | ring_unit l u /\ (u:B) IN os /\ ring_inv l u IN os}` THEN
  ABBREV_TAC `gg = galois_group(fraction_ring r,l) (h:(A#A->bool)->B)` THEN
  ABBREV_TAC
   `tu = (h:(A#A->bool)->B)(ring_fractionate r {a:A | ring_regular r a} t)` THEN
  SUBGOAL_THEN
   `!f x:B. f IN group_carrier gg /\ x IN os ==> f x IN os`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `f:B->B` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `tu:B`)) (concl th) &&
      can (find_term ((=) `os:B->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`fraction_ring r:(A#A->bool)ring`; `l:B ring`;
                 `h:(A#A->bool)->B`; `os:B->bool`; `Q:B->bool`]
    GALOIS_DVR_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `vl = dedekind_valuation (subring_generated l os,l) (I:B->B) Q` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "vmul") (CONJUNCTS_THEN2
    (LABEL_TAC "v0") (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "vg")))) THEN
  SUBGOAL_THEN
   `(tu:B) IN os /\ tu IN ring_carrier l /\ ~(tu = ring_0 l) /\
    ring_unit l tu /\ (vl:B->int) tu = &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `dedekind_domain(subring_generated l os:B ring) /\
      prime_ideal (subring_generated l os) Q /\
      ~(Q = {ring_0(subring_generated l os)}) /\
      ring_monomorphism(subring_generated l os,l) (I:B->B)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[DVR_IMP_DEDEKIND; MAXIMAL_IMP_PRIME_IDEAL; MAXIMAL_IDEAL_0; DVR;
       field_of_fractions];
      ALL_TAC] THEN
    SUBGOAL_THEN `(tu:B) IN os` ASSUME_TAC THENL
     [EXPAND_TAC "tu" THEN EXPAND_TAC "os" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN
       `(h:(A#A->bool)->B)(ring_fractionate r {a:A | ring_regular r a} t) =
        j t`
      SUBST1_TAC THENL [EXPAND_TAC "j" THEN REWRITE_TAC[o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC INTEGRAL_ELEMENT_IMAGE THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o
      MATCH_MP SUBRING_GENERATED_SUBRING_CLAUSES) THEN
    SUBGOAL_THEN `~(Q = {ring_0 l:B}) /\ ~(tu:B = ring_0 l)`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[IDEAL_GENERATED_0];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[FIELD_UNIT; subring_of]; ALL_TAC] THEN
    MP_TAC(ISPECL [`subring_generated l os:B ring`; `l:B ring`; `I:B->B`;
                   `Q:B->bool`; `tu:B`] DEDEKIND_VALUATION_IMAGE) THEN
    ASM_SIMP_TAC[I_THM] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[IDEAL_VALUATION_PRIME];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism (unit_group l,integer_group) (vl:B->int)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP; INTEGER_GROUP; SUBSET; IN_UNIV; IN_ELIM_THM;
      FIELD_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_module integer_ring gg
     (unit_group l,\n x. group_zpow (unit_group l) x n) (\f x:B. f x)`
  ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN REWRITE_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `gg:(B->B)group`;
    `(unit_group l,\n x. group_zpow (unit_group l) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`] GROUP_TATE_COHOMOLOGY_QUOTIENT_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CYCLIC_QUOTIENT_GROUP_GENERATOR THEN
  EXISTS_TAC `tu:B` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y:B. y IN group_invariants gg
                (unit_group l,\n x. group_zpow (unit_group l) x n)
                (\f x. f x) <=>
          ring_unit l y /\ !f. f IN group_carrier gg ==> f y = y`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[group_invariants; IN_ELIM_THM; UNIT_GROUP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `y:B` THEN STRIP_TAC THEN
  EXISTS_TAC `(vl:B->int) y` THEN
  REWRITE_TAC[GROUP_DIV_SUBGROUP_GENERATED; GROUP_ZPOW_SUBGROUP_GENERATED] THEN
  SUBGOAL_THEN
   `(y:B) IN group_carrier(unit_group l) /\
    tu IN group_carrier(unit_group l)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC
   `w = group_div (unit_group l) y
         (group_zpow (unit_group l) tu ((vl:B->int) y))` THEN
  SUBGOAL_THEN
   `ring_unit l (w:B) /\ !f. f IN group_carrier gg ==> f w = w`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`unit_group(l:B ring)`; `y:B`;
                     `group_zpow (unit_group l) (tu:B) ((vl:B->int) y)`]
        GROUP_DIV) THEN
      ASM_SIMP_TAC[GROUP_ZPOW; UNIT_GROUP; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_DIV; GROUP_HOMOMORPHISM_ZPOW; GROUP_ZPOW; IN_GALOIS_GROUP;
      GROUP_HOMOMORPHISM_UNIT_GROUP; ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:B) IN ou` ASSUME_TAC THENL
   [SUBGOAL_THEN `(vl:B->int) w = &0` MP_TAC THENL
     [EXPAND_TAC "w" THEN
      FIRST_ASSUM((fun th -> SIMP_TAC[MATCH_MP GROUP_HOMOMORPHISM_DIV th;
                                      MATCH_MP GROUP_HOMOMORPHISM_ZPOW th;
                                      GROUP_ZPOW;
              ASSUME `(y:B) IN group_carrier(unit_group l)`;
              ASSUME `(tu:B) IN group_carrier(unit_group l)`]) o
        check ((=) `group_homomorphism (unit_group l,integer_group)
                     (vl:B->int)` o concl)) THEN
      ASM_REWRITE_TAC[GROUP_ZPOW_INTEGER_GROUP; group_div; INTEGER_GROUP] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "v0" (MP_TAC o SPEC `w:B`) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "ou" THEN
    REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ou:B->bool) subgroup_of unit_group l /\
    (!f u:B. f IN group_carrier gg /\ u IN ou ==> f u IN ou) /\
    group_module integer_ring gg
     (subgroup_generated (unit_group l) ou,
      \n x. group_zpow (unit_group l) x n) (\f x:B. f x)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_SUBMODULE_IMP_SUBGROUP; group_submodule; module_on;
     GROUP_SUBMODULE_IMP_GROUP_MODULE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_ring`; `gg:(B->B)group`;
    `(subgroup_generated (unit_group l) ou,
      \n x. group_zpow (unit_group l) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`] TRIVIAL_GROUP_TATE_COHOMOLOGY_0) THEN
  ASM_REWRITE_TAC[SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `w:B`) THEN
  SIMP_TAC[group_invariants; IN_ELIM_THM;
           CARRIER_SUBGROUP_GENERATED_SUBGROUP;
           ASSUME `(ou:B->bool) subgroup_of unit_group l`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[group_image; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:B` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `z:B` THEN
  ASM_SMT_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; group_module_norm; GROUP_SUM_SUBGROUP_GENERATED;
    subgroup_of]);;

let GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_UNRAMIFIED = prove
 (`!(r:A ring) (l:B ring) h m s Q.
        DVR r /\ maximal_ideal r m /\ adically_complete r m /\
        FINITE(ring_carrier(quotient_ring r m)) /\ ring_char r = 0 /\
        finite_extension(fraction_ring r,l) h /\
        galois_extension(fraction_ring r,l) h /\
        s IN group_carrier(galois_group(fraction_ring r,l) h) /\
        subgroup_generated (galois_group(fraction_ring r,l) h) {s} =
        galois_group(fraction_ring r,l) h /\
        maximal_ideal
         (subring_generated l
           {x | integral_element (r,l)
                 (h o ring_fractionate r {a:A | ring_regular r a}) x}) Q /\
        group_carrier
         (inertia_group(fraction_ring r,l) h
           (subring_generated l
             {x | integral_element (r,l)
                   (h o ring_fractionate r {a | ring_regular r a}) x}) Q) =
        {I}
        ==> cyclic_group
             (FST(group_cohomology (galois_group(fraction_ring r,l) h)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x) 2)) /\
            group_carrier
             (FST(group_cohomology (galois_group(fraction_ring r,l) h)
                   (unit_group l,\n x. group_zpow (unit_group l) x n)
                   (\f x. f x) 2))
            HAS_SIZE CARD(group_carrier(galois_group(fraction_ring r,l) h))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP
    GROUP_TATE_COHOMOLOGY_0_GALOIS_UNIT_GROUP_UNRAMIFIED) THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ASM_SIMP_TAC[GROUP_COHOMOLOGY_2_GALOIS_UNIT_GROUP_CYCLIC] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC ISOMORPHIC_GROUP_CYCLICITY THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC
   `group_periodicity_map
     (galois_group(fraction_ring(r:A ring),l) (h:(A#A->bool)->B))
     (unit_group l,\n x. group_zpow (unit_group l) x n) (\f x:B. f x)
     (s:B->B)` THEN
  MP_TAC(ISPECL
   [`integer_ring`;
    `galois_group(fraction_ring(r:A ring),l) (h:(A#A->bool)->B)`;
    `(unit_group l,\n x. group_zpow (unit_group l) x n):B group#(int->B->B)`;
    `\f x. (f:B->B) x`; `s:B->B`] GROUP_COHOMOLOGY_2_CYCLIC) THEN
  ASM_SIMP_TAC[GROUP_MODULE_GALOIS_UNIT_GROUP; FINITE_GALOIS_GROUP] THEN
  MESON_TAC[MODULE_ISOMORPHISM_IMP_GROUP_ISOMORPHISM; FST]);;
