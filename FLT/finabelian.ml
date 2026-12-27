(* ========================================================================= *)
(* Finite abelian groups: the dual group Hom(L,Z/d) of a group L killed by   *)
(* d, the number of homomorphisms to a cyclic group and the number of        *)
(* homomorphisms into groups with cyclic torsion.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 57 theorems of this file are kept.  *)

needs "Library/grouptheory.ml";;
needs "Library/iter.ml";;
needs "Library/binomial.ml";;
needs "Library/products.ml";;
needs "Library/ring_groups.ml";;

(* ------------------------------------------------------------------------- *)
(* A finite abelian group L killed by d > 0 is isomorphic to its group       *)
(* Hom(L,Z/d) of homomorphisms to Z/d. Helpers: homomorphisms from cyclic    *)
(* subgroups and from sums of cyclic subgroups, the extensional              *)
(* homomorphisms as a subgroup of the product, the torsion of Z/d and the    *)
(* evaluation isomorphism.                                                   *)
(* ------------------------------------------------------------------------- *)


let CYCLIC_SUBGROUP_HOMOMORPHISM_EXISTS = prove
 (`!G (x:A) H (u:B).
        x IN group_carrier G /\ u IN group_carrier H /\
        group_element_order H u divides group_element_order G x
        ==> ?f. group_homomorphism(subgroup_generated G {x},H) f /\ f x = u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m n. group_zpow G (x:A) m = group_zpow G x n
                      ==> group_zpow H (u:B) m = group_zpow H u n`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_ZPOW_EQ] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(a:int) divides b ==> (m == n) (mod b) ==> (m == n) (mod a)`) THEN
    ASM_REWRITE_TAC[GSYM num_divides];
    ALL_TAC] THEN
  ABBREV_TAC `f = \g. group_zpow H (u:B) (@m. group_zpow G (x:A) m = g)` THEN
  SUBGOAL_THEN `!m. (f:A->B)(group_zpow G x m) = group_zpow H u m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `f:A->B` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; CARRIER_SUBGROUP_GENERATED_BY_SING;
      SUBGROUP_GENERATED; SUBSET; FORALL_IN_IMAGE; IMP_CONJ;
      RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC; GSYM GROUP_ZPOW_ADD;
      GROUP_ZPOW];
    FIRST_X_ASSUM(MP_TAC o SPEC `&1:int`) THEN ASM_SIMP_TAC[GROUP_ZPOW_1]]);;

let HOMOMORPHISMS_ABELIAN_SUBGROUP_OF_PRODUCT_GROUP = prove
 (`!(G:A group) (B:B group).
        abelian_group B
        ==> {f | group_homomorphism(G,B) f /\ EXTENSIONAL (group_carrier G) f}
            subgroup_of product_group (group_carrier G) (\x. B)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!f:A->B. group_homomorphism(G,B) (RESTRICTION (group_carrier G) f) <=>
             group_homomorphism(G,B) f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE; RESTRICTION;
      GROUP_MUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[subgroup_of; PRODUCT_GROUP; SUBSET; IN_ELIM_THM;
    REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[cartesian_product; IN_ELIM_THM; GROUP_HOMOMORPHISM; SUBSET;
      FORALL_IN_IMAGE];
    REWRITE_TAC[GROUP_HOMOMORPHISM_TRIVIAL];
    X_GEN_TAC `f:A->B` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\i. group_inv B ((f:A->B) i)) = group_inv B o f`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC `B:B group` THEN
    ASM_REWRITE_TAC[ABELIAN_GROUP_HOMOMORPHISM_INVERSION];
    ASM_SMT_TAC[ABELIAN_GROUP_HOMOMORPHISM_GROUP_MUL]]);;

let INTEGER_MOD_GROUP_TORSION_GENERATOR = prove
 (`!d k. ~(d = 0) /\ k divides d
         ==> &(d DIV k) rem &d IN group_carrier(integer_mod_group d) /\
             group_element_order (integer_mod_group d) (&(d DIV k) rem &d) =
             k /\
             !u. u IN group_carrier(integer_mod_group d) /\
                 group_pow (integer_mod_group d) u k =
                 group_id(integer_mod_group d)
                 ==> u IN group_carrier(subgroup_generated
                           (integer_mod_group d) {&(d DIV k) rem &d})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MULT_EQ_0; DE_MORGAN_THM]) THEN
  ASM_SIMP_TAC[DIV_MULT] THEN
  SUBGOAL_THEN `!y. (y rem &(k * m) == y) (mod &(k * m))` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
    EXISTS_TAC `--(y div &(k * m))` THEN
    MP_TAC(SPECL [`y:int`; `&(k * m):int`] INT_DIVISION_SIMP) THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&m rem &(k * m) IN group_carrier(integer_mod_group(k * m))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_CARRIER_INTEGER_MOD_GROUP; IN_IMAGE; IN_UNIV] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE; GROUP_POW_INTEGER_MOD_GROUP;
                 INTEGER_MOD_GROUP; INT_REM_EQ_0] THEN
    X_GEN_TAC `j:num` THEN
    TRANS_TAC EQ_TRANS `&(k * m) divides (&j:int) * &m` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `&m:int`) THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[INT_OF_NUM_MUL; GSYM num_divides; divides] THEN
      ONCE_REWRITE_TAC[ARITH_RULE
       `(j:num) * m = (k * m) * x <=> j * m = (k * x) * m`] THEN
      ASM_REWRITE_TAC[EQ_MULT_RCANCEL]];
    X_GEN_TAC `u:int` THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING;
      GROUP_ZPOW_INTEGER_MOD_GROUP; GROUP_CARRIER_INTEGER_MOD_GROUP; IN_IMAGE;
      IN_UNIV; GROUP_POW_INTEGER_MOD_GROUP; INTEGER_MOD_GROUP;
      INT_REM_EQ_0] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `x:int`) MP_TAC) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    ASM_REWRITE_TAC[int_divides; GSYM INT_OF_NUM_MUL; GSYM INT_MUL_ASSOC;
      INT_EQ_MUL_LCANCEL; INT_OF_NUM_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:int` MP_TAC) THEN
    REWRITE_TAC[IN_ELIM_THM; INT_REM_EQ] THEN
    DISCH_TAC THEN EXISTS_TAC `t:int` THEN POP_ASSUM MP_TAC THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(MP_TAC o SPEC t)) [`x:int`; `&m:int`] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE]);;


let GROUP_SUM_RESTRICTION_DELTA = prove
 (`!G (k:K->bool) j (a:A).
        j IN k /\ a IN group_carrier G
        ==> group_sum G k
              (RESTRICTION k (\l. if l = j then a else group_id G)) =
            a`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `group_sum (G:A group) {j:K}
      (RESTRICTION k (\l. if l = j then (a:A) else group_id G))` THEN
  ASM_SMT_TAC[GROUP_SUM_SUPERSET; RESTRICTION; SING_SUBSET; GROUP_SUM_SING]);;

let ABELIAN_GROUP_HOMOMORPHISM_FROM_CYCLIC_SUM = prove
 (`!(L:A group) (B:B group) t y.
        abelian_group B /\ FINITE t /\ t SUBSET group_carrier L /\
        group_isomorphism (sum_group t (\x. subgroup_generated L {x}),L)
                          (group_sum L t) /\
        (!x. x IN t ==> y x IN group_carrier B /\
                        group_element_order B (y x) divides
                        group_element_order L x)
        ==> ?f. group_homomorphism(L,B) f /\ !x. x IN t ==> f x = y x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?h. !x. x IN t
            ==> group_homomorphism(subgroup_generated L {x:A},
                                   subgroup_generated B {(y:A->B) x}) (h x) /\
                h x x = y x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    MATCH_MP_TAC CYCLIC_SUBGROUP_HOMOMORPHISM_EXISTS THEN
    ASM_SMT_TAC[GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED; SUBGROUP_GENERATED_INC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `g:A->A->A` STRIP_ASSUME_TAC o
    REWRITE_RULE[group_isomorphism; group_isomorphisms]) THEN
  EXISTS_TAC `group_sum B t o
              (\c:A->A. RESTRICTION t (\i. (h:A->A->B) i (c i))) o
              (g:A->A->A)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GROUP_HOMOMORPHISM_COMPOSE THEN
    EXISTS_TAC `sum_group t (\x:A. subgroup_generated B {(y:A->B) x})` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_ABELIAN_GROUP_SUM] THEN
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; GROUP_HOMOMORPHISM_SUM];
    ALL_TAC] THEN
  X_GEN_TAC `x0:A` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `(g:A->A->A) x0 = RESTRICTION t (\l. if l = x0 then x0 else group_id L)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC
     `RESTRICTION t (\l:A. if l = x0 then x0 else group_id L)`) THEN
    SUBGOAL_THEN `(x0:A) IN group_carrier L` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_SIMP_TAC[GROUP_SUM_RESTRICTION_DELTA]] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SUM_GROUP_EQ_PRODUCT_GROUP; PRODUCT_GROUP; IN_ELIM_THM;
                 cartesian_product;
                 REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SMT_TAC[RESTRICTION; SUBGROUP_GENERATED_INC; GROUP_ID;
      SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RESTRICTION t (\i. (h:A->A->B) i
       (RESTRICTION t (\l. if l = x0 then x0 else group_id L) i)) =
    RESTRICTION t (\l. if l = x0 then (y:A->B) x0 else group_id B)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; group_homomorphism;
     SUBGROUP_GENERATED];
    MATCH_MP_TAC GROUP_SUM_RESTRICTION_DELTA THEN ASM_SIMP_TAC[]]);;

let DUAL_EVALUATION_ISOMORPHISM = prove
 (`!(L:A group) d t.
        ~(d = 0) /\
        (!x. x IN group_carrier L ==> group_pow L x d = group_id L) /\
        FINITE t /\ t SUBSET group_carrier L /\ subgroup_generated L t = L /\
        group_isomorphism (sum_group t (\x. subgroup_generated L {x}),L)
                          (group_sum L t)
        ==> group_isomorphism
             (subgroup_generated
               (product_group (group_carrier L) (\x:A. integer_mod_group d))
               {f:A->int | group_homomorphism (L,integer_mod_group d) f /\
                           EXTENSIONAL (group_carrier L) f},
              product_group t (\x. subgroup_generated (integer_mod_group d)
                                    {&(d DIV group_element_order L x) rem &d}))
             (\f. RESTRICTION t f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A group`; `integer_mod_group d`]
    HOMOMORPHISMS_ABELIAN_SUBGROUP_OF_PRODUCT_GROUP) THEN
  REWRITE_TAC[ABELIAN_INTEGER_MOD_GROUP] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP CARRIER_SUBGROUP_GENERATED_SUBGROUP) THEN
  SUBGOAL_THEN `!x:A. x IN t ==> x IN group_carrier L` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(f:A->int) y. group_homomorphism(L,integer_mod_group d) f /\
           y IN group_carrier L
           ==> f y IN group_carrier(integer_mod_group d) /\
               group_element_order (integer_mod_group d) (f y) divides
               group_element_order L y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC
        (REWRITE_RULE[group_homomorphism; SUBSET; FORALL_IN_IMAGE] th))
     ASSUME_TAC) THEN
    ASM_SMT_TAC[GROUP_POW_EQ_ID; GROUP_HOMOMORPHISM_POW; DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A u. x IN t
            ==> (u IN group_carrier(subgroup_generated (integer_mod_group d)
                        {&(d DIV group_element_order L x) rem &d}) <=>
                 u IN group_carrier(integer_mod_group d) /\
                 group_element_order (integer_mod_group d) u divides
                 group_element_order L x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGER_MOD_GROUP_TORSION_GENERATOR;
      GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET; FINITE_SUBSET;
      FINITE_INTEGER_MOD_GROUP; GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER;
      GROUP_ELEMENT_ORDER_SUBGROUP_GENERATED; CARD_CYCLIC_SUBGROUP_ORDER;
      GROUP_POW_EQ_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_homomorphism
     (subgroup_generated
       (product_group (group_carrier L) (\x:A. integer_mod_group d))
       {f:A->int | group_homomorphism (L,integer_mod_group d) f /\
                   EXTENSIONAL (group_carrier L) f},
      product_group t (\x. subgroup_generated (integer_mod_group d)
                            {&(d DIV group_element_order L x) rem &d}))
     (\f. RESTRICTION t f)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC I [group_homomorphism] THEN
    ASM_REWRITE_TAC[CONJUNCT2 SUBGROUP_GENERATED; PRODUCT_GROUP] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; cartesian_product;
                  REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
      ASM_SMT_TAC[RESTRICTION];
      ALL_TAC; ALL_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM GROUP_MONOMORPHISM_EPIMORPHISM; GROUP_MONOMORPHISM_ALT;
                  group_epimorphism; CONJUNCT2 SUBGROUP_GENERATED;
                  PRODUCT_GROUP] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `f:A->int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `group_carrier(subgroup_generated L (t:A->bool)) SUBSET
                  group_kernel (L,integer_mod_group d) f` MP_TAC THENL
     [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
      ASM_SIMP_TAC[SUBGROUP_GROUP_KERNEL] THEN
      REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN
      X_GEN_TAC `z:A` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o C AP_THM `z:A`) THEN
      ASM_SIMP_TAC[RESTRICTION];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[group_kernel; SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN ASM_SMT_TAC[IN; IN_EXTENSIONAL];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [ASM_SMT_TAC[group_homomorphism; PRODUCT_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; cartesian_product; IN_ELIM_THM] THEN
  X_GEN_TAC `q:A->int` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A group`; `integer_mod_group d`; `t:A->bool`; `q:A->int`]
    ABELIAN_GROUP_HOMOMORPHISM_FROM_CYCLIC_SUM) THEN
  ASM_REWRITE_TAC[ABELIAN_INTEGER_MOD_GROUP] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:A->int` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `RESTRICTION (group_carrier L) (f:A->int)` THEN
  REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; RESTRICTION] THEN ASM_SMT_TAC[IN; IN_EXTENSIONAL];
    ASM_SMT_TAC[GROUP_HOMOMORPHISM_EQ; RESTRICTION]]);;

let CYCLIC_SUBGROUP_ISOMORPHIC_INTEGER_MOD_TORSION = prove
 (`!(L:A group) d x.
        ~(d = 0) /\ x IN group_carrier L /\ group_element_order L x divides d
        ==> subgroup_generated L {x} isomorphic_group
            subgroup_generated (integer_mod_group d)
              {&(d DIV group_element_order L x) rem &d}`,
  ASM_SMT_TAC[INTEGER_MOD_GROUP_TORSION_GENERATOR; DIVIDES_ZERO;
    ISOMORPHIC_FINITE_CYCLIC_GROUPS; CYCLIC_GROUP_GENERATED;
    FINITE_CYCLIC_SUBGROUP_ORDER; CARD_CYCLIC_SUBGROUP_ORDER]);;

(* ======================================================================= *)
(* FINITE_ABELIAN_GROUP_DUAL_ISOMORPHIC: a finite abelian group killed by  *)
(* d > 0 is isomorphic to its group of homomorphisms to Z/d.               *)
(* ======================================================================= *)
let FINITE_ABELIAN_GROUP_DUAL_ISOMORPHIC = prove
 (`!(L:A group) d.
        abelian_group L /\ FINITE(group_carrier L) /\ ~(d = 0) /\
        (!x. x IN group_carrier L ==> group_pow L x d = group_id L)
        ==> (subgroup_generated
               (product_group (group_carrier L) (\x:A. integer_mod_group d))
               {f:A->int | group_homomorphism (L,integer_mod_group d) f /\
                           EXTENSIONAL (group_carrier L) f})
            isomorphic_group L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:A group`; `group_carrier L:A->bool`]
    FINITELY_GENERATED_ABELIAN_SUBGROUP_STRUCTURE_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[SUBGROUP_GENERATED_GROUP_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL DUAL_EVALUATION_ISOMORPHISM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
   `product_group t (\x:A. subgroup_generated L {x})` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISOMORPHIC_GROUP_SYM; isomorphic_group;
      SUM_GROUP_EQ_PRODUCT_GROUP];
    ALL_TAC] THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
   `product_group t (\x:A. subgroup_generated (integer_mod_group d)
                             {&(d DIV group_element_order L x) rem &d})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISOMORPHIC_PRODUCT_GROUP_BIJECTIONS THEN
    MAP_EVERY EXISTS_TAC [`\x:A. x`; `\x:A. x`] THEN
    ASM_SMT_TAC[CYCLIC_SUBGROUP_ISOMORPHIC_INTEGER_MOD_TORSION;
      GROUP_POW_EQ_ID];
    ASM_SMT_TAC[ISOMORPHIC_GROUP_SYM; isomorphic_group]]);;

(* ------------------------------------------------------------------------- *)
(* A finite abelian group X killed by the order of a finite cyclic group Y   *)
(* has CARD(X) homomorphisms to Y. Helper: homomorphism sets into isomorphic *)
(* codomains have the same cardinal.                                         *)
(* ------------------------------------------------------------------------- *)

let HOMOMORPHISMS_ISOMORPHIC_CODOMAIN_CARD_EQ = prove
 (`!(X:A group) (Y:B group) (Z:C group).
        Y isomorphic_group Z
        ==> {f:A->B | group_homomorphism(X,Y) f /\
                      EXTENSIONAL (group_carrier X) f} =_c
            {f:A->C | group_homomorphism(X,Z) f /\
                      EXTENSIONAL (group_carrier X) f}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[isomorphic_group; group_isomorphism; group_isomorphisms;
              LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:B->C`; `k:C->B`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!(f:A->B) x. EXTENSIONAL (group_carrier X) f /\ ~(x IN group_carrier X)
                  ==> f x = ARB) /\
    (!(f:A->C) x. EXTENSIONAL (group_carrier X) f /\ ~(x IN group_carrier X)
                  ==> f x = ARB)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN; IN_EXTENSIONAL];
    ALL_TAC] THEN
  REWRITE_TAC[EQ_C_BIJECTIONS] THEN
  EXISTS_TAC `\f:A->B. RESTRICTION (group_carrier X) ((h:B->C) o f)` THEN
  EXISTS_TAC `\g:A->C. RESTRICTION (group_carrier X) ((k:C->B) o g)` THEN
  BETA_TAC THEN
  REWRITE_TAC[IN_ELIM_THM;
              REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
              GROUP_HOMOMORPHISM_RESTRICTION] THEN
  CONJ_TAC THENL [X_GEN_TAC `f:A->B`; X_GEN_TAC `f:A->C`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (fun th -> ASSUME_TAC th THEN
              MP_TAC(GEN_REWRITE_RULE I [group_homomorphism] th))
   ASSUME_TAC) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_COMPOSE; FUN_EQ_THM; RESTRICTION; o_THM]);;

(* ======================================================================= *)
(* CARD_GROUP_HOMOMORPHISMS_TO_CYCLIC: if the finite abelian group X is    *)
(* killed by the order of the finite cyclic group Y then there are as many *)
(* homomorphisms X -> Y as elements of X.                                  *)
(* ======================================================================= *)
let CARD_GROUP_HOMOMORPHISMS_TO_CYCLIC = prove
 (`!(X:A group) (Y:B group).
        abelian_group X /\ FINITE(group_carrier X) /\
        cyclic_group Y /\ FINITE(group_carrier Y) /\
        (!x. x IN group_carrier X
             ==> group_pow X x (CARD(group_carrier Y)) = group_id X)
        ==> CARD {f:A->B | group_homomorphism (X,Y) f /\
                           EXTENSIONAL (group_carrier X) f} =
            CARD(group_carrier X)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `n = CARD(group_carrier(Y:B group))` THEN
  SUBGOAL_THEN `~(n:num = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "n" THEN ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_EQ_CARD_IMP THEN
  ASM_SIMP_TAC[] THEN
  TRANS_TAC CARD_EQ_TRANS
   `{f:A->int | group_homomorphism(X,integer_mod_group n) f /\
                EXTENSIONAL (group_carrier X) f}` THEN
  ASM_SMT_TAC[HOMOMORPHISMS_ISOMORPHIC_CODOMAIN_CARD_EQ;
    FINITE_ABELIAN_GROUP_DUAL_ISOMORPHIC; ISOMORPHIC_GROUP_CARD_EQ;
    HOMOMORPHISMS_ABELIAN_SUBGROUP_OF_PRODUCT_GROUP; ABELIAN_INTEGER_MOD_GROUP;
    CARRIER_SUBGROUP_GENERATED_SUBGROUP; ISOMORPHIC_GROUP_INTEGER_MOD_GROUP;
      HAS_SIZE]);;

(* ------------------------------------------------------------------------- *)
(* A finite abelian X has CARD X homomorphisms into an abelian D with cyclic *)
(* n-torsion of size n.                                                      *)
(* ------------------------------------------------------------------------- *)

(* ======================================================================= *)
(* CARD_GROUP_HOMOMORPHISMS_TO_CYCLIC_TORSION: for a finite abelian group  *)
(* X and an abelian group D whose n-torsion is cyclic with n elements for  *)
(* every n >= 1 (true of Q/Z), the homomorphisms X -> D (extensional on    *)
(* the carrier of X) are as many as the elements of X.                     *)
(* ======================================================================= *)
let CARD_GROUP_HOMOMORPHISMS_TO_CYCLIC_TORSION =
  prove
   (`!(X:A group) (D:B group).
          abelian_group X /\ FINITE(group_carrier X) /\ abelian_group D /\
          (!n. ~(n = 0)
               ==> {d | d IN group_carrier D /\ group_pow D d n = group_id D}
                   HAS_SIZE n /\
                   cyclic_group
                    (subgroup_generated D
                      {d | d IN group_carrier D /\ group_pow D d n = group_id
                        D}))
          ==> CARD {f:A->B | group_homomorphism (X,D) f /\
                             EXTENSIONAL (group_carrier X) f} =
              CARD(group_carrier X)`,
    REPEAT STRIP_TAC THEN
    ABBREV_TAC `N = CARD(group_carrier(X:A group))` THEN
    SUBGOAL_THEN `~(N = 0)` ASSUME_TAC THENL
     [EXPAND_TAC "N" THEN ASM_SIMP_TAC[CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN group_carrier X ==> group_pow X x N = group_id X`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[GROUP_POW_EQ_ID; GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `N:num`) THEN ASM_REWRITE_TAC[HAS_SIZE] THEN
    ABBREV_TAC
     `tors = {d | d IN group_carrier D /\ group_pow D d N = group_id (D:B
       group)}` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(tors:B->bool) subgroup_of D` ASSUME_TAC THENL
     [EXPAND_TAC "tors" THEN
      MP_TAC(ISPECL [`D:B group`; `N:num`]
        ABELIAN_GROUP_HOMOMORPHISM_POWERING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP
        SUBGROUP_GROUP_KERNEL) THEN
      REWRITE_TAC[group_kernel];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`X:A group`; `subgroup_generated D (tors:B->bool)`]
      CARD_GROUP_HOMOMORPHISMS_TO_CYCLIC) THEN
    ASM_SIMP_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `f:A->B` THEN
    ASM_SIMP_TAC[GROUP_HOMOMORPHISM_INTO_SUBGROUP_EQ] THEN
    EQ_TAC THEN SIMP_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:A` THEN DISCH_TAC
      THEN
    EXPAND_TAC "tors" THEN ASM_SMT_TAC[group_homomorphism; IN_IMAGE;
      GROUP_HOMOMORPHISM_POW]);;
