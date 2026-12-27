(* ========================================================================= *)
(* Characters of finite abelian groups, class group characters as Hecke      *)
(* characters, and principal prime ideals of degree one.                     *)
(*                                                                           *)
(* Encodings.                                                                *)
(*  - The characters of a finite abelian group G are the set                 *)
(*    erh_hecke_dual G of group homomorphisms from G to unit_group           *)
(*    complex_ring that are EXTENSIONAL on the carrier (so the set is        *)
(*    finite, of size the order of G: ERH_HECKE_DUAL_HAS_SIZE). Any          *)
(*    homomorphism gives one by RESTRICTION (ERH_HECKE_DUAL_RESTRICTION).    *)
(*  - The class group of k is class_group(ring_of_integers k)                *)
(*    (ANT/classgroup_group.ml; its elements are ideal classes, sets of      *)
(*    ideals; the class of P is ideal_class (ring_of_integers k) P).         *)
(*    Every class group character gives a Hecke character                    *)
(*    (ERH_HECKE_CLASS_CHARACTER): unramified everywhere, Euler value at P   *)
(*    the value at the class of P. The number of the class group             *)
(*    characters is ERH_HECKE_DUAL_HAS_SIZE for the class group (order the   *)
(*    class number, HAS_SIZE_CLASS_GROUP); that they separate the classes    *)
(*    is ERH_HECKE_DUAL_SEPARATES.                                           *)
(*  - ERH_HECKE_PRINCIPAL_PRIMES gives a nonzero prime ideal P of the ring   *)
(*    of integers of k, principal (principal_ideal of                        *)
(*    Library/ringtheory.ml), unramified over Z (absolute ramification       *)
(*    index tr_arith_fin_place_e k P = 1), of prime norm larger than n.      *)
(*                                                                           *)
(* The principal primes are derived from the boundary behaviour              *)
(* ERH_HECKE_BOUNDARY of the class group characters alone: the sum over      *)
(* the characters of their degree-one prime sums counts the principal        *)
(* degree-one primes, with a pole at 1 of residue 1, so there are            *)
(* infinitely many. Dirichlet densities are not defined.                     *)
(*                                                                           *)
(* Proofs. The dual facts: the size by                                       *)
(* CARD_GROUP_HOMOMORPHISMS_TO_CYCLIC_TORSION of FLT/finabelian.ml (the      *)
(* complex roots of unity of each order form a cyclic group of that order);  *)
(* separation by a cyclic quotient                                           *)
(* (FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_SEPARATING) and the characters of a *)
(* finite cyclic group (CYCLIC_GROUP_CHARACTER_SUM of                        *)
(* Multivariate/cyclic_group_characters.ml); orthogonality by translating    *)
(* the characters with a separating one. The Hecke character of a class      *)
(* group character chi is chi of the class of the finite part of an idele    *)
(* (finite_idele_class, onto the class group by                              *)
(* GROUP_EPIMORPHISM_IDELE_CLASS of FLT/unit_ideles.ml): it is 1 on the      *)
(* unit ideles, hence continuous (the open box of IDELE_TOPOLOGY_BOX_OPEN)   *)
(* and unramified at every place (HECKE_ADMITS_MODULUS_UNRAMIFIED), 1 on the *)
(* principal ideles (FINITE_IDELE_CLASS_PRINCIPAL), and its value at the     *)
(* uniformizer idele of P is chi of the class of P                           *)
(* (HCA_UNIFORMIZER_IDELE_VALUATION, DIVISOR_SYMBOL_OF). Principal primes:   *)
(* the sum over the class characters of the boundary statements              *)
(* ERH_HECKE_BOUNDARY has the term 1/(s - 1), only the trivial character     *)
(* contributing; by orthogonality the character sum of the weights at a      *)
(* rational prime p is h times the number of principal degree-one places     *)
(* above p. If no principal place had e = 1 and prime norm larger than n,    *)
(* this sum would vanish outside a finite set of primes (the ramified ones,  *)
(* NUMBER_FIELD_FINITE_RAMIFIED_PRIMES, and those up to n), so 1/(s - 1)     *)
(* would be a finite Dirichlet polynomial minus a function continuous on Re  *)
(* s >= 1, which is impossible near s = 1 (ERH_HECKE_DUAL_POLE).             *)
(*                                                                           *)
(* Auxiliary lemmas: ERH_HECKE_DUAL_HOMOMORPHISM, _ID, _POW_CARD, _ALT,      *)
(* _FINITE, _ROOTS, _ROOTS_CYCLIC, _HOM_MUL, _HOM_INV, _IMP_HOMOMORPHISM,    *)
(* _ARB (characters); _CLASS_UNIT, _BOX_UNIT, _CONTINUOUS, _IDELE_CLASS,     *)
(* _UNIFORMIZER_CLASS, _PRINCIPAL_CLASS (class characters); _TRIVIAL_SUM,    *)
(* _POLE, _EXCEPTIONAL, _WEIGHT_SUM, _EXP_CONTINUOUS (principal primes).     *)
(*                                                                           *)
(* Overload priority: prioritize_complex (stated in the preamble).           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ANT/classgroup_group.ml";;
needs "FLT/finabelian.ml";;
needs "Multivariate/cyclic_group_characters.ml";;
needs "RH/erh_hecke_prime.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The characters of a group.                                                *)
(* ------------------------------------------------------------------------- *)

let erh_hecke_dual = new_definition
 `erh_hecke_dual (G:B group) =
        {chi:B->complex | group_homomorphism(G,unit_group complex_ring) chi /\
                          chi IN EXTENSIONAL (group_carrier G)}`;;

let ERH_HECKE_DUAL_RESTRICTION = prove
 (`!(G:B group) (chi:B->complex).
        group_homomorphism(G,unit_group complex_ring) chi
        ==> RESTRICTION (group_carrier G) chi IN erh_hecke_dual G`,
  SIMP_TAC[erh_hecke_dual; IN_ELIM_THM; GROUP_HOMOMORPHISM_RESTRICTION;
           RESTRICTION_IN_EXTENSIONAL]);;

let ERH_HECKE_DUAL_HOMOMORPHISM = prove
 (`!(G:B group) (chi:B->complex).
        group_homomorphism(G,unit_group complex_ring) chi <=>
        (!x. x IN group_carrier G ==> ~(chi x = Cx(&0))) /\
        (!x y. x IN group_carrier G /\ y IN group_carrier G
               ==> chi(group_mul G x y) = chi x * chi y)`,
  REWRITE_TAC[GROUP_HOMOMORPHISM; UNIT_GROUP_COMPLEX_RING; SUBSET;
              FORALL_IN_IMAGE; IN_ELIM_THM]);;

let ERH_HECKE_DUAL_ID = prove
 (`!(G:B group) (chi:B->complex).
        group_homomorphism(G,unit_group complex_ring) chi
        ==> chi(group_id G) = Cx(&1)`,
  ASM_SIMP_TAC[group_homomorphism; UNIT_GROUP_COMPLEX_RING]);;

let ERH_HECKE_DUAL_POW_CARD = prove
 (`!(G:B group) (chi:B->complex) x.
        FINITE(group_carrier G) /\
        group_homomorphism(G,unit_group complex_ring) chi /\
        x IN group_carrier G
        ==> chi x pow CARD(group_carrier G) = Cx(&1)`,
  ASM_SMT_TAC[GROUP_HOMOMORPHISM_POW; GROUP_POW_GROUP_ORDER;
    GROUP_POW_UNIT_GROUP_COMPLEX_RING; ERH_HECKE_DUAL_ID]);;

let ERH_HECKE_DUAL_ALT = prove
 (`!G:B group.
        erh_hecke_dual G =
        {chi | group_homomorphism(G,unit_group complex_ring) chi /\
               EXTENSIONAL (group_carrier G) chi}`,
  ASM_SIMP_TAC[erh_hecke_dual; IN]);;

let ERH_HECKE_DUAL_FINITE = prove
 (`!G:B group. FINITE(group_carrier G) ==> FINITE(erh_hecke_dual G)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `cartesian_product (group_carrier G)
                (\x:B. {z | z pow CARD(group_carrier G) = Cx(&1)})` THEN
  ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT; FINITE_RESTRICT;
    FINITE_COMPLEX_ROOTS_UNITY; SUBSET; ERH_HECKE_DUAL_ALT; IN_CARTESIAN_PRODUCT;
    IN_ELIM_THM; ERH_HECKE_DUAL_POW_CARD; CARD_EQ_0; GROUP_CARRIER_NONEMPTY]);;

let ERH_HECKE_DUAL_ROOTS = prove
 (`!n. ~(n = 0)
       ==> {d | d IN group_carrier(unit_group complex_ring) /\
                group_pow (unit_group complex_ring) d n =
                group_id(unit_group complex_ring)} =
           {z | z pow n = Cx(&1)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[UNIT_GROUP_COMPLEX_RING; GROUP_POW_UNIT_GROUP_COMPLEX_RING;
              EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[COMPLEX_POW_ZERO; CX_INJ]);;

let ERH_HECKE_DUAL_ROOTS_CYCLIC = prove
 (`!n. ~(n = 0)
       ==> cyclic_group(subgroup_generated (unit_group complex_ring)
                          {z | z pow n = Cx(&1)})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `n:num`]
    INTEGRAL_DOMAIN_ROOTS_OF_UNITY_CYCLIC) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INTEGRAL_DOMAIN_COMPLEX_RING] THEN ASM_ARITH_TAC;
    REWRITE_TAC[COMPLEX_RING_POW; COMPLEX_RING_CLAUSES; IN_UNIV]] THEN
  DISCH_THEN(X_CHOOSE_THEN `z:complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `{z:complex | z pow n = Cx(&1)} SUBSET
                group_carrier(unit_group complex_ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[UNIT_GROUP_COMPLEX_RING; SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[COMPLEX_POW_ZERO; CX_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `subgroup_generated (unit_group complex_ring) {z | z pow n = Cx(&1)} =
    subgroup_generated (unit_group complex_ring) {z}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBGROUPS_GENERATED_EQ THEN
   ASM_SMT_TAC[GROUP_POW_UNIT_GROUP_COMPLEX_RING; GROUP_POW_SUBGROUP_GENERATED;
     GROUP_POW; SUBGROUP_GENERATED_INC];
    REWRITE_TAC[CYCLIC_GROUP_GENERATED]]);;

let ERH_HECKE_DUAL_HAS_SIZE = prove
 (`!G:B group.
        FINITE(group_carrier G) /\ abelian_group G
        ==> erh_hecke_dual G HAS_SIZE CARD(group_carrier G)`,
  ASM_SMT_TAC[HAS_SIZE; ERH_HECKE_DUAL_FINITE; ERH_HECKE_DUAL_ALT;
    CARD_GROUP_HOMOMORPHISMS_TO_CYCLIC_TORSION; ABELIAN_UNIT_GROUP;
    ERH_HECKE_DUAL_ROOTS; ERH_HECKE_DUAL_ROOTS_CYCLIC; HAS_SIZE_COMPLEX_ROOTS_UNITY;
    LE_1]);;

let ERH_HECKE_DUAL_SEPARATES = prove
 (`!(G:B group) x.
        FINITE(group_carrier G) /\ abelian_group G /\
        x IN group_carrier G /\ ~(x = group_id G)
        ==> ?chi. chi IN erh_hecke_dual G /\ ~(chi x = Cx(&1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:B group`; `{group_id G:B}`; `x:B`]
    FINITE_ABELIAN_GROUP_CYCLIC_QUOTIENT_SEPARATING) THEN
  ASM_REWRITE_TAC[TRIVIAL_SUBGROUP_OF; IN_SING] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(N:B->bool) normal_subgroup_of G` ASSUME_TAC THENL
   [ASM_MESON_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(group_carrier(quotient_group G (N:B->bool)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[FINITE_QUOTIENT_GROUP]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [cyclic_group]) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:B->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_homomorphism(G,quotient_group G N) (right_coset G (N:B->bool))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_HOMOMORPHISM_RIGHT_COSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `right_coset G N (x:B) IN group_carrier(quotient_group G N) /\
    ~(right_coset G N x = group_id(quotient_group G N))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
        [group_homomorphism]) THEN
      ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
      ASM_SIMP_TAC[QUOTIENT_GROUP_ID; RIGHT_COSET_EQ_SUBGROUP]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`quotient_group G (N:B->bool)`; `g:B->bool`;
                 `right_coset G N (x:B)`] CYCLIC_GROUP_CHARACTER_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?t. ~(cyclic_group_character (quotient_group G N) g t
           (right_coset G N (x:B)) = Cx(&1))`
  STRIP_ASSUME_TAC THENL
   [REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    UNDISCH_TAC
     `vsum {t | t < CARD(group_carrier(quotient_group G (N:B->bool)))}
           (\t. cyclic_group_character (quotient_group G N) g t
                  (right_coset G N (x:B))) = Cx(&0)` THEN
    ASM_SIMP_TAC[VSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; COMPLEX_CMUL;
      COMPLEX_MUL_RID; CX_INJ; REAL_OF_NUM_EQ; CARD_EQ_0; GROUP_CARRIER_NONEMPTY];
    ALL_TAC] THEN
  EXISTS_TAC
   `RESTRICTION (group_carrier G)
     (cyclic_group_character (quotient_group G N) g t o
      right_coset G (N:B->bool))` THEN
  ASM_SMT_TAC[ERH_HECKE_DUAL_RESTRICTION; GROUP_HOMOMORPHISM_COMPOSE;
    CYCLIC_GROUP_CHARACTER_HOMOMORPHISM; RESTRICTION; o_THM]);;

let ERH_HECKE_DUAL_HOM_MUL = prove
 (`!(G:B group) f g.
        group_homomorphism(G,unit_group complex_ring) f /\
        group_homomorphism(G,unit_group complex_ring) g
        ==> group_homomorphism(G,unit_group complex_ring) (\y. f y * g y)`,
  REWRITE_TAC[ERH_HECKE_DUAL_HOMOMORPHISM; COMPLEX_ENTIRE; DE_MORGAN_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

let ERH_HECKE_DUAL_HOM_INV = prove
 (`!(G:B group) f.
        group_homomorphism(G,unit_group complex_ring) f
        ==> group_homomorphism(G,unit_group complex_ring) (\y. inv(f y))`,
  ASM_SMT_TAC[ERH_HECKE_DUAL_HOMOMORPHISM; COMPLEX_INV_EQ_0; COMPLEX_INV_MUL]);;

let ERH_HECKE_DUAL_IMP_HOMOMORPHISM = prove
 (`!(G:B group) chi.
        chi IN erh_hecke_dual G
        ==> group_homomorphism(G,unit_group complex_ring) chi`,
  SIMP_TAC[erh_hecke_dual; IN_ELIM_THM]);;

let ERH_HECKE_DUAL_ARB = prove
 (`!(G:B group) chi y.
        chi IN erh_hecke_dual G /\ ~(y IN group_carrier G) ==> chi y = ARB`,
  REWRITE_TAC[erh_hecke_dual; IN_ELIM_THM; EXTENSIONAL] THEN SET_TAC[]);;

let ERH_HECKE_DUAL_ORTHOGONALITY = prove
 (`!(G:B group) x.
        FINITE(group_carrier G) /\ abelian_group G /\ x IN group_carrier G
        ==> vsum (erh_hecke_dual G) (\chi. chi x) =
            if x = group_id G then Cx(&(CARD(group_carrier G))) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ERH_HECKE_DUAL_HAS_SIZE) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    TRANS_TAC EQ_TRANS `vsum (erh_hecke_dual G) (\chi:B->complex. Cx(&1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN
      SIMP_TAC[erh_hecke_dual; IN_ELIM_THM; ERH_HECKE_DUAL_ID];
      ASM_SIMP_TAC[VSUM_CONST; COMPLEX_CMUL; COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ERH_HECKE_DUAL_SEPARATES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi0:B->complex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ERH_HECKE_DUAL_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `!y. y IN group_carrier G ==> ~((chi0:B->complex) y = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_DUAL_HOMOMORPHISM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (erh_hecke_dual G) (\chi:B->complex. chi x) =
    vsum (erh_hecke_dual G) (\chi. chi0 x * chi x)`
  MP_TAC THENL
   [MP_TAC(ISPECL
     [`\chi:B->complex. chi (x:B)`;
      `\chi:B->complex. RESTRICTION (group_carrier G) (\y. chi0 y * chi y)`;
      `erh_hecke_dual(G:B group)`] VSUM_BIJECTION) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [ASM_SMT_TAC[ERH_HECKE_DUAL_RESTRICTION; ERH_HECKE_DUAL_HOM_MUL;
         ERH_HECKE_DUAL_IMP_HOMOMORPHISM];
        ALL_TAC] THEN
      X_GEN_TAC `psi:B->complex` THEN DISCH_TAC THEN
      REWRITE_TAC[EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL
       [EXISTS_TAC `RESTRICTION (group_carrier G)
                      (\y. inv((chi0:B->complex) y) * psi y)` THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC[ERH_HECKE_DUAL_RESTRICTION; ERH_HECKE_DUAL_HOM_MUL;
            ERH_HECKE_DUAL_HOM_INV; ERH_HECKE_DUAL_IMP_HOMOMORPHISM];
          ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; COMPLEX_MUL_ASSOC; COMPLEX_MUL_RINV;
            COMPLEX_MUL_LID; ERH_HECKE_DUAL_ARB]];
        ASM_SMT_TAC[FUN_EQ_THM; ERH_HECKE_DUAL_ARB; RESTRICTION;
          COMPLEX_EQ_MUL_LCANCEL]];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[o_DEF; RESTRICTION]];
    ASM_SIMP_TAC[VSUM_COMPLEX_LMUL] THEN
    SPEC_TAC(`vsum (erh_hecke_dual G) (\chi:B->complex. chi x)`,`S:complex`) THEN
    UNDISCH_TAC `~((chi0:B->complex) x = Cx(&1))` THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Class group characters are Hecke characters.                              *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_DUAL_CLASS_UNIT = prove
 (`!(k:A ring) u.
        number_field k /\ u IN unit_ideles_outside k {}
        ==> finite_idele_class (ring_of_integers k) (SND u) =
            group_id(class_group(ring_of_integers k))`,
  REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers k:A ring`; `{}:(A->bool)->bool`;
     `SND(u:adele)`] FINITE_IDELE_CLASS_UNIT_IDELES_OUTSIDE) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN
  SUBGOAL_THEN
   `{ideal_class (ring_of_integers k) P | P |
     P IN {} /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0 (ring_of_integers k:A ring)})} = {}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY]; ALL_TAC] THEN
  ASM_SMT_TAC[trivial_group; TRIVIAL_GROUP_SUBGROUP_GENERATED_EMPTY;
    SUBGROUP_GENERATED]);;

let ERH_HECKE_DUAL_BOX_UNIT = prove
 (`!(k:A ring) y.
        number_field k /\ ring_unit (adele_ring k) y /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> SND y P IN higher_units_at (ring_of_integers k) P 0)
        ==> y IN unit_ideles_outside k {}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[unit_ideles_outside; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_UNIT_IDELES_OUTSIDE; DEDEKIND_RING_OF_INTEGERS;
    IDELE_FINITE_PART; HIGHER_UNITS_AT_FINITE_ADELE_VALUATION; RING_OF_INTEGERS]);;

let ERH_HECKE_DUAL_CONTINUOUS = prove
 (`!(k:A ring)
    (f:adele->complex).
        number_field k /\
        (!x b. ring_unit (adele_ring k) x /\ b IN unit_ideles_outside k {}
               ==> f(ring_mul (adele_ring k) x b) = f x)
        ==> continuous_map (idele_topology k,euclidean) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY_CONSTANT THEN
  ASM_SIMP_TAC[TOPSPACE_EUCLIDEAN; IN_UNIV; TOPSPACE_IDELE_TOPOLOGY;
    IN_ELIM_THM] THEN
  X_GEN_TAC `x:adele` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `topspace(infinite_idele_topology(k:A ring))`;
                 `(\P:A->bool. 0)`] IDELE_TOPOLOGY_BOX_OPEN) THEN
  ASM_REWRITE_TAC[OPEN_IN_TOPSPACE; EMPTY_GSPEC; FINITE_EMPTY] THEN
  ABBREV_TAC
   `B = {y:adele |
         y IN group_carrier(unit_group(adele_ring k)) /\
         FST y IN topspace(infinite_idele_topology k) /\
         !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> SND y P IN higher_units_at (ring_of_integers k) P 0}` THEN
  DISCH_TAC THEN
  EXISTS_TAC `left_coset (unit_group(adele_ring k)) x (B:adele->bool)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES; TOPOLOGICAL_GROUP_IDELES;
     UNIT_GROUP; IN_ELIM_THM];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; UNIT_GROUP] THEN
    EXISTS_TAC `ring_1(adele_ring(k:A ring))` THEN
    ASM_SIMP_TAC[RING_MUL_RID; RING_UNIT_IN_CARRIER] THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP; RING_UNIT_1;
      TOPSPACE_INFINITE_IDELE_TOPOLOGY] THEN
    ASM_SMT_TAC[adele_ring; PROD_RING; RING_UNIT_1;
      HIGHER_UNITS_AT_FINITE_ADELE_VALUATION; DEDEKIND_RING_OF_INTEGERS;
      RING_OF_INTEGERS; FINITE_ADELE_VALUATION_1];
    REWRITE_TAC[LEFT_COSET_AS_IMAGE; FORALL_IN_IMAGE; UNIT_GROUP] THEN
    X_GEN_TAC `b:adele` THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[IN_ELIM_THM; UNIT_GROUP] THEN
    ASM_SMT_TAC[ERH_HECKE_DUAL_BOX_UNIT]]);;

let ERH_HECKE_DUAL_IDELE_CLASS = prove
 (`!(k:A ring).
        number_field k
        ==> group_homomorphism
             (unit_group(adele_ring k),class_group(ring_of_integers k))
             (\x. finite_idele_class (ring_of_integers k) (SND x)) /\
            (!x. ring_unit (adele_ring k) x
                 ==> finite_idele_class (ring_of_integers k) (SND x) IN
                     group_carrier(class_group(ring_of_integers k))) /\
            (!c. c IN group_carrier(class_group(ring_of_integers k))
                 ==> ?x. ring_unit (adele_ring k) x /\
                         finite_idele_class (ring_of_integers k) (SND x) = c)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP GROUP_EPIMORPHISM_IDELE_CLASS) THEN
  REWRITE_TAC[group_epimorphism; o_DEF] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism]) THEN
  REWRITE_TAC[EXTENSION; SUBSET; FORALL_IN_IMAGE; IN_IMAGE; UNIT_GROUP;
              IN_ELIM_THM] THEN
  SMT_TAC[]);;

let ERH_HECKE_DUAL_UNIFORMIZER_CLASS = prove
 (`!(k:A ring) P.
        number_field k /\ P IN tr_arith_fin_place k
        ==> finite_idele_class (ring_of_integers k)
              (SND(uniformizer_idele k P)) =
            ideal_class (ring_of_integers k) P`,
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HCA_UNIFORMIZER_IDELE_VALUATION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IDELE_FINITE_PART) THEN
  ASM_SIMP_TAC[FINITE_IDELE_CLASS_CONTENT; DEDEKIND_RING_OF_INTEGERS] THEN
  SUBGOAL_THEN
   `finite_idele_content (ring_of_integers k) (SND(uniformizer_idele k P)) =
    frag_of (P:A->bool)`
  SUBST1_TAC THENL
   [REWRITE_TAC[finite_idele_content; frag_of] THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[RING_OF_INTEGERS];
    ASM_SMT_TAC[DIVISOR_SYMBOL_OF; IDEAL_CLASS_IN_CLASS_GROUP;
      DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; PRIME_IMP_RING_IDEAL]]);;

let ERH_HECKE_DUAL_PRINCIPAL_CLASS = prove
 (`!(k:A ring) x.
        number_field k /\ x IN principal_ideles k
        ==> finite_idele_class (ring_of_integers k) (SND x) =
            group_id(class_group(ring_of_integers k))`,
  ASM_SMT_TAC[principal_ideles; IN_IMAGE; adele_map; FINITE_IDELE_CLASS_PRINCIPAL;
    RING_OF_INTEGERS_FRACTION_FIELD; FIELD_UNIT;
    NUMBER_FIELD_IMP_FIELD]);;

let ERH_HECKE_CLASS_CHARACTER = prove
 (`!(k:A ring) (chi:((A->bool)->bool)->complex).
        number_field k /\
        group_homomorphism(class_group(ring_of_integers k),unit_group complex_ring)
                          chi
        ==> ?om. finite_order_hecke_character k om /\
                 (erh_hecke_trivial k om <=>
                  !c. c IN group_carrier(class_group(ring_of_integers k))
                      ==> chi c = Cx(&1)) /\
                 !P. P IN tr_arith_fin_place k
                     ==> hecke_unramified_at k om P /\
                         erh_hecke_euler k om P =
                         chi(ideal_class (ring_of_integers k) P)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ERH_HECKE_DUAL_IDELE_CLASS) THEN
  ABBREV_TAC
   `om = \x:adele.
           (chi:((A->bool)->bool)->complex)
             (finite_idele_class (ring_of_integers k) (SND x))` THEN
  EXISTS_TAC `om:adele->complex` THEN
  SUBGOAL_THEN
   `group_homomorphism(unit_group(adele_ring (k:A ring)),unit_group complex_ring)
      om`
  (LABEL_TAC "omhom") THENL
   [ASM_SMT_TAC[o_DEF; GROUP_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN unit_ideles_outside (k:A ring) {} ==> om b = Cx(&1)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_DUAL_CLASS_UNIT; ERH_HECKE_DUAL_ID];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[finite_order_hecke_character; hecke_character] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ERH_HECKE_DUAL_PRINCIPAL_CLASS; ERH_HECKE_DUAL_ID];
      MATCH_MP_TAC ERH_HECKE_DUAL_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `ring_unit (adele_ring k) (b:adele)` ASSUME_TAC THENL
       [UNDISCH_TAC `b IN unit_ideles_outside (k:A ring) {}` THEN
        SIMP_TAC[unit_ideles_outside; IN_ELIM_THM];
        ALL_TAC] THEN
      USE_THEN "omhom" (MP_TAC o CONJUNCT2 o
        GEN_REWRITE_RULE I [ERH_HECKE_DUAL_HOMOMORPHISM]) THEN
      ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; COMPLEX_MUL_RID];
      EXISTS_TAC `CARD(group_carrier(class_group(ring_of_integers(k:A ring))))` THEN
      ASM_SIMP_TAC[CARD_EQ_0; FINITE_CLASS_GROUP; GROUP_CARRIER_NONEMPTY;
        UNIT_GROUP; IN_ELIM_THM] THEN
      ASM_SMT_TAC[ERH_HECKE_DUAL_POW_CARD; FINITE_CLASS_GROUP]];
    ASM_SMT_TAC[erh_hecke_trivial];
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `hecke_unramified_at (k:A ring) om P`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HECKE_ADMITS_MODULUS_UNRAMIFIED THEN
      EXISTS_TAC `ring_carrier(ring_of_integers(k:A ring))` THEN
      UNDISCH_TAC `(P:A->bool) IN tr_arith_fin_place k` THEN
      REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[hecke_admits_modulus];
        UNDISCH_TAC `prime_ideal (ring_of_integers k) (P:A->bool)` THEN
        REWRITE_TAC[prime_ideal; proper_ideal] THEN SET_TAC[]];
      ASM_SMT_TAC[erh_hecke_euler; ERH_HECKE_DUAL_UNIFORMIZER_CLASS]]]);;

(* ------------------------------------------------------------------------- *)
(* Principal primes of degree one of arbitrarily large norm.                 *)
(* ------------------------------------------------------------------------- *)

let ERH_HECKE_DUAL_TRIVIAL_SUM = prove
 (`!G:B group.
        vsum (erh_hecke_dual G)
             (\chi. if !c. c IN group_carrier G ==> chi c = Cx(&1)
                    then Cx(&1) else Cx(&0)) = Cx(&1)`,
  GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (erh_hecke_dual G)
         (\chi:B->complex.
             if chi = RESTRICTION (group_carrier G) (\c. Cx(&1))
             then Cx(&1) else vec 0)` THEN
  ASM_SMT_TAC[VSUM_EQ; COMPLEX_VEC_0; VSUM_DELTA; ERH_HECKE_DUAL_RESTRICTION;
    ERH_HECKE_DUAL_HOMOMORPHISM; COMPLEX_MUL_LID; FUN_EQ_THM; RESTRICTION;
      ERH_HECKE_DUAL_ARB]);;

let ERH_HECKE_DUAL_POLE = prove
 (`!K:complex->complex.
        K continuous_on {s | &1 <= Re s}
        ==> ~(!s. &1 < Re s ==> K s = inv(s - Cx(&1)))`,
  GEN_TAC THEN REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
  DISCH_THEN(MP_TAC o SPEC `Cx(&1)`) THEN
  REWRITE_TAC[IN_ELIM_THM; RE_CX; REAL_LE_REFL; continuous_within] THEN
  DISCH_THEN(MP_TAC o SPEC `&1`) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN DISCH_TAC THEN
  ABBREV_TAC `N = norm((K:complex->complex)(Cx(&1)))` THEN
  ABBREV_TAC `t = min (d / &2) (inv(N + &2))` THEN
  SUBGOAL_THEN `&0 < t /\ t < d /\ N + &2 <= inv t` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV; REAL_INV_INV; REAL_LE_INV2; NORM_POS_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Cx(&1 + t)`) THEN
  ASM_SMT_TAC[RE_CX; dist; CX_SUB; COMPLEX_NORM_CX; CX_INV;
    NORM_TRIANGLE_SUB]);;

let ERH_HECKE_DUAL_EXCEPTIONAL = prove
 (`!(k:A ring) n.
        number_field k
        ==> ?E. FINITE E /\
                !p P. prime p /\ ~(p IN E) /\ P IN erh_hecke_ones k p
                      ==> tr_arith_fin_place_e k P = 1 /\
                          prime(ideal_norm (ring_of_integers k) P) /\
                          n < ideal_norm (ring_of_integers k) P`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{p | p <= n} UNION
    {p | prime p /\
         ?P. prime_ideal (ring_of_integers k) P /\
             ring_of_num (k:A ring) p IN P /\
             1 < ramification_index (integer_ring,ring_of_integers k)
                   (ring_of_int k) P}` THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_NUMSEG_LE;
               NUMBER_FIELD_FINITE_RAMIFIED_PRIMES] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM; NOT_LE; NOT_EXISTS_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `P:A->bool`)) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ERH_HECKE_MEM_ONES]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ideal_norm (ring_of_integers k) (P:A->bool) = p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC ERH_HECKE_IDEAL_NORM_ONES THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_RES_PRIME_MEM) THEN
  MP_TAC(SPEC_ALL TR_ARITH_FIN_PLACE_E_POS) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(P:A->bool) IN tr_arith_fin_place k` THEN
  REWRITE_TAC[tr_arith_fin_place; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_arith_fin_place_e]);;

let ERH_HECKE_DUAL_WEIGHT_SUM = prove
 (`!(k:A ring) OM p.
        number_field k /\
        (!chi P. chi IN erh_hecke_dual(class_group(ring_of_integers k)) /\
                 P IN tr_arith_fin_place k
                 ==> erh_hecke_euler k (OM chi) P =
                     chi(ideal_class (ring_of_integers k) P))
        ==> vsum (erh_hecke_dual(class_group(ring_of_integers k)))
                 (\chi. erh_hecke_weight k (OM chi) p) =
            vsum (erh_hecke_ones k p)
                 (\P. if principal_ideal (ring_of_integers k) P
                      then Cx(&(CARD(group_carrier
                                  (class_group(ring_of_integers k)))))
                      else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[erh_hecke_weight] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\(chi:((A->bool)->bool)->complex) P.
        erh_hecke_euler (k:A ring) (OM chi) P`;
    `erh_hecke_dual(class_group(ring_of_integers(k:A ring)))`;
    `erh_hecke_ones (k:A ring) p`] VSUM_SWAP)) THEN
  ASM_SIMP_TAC[ERH_HECKE_DUAL_FINITE; FINITE_CLASS_GROUP;
               ERH_HECKE_ONES_FINITE] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  ASM_SIMP_TAC[ERH_HECKE_MEM_ONES; tr_arith_fin_place; IN_ELIM_THM;
    RING_OF_INTEGERS; ERH_HECKE_DUAL_ORTHOGONALITY; FINITE_CLASS_GROUP;
    ABELIAN_CLASS_GROUP; DEDEKIND_RING_OF_INTEGERS; IDEAL_CLASS_IN_CLASS_GROUP;
    PRIME_IMP_RING_IDEAL; IDEAL_CLASS_EQ_ID]);;

let ERH_HECKE_DUAL_EXP_CONTINUOUS = prove
 (`!(c:complex) (w:complex) (s:complex->bool).
        (\z. c * w * cexp(--z * w)) continuous_on s`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
  SUBGOAL_THEN `(\z. cexp(--z * w)) = cexp o (\z. --z * w)` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
  SUBGOAL_THEN `(\z. --z * w) = (\z. z * --w)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL THEN REWRITE_TAC[CONTINUOUS_ON_ID]);;

let ERH_HECKE_PRINCIPAL_PRIMES = prove
 (`!(k:A ring) n.
        number_field k
        ==> ?P. P IN tr_arith_fin_place k /\
                principal_ideal (ring_of_integers k) P /\
                tr_arith_fin_place_e k P = 1 /\
                prime(ideal_norm (ring_of_integers k) P) /\
                n < ideal_norm (ring_of_integers k) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `E:num->bool` STRIP_ASSUME_TAC o
    SPEC `n:num` o MATCH_MP ERH_HECKE_DUAL_EXCEPTIONAL) THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
  SUBGOAL_THEN
   `FINITE(erh_hecke_dual(class_group(ring_of_integers(k:A ring))))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ERH_HECKE_DUAL_FINITE; FINITE_CLASS_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?OM. !chi. chi IN erh_hecke_dual(class_group(ring_of_integers(k:A ring)))
               ==> finite_order_hecke_character k (OM chi) /\
                   (erh_hecke_trivial k (OM chi) <=>
                    !c. c IN group_carrier(class_group(ring_of_integers k))
                        ==> chi c = Cx(&1)) /\
                   !P. P IN tr_arith_fin_place k
                       ==> hecke_unramified_at k (OM chi) P /\
                           erh_hecke_euler k (OM chi) P =
                           chi(ideal_class (ring_of_integers k) P)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[ERH_HECKE_CLASS_CHARACTER; ERH_HECKE_DUAL_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?bnd. !chi. chi IN erh_hecke_dual(class_group(ring_of_integers(k:A ring)))
              ==> bnd chi continuous_on {s | &1 <= Re s} /\
                  !s. &1 < Re s
                      ==> ((\p. erh_hecke_weight k (OM chi) p *
                                Cx(log(&p)) * cexp(--s * Cx(log(&p)))) sums
                           (bnd chi s +
                            (if !c. c IN group_carrier
                                          (class_group(ring_of_integers k))
                                    ==> chi c = Cx(&1)
                             then Cx(&1) else Cx(&0)) / (s - Cx(&1))))
                          {p | prime p}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[ERH_HECKE_BOUNDARY; erh_hecke_boundary_at];
    ALL_TAC] THEN
  ABBREV_TAC
   `W = \p. vsum (erh_hecke_dual(class_group(ring_of_integers k)))
                 (\chi. erh_hecke_weight (k:A ring) (OM chi) p)` THEN
  SUBGOAL_THEN `!p. prime p /\ ~(p IN E) ==> (W:num->complex) p = Cx(&0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ERH_HECKE_DUAL_WEIGHT_SUM; COMPLEX_VEC_0; VSUM_EQ_0;
      ERH_HECKE_MEM_ONES];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\s. vsum (E INTER {p | prime p})
             (\p. (W:num->complex) p * Cx(log(&p)) * cexp(--s * Cx(log(&p)))) -
        vsum (erh_hecke_dual(class_group(ring_of_integers(k:A ring))))
             (\chi. bnd chi s)`
   ERH_HECKE_DUAL_POLE) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_VSUM; FINITE_INTER;
      ERH_HECKE_DUAL_EXP_CONTINUOUS];
    ALL_TAC] THEN
  X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\(chi:((A->bool)->bool)->complex) (p:num).
       erh_hecke_weight (k:A ring) (OM chi) p * Cx(log(&p)) *
       cexp(--s * Cx(log(&p)))`;
    `\chi:((A->bool)->bool)->complex.
       bnd chi s +
       (if !c. c IN group_carrier(class_group(ring_of_integers(k:A ring)))
               ==> chi c = Cx(&1)
        then Cx(&1) else Cx(&0)) / (s - Cx(&1))`;
    `{p:num | prime p}`;
    `erh_hecke_dual(class_group(ring_of_integers(k:A ring)))`]
   SERIES_VSUM_FINITE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; VSUM_ADD; complex_div; ERH_HECKE_DUAL_TRIVIAL_SUM;
    COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN
   `(\p. vsum (erh_hecke_dual (class_group (ring_of_integers(k:A ring))))
              (\chi. erh_hecke_weight k (OM chi) p) *
         Cx(log(&p)) * cexp(--s * Cx(log(&p)))) =
    (\p. W p * Cx(log(&p)) * cexp(--s * Cx(log(&p))))`
  SUBST1_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "sums") THEN
  MP_TAC(ISPECL
   [`\p. (W:num->complex) p * Cx(log(&p)) * cexp(--s * Cx(log(&p)))`;
    `E:num->bool`; `{p:num | prime p}`] SERIES_FINITE_SUPPORT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_INTER; IN_ELIM_THM; COMPLEX_MUL_LZERO;
                 COMPLEX_VEC_0];
    DISCH_TAC] THEN
  REMOVE_THEN "sums" (fun th ->
    FIRST_ASSUM(MP_TAC o MATCH_MP SERIES_UNIQUE o CONJ th)) THEN
  CONV_TAC COMPLEX_RING);;
