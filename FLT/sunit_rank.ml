(* ========================================================================= *)
(* The S-unit theorem for a number field k, and the logarithmic embedding of *)
(* the S-units that FLT/sidele_cohomology.ml needs. S is a set of primes of  *)
(* O = ring_of_integers k as in ANT/sunits.ml (elements of S that are not    *)
(* nonzero primes are ignored); write S' for the nonzero primes in S and r = *)
(* CARD(infinite_places k) - 1 for the unit rank. Any CARD S' +              *)
(* CARD(infinite_places k) S-units satisfy a nontrivial relation             *)
(* (NUMBER_FIELD_S_UNITS_DEPENDENT), and there are fundamental S-units: CARD *)
(* S' + r independent S-units such that every S-unit is a root of unity      *)
(* times a product of integer powers of them                                 *)
(* (NUMBER_FIELD_FUNDAMENTAL_S_UNITS, in the form of                         *)
(* NUMBER_FIELD_FUNDAMENTAL_UNITS of ANT/unit_theorem.ml).                   *)
(* If k contains a primitive n-th                                            *)
(* root of unity, the quotient of the S-units by their n-th powers has n EXP *)
(* (CARD S' + r + 1) elements (NUMBER_FIELD_S_UNITS_MOD_POWERS).             *)
(*                                                                           *)
(* The places of S are W = IMAGE INL S' UNION IMAGE INR (infinite_places k), *)
(* of type (A->bool)+(A->real): the primes themselves and ANT's infinite     *)
(* places. The new constant place_log k x w is log |x|_w, with the           *)
(* normalized |x|_P = N(P) zpow --v_P(x) at a prime P and e_v log v(x) at an *)
(* infinite place v, e_v the number of complex embeddings inducing v. It is  *)
(* additive on the nonzero elements (NUMBER_FIELD_PLACE_LOG_MUL) and it sums *)
(* to 0 over W on the S-units (NUMBER_FIELD_PLACE_LOG_SUM, the product       *)
(* formula). For f in the Galois group of (k,l) h,                           *)
(* place_log l (f x) (f.w) = place_log l x w with f.(INL Q) = INL(IMAGE f Q) *)
(* and f.(INR v) = INR(v o inverse f) (NUMBER_FIELD_PLACE_LOG_CONJUGATE; N(f *)
(* Q) = N(Q) is NUMBER_FIELD_IDEAL_NORM_CONJUGATE).                          *)
(*                                                                           *)
(* Two lemmas on finitely generated abelian groups: the free part            *)
(* (FINITELY_GENERATED_ABELIAN_GROUP_INDEPENDENT_BASIS of                    *)
(* ANT/fingen_group.ml: a finite independent set t                           *)
(* such that every element is an element of finite order times a product of  *)
(* integer powers of the elements of t, and no independent set is larger     *)
(* than t), and the uniqueness of that representation                        *)
(* (ABELIAN_GROUP_FREE_PART_UNIQUE).                                         *)
(*                                                                           *)
(* Routes. Dependence, independence and the fundamental S-units are          *)
(* S_UNIT_GROUP_DEPENDENT, S_UNIT_GROUP_INDEPENDENT and                      *)
(* S_UNIT_GROUP_FUNDAMENTAL of ANT/sunit_rank.ml, applied to S': the S-units *)
(* of S' are those of S (S_UNIT_GROUP_NONZERO_PRIMES). The generator w(P) of *)
(* P^h for P in S', h the class number (NUMBER_FIELD_S_UNIT_PRIME_GENERATOR) *)
(* is that of NUMBER_FIELD_PRIME_POW_GENERATOR, an S-unit because P is in S. *)
(* Powers: the roots of unity are                                            *)
(* S-units of finite order (NUMBER_FIELD_ROOT_OF_UNITY_S_UNIT); with z0 a    *)
(* generator of the roots of unity (NUMBER_FIELD_ROOTS_OF_UNITY_CYCLIC, n    *)
(* dividing its order), (j,c) |-> the coset of z0^j prod_t t^(c t), j < n    *)
(* and c < n on t, is a bijection onto the quotient: onto by division with   *)
(* remainder of the exponents, one-to-one by the uniqueness of the           *)
(* representation (ABELIAN_GROUP_FREE_PART_UNIQUE). Dominant units: for      *)
(* each infinite place v there is a unit with log                            *)
(* |u|_v' < 0 at every other infinite place                                  *)
(* (NUMBER_FIELD_PLACE_LOG_DOMINANT_UNIT, from                               *)
(* NUMBER_FIELD_UNIT_DOMINANT_PLACE). Conjugation:                           *)
(* NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE, IDEAL_NORM_RESIDUE_IMAGE, and  *)
(* g |-> g o f, a bijection between the embeddings inducing v o inverse f    *)
(* and those inducing v.                                                     *)
(*                                                                           *)
(* ABELIAN_GROUP_FREE_PART_UNIQUE is here, and                               *)
(* NUMBER_FIELD_IDEAL_NORM_CONJUGATE is in ANT/nf_decomposition.ml.          *)
(*                                                                           *)
(* Uses: ANT/nf_valuation.ml, ANT/fingen_group.ml, ANT/sunits.ml,            *)
(* ANT/unit_theorem.ml (and with it ANT/complex_embeddings.ml,               *)
(* Multivariate/transcendentals.ml for log), ANT/product_formula.ml,         *)
(* ANT/classgroup_group.ml, ANT/nf_decomposition.ml and ANT/sunit_rank.ml    *)
(* (the S-unit theorem for a finite set of nonzero primes).                  *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 22 theorems of this file are kept.  *)

needs "Algebra/vectorspaces.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/sunits.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/sunit_rank.ml";;

(* ------------------------------------------------------------------------- *)
(* The free part of a finitely generated abelian group.                      *)
(* ------------------------------------------------------------------------- *)

(* The representation is unique: raise to a common multiple of the two       *)
(* orders and use the independence.                                          *)
let ABELIAN_GROUP_FREE_PART_UNIQUE = prove
 (`!G t (z:A) z' a a'.
        abelian_group G /\ FINITE t /\ t SUBSET group_carrier G /\
        (!n. group_sum G t (\x. group_zpow G x (n x)) = group_id G
             ==> !x. x IN t ==> n x = &0) /\
        z IN group_carrier G /\ ~(group_element_order G z = 0) /\
        z' IN group_carrier G /\ ~(group_element_order G z' = 0) /\
        group_mul G z (group_sum G t (\x. group_zpow G x (a x))) =
        group_mul G z' (group_sum G t (\x. group_zpow G x (a' x)))
        ==> z = z' /\ !x. x IN t ==> a x = a' x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "indep")
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `!x:A. x IN t ==> x IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A->int. FINITE {x | x IN t /\
                          ~(group_zpow G x (b x) = group_id G)} /\
               (!x. x IN t ==> group_zpow G x (b x) IN group_carrier G)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW]; ALL_TAC] THEN
  ABBREV_TAC
   `m = group_element_order G (z:A) * group_element_order G (z':A)` THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN ASM_REWRITE_TAC[MULT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow G (z:A) (&m) = group_id G /\
    group_zpow G (z':A) (&m) = group_id G`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW_EQ_ID; num_divides; DIVIDES_LMUL;
     DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b:A->int.
      group_zpow G (group_sum G t (\x. group_zpow G x (b x))) (&m) =
      group_sum G t (\x. group_zpow G x (b x * &m))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[ABELIAN_GROUP_SUM_ZPOW; GROUP_SUM_EQ; GROUP_ZPOW_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b c:A->int.
      group_sum G t (\x. group_zpow G x (b x - c x)) =
      group_div G (group_sum G t (\x. group_zpow G x (b x)))
                  (group_sum G t (\x. group_zpow G x (c x)))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_SIMP_TAC[group_div; GSYM ABELIAN_GROUP_SUM_INV;
      GSYM ABELIAN_GROUP_SUM_MUL; GROUP_INV; FINITE_RESTRICT] THEN
    ASM_SMT_TAC[GROUP_SUM_EQ; GROUP_ZPOW_NEG; GROUP_ZPOW_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN t ==> (a:A->int) x = a' x` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_sum G t (\x. group_zpow G x ((a:A->int) x * &m)) =
      group_sum G t (\x. group_zpow G x ((a':A->int) x * &m))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_SUM; GROUP_MUL_LID];
      ALL_TAC] THEN
    USE_THEN "indep" (MP_TAC o SPEC
     `\x:A. (a:A->int) x * &m - a' x * &m`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC GROUP_DIV_REFL THEN REWRITE_TAC[GROUP_SUM];
      ASM_SMT_TAC[INT_SUB_RDISTRIB; INT_ENTIRE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC
   `group_mul G (z:A) (group_sum G t (\x. group_zpow G x (a x))) =
    group_mul G z' (group_sum G t (\x. group_zpow G x (a' x)))` THEN
  SUBGOAL_THEN
   `group_sum G t (\x. group_zpow G x ((a:A->int) x)) =
    group_sum G t (\x. group_zpow G x ((a':A->int) x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC GROUP_SUM_EQ THEN ASM_SIMP_TAC[];
    ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_SUM]]);;


(* ------------------------------------------------------------------------- *)
(* Any CARD S' + CARD(infinite_places k) S-units are dependent.              *)
(* ------------------------------------------------------------------------- *)

(* The elements of S that are not nonzero primes do not change the S-units.  *)
let S_UNIT_GROUP_NONZERO_PRIMES = prove
 (`!k:A ring S.
        s_unit_group k {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                            ~(P = {ring_0 k})} =
        s_unit_group k S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s_unit_group] THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

(* S_UNIT_GROUP_DEPENDENT for the nonzero primes of S; there is at least one *)
(* infinite place.                                                           *)
let NUMBER_FIELD_S_UNITS_DEPENDENT =
  prove
   (`!k:A ring S t.
        number_field k /\ FINITE S /\ FINITE t /\
        t SUBSET group_carrier(s_unit_group k S) /\
        CARD {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k})} +
        CARD(infinite_places k) <= CARD t
        ==> ?n. (?u. u IN t /\ ~(n u = &0)) /\
                group_sum (s_unit_group k S) t
                  (\u. group_zpow (s_unit_group k S) u (n u)) =
                ring_1 k`,
    REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM S_UNIT_GROUP_NONZERO_PRIMES] THEN
    STRIP_TAC THEN MATCH_MP_TAC S_UNIT_GROUP_DEPENDENT THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    ASM_SMT_TAC[CARD_EQ_0; FINITE_INFINITE_PLACES; INFINITE_PLACES_NONEMPTY]);;


(* ------------------------------------------------------------------------- *)
(* CARD S' + r independent S-units.                                          *)
(* ------------------------------------------------------------------------- *)

(* For P in S, an S-unit generating P^h, h the class number: its valuation   *)
(* is h at P and 0 at the other nonzero primes.                              *)
let NUMBER_FIELD_S_UNIT_PRIME_GENERATOR = prove
 (`!k:A ring S P.
        number_field k /\ P IN S /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ?a. a IN group_carrier(s_unit_group k S) /\
                !Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                    ==> dedekind_valuation (ring_of_integers k,k) I Q a =
                        if Q = P then &(class_number(ring_of_integers k))
                        else &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_PRIME_POW_GENERATOR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:A` THEN
  ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM; COND_RAND; COND_EXPAND] THEN
  ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* Fundamental S-units.                                                      *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_ROOT_OF_UNITY_S_UNIT = prove
 (`!k:A ring S x m.
        number_field k /\ x IN ring_carrier k /\
        1 <= m /\ ring_pow k x m = ring_1 k
        ==> x IN group_carrier(s_unit_group k S) /\
            ~(group_element_order (s_unit_group k S) x = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN
    ASM_SMT_TAC[NUMBER_FIELD_VALUATION_POW; NUMBER_FIELD_VALUATION_1;
      INT_ENTIRE; RING_POW_ZERO; FIELD_NONTRIVIAL];
    DISCH_TAC] THEN
  ASM_SMT_TAC[GROUP_ELEMENT_ORDER_EQ_0; S_UNIT_GROUP_POW; S_UNIT_GROUP]);;

let NUMBER_FIELD_FUNDAMENTAL_S_UNITS = prove
 (`!k:A ring S.
        number_field k /\ FINITE S
        ==> ?t. t HAS_SIZE
                (CARD {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k})} +
                 (CARD(infinite_places k) - 1)) /\
                t SUBSET group_carrier(s_unit_group k S) /\
                (!n. group_sum (s_unit_group k S) t
                       (\u. group_zpow (s_unit_group k S) u (n u)) =
                     ring_1 k
                     ==> !u. u IN t ==> n u = &0) /\
                !u. u IN group_carrier(s_unit_group k S)
                    ==> ?z n. z IN ring_carrier k /\
                              (?m. 1 <= m /\ ring_pow k z m = ring_1 k) /\
                              u = ring_mul k z
                                   (group_sum (s_unit_group k S) t
                                     (\x. group_zpow (s_unit_group k S) x
                                                     (n x)))`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM S_UNIT_GROUP_NONZERO_PRIMES] THEN
  STRIP_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  ASM_SIMP_TAC[S_UNIT_GROUP_FUNDAMENTAL; FINITE_RESTRICT; IN_ELIM_THM]);;

let NUMBER_FIELD_S_UNITS_MOD_POWERS_REPMUL = prove
 (`!G (z0:A) t p a q b n.
      abelian_group G /\ z0 IN group_carrier G /\ FINITE t /\
      t SUBSET group_carrier G
      ==> group_mul G
           (group_mul G (group_zpow G z0 p)
              (group_sum G t (\y. group_zpow G y (a y))))
           (group_pow G
             (group_mul G (group_zpow G z0 q)
                (group_sum G t (\y. group_zpow G y (b y)))) n) =
          group_mul G (group_zpow G z0 (p + &n * q))
            (group_sum G t (\y. group_zpow G y (a y + &n * b y)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!y:A. y IN t ==> y IN group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM GROUP_NPOW; ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW;
    GROUP_SUM] THEN
  SUBGOAL_THEN
   `group_zpow G (group_zpow G (z0:A) q) (&n) = group_zpow G z0 (&n * q)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_ZPOW_MUL] THEN AP_TERM_TAC THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow G (group_sum G t (\y. group_zpow G y ((b:A->int) y))) (&n) =
    group_sum G t (\y:A. group_zpow G y (&n * b y))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) ABELIAN_GROUP_SUM_ZPOW o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; GROUP_ZPOW] THEN
    ASM_SMT_TAC[GROUP_SUM_EQ; GROUP_ZPOW_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_MUL_MUL_SWAP; GROUP_ZPOW; GROUP_SUM;
    GROUP_ZPOW_ADD; ABELIAN_GROUP_SUM_MUL; FINITE_RESTRICT]);;

(* ------------------------------------------------------------------------- *)
(* The S-units modulo n-th powers.                                           *)
(* ------------------------------------------------------------------------- *)

(* With ANT's form ring_order k z = n of a primitive n-th root of unity.     *)
(* The lemma before it multiplies a representation by the n-th power of      *)
(* another.                                                                  *)
let NUMBER_FIELD_S_UNITS_MOD_POWERS =
  prove
   (`!k:A ring S n z.
        number_field k /\ FINITE S /\ ~(n = 0) /\
        z IN ring_carrier k /\ ring_order k z = n
        ==> group_carrier
             (quotient_group (s_unit_group k S)
               {ring_pow k x n | x | x IN group_carrier(s_unit_group k S)})
            HAS_SIZE
            n EXP (CARD {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                             ~(P = {ring_0 k})} +
                   CARD(infinite_places k))`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `S' = {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k:A})}` THEN
    STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    ABBREV_TAC `G = s_unit_group k (S:(A->bool)->bool)` THEN
    SUBGOAL_THEN `abelian_group(G:A group)` ASSUME_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[ABELIAN_S_UNIT_GROUP]; ALL_TAC] THEN
    SUBGOAL_THEN
     `{ring_pow k x n | x | x IN group_carrier G} =
      IMAGE (\x:A. group_pow G x n) (group_carrier G)`
    SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[S_UNIT_GROUP_POW; SIMPLE_IMAGE];
      ALL_TAC] THEN
    ABBREV_TAC `N = IMAGE (\x:A. group_pow G x n) (group_carrier G)` THEN
    SUBGOAL_THEN `(N:A->bool) normal_subgroup_of G /\ N subgroup_of G`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP] THEN EXPAND_TAC "N" THEN
      MP_TAC(ISPECL [`G:A group`; `G:A group`; `\x:A. group_pow G x n`]
        SUBGROUP_GROUP_IMAGE) THEN
      ASM_SIMP_TAC[ABELIAN_GROUP_HOMOMORPHISM_POWERING; group_image];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_FUNDAMENTAL_S_UNITS) THEN
    ASM_REWRITE_TAC[HAS_SIZE] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A->bool` (CONJUNCTS_THEN2
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "card"))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "indep")
       (LABEL_TAC "rep"))))) THEN
    SUBGOAL_THEN
     `group_id G = ring_1 k:A /\ group_mul G = ring_mul k /\
      (!x m. group_pow G x m = ring_pow k x m)`
    (LABEL_TAC "gops") THENL
     [EXPAND_TAC "G" THEN ASM_SIMP_TAC[S_UNIT_GROUP; S_UNIT_GROUP_POW];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL NUMBER_FIELD_ROOTS_OF_UNITY_CYCLIC) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `z0:A` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m0:num` STRIP_ASSUME_TAC)
       (LABEL_TAC "cyc")))) THEN
    SUBGOAL_THEN
     `!x:A m. x IN ring_carrier k /\ 1 <= m /\ ring_pow k x m = ring_1 k
              ==> x IN group_carrier G /\ ~(group_element_order G x = 0)`
    (LABEL_TAC "rou") THENL
     [ASM_SMT_TAC[NUMBER_FIELD_ROOT_OF_UNITY_S_UNIT];
      ALL_TAC] THEN
    USE_THEN "rou" (MP_TAC o SPECL [`z0:A`; `m0:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ABBREV_TAC `w = group_element_order G (z0:A)` THEN
    SUBGOAL_THEN `(n:num) divides w` ASSUME_TAC THENL
     [SUBGOAL_THEN `ring_pow k (z0:A) w = ring_1 k` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`G:A group`; `z0:A`; `w:num`] GROUP_POW_EQ_ID) THEN
        ASM_REWRITE_TAC[DIVIDES_REFL];
        ALL_TAC] THEN
      SUBGOAL_THEN `ring_pow k (z:A) n = ring_1 k` ASSUME_TAC THENL
       [ASM_SMT_TAC[RING_POW_EQ_1; DIVIDES_REFL];
        ALL_TAC] THEN
      USE_THEN "cyc" (MP_TAC o SPEC `z:A`) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_TAC `j0:num`) THEN
      UNDISCH_TAC `ring_order k (z:A) = n` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC[GSYM RING_POW_EQ_1; RING_POW_POW] THEN
      ONCE_REWRITE_TAC[MULT_SYM] THEN
      ASM_SIMP_TAC[GSYM RING_POW_POW; RING_POW_ONE];
      ALL_TAC] THEN
    USE_THEN "gops" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th])) THEN
    REMOVE_THEN "gops" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `!u:A. u IN group_carrier G
            ==> ?m a. u = group_mul G (group_zpow G z0 (&m))
                                      (group_sum G t (\y. group_zpow
                                                      G y (a y)))`
    (LABEL_TAC "rep2") THENL
     [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
      USE_THEN "rep" (MP_TAC o SPEC `u:A`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `zt:A` (X_CHOOSE_THEN `a:A->int`
        STRIP_ASSUME_TAC)) THEN
      USE_THEN "cyc" (MP_TAC o SPEC `zt:A`) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `j:num` SUBST_ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [`j:num`; `a:A->int`] THEN
      ASM_REWRITE_TAC[GROUP_NPOW];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p. ~(group_element_order G (group_zpow G (z0:A) p) = 0)`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0; GROUP_ZPOW;
        NOT_FORALL_THM; NOT_IMP] THEN EXISTS_TAC `w:num` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM GROUP_NPOW] THEN
      ASM_SMT_TAC[GROUP_ZPOW_MUL; GROUP_ZPOW_EQ_ID; num_divides;
        DIVIDES_REFL; GROUP_ZPOW_ID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!p p' (a:A->int) a'.
        group_mul G (group_zpow G z0 p)
          (group_sum G t (\y. group_zpow G y (a y))) =
        group_mul G (group_zpow G z0 p')
          (group_sum G t (\y. group_zpow G y (a' y)))
        ==> (p == p') (mod &w) /\ !y. y IN t ==> a y = a' y`
    (LABEL_TAC "uniq") THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`G:A group`; `t:A->bool`; `group_zpow G (z0:A) p`;
                     `group_zpow G (z0:A) p'`; `a:A->int`; `a':A->int`]
        ABELIAN_GROUP_FREE_PART_UNIQUE) THEN
      ASM_SMT_TAC[GROUP_ZPOW; GROUP_ZPOW_EQ];
      ALL_TAC] THEN
    REMOVE_THEN "indep" (K ALL_TAC) THEN
    ABBREV_TAC
     `E = {c:A->num | (!y. y IN t ==> c y IN {i | i < n}) /\
                      (!y. ~(y IN t) ==> c y = 0)}` THEN
    SUBGOAL_THEN
     `({j | j < n} CROSS (E:(A->num)->bool)) HAS_SIZE
      n * n EXP CARD(t:A->bool)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC HAS_SIZE_CROSS THEN REWRITE_TAC[HAS_SIZE_NUMSEG_LT] THEN
      EXPAND_TAC "E" THEN MATCH_MP_TAC HAS_SIZE_FUNSPACE THEN
      ASM_REWRITE_TAC[HAS_SIZE_NUMSEG_LT; HAS_SIZE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `n EXP (CARD(S':(A->bool)->bool) + CARD(infinite_places(k:A ring))) =
      n * n EXP CARD(t:A->bool)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[infinite_places; IMAGE_EQ_EMPTY; COMPLEX_EMBEDDINGS_NONEMPTY;
       CARD_EQ_0; FINITE_INFINITE_PLACES; EXP];
      REWRITE_TAC[GSYM HAS_SIZE]] THEN
    SUBGOAL_THEN
     `(!r v:A. r IN group_carrier G /\ v IN group_carrier G
               ==> group_div G (group_mul G r v) r = v) /\
      (!r r':A. r IN group_carrier G /\ r' IN group_carrier G
                ==> group_mul G r' (group_div G r r') = r)`
    (CONJUNCTS_THEN2 (LABEL_TAC "divmul") (LABEL_TAC "muldiv")) THENL
     [ASM_SMT_TAC[group_div; abelian_group; GROUP_MUL_ASSOC; GROUP_INV;
       GROUP_MUL_RINV; GROUP_MUL_RID];
      ALL_TAC] THEN
    ABBREV_TAC
     `rho = \j (c:A->num). group_mul G (group_zpow G (z0:A) (&j))
                             (group_sum G t (\y. group_zpow G y (&(c y))))` THEN
    SUBGOAL_THEN `!j c. (rho:num->(A->num)->A) j c IN group_carrier G`
    ASSUME_TAC THENL
     [EXPAND_TAC "rho" THEN SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_SUM;
                                     ASSUME `(z0:A) IN group_carrier G`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `group_carrier(quotient_group G N) =
      IMAGE (\p. right_coset G N ((rho:num->(A->num)->A) (FST p) (SND p)))
            ({j | j < n} CROSS E)`
    SUBST1_TAC THENL
     [REMOVE_THEN "uniq" (K ALL_TAC) THEN
      ASM_SIMP_TAC[QUOTIENT_GROUP] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `X:A->bool` THEN
      REWRITE_TAC[IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS] THEN
      EQ_TAC THENL
       [DISCH_THEN(X_CHOOSE_THEN `x:A` (CONJUNCTS_THEN2 ASSUME_TAC
          SUBST1_TAC)) THEN
        USE_THEN "rep2" (MP_TAC o SPEC `x:A`) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `a:A->int`
          SUBST_ALL_TAC)) THEN
        MAP_EVERY EXISTS_TAC
         [`m MOD n`;
          `\y:A. if y IN t then num_of_int((a:A->int) y rem &n) else 0`] THEN
        SUBGOAL_THEN
         `!y:A. y IN t
                ==> &0 <= (a:A->int) y rem &n /\ a y rem &n < &n /\
                    a y rem &n + &n * a y div &n = a y`
        (LABEL_TAC "dv") THENL
         [ASM_SMT_TAC[];
          ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [ALL_TAC;
          ASM_SIMP_TAC[DIVISION];
          EXPAND_TAC "E" THEN ASM_SMT_TAC[]] THEN
        ASM_SIMP_TAC[RIGHT_COSET_EQ] THEN
        SUBGOAL_THEN
         `group_mul G (group_zpow G z0 (&m))
             (group_sum G t (\y:A. group_zpow G y ((a:A->int) y))) =
          group_mul G
           ((rho:num->(A->num)->A) (m MOD n)
              (\y:A. if y IN t then num_of_int(a y rem &n) else 0))
           (group_pow G (group_mul G (group_zpow G z0 (&(m DIV n)))
                          (group_sum G t (\y. group_zpow G y (a y div &n)))) n)`
        SUBST1_TAC THENL
         [EXPAND_TAC "rho" THEN
          ASM_SIMP_TAC[NUMBER_FIELD_S_UNITS_MOD_POWERS_REPMUL] THEN BINOP_TAC
            THENL
           [ASM_SMT_TAC[INT_OF_NUM_MUL];
            ASM_SMT_TAC[GROUP_SUM_EQ]];
          ALL_TAC] THEN
        ASM_SMT_TAC[GROUP_POW; GROUP_MUL; GROUP_ZPOW; GROUP_SUM; IN_IMAGE];
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `c:A->num`; `j':num`; `c':A->num`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `(!y:A. ~(y IN t) ==> (c:A->num) y = 0 /\ (c':A->num) y = 0) /\
      (!y. y IN t ==> c y < n /\ c' y < n)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(c:A->num) IN E` THEN UNDISCH_TAC `(c':A->num) IN E` THEN
      EXPAND_TAC "E" THEN REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`G:A group`; `N:A->bool`;
                   `(rho:num->(A->num)->A) j c`;
                   `(rho:num->(A->num)->A) j' c'`] RIGHT_COSET_EQ) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "N" THEN REWRITE_TAC[IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
    USE_THEN "rep2" (MP_TAC o SPEC `v:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `mv:num` (X_CHOOSE_THEN `bv:A->int`
      SUBST_ALL_TAC)) THEN
    SUBGOAL_THEN
     `(rho:num->(A->num)->A) j c =
      group_mul G (group_zpow G z0 (&j' + &n * &mv))
        (group_sum G t (\y:A. group_zpow G y (&((c':A->num) y) + &n * bv y)))`
    MP_TAC THENL
     [REMOVE_THEN "uniq" (K ALL_TAC) THEN
      REMOVE_THEN "muldiv" (MP_TAC o SPECL
       [`(rho:num->(A->num)->A) j c`; `(rho:num->(A->num)->A) j' c'`]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      EXPAND_TAC "rho" THEN
        ASM_SIMP_TAC[NUMBER_FIELD_S_UNITS_MOD_POWERS_REPMUL];
      ALL_TAC] THEN
    EXPAND_TAC "rho" THEN
    REMOVE_THEN "uniq" (fun th -> DISCH_THEN(MP_TAC o MATCH_MP th)) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `n:num` THEN
      ASM_REWRITE_TAC[num_congruent] THEN
      UNDISCH_TAC `(&j:int == &j' + &n * &mv) (mod &w)` THEN
      UNDISCH_TAC `(n:num) divides w` THEN REWRITE_TAC[num_divides] THEN
      CONV_TAC INTEGER_RULE;
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:A` THEN
      ASM_CASES_TAC `(y:A) IN t` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[num_congruent] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:A` o
        check (free_in `bv:A->int` o concl)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* The logarithmic embedding of the S-units.                                 *)
(* ------------------------------------------------------------------------- *)

(* place_log k x w is log |x|_w at a place w: at INL P, -v_P(x) log N(P) =   *)
(* log(N(P) zpow --v_P(x)); at INR v, e_v log v(x) with e_v the number of    *)
(* complex embeddings g with v = norm o g.                                   *)
let place_log = define
 `(place_log (k:A ring) (x:A) (INL P:(A->bool)+(A->real)) =
     --(real_of_int(dedekind_valuation (ring_of_integers k,k) I P x)) *
     log(&(ideal_norm (ring_of_integers k) P))) /\
  (place_log (k:A ring) (x:A) (INR v:(A->bool)+(A->real)) =
     &(CARD {g | g IN complex_embeddings k /\ (\y. norm(g y)) = v}) *
     log(v x))`;;

let NUMBER_FIELD_PLACE_LOG_MUL = prove
 (`!k:A ring x y.
        number_field k /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        y IN ring_carrier k /\ ~(y = ring_0 k)
        ==> (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
                 ==> place_log k (ring_mul k x y) (INL P) =
                     place_log k x (INL P) + place_log k y (INL P)) /\
            (!v. v IN infinite_places k
                 ==> place_log k (ring_mul k x y) (INR v) =
                     place_log k x (INR v) + place_log k y (INR v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  REWRITE_TAC[place_log] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_VALUATION_MUL];
    ASM_SIMP_TAC[infinite_places; FORALL_IN_IMAGE; COMPLEX_EMBEDDINGS_NORM_MUL;
      LOG_MUL; COMPLEX_EMBEDDINGS_NORM_POS; REAL_ADD_LDISTRIB]]);;

(* The product formula over S' (S_UNIT_GROUP_PRODUCT_FORMULA), its           *)
(* logarithm (LOG_PRODUCT), and the fibres of the embeddings over the        *)
(* infinite places (SUM_IMAGE_GEN).                                          *)
let NUMBER_FIELD_PLACE_LOG_SUM =
  prove
   (`!k:A ring S x.
        number_field k /\ FINITE S /\ x IN group_carrier(s_unit_group k S)
        ==> sum (IMAGE INL {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                                ~(P = {ring_0 k})} UNION
                 IMAGE INR (infinite_places k))
                (place_log k x) = &0`,
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     `S' = {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                ~(P = {ring_0 k:A})}` THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL S_UNIT_GROUP_PRODUCT_FORMULA) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(LABEL_TAC "pf") THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
    SUBGOAL_THEN
     `FINITE(S':(A->bool)->bool) /\
      (!P. P IN S'
           ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k:A}))`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "S'" THEN ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM];
      ALL_TAC] THEN
    UNDISCH_TAC `(x:A) IN group_carrier(s_unit_group k S)` THEN
    ASM_SIMP_TAC[S_UNIT_GROUP; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `DISJOINT (IMAGE INL (S':(A->bool)->bool))
               (IMAGE INR (infinite_places(k:A ring)))`
    ASSUME_TAC THENL
     [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
      MESON_TAC[distinctness "sum"];
      ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_UNION; FINITE_IMAGE; FINITE_INFINITE_PLACES; SUM_IMAGE;
      injectivity "sum"; o_DEF; place_log] THEN
    SUBGOAL_THEN
     `sum (infinite_places k)
       (\v. &(CARD {g | g IN complex_embeddings k /\ (\y. norm(g y)) = v}) *
            log(v x)) =
      sum (complex_embeddings k) (\g. log(norm((g:A->complex) x)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`\g:A->complex. \y:A. norm(g y)`;
                     `\g:A->complex. log(norm(g(x:A)))`;
                     `complex_embeddings(k:A ring)`] SUM_IMAGE_GEN) THEN
      ASM_REWRITE_TAC[GSYM infinite_places] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC SUM_EQ THEN
      REWRITE_TAC[infinite_places; FORALL_IN_IMAGE] THEN
      X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
      TRANS_TAC EQ_TRANS
       `sum {g | g IN complex_embeddings k /\
                 (\y. norm(g y)) = (\y:A. norm((h:A->complex) y))}
            (\g:A->complex. log(norm(h(x:A))))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[SUM_CONST; FINITE_RESTRICT];
        ASM_SMT_TAC[SUM_EQ]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!P. P IN S' ==> &0 <
      (&(ideal_norm (ring_of_integers k) (P:A->bool)):real)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[IDEAL_NORM_GT_1; RING_OF_INTEGERS_FINITE_QUOTIENT;
       prime_ideal; proper_ideal; PSUBSET];
      ALL_TAC] THEN
    REMOVE_THEN "pf" (MP_TAC o AP_TERM `log`) THEN
    ASM_SIMP_TAC[LOG_PRODUCT; REAL_ZPOW_LT; COMPLEX_EMBEDDINGS_NORM_POS] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[LOG_ZPOW; GSYM SUM_ADD; REAL_MUL_LNEG; REAL_ADD_LINV; SUM_0]);;

let NUMBER_FIELD_PLACE_LOG_DOMINANT_UNIT = prove
 (`!k:A ring v.
        number_field k /\ v IN infinite_places k
        ==> ?u. ring_unit (ring_of_integers k) u /\
                (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                     ==> place_log k u (INL Q) = &0) /\
                (!w. w IN infinite_places k /\ ~(w = v)
                     ==> place_log k u (INR w) < &0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `g:A->complex` (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) o
    REWRITE_RULE[infinite_places; IN_IMAGE])) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_UNIT_DOMINANT_PLACE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(u:A) IN ring_carrier k /\ ~(u = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_VALUATION_UNIT; RING_UNIT_IN_CARRIER;
     RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[place_log; NUMBER_FIELD_VALUATION_UNIT];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; infinite_places;
              FORALL_IN_IMAGE] THEN
  X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[place_log] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < c * --a ==> c * a < &0:real`) THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LT; ARITH_RULE `0 < n <=> ~(n = 0)`; CARD_EQ_0;
      FINITE_RESTRICT; GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm((h:A->complex) u) < &1` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC
     `~((\x:A. norm((h:A->complex) x)) = (\x. norm((g:A->complex) x)))` THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:A` THEN
    ASM_CASES_TAC `(x:A) IN ring_carrier k` THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `(g:A->complex) IN complex_embeddings k` THEN
    UNDISCH_TAC `(h:A->complex) IN complex_embeddings k` THEN
    ASM_SIMP_TAC[complex_embeddings; IN_ELIM_THM; EXTENSIONAL];
    ALL_TAC] THEN
  ASM_SMT_TAC[LOG_MONO_LT; COMPLEX_EMBEDDINGS_NORM_POS;
    LOG_1]);;

(* ------------------------------------------------------------------------- *)
(* Galois conjugation.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The equivariance lemma: place_log l (f x) (f.w) = place_log l x w for     *)
(* f.(INL Q) = INL(IMAGE f Q) and f.(INR v) = INR(v o inverse f).            *)
let NUMBER_FIELD_PLACE_LOG_CONJUGATE = prove
 (`!(h:A->B) k l f x.
        number_field l /\ f IN group_carrier(galois_group(k,l) h) /\
        x IN ring_carrier l /\ ~(x = ring_0 l)
        ==> (!Q. prime_ideal (ring_of_integers l) Q /\ ~(Q = {ring_0 l})
                 ==> place_log l (f x) (INL(IMAGE f Q)) =
                     place_log l x (INL Q)) /\
            (!v. place_log l (f x) (INR(v o inverse f)) =
                 place_log l x (INR v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[place_log; NUMBER_FIELD_DEDEKIND_VALUATION_CONJUGATE;
     NUMBER_FIELD_IDEAL_NORM_CONJUGATE];
    ALL_TAC] THEN
  X_GEN_TAC `v:B->real` THEN REWRITE_TAC[place_log; o_THM] THEN
  MP_TAC(SPEC_ALL GALOIS_GROUP_PERMUTES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP PERMUTES_INVERSES) THEN
  ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(l,l) (f:B->B) /\
    ring_homomorphism(l,l) (inverse(f:B->B))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_INV; GALOIS_GROUP; GALOIS_GROUP_RING_AUTOMORPHISM;
     ring_automorphism; RING_ISOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!y. ~(y IN ring_carrier l) ==> (f:B->B) y = y) /\
    (!y. ~(y IN ring_carrier l) ==> inverse(f:B->B) y = y)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[permutes];
    ALL_TAC] THEN
  MATCH_MP_TAC BIJECTIONS_CARD_EQ THEN
  MAP_EVERY EXISTS_TAC [`\g:B->complex. g o (f:B->B)`;
                        `\g:B->complex. g o inverse(f:B->B)`] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; FINITE_RESTRICT; FINITE_COMPLEX_EMBEDDINGS;
    complex_embeddings; EXTENSIONAL; RING_HOMOMORPHISM_COMPOSE; o_THM;
    FUN_EQ_THM]);;
