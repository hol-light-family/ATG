(* ========================================================================= *)
(* The torsion subgroup of an elliptic curve over Q (ec_qtorsion), and       *)
(* explicit curves whose torsion is exactly one of nine groups of Mazur's    *)
(* list (the theorems MAZUR_EXAMPLE_..): Z/2, Z/3, Z/4, Z/6, Z/7,            *)
(* Z/2 x Z/2, Z/2 x Z/4, Z/2 x Z/6 and Z/2 x Z/8. The torsion is cyclic of   *)
(* order n once there is a point of order n and an odd prime p of good       *)
(* reduction with at most n points over F_p (SXA_QTORSION_CYCLIC_ODD), and   *)
(* Z/2 x Z/2n once there are a point P of order 2n, a point of order 2       *)
(* outside <P> and such a prime with at most 4n points                       *)
(* (SXC_QTORSION_BICYCLIC_REDUCTION).                                        *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 100 theorems of this file are kept. *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ectorsion.ml";;
needs "Elliptic/congruent.ml";;
needs "Elliptic/minimal.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_mazur_iface = !the_interface;;
let ellport_mazur_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The torsion subgroup of E(Q).                                             *)
(* ------------------------------------------------------------------------- *)

let ec_qtorsion = define
 `ec_qtorsion(a1,a2,a3,a4,a6) =
        subgroup_generated (ec_group(rational_field,a1,a2,a3,a4,a6))
         {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
              ?n. ~(n = 0) /\
                  group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n =
                  NONE}`;;

(* ------------------------------------------------------------------------- *)
(* The torsion subgroup from its size and generators.                        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Finite subgroups that are cyclic or Z/2 x Z/2n.                           *)
(* ------------------------------------------------------------------------- *)

let SGR_SUBGROUP_CYCLIC = prove
 (`!G (s:A->bool) x n.
        s subgroup_of G /\ FINITE s /\ CARD s = n /\ x IN s /\
        group_element_order G x = n
        ==> subgroup_generated G s isomorphic_group integer_mod_group n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G {x:A}) SUBSET s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_carrier(subgroup_generated G {x:A}) = s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`] CARD_CYCLIC_SUBGROUP_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `subgroup_generated G s = subgroup_generated G {x:A}`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SYM th]) THEN
    REWRITE_TAC[SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integer_mod_group n = integer_mod_group(group_element_order G (x:A))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
  MATCH_MP_TAC GROUP_ISOMORPHISM_IMP_ISOMORPHIC THEN
  EXISTS_TAC `group_zpow G (x:A)` THEN
  ASM_SIMP_TAC[GROUP_ISOMORPHISM_GROUP_ZPOW_GEN]);;

let SGR_SUBGROUP_BICYCLIC = prove
 (`!G (s:A->bool) x y n.
        abelian_group G /\ s subgroup_of G /\ FINITE s /\ CARD s = 4 * n /\
        x IN s /\ y IN s /\
        group_element_order G x = 2 * n /\ group_element_order G y = 2 /\
        (!k. ~(group_pow G x k = y))
        ==> subgroup_generated G s isomorphic_group
            prod_group (integer_mod_group 2) (integer_mod_group (2 * n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:A) IN group_carrier G /\ (y:A) IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_IMP_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G {x:A}) SUBSET s /\
    group_carrier(subgroup_generated G {y:A}) SUBSET s`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN
    ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(group_carrier(subgroup_generated G {x:A})) /\
    FINITE(group_carrier(subgroup_generated G {y:A}))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_carrier(subgroup_generated G {y:A}) INTER
    group_carrier(subgroup_generated G {x:A}) = {group_id G}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `group_carrier(subgroup_generated G {y:A}) = {group_id G,y}`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`G:A group`; `y:A`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      REWRITE_TAC[ARITH_RULE `(k:num) < 2 <=> k = 0 \/ k = 1`] THEN
      REWRITE_TAC[RIGHT_OR_DISTRIB; EXISTS_OR_THM; UNWIND_THM2] THEN
      ASM_SIMP_TAC[group_pow; GROUP_POW_1];
      ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE
     `(a:A) IN t /\ ~(b IN t) ==> {a,b} INTER t = {a}`) THEN
    SIMP_TAC[IN_SUBGROUP_ID; SUBGROUP_SUBGROUP_GENERATED] THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`] FINITE_CYCLIC_SUBGROUP_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_setmul G (group_carrier(subgroup_generated G {y:A}))
                   (group_carrier(subgroup_generated G {x:A})) = s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN
      EXISTS_TAC `group_setmul G s (s:A->bool)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC GROUP_SETMUL_MONO THEN ASM_REWRITE_TAC[];
        ASM_SIMP_TAC[GROUP_SETMUL_SUBGROUP; SUBSET_REFL]];
      MP_TAC(ISPECL [`G:A group`; `group_carrier(subgroup_generated G {y:A})`;
                     `group_carrier(subgroup_generated G {x:A})`]
        CARD_GROUP_SETMUL_MUL) THEN
      ASM_SIMP_TAC[SUBGROUP_SUBGROUP_GENERATED; CARD_SING;
                   CARD_CYCLIC_SUBGROUP_ORDER] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:A group`; `group_carrier(subgroup_generated G {y:A})`;
                 `group_carrier(subgroup_generated G {x:A})`]
    ISOMORPHIC_PROD_GROUP_SUBGROUP_GENERATED) THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_NORMAL_SUBGROUP; SUBGROUP_SUBGROUP_GENERATED] THEN
  REWRITE_TAC[SUBGROUP_GENERATED_BY_SUBGROUP_GENERATED] THEN DISCH_TAC THEN
  TRANS_TAC ISOMORPHIC_GROUP_TRANS
   `prod_group (subgroup_generated G {y:A}) (subgroup_generated G {x:A})` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ISOMORPHIC_GROUP_PROD_GROUPS THEN
    ONCE_REWRITE_TAC[ISOMORPHIC_GROUP_SYM] THEN
    MP_TAC(ISPECL [`G:A group`; `y:A`] GROUP_ISOMORPHISM_GROUP_ZPOW_GEN) THEN
    MP_TAC(ISPECL [`G:A group`; `x:A`] GROUP_ISOMORPHISM_GROUP_ZPOW_GEN) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[GROUP_ISOMORPHISM_IMP_ISOMORPHIC]]);;

(* ------------------------------------------------------------------------- *)
(* The torsion subgroup of E(Q).                                             *)
(* ------------------------------------------------------------------------- *)

let SGR_QTORSION_TORSION = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)
        ==> abelian_group(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
            {P | ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
                 ?k. ~(k = 0) /\
                     group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                               P k = NONE} =
            {P | P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
                 ~(group_element_order
                     (ec_group(rational_field,a1,a2,a3,a4,a6)) P = 0)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `G = ec_group(rational_field,a1,a2,a3,a4,a6)` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `Q:(real#real)option` THEN
  ASM_CASES_TAC `ec_curve(rational_field,a1,a2,a3,a4,a6) Q` THEN
  ASM_REWRITE_TAC[IN] THEN
  SUBGOAL_THEN `Q IN group_carrier(G:((real#real)option)group)` MP_TAC THENL
   [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SIMP_TAC[GROUP_ELEMENT_ORDER_EQ_0] THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let EC_QTORSION_CYCLIC = prove
 (`!a1 a2 a3 a4 a6 P n.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        FINITE {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                    ?k. ~(k = 0) /\
                        group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                  Q k = NONE} /\
        CARD {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                  ?k. ~(k = 0) /\
                      group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                Q k = NONE} = n /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P = n /\
        1 <= n
        ==> ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group integer_mod_group n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    SGR_QTORSION_TORSION) THEN
  ASM_REWRITE_TAC[ec_qtorsion] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MATCH_MP_TAC SGR_SUBGROUP_CYCLIC THEN
  EXISTS_TAC `P:(real#real)option` THEN
  ASM_SIMP_TAC[SUBGROUP_OF_TORSION; IN_ELIM_THM] THEN
  UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC);;

let EC_QTORSION_BICYCLIC = prove
 (`!a1 a2 a3 a4 a6 P T n.
        rational a1 /\ rational a2 /\ rational a3 /\ rational a4 /\
        rational a6 /\ ~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0) /\
        FINITE {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                    ?k. ~(k = 0) /\
                        group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                  Q k = NONE} /\
        CARD {Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
                  ?k. ~(k = 0) /\
                      group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                Q k = NONE} = 4 * n /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        T IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P =
        2 * n /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) T = 2 /\
        (!k. ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P k = T)) /\
        1 <= n
        ==> ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group
            prod_group (integer_mod_group 2) (integer_mod_group (2 * n))`,
  MAP_EVERY X_GEN_TAC
   [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`;
    `P:(real#real)option`; `R:(real#real)option`; `n:num`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    SGR_QTORSION_TORSION) THEN
  ASM_REWRITE_TAC[ec_qtorsion] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC) THEN
  MATCH_MP_TAC SGR_SUBGROUP_BICYCLIC THEN
  MAP_EVERY EXISTS_TAC [`P:(real#real)option`; `R:(real#real)option`] THEN
  ASM_SIMP_TAC[SUBGROUP_OF_TORSION; IN_ELIM_THM; ARITH_EQ] THEN
  UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Explicit point arithmetic and point counts; curves with torsion           *)
(* exactly Z/2, Z/3, Z/4, Z/6 and Z/7.                                       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Generic facts about E(Q) for rational coefficients.                       *)
(* ------------------------------------------------------------------------- *)

let SXA_EC_RATIONAL_GROUP = prove
 (`!a1 a2 a3 a4 a6.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) =
            ec_points(rational_field,a1,a2,a3,a4,a6) /\
            group_id(ec_group(rational_field,a1,a2,a3,a4,a6)) = NONE /\
            group_mul(ec_group(rational_field,a1,a2,a3,a4,a6)) =
            ec_add(rational_field,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rational_field`; `a1:real`; `a2:real`; `a3:real`;
                 `a4:real`; `a6:real`] EC_GROUP) THEN
  ASM_REWRITE_TAC[FIELD_RATIONAL_FIELD; IN_RATIONAL_FIELD] THEN
  SIMP_TAC[]);;

let SXA_EC_RATIONAL_POW = prove
 (`!a1 a2 a3 a4 a6 P n.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6
        ==> group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P 0 = NONE /\
            group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P (SUC n) =
            ec_add(rational_field,a1,a2,a3,a4,a6) P
             (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SXA_EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[group_pow]);;

let SXA_EC_ORDER = prove
 (`!a1 a2 a3 a4 a6 P n.
        rational a1 /\ rational a2 /\ rational a3 /\
        rational a4 /\ rational a6 /\
        ec_points(rational_field,a1,a2,a3,a4,a6) P /\ ~(n = 0) /\
        group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P n = NONE /\
        (!m. m < n
             ==> 0 < m
                 ==> ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6))
                                 P m = NONE))
        ==> P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
            group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P =
            n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    SXA_EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[GROUP_ELEMENT_ORDER_UNIQUE_ALT] THEN ASM_MESON_TAC[]);;

let SXA_GROUP_POW_IMAGE_CARD = prove
 (`!G (x:A) n.
        x IN group_carrier G /\ group_element_order G x = n
        ==> FINITE(IMAGE (group_pow G x) {k | k < n}) /\
            CARD(IMAGE (group_pow G x) {k | k < n}) = n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[GROUP_POW_EQ] THEN
  MESON_TAC[CONG_IMP_EQ]);;

let SXA_RAT_PMULT_NUM = prove
 (`!p n. prime p
         ==> (rat_pmult p 1 (&n) <=> p divides n) /\
             (rat_pmult p 1 (--(&n)) <=> p divides n)`,
  ASM_SMT_TAC[RAT_PMULT_INT; INT_DIVIDES_RNEG;
    num_divides]);;

let SXA_RAT_REDUCE_NUM = prove
 (`!p n. prime p
         ==> rat_reduce p (&n) = &(n MOD p) /\
             rat_reduce p (--(&n)) = --(&n) rem &p`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_neg_th] THEN
  ASM_SIMP_TAC[RAT_REDUCE_INT; INT_OF_NUM_REM]);;

(* ------------------------------------------------------------------------- *)
(* A point P of order n, and at most n points over F_p at an odd prime p of  *)
(* good reduction: the torsion subgroup is cyclic of order n.                *)
(* ------------------------------------------------------------------------- *)

let SXA_QTORSION_CYCLIC_ODD = prove
 (`!p a1 a2 a3 a4 a6 P n.
        prime p /\ ~(p = 2) /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P = n /\
        ~(n = 0) /\
        CARD(ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                      rat_reduce p a3,rat_reduce p a4,rat_reduce p a6)) <= n
        ==> ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group integer_mod_group n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_PMULT_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:(real#real)option`; `n:num`] SXA_GROUP_POW_IMAGE_CARD) THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:(real#real)option`] GROUP_POW_ELEMENT_ORDER) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
         ?k. ~(k = 0) /\
             group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q k = NONE} =
    IMAGE (group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P) {k | k < n}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_TORSION_FROM_REDUCTION_ODD THEN
    EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                   `P:(real#real)option`; `n:num`; `k:num`]
      GROUP_POW_TORSION_MULTIPLE) THEN
    MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
      EC_RATIONAL_GROUP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `P IN group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))` THEN
    ASM_REWRITE_TAC[IN] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EC_QTORSION_CYCLIC THEN
  EXISTS_TAC `P:(real#real)option` THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Explicit arithmetic. SXA_EC_ADD_CONV evaluates                            *)
(* ec_add(rational_field,a1,a2,a3,a4,a6) P Q for rational constants;         *)
(* SXA_EC_POWERS cs P lists |- group_pow G P k = kP for k = 0, ..., n with   *)
(* nP = NONE (cs = [a1; a2; a3; a4; a6]); SXA_EC_ORDER_RULE cs P proves      *)
(* P IN group_carrier G /\ group_element_order G P = n.                      *)
(* ------------------------------------------------------------------------- *)

let SXA_EC_ADD_CONV =
  GEN_REWRITE_CONV I [ec_add] THENC
  REWRITE_CONV[RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THENC
  TOP_DEPTH_CONV let_CONV THENC
  REAL_RAT_REDUCE_CONV THENC
  SIMP_CONV[RATIONAL_FIELD_OPS; IN_RATIONAL_FIELD; RATIONAL_CLOSED] THENC
  REAL_RAT_REDUCE_CONV;;

let SXA_RATIONAL_RULE =
  let rat_tm = `rational` in
  fun tms ->
    EQT_ELIM(SIMP_CONV[RATIONAL_CLOSED]
      (list_mk_conj(map (curry mk_comb rat_tm) tms)));;

let SXA_EC_POWERS =
  let none_tm = `NONE:(real#real)option` and n_tm = `n:num` in
  fun cs pt ->
    let th = MP (SPECL (cs @ [pt; n_tm]) SXA_EC_RATIONAL_POW)
                (SXA_RATIONAL_RULE cs) in
    let th0 = CONJUNCT1 th and thsuc = GEN n_tm (CONJUNCT2 th) in
    let rec loop k thk acc =
      if k > 64 then failwith "SXA_EC_POWERS: no small order" else
      let eq1 = AP_TERM (rator(lhs(concl thk)))
                        (num_CONV(mk_small_numeral(k + 1))) in
      let eq2 = SPEC (mk_small_numeral k) thsuc in
      let eq3 = AP_TERM (rator(rhs(concl eq2))) thk in
      let eq4 = SXA_EC_ADD_CONV(rhs(concl eq3)) in
      let thk1 = TRANS eq1 (TRANS eq2 (TRANS eq3 eq4)) in
      if rhs(concl thk1) = none_tm then rev(thk1::acc)
      else loop (k + 1) thk1 (thk1::acc) in
    loop 0 th0 [th0];;

let SXA_EC_POINTS_RULE =
  fun tm ->
    EQT_ELIM((REWRITE_CONV[ec_points; ec_curve; RATIONAL_FIELD_CLAUSES;
                           IN_RATIONAL_FIELD; RATIONAL_FIELD_OPS] THENC
              REAL_RAT_REDUCE_CONV THENC
              SIMP_CONV[RATIONAL_CLOSED]) tm);;

let SXA_EC_ORDER_RULE =
  let rf_tm = `rational_field` in
  fun cs pt ->
    let ths = SXA_EC_POWERS cs pt in
    let ntm = mk_small_numeral(length ths - 1) in
    let th = SPECL (cs @ [pt; ntm]) SXA_EC_ORDER in
    let e = end_itlist (curry mk_pair) (rf_tm::cs) in
    let ptsth = SXA_EC_POINTS_RULE
                  (mk_comb(list_mk_icomb "ec_points" [e],pt)) in
    let antth =
      prove(lhand(concl th),
        REWRITE_TAC[SXA_RATIONAL_RULE cs; ptsth; last ths] THEN
        CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
        REWRITE_TAC(option_DISTINCT :: ths) THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]) in
    MP th antth;;

(* ------------------------------------------------------------------------- *)
(* Discriminants, reductions of integer coefficients, cardinalities of       *)
(* explicit finite sets and point counts over F_p. SXA_EC_MODP_CARD p cs     *)
(* proves |- CARD(ec_curve(integer_mod_ring p,c1,c2,c3,c4,c6)) = N for       *)
(* residues ci = &k (0 <= k < p), listing the points by enumeration.         *)
(* ------------------------------------------------------------------------- *)

let SXA_EC_DISC_CONV =
  REWRITE_CONV[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
               RATIONAL_FIELD_OPS] THENC
  REAL_RAT_REDUCE_CONV;;

let SXA_RAT_REDUCE_RULE =
  let rr_tm = `rat_reduce` in
  fun pth tm ->
    let th = MATCH_MP SXA_RAT_REDUCE_NUM pth in
    (REWRITE_CONV[th] THENC INT_REDUCE_CONV THENC NUM_REDUCE_CONV)
      (mk_comb(mk_comb(rr_tm,rand(concl pth)),tm));;

let SXA_CARD_CONV =
  let pth = CONJUNCT1 CARD_CLAUSES and suc_tm = `SUC` in
  let fin_rule tm =
    EQT_ELIM(REWRITE_CONV[FINITE_INSERT; FINITE_EMPTY] tm)
  and notin_rule tm =
    EQT_ELIM((REWRITE_CONV[IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
                           option_INJ; PAIR_EQ] THENC
              REAL_RAT_REDUCE_CONV THENC INT_REDUCE_CONV THENC
              REWRITE_CONV[]) tm) in
  let rec conv tm =
    let s = rand tm in
    if is_const s then INST_TYPE [hd(snd(dest_type(type_of s))),aty] pth
    else
      let ins,t = dest_comb s in
      let th = ISPECL [rand ins; t] FLT3_CARD_INSERT in
      let ant = lhand(concl th) in
      let th1 = MP th (CONJ (fin_rule(lhand ant)) (notin_rule(rand ant))) in
      let th2 = conv(mk_comb(rator tm,t)) in
      TRANS th1 (CONV_RULE(RAND_CONV NUM_SUC_CONV) (AP_TERM suc_tm th2)) in
  conv;;

let SXA_EC_MODP_CARD =
  let none_tm = `NONE:(int#int)option`
  and some_tm = `SOME:int#int->(int#int)option`
  and card_tm = `CARD:((int#int)option->bool)->num`
  and ty = `:(int#int)option` in
  let mk_int i = mk_comb(`int_of_num`,mk_small_numeral i) in
  let dest_int tm = dest_small_numeral(rand tm) in
  fun p cs ->
    let c1,c2,c3,c4,c6 =
      match map dest_int cs with
        [c1;c2;c3;c4;c6] -> c1,c2,c3,c4,c6
      | _ -> failwith "SXA_EC_MODP_CARD" in
    let md x = ((x mod p) + p) mod p in
    let pts = ref [] in
    for x = p - 1 downto 0 do
      for y = p - 1 downto 0 do
        if md(y * y + c1 * x * y + c3 * y) =
           md(x * x * x + c2 * x * x + c4 * x + c6)
        then pts := mk_comb(some_tm,mk_pair(mk_int x,mk_int y)) :: !pts
      done
    done;
    let s = mk_setenum(none_tm :: !pts,ty) in
    let e = list_mk_icomb "ec_curve"
      [end_itlist (curry mk_pair)
        (mk_comb(`integer_mod_ring`,mk_small_numeral p)::cs)] in
    let sth = prove(mk_eq(e,s),EC_CURVE_MODP_TAC p) in
    TRANS (AP_TERM card_tm sth) (SXA_CARD_CONV(mk_comb(card_tm,s)));;

(* ------------------------------------------------------------------------- *)
(* A tactic for goals ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group           *)
(* integer_mod_group n with integer constants a_i: SXA_CYCLIC_TAC p P uses   *)
(* the reduction at the odd prime p.                                         *)
(* ------------------------------------------------------------------------- *)

let SXA_CYCLIC_TAC =
  let rf_tm = `rational_field` and prime_tm = `prime` in
  fun p pt (asl,w as gl) ->
    let cs = striplist dest_pair (rand(lhand w)) in
    let ptm = mk_small_numeral p in
    let pth = EQT_ELIM(PRIME_CONV(mk_comb(prime_tm,ptm))) in
    let ordth = SXA_EC_ORDER_RULE cs pt in
    let redths = map (SXA_RAT_REDUCE_RULE pth) cs in
    let cardth = SXA_EC_MODP_CARD p (map (rhs o concl) redths) in
    let discth = SXA_EC_DISC_CONV
      (list_mk_icomb "ec_disc" [end_itlist (curry mk_pair) (rf_tm::cs)]) in
    (MATCH_MP_TAC SXA_QTORSION_CYCLIC_ODD THEN
     MAP_EVERY EXISTS_TAC [ptm; pt] THEN
     REWRITE_TAC[pth; ordth; discth; MATCH_MP SXA_RAT_PMULT_NUM pth] THEN
     REWRITE_TAC redths THEN REWRITE_TAC[cardth] THEN
     CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN
     SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH]) gl;;

(* ------------------------------------------------------------------------- *)
(* The examples: torsion Z/2, Z/3, Z/4 generated by (0,0), (0,0), (2,4),     *)
(* and torsion Z/6, Z/7 generated by (9,23), (-1,2).                         *)
(* ------------------------------------------------------------------------- *)

let MAZUR_EXAMPLE_2 = prove
 (`ec_qtorsion(&0,--(&5),&0,--(&3),&0) isomorphic_group integer_mod_group 2`,
  SXA_CYCLIC_TAC 5 `SOME(&0,&0)`);;

let MAZUR_EXAMPLE_3 = prove
 (`ec_qtorsion(&1,&0,&1,&0,&0) isomorphic_group integer_mod_group 3`,
  SXA_CYCLIC_TAC 3 `SOME(&0,&0)`);;

let MAZUR_EXAMPLE_4 = prove
 (`ec_qtorsion(&0,&0,&0,&4,&0) isomorphic_group integer_mod_group 4`,
  SXA_CYCLIC_TAC 3 `SOME(&2,&4)`);;

let MAZUR_EXAMPLE_6 = prove
 (`ec_qtorsion(&1,&0,&1,&4,--(&6)) isomorphic_group integer_mod_group 6`,
  SXA_CYCLIC_TAC 3 `SOME(&9,&23)`);;

let MAZUR_EXAMPLE_7 = prove
 (`ec_qtorsion(&1,--(&1),&1,--(&3),&3) isomorphic_group integer_mod_group 7`,
  SXA_CYCLIC_TAC 3 `SOME(--(&1),&2)`);;

(* ------------------------------------------------------------------------- *)
(* Curves with torsion exactly Z/2 x Z/2n.                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The group law on explicit rational points.                                *)
(* ------------------------------------------------------------------------- *)

let SXC_EC_ADD_RATIONAL = prove
 (`!a1 a2 a3 a4 a6 x1 y1 x2 y2.
        rational a1 /\ rational a3 /\ rational x1 /\ rational y1 /\
        rational x2
        ==> ec_add(rational_field,a1,a2,a3,a4,a6) (SOME(x1,y1)) (SOME(x2,y2)) =
            if x1 = x2 /\ y1 + y2 + a1 * x2 + a3 = &0 then NONE
            else let l = if x1 = x2
                         then ((&3 * x1 pow 2 + &2 * a2 * x1 + a4) - a1 * y1) /
                              (&2 * y1 + a1 * x1 + a3)
                         else (y2 - y1) / (x2 - x1) in
                 let x3 = (l pow 2 + a1 * l) - (a2 + x1 + x2) in
                 let y3 = --((l + a1) * x3 + y1 - l * x1) - a3 in
                 SOME(x3,y3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rational(&2 * y1 + a1 * x1 + a3) /\ rational(x2 - x1)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RATIONAL_CLOSED]; ALL_TAC] THEN
  REWRITE_TAC[ec_add; RATIONAL_FIELD_CLAUSES; RATIONAL_FIELD_OPS] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM IN_RATIONAL_FIELD]) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP (last(CONJUNCTS RATIONAL_FIELD_OPS)) th])));;

let SXC_RATIONAL_CONV tm =
  EQT_ELIM(SIMP_CONV[RATIONAL_CLOSED] tm);;

let SXC_EC_ADD_CONV =
  let lth = CONJUNCT1 ec_add
  and rth = CONJUNCT1(CONJUNCT2 ec_add) in
  let eval = REAL_RAT_REDUCE_CONV THENC REWRITE_CONV[] THENC
             TOP_DEPTH_CONV let_CONV THENC REAL_RAT_REDUCE_CONV in
  fun tm ->
    try REWR_CONV lth tm with Failure _ ->
    try REWR_CONV rth tm with Failure _ ->
    let th = PART_MATCH (lhs o rand) SXC_EC_ADD_RATIONAL tm in
    let ath = end_itlist CONJ
                (map SXC_RATIONAL_CONV (conjuncts(lhand(concl th)))) in
    CONV_RULE(RAND_CONV eval) (MP th ath);;

(* ------------------------------------------------------------------------- *)
(* Discriminants, points on the curve and the group of an explicit curve:    *)
(* SXC_EC_GROUP_RULE `(a1,a2,a3,a4,a6)` instantiates EC_RATIONAL_GROUP.      *)
(* ------------------------------------------------------------------------- *)

let SXC_EC_DISC_CONV =
  REWRITE_CONV[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8; RATIONAL_FIELD_CLAUSES;
               RATIONAL_FIELD_OPS] THENC
  REAL_RAT_REDUCE_CONV;;

let SXC_EC_CURVE_CONV =
  REWRITE_CONV[EC_CURVE_RATIONAL_SOME; CONJUNCT1 ec_curve] THENC
  REAL_RAT_REDUCE_CONV THENC SIMP_CONV[RATIONAL_CLOSED];;

let SXC_EC_GROUP_RULE tup =
  let cs = striplist dest_pair tup in
  let rats = map (fun a -> SXC_RATIONAL_CONV(mk_comb(`rational`,a))) cs in
  let dtm = list_mk_icomb "ec_disc" [mk_pair(`rational_field`,tup)] in
  let dth = SXC_EC_DISC_CONV dtm in
  let nzth = EQT_ELIM((REWRITE_CONV[dth] THENC REAL_RAT_REDUCE_CONV THENC
                       REWRITE_CONV[]) (mk_neg(mk_eq(dtm,`&0`)))) in
  MP (SPECL cs EC_RATIONAL_GROUP) (end_itlist CONJ (rats @ [nzth]));;

let SXC_EC_CARRIER_RULE gth ptm =
  let cth = el 1 (CONJUNCTS gth) in
  let gtm = rand(lhs(concl cth)) in
  let tm = mk_icomb(mk_icomb(mk_const("IN",[]),ptm),
                    list_mk_icomb "group_carrier" [gtm]) in
  EQT_ELIM((RAND_CONV(REWR_CONV cth) THENC REWR_CONV IN THENC
            SXC_EC_CURVE_CONV) tm);;

(* ------------------------------------------------------------------------- *)
(* Multiples and element orders. SXC_LT_CASES_CONV `m < 3` gives             *)
(* m < 3 <=> m = 2 \/ m = 1 \/ m = 0 in linear time (ARITH_RULE is           *)
(* exponential in the number of cases). SXC_EC_POWERS gth P n lists the      *)
(* theorems group_pow G P k = P_k for k = 0, ..., n.                         *)
(* ------------------------------------------------------------------------- *)

let SXC_LT_CASES_CONV =
  let lt0 = CONJUNCT1 LT and ltS = CONJUNCT2 LT in
  let rec conv tm =
    if dest_small_numeral(rand tm) = 0 then REWR_CONV lt0 tm
    else (RAND_CONV num_CONV THENC REWR_CONV ltS THENC RAND_CONV conv) tm in
  conv THENC REWRITE_CONV[OR_CLAUSES];;

let SXC_EC_POWERS gth ptm n =
  let ths = CONJUNCTS gth in
  let idth = el 2 ths and multh = el 4 ths in
  let gtm = rand(lhs(concl idth)) in
  let gp0 = CONJUNCT1 group_pow and gpS = CONJUNCT2 group_pow in
  let mk_pow k = list_mk_icomb "group_pow" [gtm; ptm; k] in
  let th0 = CONV_RULE(RAND_CONV(REWR_CONV idth))
                     (REWR_CONV gp0 (mk_pow `0`)) in
  let rec powers k thk acc =
    if k >= n then rev(thk::acc) else
    let th1 = REWR_CONV gpS (mk_pow(mk_comb(`SUC`,mk_small_numeral k))) in
    let th2 = CONV_RULE(LAND_CONV(RAND_CONV NUM_SUC_CONV)) th1 in
    let th3 = CONV_RULE(RAND_CONV(RATOR_CONV(RATOR_CONV(REWR_CONV multh))
                THENC RAND_CONV(REWR_CONV thk) THENC SXC_EC_ADD_CONV)) th2 in
    powers (k + 1) th3 (thk::acc) in
  powers 0 th0 [];;

let SXC_EC_ORDER_RULE gth ptm n =
  let ths = SXC_EC_POWERS gth ptm n in
  let idth = el 2 (CONJUNCTS gth) in
  let gtm = rand(lhs(concl idth)) in
  let ntm = mk_small_numeral n in
  let inth = SXC_EC_CARRIER_RULE gth ptm in
  let nzth = EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_eq(ntm,`0`)))) in
  let uth = MP (ISPECL [gtm; ptm; ntm] GROUP_ELEMENT_ORDER_UNIQUE_ALT)
               (CONJ inth nzth) in
  let m = mk_var("m",`:num`) in
  let tac =
    CONJ_TAC THENL
     [REWRITE_TAC(idth :: ths);
      X_GEN_TAC m THEN ONCE_REWRITE_TAC[IMP_CONJ_ALT] THEN
      CONV_TAC(LAND_CONV SXC_LT_CASES_CONV) THEN
      DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC(idth :: option_DISTINCT :: ths) THEN
      CONV_TAC NUM_REDUCE_CONV] in
  EQ_MP (SYM uth) (prove(rand(concl uth),tac));;

let SXC_EC_NOT_MULTIPLE_RULE gth ptm rtm n =
  let ths = SXC_EC_POWERS gth ptm n in
  let gtm = rand(lhs(concl(el 2 (CONJUNCTS gth)))) in
  let m = mk_var("m",`:num`) in
  let tm = mk_forall(m,mk_imp(mk_binop `(<):num->num->bool` m
                                (mk_small_numeral n),
             mk_neg(mk_eq(list_mk_icomb "group_pow" [gtm; ptm; m],rtm)))) in
  prove(tm,
    X_GEN_TAC m THEN CONV_TAC(LAND_CONV SXC_LT_CASES_CONV) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC ths THEN
    REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV);;

let SXC_RAT_REDUCE_CONV_PTH_1 = prove
 (`!p n. prime p
         ==> rat_reduce p (&n) = &n rem &p /\
             rat_reduce p (--(&n)) = --(&n) rem &p`,
  SIMP_TAC[GSYM int_of_num_th; GSYM int_neg_th; RAT_REDUCE_INT]);;

(* ------------------------------------------------------------------------- *)
(* Reduction modulo p and point counts. SXC_MODP_CARD_CONV evaluates        *)
(* CARD(ec_curve(integer_mod_ring p,c1,c2,c3,c4,c6)), where the c_i are      *)
(* residues &r or rat_reduce p of integer numerals.                          *)
(* ------------------------------------------------------------------------- *)

let SXC_RAT_REDUCE_CONV =
  fun pth' ->
    let ths = CONJUNCTS(SPEC_ALL(MATCH_MP SXC_RAT_REDUCE_CONV_PTH_1 pth')) in
    FIRST_CONV(map REWR_CONV ths) THENC INT_REDUCE_CONV;;

let SXC_CARD_CONV =
  SIMP_CONV[FLT3_CARD_INSERT; CONJUNCT1 CARD_CLAUSES; FINITE_INSERT;
            FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; option_DISTINCT;
            option_INJ; PAIR_EQ; INT_OF_NUM_EQ; ARITH_EQ] THENC
  NUM_REDUCE_CONV;;

let SXC_MODP_CARD_CONV =
  let points p (c1,c2,c3,c4,c6) =
    let md x = ((x mod p) + p) mod p in
    let pts = ref [] in
    for x = 0 to p - 1 do
      for y = 0 to p - 1 do
        if md (y * y + c1 * x * y + c3 * y -
               (x * x * x + c2 * x * x + c4 * x + c6)) = 0
        then pts := (x,y) :: !pts
      done
    done;
    rev !pts in
  let mk_point (x,y) =
    let mk i = mk_comb(`int_of_num`,mk_small_numeral i) in
    mk_comb(`SOME:int#int->(int#int)option`,mk_pair(mk x,mk y)) in
  fun tm ->
    let tup = rand(rand tm) in
    let p = dest_small_numeral(rand(lhand tup)) in
    let pth = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,mk_small_numeral p))) in
    let th1 = RAND_CONV(RAND_CONV(RAND_CONV
                (DEPTH_CONV(SXC_RAT_REDUCE_CONV pth)))) tm in
    let ctm = rand(rand(concl th1)) in
    let rs = map (dest_small_numeral o rand)
                 (striplist dest_pair (rand(rand ctm))) in
    let cs = match rs with
               [c1;c2;c3;c4;c6] -> (c1,c2,c3,c4,c6)
             | _ -> failwith "SXC_MODP_CARD_CONV" in
    let stm = mk_setenum(`NONE:(int#int)option` ::
                         map mk_point (points p cs),`:(int#int)option`) in
    let sth = prove(mk_eq(ctm,stm),EC_CURVE_MODP_TAC p) in
    CONV_RULE(RAND_CONV(RAND_CONV(K sth) THENC SXC_CARD_CONV)) th1;;

(* ------------------------------------------------------------------------- *)
(* Group theory: if P has order 2n, R^2 = 1 and R is no power of P, the 4n   *)
(* elements P^i and P^i R (i < 2n) are distinct and killed by 2n.            *)
(* ------------------------------------------------------------------------- *)

let SXC_GROUP_POW_SHIFT = prove
 (`!G (x:A) y i j n.
        x IN group_carrier G /\ y IN group_carrier G /\
        group_pow G x n = group_id G /\ j <= n /\
        group_pow G x i = group_mul G (group_pow G x j) y
        ==> y = group_pow G x ((n - j) + i)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_POW_ADD; GROUP_POW; GROUP_MUL_ASSOC] THEN
  ASM_SIMP_TAC[GSYM GROUP_POW_ADD; SUB_ADD; GROUP_MUL_LID]);;

let SXC_BICYCLIC_SET = prove
 (`!G (P:A) R n.
        abelian_group G /\ P IN group_carrier G /\ R IN group_carrier G /\
        group_element_order G P = 2 * n /\ group_pow G R 2 = group_id G /\
        (!k. ~(group_pow G P k = R)) /\ ~(n = 0)
        ==> ?s. FINITE s /\ CARD s = 4 * n /\
                !Q. Q IN s ==> Q IN group_carrier G /\
                               group_pow G Q (2 * n) = group_id G`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `IMAGE (\i. group_pow G (P:A) i) {i | i < 2 * n} UNION
              IMAGE (\i. group_mul G (group_pow G P i) R) {i | i < 2 * n}` THEN
  SUBGOAL_THEN `group_pow G (P:A) (2 * n) = group_id G` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_POW_ELEMENT_ORDER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. group_pow G (group_pow G (P:A) i) (2 * n) = group_id G`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM GROUP_POW_MUL] THEN
    ONCE_REWRITE_TAC[MULT_SYM] THEN
    ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_pow G (R:A) (2 * n) = group_id G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GROUP_POW_MUL; GROUP_POW_ID]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < 2 * n /\ j < 2 * n /\ group_pow G (P:A) i = group_pow G P j
          ==> i = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONG_IMP_EQ THEN
    EXISTS_TAC `2 * n` THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`; `i:num`; `j:num`] GROUP_POW_EQ) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i < 2 * n /\ j < 2 * n
          ==> ~(group_pow G (P:A) i = group_mul G (group_pow G P j) R)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `P:A`; `R:A`; `i:num`; `j:num`; `2 * n`]
      SXC_GROUP_POW_SHIFT) THEN
    ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG_LT];
    ALL_TAC;
    REWRITE_TAC[FORALL_IN_UNION; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[GROUP_POW; GROUP_MUL; ABELIAN_GROUP_MUL_POW] THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE
   `(a:num) = 2 * n /\ b = 2 * n ==> a + b = 4 * n`) THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
  REWRITE_TAC[CARD_NUMSEG_LT; FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  ASM_SIMP_TAC[GROUP_MUL_RCANCEL; GROUP_POW]);;

(* ------------------------------------------------------------------------- *)
(* The torsion is Z/2 x Z/2n once P of order 2n and R of order 2 outside    *)
(* <P> are found and an odd good prime p has #E(F_p) <= 4n.                  *)
(* ------------------------------------------------------------------------- *)

let SXC_QTORSION_BICYCLIC_REDUCTION = prove
 (`!p a1 a2 a3 a4 a6 P R n.
        prime p /\ ~(p = 2) /\
        rat_pint p a1 /\ rat_pint p a2 /\ rat_pint p a3 /\
        rat_pint p a4 /\ rat_pint p a6 /\
        ~rat_pmult p 1 (ec_disc(rational_field,a1,a2,a3,a4,a6)) /\
        CARD(ec_curve(integer_mod_ring p,rat_reduce p a1,rat_reduce p a2,
                      rat_reduce p a3,rat_reduce p a4,rat_reduce p a6))
        <= 4 * n /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) P /\
        ec_curve(rational_field,a1,a2,a3,a4,a6) R /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) P =
        2 * n /\
        group_element_order (ec_group(rational_field,a1,a2,a3,a4,a6)) R = 2 /\
        (!k. k < 2 * n
             ==> ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P k =
                   R)) /\
        1 <= n
        ==> ec_qtorsion(a1,a2,a3,a4,a6) isomorphic_group
            prod_group (integer_mod_group 2) (integer_mod_group (2 * n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rational a1 /\ rational a2 /\ rational a3 /\
                rational a4 /\ rational a6` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RAT_PINT_RATIONAL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ec_disc(rational_field,a1,a2,a3,a4,a6) = &0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RAT_PMULT_NONZERO THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `1`] THEN ASM_MESON_TAC[PRIME_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`a1:real`; `a2:real`; `a3:real`; `a4:real`; `a6:real`]
    EC_RATIONAL_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(P:(real#real)option) IN
    group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6)) /\
    (R:(real#real)option) IN
    group_carrier(ec_group(rational_field,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ~(group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) P k =
          (R:(real#real)option))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                   `P:(real#real)option`; `k:num`]
      GROUP_POW_MOD_ELEMENT_ORDER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN
    UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ec_group(rational_field,a1,a2,a3,a4,a6)`;
                 `P:(real#real)option`; `R:(real#real)option`; `n:num`]
    SXC_BICYCLIC_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_id(ec_group(rational_field,a1,a2,a3,a4,a6)) =
                    NONE`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `group_element_order
                     (ec_group(rational_field,a1,a2,a3,a4,a6)) R = 2`)) THEN
      ASM_SIMP_TAC[GROUP_POW_ELEMENT_ORDER];
      UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `s:(real#real)option->bool`
      STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `{Q | ec_curve(rational_field,a1,a2,a3,a4,a6) Q /\
         ?k. ~(k = 0) /\
             group_pow (ec_group(rational_field,a1,a2,a3,a4,a6)) Q k =
             NONE} = s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EC_TORSION_FROM_REDUCTION_ODD THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `Q:(real#real)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(real#real)option`) THEN
    ASM_REWRITE_TAC[IN] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `2 * n` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `1 <= (n:num)` THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EC_QTORSION_BICYCLIC THEN
  MAP_EVERY EXISTS_TAC [`P:(real#real)option`; `R:(real#real)option`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* SXC_EC_FACT_TAC proves the computational hypotheses for explicit data:    *)
(* primality, p-integrality, good reduction, a point count over F_p, points  *)
(* on the curve, element orders and "R is no multiple of P below n".         *)
(* SXC_BICYCLIC_TAC p P R then proves ec_qtorsion(...) isomorphic_group      *)
(* prod_group (integer_mod_group 2) (integer_mod_group N).                   *)
(* ------------------------------------------------------------------------- *)

let SXC_EC_FACT_TAC : tactic = fun (asl,w as gl) ->
  let has_head s tm =
    let h,_ = strip_comb tm in is_const h && fst(dest_const h) = s in
  let gtup g = snd(dest_pair(rand g)) in
  if has_head "prime" w then CONV_TAC PRIME_CONV gl
  else if has_head "rat_pint" w then
    SIMP_TAC[RAT_PINT_NUM; RAT_PINT_NEG; ARITH_EQ] gl
  else if is_neg w && can (term_match [] `rat_pmult p 1 x`) (rand w) then
    let pth = EQT_ELIM(PRIME_CONV(mk_comb(`prime`,lhand(rator(rand w))))) in
    (CONV_TAC(RAND_CONV(RAND_CONV SXC_EC_DISC_CONV)) THEN
     REWRITE_TAC[MATCH_MP SXA_RAT_PMULT_NUM pth] THEN
     CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]) gl
  else if can (term_match []
     `CARD(ec_curve(integer_mod_ring p,c:int#int#int#int#int)) <= n`) w then
    (CONV_TAC(LAND_CONV SXC_MODP_CARD_CONV) THEN CONV_TAC NUM_REDUCE_CONV) gl
  else if can (term_match []
     `ec_curve(rational_field,c:real#real#real#real#real) P`) w then
    CONV_TAC SXC_EC_CURVE_CONV gl
  else if can (term_match []
     `group_element_order G (P:(real#real)option) = n`) w then
    let g = lhand(lhs w) and ptm = rand(lhs w) in
    let gth = SXC_EC_GROUP_RULE (gtup g) in
    ACCEPT_TAC(SXC_EC_ORDER_RULE gth ptm (dest_small_numeral(rhs w))) gl
  else if can (term_match []
     `!k. k < n ==> ~(group_pow G (P:(real#real)option) k = R)`) w then
    let k,bod = dest_forall w in
    let ntm = rand(lhand bod) and eq = rand(rand bod) in
    let g = lhand(rator(lhs eq)) and ptm = rand(rator(lhs eq)) in
    let gth = SXC_EC_GROUP_RULE (gtup g) in
    MATCH_ACCEPT_TAC(SXC_EC_NOT_MULTIPLE_RULE gth ptm (rhs eq)
                       (dest_small_numeral ntm)) gl
  else CONV_TAC NUM_REDUCE_CONV gl;;

let SXC_BICYCLIC_TAC p ptm rtm : tactic = fun (asl,w as gl) ->
  let tup = rand(lhand w) in
  let nn = dest_small_numeral(rand(rand(rand w))) in
  if nn mod 2 <> 0 then failwith "SXC_BICYCLIC_TAC" else
  let th0 = SPECL ([mk_small_numeral p] @ striplist dest_pair tup @
                   [ptm; rtm; mk_small_numeral(nn / 2)])
                  SXC_QTORSION_BICYCLIC_REDUCTION in
  let th1 = CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV
              NUM_MULT_CONV)))) th0 in
  (MATCH_MP_TAC th1 THEN REPEAT CONJ_TAC THEN
   TRY(CONV_TAC NUM_REDUCE_CONV) THEN SXC_EC_FACT_TAC) gl;;

(* ------------------------------------------------------------------------- *)
(* The four curves.                                                          *)
(* ------------------------------------------------------------------------- *)

let MAZUR_EXAMPLE_2X2 = prove
 (`ec_qtorsion(&0,&0,&0,--(&1),&0) isomorphic_group
  prod_group (integer_mod_group 2) (integer_mod_group 2)`,
  SXC_BICYCLIC_TAC 3 `SOME(--(&1),&0)` `SOME(&0,&0)`);;

let MAZUR_EXAMPLE_2X4 = prove
 (`ec_qtorsion(&1,&1,&1,--(&10),--(&10)) isomorphic_group
  prod_group (integer_mod_group 2) (integer_mod_group 4)`,
  SXC_BICYCLIC_TAC 7 `SOME(--(&2),&3)` `SOME(--(&1),&0)`);;

let MAZUR_EXAMPLE_2X6 = prove
 (`ec_qtorsion(&1,&0,&1,--(&19),&26) isomorphic_group
  prod_group (integer_mod_group 2) (integer_mod_group 6)`,
  SXC_BICYCLIC_TAC 7 `SOME(&1,&2)` `SOME(&3,--(&2))`);;

let MAZUR_EXAMPLE_2X8 = prove
 (`ec_qtorsion(&1,&0,&0,--(&1070),&7812) isomorphic_group
  prod_group (integer_mod_group 2) (integer_mod_group 8)`,
  SXC_BICYCLIC_TAC 11 `SOME(&4,&58)` `SOME(--(&36),&18)`);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_mazur_iface;;
type_invention_error := ellport_mazur_tie;;
