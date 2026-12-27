(* ========================================================================= *)
(* Fundamental domains of the principal ideles and integration against the   *)
(* idele norm: a fundamental domain d of the principal ideles in the         *)
(* ideles of a number field k, finiteness and positivity of the Haar         *)
(* measure of norm bands in d, and the formula integral over d of f(N x) =   *)
(* V * integral over (0,inf) of f(y) / y.                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 40 theorems of this file are kept.  *)

needs "Multivariate/realanalysis.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/haarmeasure.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/fundomain.ml";;
needs "FLT/ideles.ml";;
needs "FLT/unit_ideles.ml";;
needs "FLT/ideleclass_haar.ml";;
needs "FLT/exactfundomain.ml";;
needs "FLT/adelichaar.ml";;
needs "FLT/idelenormone.ml";;

(* ------------------------------------------------------------------------- *)
(* A real function continuous on the positive reals composed with the        *)
(* idele norm is continuous on the ideles.                                   *)
(* ------------------------------------------------------------------------- *)
let CONTINUOUS_MAP_IDELE_NORM_COMPOSE = prove
 (`!(k:A ring) g.
        number_field k /\ g real_continuous_on {s | &0 < s}
        ==> continuous_map (idele_topology k,euclideanreal) (g o idele_norm k)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `subtopology euclideanreal {s:real | &0 < s}` THEN
  ASM_SIMP_TAC[GSYM REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP;
               CONTINUOUS_MAP_IN_SUBTOPOLOGY; CONTINUOUS_MAP_IDELE_NORM;
               SUBSET; FORALL_IN_IMAGE; TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM;
               IDELE_NORM_POS]);;

(* ------------------------------------------------------------------------- *)
(* What the proofs below take from their three hypotheses: the carrier and   *)
(* the Borel sets of m, d as a measurable set of ideles, and the principal   *)
(* ideles as a countable subgroup of ideles of norm 1.                       *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_BASICS = prove
 (`!(k:A ring) m d.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d
        ==> measure_carrier m = {x | ring_unit (adele_ring k) x} /\
            left_invariant_measure (unit_group(adele_ring k)) m /\
            (!s. borel_in (idele_topology k) s ==> s IN measure_sets m) /\
            d IN measure_sets m /\
            (!x. x IN d ==> ring_unit (adele_ring k) x) /\
            principal_ideles k subgroup_of unit_group(adele_ring k) /\
            COUNTABLE(principal_ideles k) /\
            (!z. z IN principal_ideles k
                 ==> ring_unit (adele_ring k) z /\ idele_norm k z = &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[haar_measure; radon_measure] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [fundamental_domain]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MEASURE_SETS_SUBSET_CARRIER) THEN
  ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; PRINCIPAL_IDELES_SUBGROUP;
    COUNTABLE_PRINCIPAL_IDELES; SUBSET; IN_ELIM_THM; principal_ideles;
    FORALL_IN_IMAGE; RING_UNIT_ADELE_MAP; IDELE_NORM_ADELE_MAP; FIELD_UNIT;
    NUMBER_FIELD_IMP_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The part of d that a continuous map sends into a Borel set is measurable. *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_PREIMAGE_BOREL = prove
 (`!(k:A ring) h (top:B topology) s m d.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
        continuous_map (idele_topology k,top) h /\ borel_in top s
        ==> {x | x IN d /\ h x IN s} IN measure_sets m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_FUNDAMENTAL_DOMAIN_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `{x | x IN d /\ h x IN (s:B->bool)} =
    d INTER {x | x IN topspace(idele_topology(k:A ring)) /\ h x IN s}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x. x IN d ==> (P x <=> x IN s))
      ==> {x:C | x IN d /\ P x} = d INTER s`) THEN
    ASM_SIMP_TAC[TOPSPACE_IDELE_TOPOLOGY; IN_ELIM_THM];
    ASM_SMT_TAC[MEASURE_SETS_INTER; BOREL_IN_CONTINUOUS_MAP_PREIMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* A set s that is stable under a countable subgroup gam is, up to a null    *)
(* set, the union of the translates by gam of its part in a fundamental      *)
(* domain d: so s is measurable when that part is, and null when that part   *)
(* is.                                                                       *)
(* ------------------------------------------------------------------------- *)
let FUNDAMENTAL_DOMAIN_INVARIANT_SET = prove
 (`!s G gam (m:A measure_space) d.
        left_invariant_measure G m /\ gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m d /\
        s SUBSET group_carrier G /\
        (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s)
        ==> (d INTER s IN measure_sets m ==> s IN measure_sets m) /\
            (measure_null m (d INTER s) ==> measure_null m s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fundamental_domain; measure_ae] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [left_invariant_measure]) THEN
  SUBGOAL_THEN
   `?f:num->A. (!i. f i IN gam) /\ (!z. z IN gam ==> ?i. f i = z)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `gam:A->bool` COUNTABLE_AS_IMAGE) THEN
    ASM_SIMP_TAC[SUBGROUP_OF_IMP_NONEMPTY] THEN MATCH_MP_TAC MONO_EXISTS THEN
    SET_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subgroup_of]) THEN
  SUBGOAL_THEN `d INTER s SUBSET group_carrier(G:A group)` ASSUME_TAC THENL
   [UNDISCH_TAC `s SUBSET group_carrier(G:A group)` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. (f:num->A) i IN group_carrier G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  ABBREV_TAC
   `u = UNIONS {left_coset G (group_inv G ((f:num->A) i)) (d INTER s) |
                i IN (:num)}` THEN
  SUBGOAL_THEN `(u:A->bool) SUBSET s /\ s DIFF u SUBSET n`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC; LEFT_COSET_AS_IMAGE; SUBSET;
        FORALL_IN_IMAGE; IN_INTER];
      REWRITE_TAC[SUBSET; IN_DIFF; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV] THEN
      ASM_SMT_TAC[IN_LEFT_COSET_INV]];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(s:A->bool) = u UNION (s DIFF u)` SUBST1_TAC THENL
     [UNDISCH_TAC `(u:A->bool) SUBSET s` THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_UNION THEN CONJ_TAC THENL
     [EXPAND_TAC "u" THEN MATCH_MP_TAC MEASURE_SETS_UNIONS THEN
      ASM_SIMP_TAC[SIMPLE_IMAGE; SUBSET; FORALL_IN_IMAGE; COUNTABLE_IMAGE;
        NUM_COUNTABLE; LEFT_INVARIANT_MEASURE_TRANSLATE;
        GROUP_INV];
      ASM_SIMP_TAC[MEASURE_NULL_COMPLETE]];
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC `(n:A->bool) UNION u` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURE_NULL_UNION THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "u" THEN MATCH_MP_TAC MEASURE_NULL_COUNTABLE_UNIONS THEN
      ASM_SMT_TAC[measure_null; LEFT_INVARIANT_MEASURE_TRANSLATE];
      UNDISCH_TAC `s DIFF u SUBSET (n:A->bool)` THEN SET_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* In an abelian group the part in d of a translate of such a set s has the  *)
(* measure of the part of s in d (the translate of d is a fundamental domain *)
(* as well, and both meet the translate of s in the same measure).           *)
(* ------------------------------------------------------------------------- *)
let FUNDAMENTAL_DOMAIN_TRANSLATE_INVARIANT_SET = prove
 (`!G gam (m:A measure_space) d a s.
        abelian_group G /\ left_invariant_measure G m /\
        gam subgroup_of G /\ COUNTABLE gam /\
        fundamental_domain gam (group_mul G) m d /\
        a IN group_carrier G /\ s SUBSET group_carrier G /\
        (!z x. z IN gam /\ x IN s ==> group_mul G z x IN s) /\
        d INTER s IN measure_sets m
        ==> d INTER left_coset G a s IN measure_sets m /\
            (d INTER left_coset G a s IN measure_finite m <=>
             d INTER s IN measure_finite m) /\
            measure_value m (d INTER left_coset G a s) =
            measure_value m (d INTER s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FUNDAMENTAL_DOMAIN_INVARIANT_SET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `(d:A->bool) IN measure_sets m /\ d SUBSET group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[fundamental_domain; MEASURE_SETS_SUBSET_CARRIER;
                  left_invariant_measure];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`G:A group`; `gam:A->bool`; `m:A measure_space`; `d:A->bool`;
    `left_coset G (a:A) d`; `left_coset G (a:A) s`]
   FUNDAMENTAL_DOMAIN_MEASURE_SET_EQ) THEN
  ASM_SIMP_TAC[FUNDAMENTAL_DOMAIN_LEFT_COSET; MEASURE_SETS_INTER;
               LEFT_INVARIANT_MEASURE_TRANSLATE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[LEFT_COSET_AS_IMAGE; IN_IMAGE; ABELIAN_GROUP_MUL_AC];
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)] THEN
  SUBGOAL_THEN
   `left_coset G a d INTER left_coset G a s = left_coset G (a:A) (d INTER s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[LEFT_COSET_AS_IMAGE] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(SET_RULE
     `!c. (!x y. x IN c /\ y IN c /\ f x = f y ==> x = y) /\
          s SUBSET c /\ t SUBSET c
          ==> IMAGE (f:A->A) (s INTER t) = IMAGE f s INTER IMAGE f t`) THEN
    ASM_SMT_TAC[GROUP_MUL_LCANCEL];
    ASM_SIMP_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE;
                 SET_RULE `s SUBSET c ==> (t:A->bool) INTER s SUBSET c`]]);;

(* ------------------------------------------------------------------------- *)
(* The classes of the ideles of a norm band a <= N x <= b with 0 < a lie in  *)
(* a compact set of the idele class group: the image of s[a,b] * w for a     *)
(* continuous section s of the norm and a compact set w that meets every     *)
(* class of ideles of norm 1.                                                *)
(* ------------------------------------------------------------------------- *)
let IDELE_NORM_BAND_CLASS_COMPACT = prove
 (`!(k:A ring) a b.
        number_field k /\ &0 < a
        ==> ?c. compact_in (idele_class_topology k) c /\
                !x. ring_unit (adele_ring k) x /\
                    a <= idele_norm k x /\ idele_norm k x <= b
                    ==> right_coset (unit_group(adele_ring k))
                                    (principal_ideles k) x IN c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NORM_ONE_IDELE_COMPACT_COVER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP IDELE_NORM_CONTINUOUS_SECTION) THEN
  EXISTS_TAC
   `IMAGE (right_coset (unit_group(adele_ring k)) (principal_ideles k))
          (group_setmul (unit_group(adele_ring(k:A ring)))
                        (IMAGE s (real_interval[a,b])) w)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `idele_topology(k:A ring)` THEN
    ASM_SIMP_TAC[IDELE_CLASS_TOPOLOGY_BASIC] THEN
    MATCH_MP_TAC COMPACT_IN_GROUP_SETMUL THEN
    ASM_SIMP_TAC[TOPOLOGICAL_GROUP_IDELES] THEN
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology euclideanreal {x:real | &0 < x}` THEN
    ASM_SMT_TAC[COMPACT_IN_SUBTOPOLOGY; COMPACT_IN_EUCLIDEANREAL_INTERVAL;
      IN_REAL_INTERVAL];
    ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring(k:A ring)) (s(idele_norm k x))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [group_homomorphism])
    THEN ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; UNIT_GROUP; IN_ELIM_THM;
      SUBGROUP_GENERATED_INC; FIELD_UNIT; FIELD_REAL_RING; REAL_RING_CLAUSES;
      IN_UNIV; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?y. ring_unit (adele_ring(k:A ring)) y /\
        ring_mul (adele_ring k) (s(idele_norm k x)) y = x`
  (CHOOSE_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sy"))) THENL
   [EXISTS_TAC `ring_mul (adele_ring(k:A ring))
                  (ring_inv (adele_ring k) (s(idele_norm k x))) x` THEN
    ASM_SIMP_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_ASSOC;
      RING_UNIT_IN_CARRIER; RING_MUL_RINV; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `idele_norm (k:A ring) y = &1` ASSUME_TAC THENL
   [REMOVE_THEN "sy" (MP_TAC o AP_TERM `idele_norm (k:A ring)`) THEN
    ASM_SIMP_TAC[IDELE_NORM_MUL] THEN
    UNDISCH_TAC `&0 < idele_norm (k:A ring) x` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?q. ring_unit (k:A ring) q /\
        ring_mul (adele_ring k) (adele_map k q) y IN w`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `ring_mul (adele_ring(k:A ring)) (s(idele_norm k x))
                (ring_mul (adele_ring k) (adele_map k q) y)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `ring_mul (adele_ring(k:A ring)) (s(idele_norm k x))
               (ring_mul (adele_ring k) (adele_map k q) y) =
      ring_mul (adele_ring k) (adele_map k q) x`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(RING_RULE
       `!r a b c x:B.
           a IN ring_carrier r /\ b IN ring_carrier r /\
           c IN ring_carrier r /\ x IN ring_carrier r /\
           ring_mul r a c = x
           ==> ring_mul r a (ring_mul r b c) = ring_mul r b x`) THEN
      ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_UNIT_ADELE_MAP];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    ASM_SIMP_TAC[RIGHT_COSET_EQ; PRINCIPAL_IDELES_SUBGROUP; UNIT_GROUP;
                 IN_ELIM_THM; RING_UNIT_MUL; RING_UNIT_ADELE_MAP; group_div;
                 GSYM RING_MUL_ASSOC; RING_MUL_RINV; RING_MUL_RID; RING_INV;
                 RING_UNIT_IN_CARRIER] THEN
    ASM_SMT_TAC[principal_ideles; FUN_IN_IMAGE];
    REWRITE_TAC[group_setmul; UNIT_GROUP] THEN
    ASM_SMT_TAC[FUN_IN_IMAGE; IN_REAL_INTERVAL]]);;

(* ------------------------------------------------------------------------- *)
(* A fundamental domain d of the principal ideles meets each norm band       *)
(* a <= N x <= b with 0 < a in a set of finite Haar measure (the class       *)
(* images of the band lie in a compact set of the idele class group).        *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE =
  prove
 (`!(k:A ring) m d a b.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
        &0 < a
        ==> d INTER {x | ring_unit (adele_ring k) x /\
                         a <= idele_norm k x /\ idele_norm k x <= b}
            IN measure_finite m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_FUNDAMENTAL_DOMAIN_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_NORM_BAND_CLASS_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_CLASS_PUSHFORWARD_MEASURE_COMPACT_FINITE) THEN
  ASM_REWRITE_TAC[UNIT_GROUP] THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
  SUBGOAL_THEN
   `!x. x IN d
        ==> right_coset (unit_group(adele_ring(k:A ring)))
                        (principal_ideles k) x
            IN group_carrier(idele_class_group k)`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `k:A ring` IDELE_CLASS_MAP_HAAR_PUSHFORWARD_HYPS) THEN
    ASM_REWRITE_TAC[UNIT_GROUP] THEN
    UNDISCH_TAC `!x. x IN d ==> ring_unit (adele_ring(k:A ring)) x` THEN
    SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PUSHFORWARD_RESTRICT_MEASURE] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
  EXISTS_TAC
   `{x | x IN d /\
         right_coset (unit_group(adele_ring(k:A ring)))
                     (principal_ideles k) x IN c}` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN
    MP_TAC(ISPECL [`idele_norm(k:A ring)`; `idele_topology(k:A ring)`;
                   `euclideanreal`; `real_interval[a,b]`]
      CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; TOPSPACE_IDELE_TOPOLOGY;
      GSYM REAL_CLOSED_IN; REAL_CLOSED_REAL_INTERVAL; IN_ELIM_THM;
      IN_REAL_INTERVAL];
    ASM_SIMP_TAC[SUBSET; IN_INTER; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Multiplying the norm by c > 0 in a condition N x IN B changes neither     *)
(* the measure nor the finiteness of the part in d of the set of the ideles  *)
(* that satisfy it: that set is a translate, by an idele of norm c, of a     *)
(* set that is stable under the principal ideles.                            *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_NORM_SCALE = prove
 (`!B c (k:A ring) m d.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
     &0 < c /\
     d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B}
     IN measure_sets m
     ==> d INTER {x | ring_unit (adele_ring k) x /\ c * idele_norm k x IN B}
         IN measure_sets m /\
         (d INTER {x | ring_unit (adele_ring k) x /\ c * idele_norm k x IN B}
          IN measure_finite m <=>
          d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B}
          IN measure_finite m) /\
         measure_value m
          (d INTER {x | ring_unit (adele_ring k) x /\
                        c * idele_norm k x IN B}) =
         measure_value m
          (d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_FUNDAMENTAL_DOMAIN_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?u. ring_unit (adele_ring(k:A ring)) u /\ idele_norm k u = c`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `d INTER {x | ring_unit (adele_ring(k:A ring)) x /\
                 c * idele_norm k x IN B} =
    d INTER left_coset (unit_group(adele_ring k))
                       (group_inv (unit_group(adele_ring k)) u)
                       {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x. x IN d ==> (x IN s <=> x IN t))
      ==> (d:B->bool) INTER s = d INTER t`) THEN
    ASM_SIMP_TAC[IN_LEFT_COSET_INV; UNIT_GROUP; IN_ELIM_THM; SUBSET;
                 RING_UNIT_MUL; IDELE_NORM_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_DOMAIN_TRANSLATE_INVARIANT_SET THEN
  EXISTS_TAC `principal_ideles(k:A ring)` THEN
  ASM_SIMP_TAC[ABELIAN_UNIT_GROUP; UNIT_GROUP; IN_ELIM_THM; SUBSET;
               RING_UNIT_INV; RING_UNIT_MUL; IDELE_NORM_MUL; REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The same without the hypothesis that the part in d is measurable: it is   *)
(* measurable for N x IN B exactly when it is so for c * N x IN B.           *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_NORM_SCALE_EQ = prove
 (`!B c (k:A ring) m d.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
     &0 < c
     ==> (d INTER {x | ring_unit (adele_ring k) x /\ c * idele_norm k x IN B}
          IN measure_sets m <=>
          d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B}
          IN measure_sets m) /\
         (d INTER {x | ring_unit (adele_ring k) x /\ c * idele_norm k x IN B}
          IN measure_finite m <=>
          d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B}
          IN measure_finite m) /\
         measure_value m
          (d INTER {x | ring_unit (adele_ring k) x /\
                        c * idele_norm k x IN B}) =
         measure_value m
          (d INTER {x | ring_unit (adele_ring k) x /\ idele_norm k x IN B})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `d INTER {x | ring_unit (adele_ring(k:A ring)) x /\ idele_norm k x IN B}
    IN measure_sets m`
  THENL
   [ASM_SIMP_TAC[IDELE_FUNDAMENTAL_DOMAIN_NORM_SCALE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(d INTER {x | ring_unit (adele_ring(k:A ring)) x /\
                   c * idele_norm k x IN B}
      IN measure_sets m)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPEC_ALL(ISPECL [`{y:real | c * y IN B}`; `inv c:real`]
      IDELE_FUNDAMENTAL_DOMAIN_NORM_SCALE)) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; REAL_LT_INV_EQ; REAL_MUL_ASSOC; REAL_MUL_RINV;
                 REAL_LT_IMP_NZ; REAL_MUL_LID];
    ASM_MESON_TAC[MEASURE_FINITE_IMP_SETS; MEASURE_VALUE_NOT_FINITE]]);;

(* ------------------------------------------------------------------------- *)
(* Scaling a norm band by c > 0 does not change its measure in d.            *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_SCALE = prove
 (`!(k:A ring) m d a b c.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
        &0 < c
        ==> measure_value m
             (d INTER {x | ring_unit (adele_ring k) x /\
                           c * a <= idele_norm k x /\ idele_norm k x <= c * b})
                               =
            measure_value m
             (d INTER {x | ring_unit (adele_ring k) x /\
                           a <= idele_norm k x /\ idele_norm k x <= b})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL(ISPECL [`{y:real | a <= y /\ y <= b}`; `inv c:real`]
    IDELE_FUNDAMENTAL_DOMAIN_NORM_SCALE_EQ)) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ]);;

(* ------------------------------------------------------------------------- *)
(* A measurable set that meets every orbit of a subgroup h exactly once is   *)
(* a fundamental domain of h.                                                *)
(* ------------------------------------------------------------------------- *)
let EXACT_IMP_FUNDAMENTAL_DOMAIN = prove
 (`!(G:A group) h (m:A measure_space) d.
        h subgroup_of G /\ measure_carrier m = group_carrier G /\
        d IN measure_sets m /\
        (!x. x IN group_carrier G ==> ?!z. z IN h /\ group_mul G z x IN d)
        ==> fundamental_domain h (group_mul G) m d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[subgroup_of] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[fundamental_domain] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_AE_TRIVIAL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[MEASURE_NULL_EMPTY]
   `s = {} ==> measure_null (m:A measure_space) s`) THEN
  REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; NOT_IN_EMPTY] THEN
  X_GEN_TAC `y:A` THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(a:A) IN group_carrier G /\ b IN group_carrier G`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER; SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN
  ASM_SIMP_TAC[EXISTS_UNIQUE_THM] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`group_id G:A`; `group_mul G (group_inv G w) z:A`] o CONJUNCT2) THEN
  ASM_SMT_TAC[GROUP_MUL_LID; GROUP_MUL_ASSOC;
    GROUP_MUL_RINV; GROUP_MUL_LINV]);;

(* ------------------------------------------------------------------------- *)
(* The principal ideles have a fundamental domain in the ideles that meets   *)
(* every orbit exactly once (a Borel set: the principal ideles are discrete  *)
(* and the idele topology is second countable).                              *)
(* ------------------------------------------------------------------------- *)
let IDELE_EXACT_FUNDAMENTAL_DOMAIN = prove
 (`!(k:A ring) m.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m
        ==> ?d. fundamental_domain (principal_ideles k)
                                   (ring_mul (adele_ring k)) m d /\
                (!x. ring_unit (adele_ring k) x
                     ==> ?!z. z IN principal_ideles k /\
                              ring_mul (adele_ring k) z x IN d)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  MP_TAC(ISPECL
   [`unit_group(adele_ring(k:A ring))`; `idele_topology(k:A ring)`;
    `principal_ideles(k:A ring)`]
   EXACT_FUNDAMENTAL_DOMAIN_DISCRETE_SUBGROUP) THEN
  ASM_SIMP_TAC[SECOND_COUNTABLE_IDELE_TOPOLOGY;
               PRINCIPAL_IDELES_SUBGROUP; PRINCIPAL_IDELES_OPEN_INTER_SING;
               UNIT_GROUP; IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[UNIT_GROUP; IN_ELIM_THM]
   (ISPEC `unit_group(adele_ring(k:A ring))`
     EXACT_IMP_FUNDAMENTAL_DOMAIN)) THEN
  ASM_SIMP_TAC[PRINCIPAL_IDELES_SUBGROUP; TOPSPACE_IDELE_TOPOLOGY] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[BOREL_IN_UNIONS; SIMPLE_IMAGE;
    FORALL_IN_IMAGE; COUNTABLE_IMAGE; NUM_COUNTABLE; BOREL_IN_DIFF;
    OPEN_IMP_BOREL_IN]);;

let REAL_INTEGRABLE_INV_SQRT_CUTOFF = prove
 (`!K. (\t. if t <= &1 then K * inv(sqrt t) else &0) real_integrable_on
       {t | &0 < t}`,
  GEN_TAC THEN
  SUBGOAL_THEN `(\t. inv(sqrt t)) real_integrable_on real_interval[&0,&1]`
  ASSUME_TAC THENL
   [REWRITE_TAC[real_integrable_on] THEN
    EXISTS_TAC `(\t. &2 * sqrt t) (&1) - (\t. &2 * sqrt t) (&0)` THEN
    MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR THEN
    REWRITE_TAC[REAL_POS] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_SQRT];
      X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC
          THEN
      MP_TAC(ISPEC `t:real` HAS_REAL_DERIVATIVE_SQRT) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `&2:real` o MATCH_MP
          HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN `&0 < sqrt t` MP_TAC THENL
       [ASM_SIMP_TAC[SQRT_POS_LT]; CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_INTEGRABLE_RESTRICT_UNIV] THEN
  FIRST_ASSUM(MP_TAC o SPEC `K:real` o MATCH_MP REAL_INTEGRABLE_LMUL) THEN
  ONCE_REWRITE_TAC[GSYM REAL_INTEGRABLE_RESTRICT_UNIV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; IN_REAL_INTERVAL; IN_ELIM_THM; IN_UNIV] THEN
  ASM_SMT_TAC[SQRT_0; REAL_INV_0]);;

(* ------------------------------------------------------------------------- *)
(* A function of two real arguments that is monotone on bands, subadditive   *)
(* along a <= b <= c and unchanged when both arguments are scaled grows at   *)
(* most linearly on the bands [inv x,x]: cut [inv x,x] into [inv x,2 inv x], *)
(* [2 inv x,x / 2] and [x / 2,x] (induction on n with x <= 2 pow n).         *)
(* ------------------------------------------------------------------------- *)
let REAL_BAND_LINEAR_BOUND = prove
 (`!f:real->real->real.
        (!a b a' b'. &0 < a' /\ a' <= a /\ b <= b' ==> f a b <= f a' b') /\
        (!a b c. &0 < a /\ a <= b /\ b <= c ==> f a c <= f a b + f b c) /\
        (!c a b. &0 < c ==> f (c * a) (c * b) = f a b) /\
        (!a b. &0 <= f a b)
        ==> ?K. &0 <= K /\ !x. &1 <= x ==> f (inv x) x <= K * x`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mono") (CONJUNCTS_THEN2
   (LABEL_TAC "sub") (CONJUNCTS_THEN2 (LABEL_TAC "scale") ASSUME_TAC))) THEN
  ABBREV_TAC `K = &2 * (f:real->real->real) (&1) (&2) + f (inv(&2)) (&2)` THEN
  EXISTS_TAC `K:real` THEN
  SUBGOAL_THEN
   `&2 * (f:real->real->real) (&1) (&2) <= K /\ f (inv(&2)) (&2) <= K /\
    &0 <= K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!x. &1 <= x /\ x <= &2 ==> (f:real->real->real) (inv x) x <= K * x`
  (LABEL_TAC "small") THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(f:real->real->real) (inv(&2)) (&2)` THEN
    CONJ_TAC THENL
     [USE_THEN "mono" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `K * &1` THEN
      ASM_SIMP_TAC[REAL_LE_LMUL] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n x. &1 <= x /\ x <= &2 pow n
          ==> (f:real->real->real) (inv x) x <= K * x`
  (fun th -> MESON_TAC[th; REAL_ARCH_POW2; REAL_LT_IMP_LE]) THEN
  MATCH_MP_TAC num_INDUCTION THEN REWRITE_TAC[real_pow] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    X_GEN_TAC `n:num` THEN DISCH_THEN(LABEL_TAC "ih")] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN ASM_CASES_TAC `x <= &2` THENL
   [USE_THEN "small" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < inv x /\ &2 * inv x <= &1 /\ &0 < x / &2 /\
    inv(x / &2) = &2 * inv x`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INV_DIV; REAL_LT_INV_EQ; GSYM real_div;
                 REAL_LE_LDIV_EQ; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPEC `x / &2`) THEN
  USE_THEN "sub" (MP_TAC o SPECL [`inv x:real`; `&2 * inv x`; `x:real`]) THEN
  USE_THEN "sub" (MP_TAC o SPECL [`&2 * inv x`; `x / &2`; `x:real`]) THEN
  USE_THEN "scale" (MP_TAC o SPECL [`inv x:real`; `&1`; `&2`]) THEN
  USE_THEN "scale" (MP_TAC o SPECL [`x / &2`; `&1`; `&2`]) THEN
  REWRITE_TAC[REAL_MUL_RID; ASSUME `inv(x / &2) = &2 * inv x`;
    REAL_ARITH `x / &2 * &2 = x /\ inv x * &2 = &2 * inv x`] THEN
  SUBGOAL_THEN `K * &1 <= K * x / &2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The measure in d of the band [inv x,x] grows at most linearly in x.       *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_LINEAR = prove
 (`!(k:A ring) m d.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
        fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d
        ==> ?K. &0 <= K /\
                !x. &1 <= x
                    ==> measure_value m
                         (d INTER {y | ring_unit (adele_ring k) y /\
                                       inv x <= idele_norm k y /\
                                       idele_norm k y <= x})
                        <= K * x`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_BAND_LINEAR_BOUND THEN
  ASM_SIMP_TAC[MEASURE_VALUE_POS; IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_SCALE] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_VALUE_MONO THEN
    ASM_SIMP_TAC[IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE;
                 MEASURE_FINITE_IMP_SETS];
    SUBGOAL_THEN `&0 < b` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (rand o rand) MEASURE_VALUE_SUBADDITIVE o
      rand o snd) THEN
    ASM_SIMP_TAC[IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= u ==> u <= y ==> x <= y`) THEN
    MATCH_MP_TAC MEASURE_VALUE_MONO THEN
    ASM_SIMP_TAC[IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE;
                 MEASURE_FINITE_IMP_SETS; MEASURE_FINITE_UNION]] THEN
  ASM_SMT_TAC[]);;

let REAL_MIN_INV_POW_RPOW_BOUND = prove
 (`!n r s. abs r + &2 <= &n /\ &0 < s
           ==> &0 < min s (inv s) pow n * s rpow r /\
               min s (inv s) pow n * s rpow r <= min s (inv s) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; RPOW_POS_LT; REAL_POW_LT; REAL_LT_MIN;
                 REAL_LT_INV_EQ];
    ALL_TAC] THEN
  ASM_CASES_TAC `(s:real) <= &1` THENL
   [ASM_SMT_TAC[REAL_INV_1_LE; RPOW_POW; RPOW_ADD;
      RPOW_MONO_INV];
    SUBGOAL_THEN `min s (inv s) = inv s` SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_INV_LE_1];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_INV; GSYM RPOW_POW; GSYM RPOW_NEG] THEN
    ASM_SMT_TAC[RPOW_ADD; RPOW_MONO_LE]]);;

let REAL_MIN_INV_POW2_LEVEL_BAND = prove
 (`!N w t. &0 < N /\ &0 < t /\ t < w /\ w <= min N (inv N) pow 2
           ==> t < &1 /\ sqrt t <= N /\ N <= inv(sqrt t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `u = min N (inv N)` THEN
  SUBGOAL_THEN `&0 < u /\ u <= N /\ u <= inv N /\ u <= &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV_EQ; REAL_INV_LE_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt t < u` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_LSQRT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[SQRT_POS_LT; REAL_POW_1_LE; REAL_LT_INV2; REAL_INV_INV]);;

(* ------------------------------------------------------------------------- *)
(* There is a fundamental domain of the principal ideles on which the        *)
(* powers of min (N x) (inv(N x)) times powers of the norm are integrable    *)
(* (band measures grow at most linearly; layer-cake integral).               *)
(* ------------------------------------------------------------------------- *)
let EXISTS_FUNDAMENTAL_DOMAIN_PRINCIPAL_IDELES_INTEGRABLE =
  prove
 (`!(k:A ring) m.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m
     ==> ?d. d IN measure_sets m /\
             fundamental_domain (principal_ideles k) (ring_mul (adele_ring k))
                                m d /\
             !r. ?n. measure_real_integrable (restrict_measure m d)
                       (\a. min (idele_norm k a) (inv(idele_norm k a)) pow n *
                            idele_norm k a rpow r)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_EXACT_FUNDAMENTAL_DOMAIN) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL IDELE_FUNDAMENTAL_DOMAIN_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `r:real` THEN MP_TAC(SPEC `abs r + &2` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(\a. min (idele_norm (k:A ring) a) (inv(idele_norm k a)) pow n *
         idele_norm k a rpow r) =
    (\a. (\s. min s (inv s) pow n * s rpow r) (idele_norm k a))`
  SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `g = \s. min s (inv s) pow n * s rpow r` THEN
  SUBGOAL_THEN
   `(g:real->real) real_continuous_on {s | &0 < s} /\
    (!s. &0 < s ==> &0 <= g s) /\
    (!s t. &0 < s /\ &0 < t /\ t < g s
           ==> t < &1 /\ sqrt t <= s /\ s <= inv(sqrt t))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
        REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
        MATCH_MP_TAC(REWRITE_RULE[ETA_AX]
          (ISPEC `\x:real. x` REAL_CONTINUOUS_ON_INV)) THEN
        REWRITE_TAC[REAL_CONTINUOUS_ON_ID; IN_ELIM_THM] THEN REAL_ARITH_TAC;
        ASM_SMT_TAC[REAL_CONTINUOUS_ON_RPOW]];
      ASM_SMT_TAC[REAL_MIN_INV_POW_RPOW_BOUND];
      ASM_SMT_TAC[REAL_MIN_INV_POW2_LEVEL_BAND; REAL_MIN_INV_POW_RPOW_BOUND]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN d ==> &0 <= g(idele_norm (k:A ring) x)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IDELE_NORM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. {x | x IN d /\ t < g(idele_norm (k:A ring) x)} IN measure_sets m`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPEC_ALL(ISPECL
     [`k:A ring`; `(g:real->real) o idele_norm (k:A ring)`; `euclideanreal`;
      `{y:real | t < y}`] IDELE_FUNDAMENTAL_DOMAIN_PREIMAGE_BOREL)) THEN
    ASM_SIMP_TAC[o_THM; IN_ELIM_THM; CONTINUOUS_MAP_IDELE_NORM_COMPOSE] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
    REWRITE_TAC[GSYM REAL_OPEN_IN; GSYM real_gt; REAL_OPEN_HALFSPACE_GT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t
        ==> {x | x IN d /\ t < g(idele_norm (k:A ring) x)} SUBSET
            d INTER {y | ring_unit (adele_ring k) y /\
                         inv(inv(sqrt t)) <= idele_norm k y /\
                         idele_norm k y <= inv(sqrt t)} /\
            (~(t <= &1) ==> {x | x IN d /\ t < g(idele_norm k x)} = {})`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!x. x IN d /\ t < g(idele_norm (k:A ring) x)
          ==> t < &1 /\ sqrt t <= idele_norm k x /\
              idele_norm k x <= inv(sqrt t)`
    (fun th ->
      REWRITE_TAC[SUBSET; EXTENSION; IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY;
                  REAL_INV_INV] THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[th]; MESON_TAC[th; REAL_NOT_LE; REAL_LT_ANTISYM]]) THEN
    ASM_SMT_TAC[IDELE_NORM_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t
        ==> {x | x IN d /\ t < g(idele_norm (k:A ring) x)} IN
            measure_finite m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
    EXISTS_TAC
     `d INTER {y | ring_unit (adele_ring(k:A ring)) y /\
                   inv(inv(sqrt t)) <= idele_norm k y /\
                   idele_norm k y <= inv(sqrt t)}` THEN
    ASM_SIMP_TAC[IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE; REAL_LT_INV_EQ;
                 SQRT_POS_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS; MEASURE_MEASURABLE_REAL;
               RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_RESTRICT] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_DECREASING_POS_BOUND THEN
  EXISTS_TAC `\t. if t <= &1 then K * inv(sqrt t) else &0` THEN
  REWRITE_TAC[REAL_INTEGRABLE_INV_SQRT_CUTOFF; MEASURE_VALUE_POS] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURE_VALUE_MONO THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[MEASURE_VALUE_EMPTY; REAL_LE_REFL]] THEN
  TRANS_TAC REAL_LE_TRANS
   `measure_value m
     (d INTER {y | ring_unit (adele_ring(k:A ring)) y /\
                   inv(inv(sqrt t)) <= idele_norm k y /\
                   idele_norm k y <= inv(sqrt t)})` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[MEASURE_VALUE_MONO; IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE;
      REAL_LT_INV_EQ; SQRT_POS_LT];
    ASM_SMT_TAC[REAL_INV_1_LE; SQRT_POS_LT; REAL_LE_LSQRT]]);;

(* ------------------------------------------------------------------------- *)
(* The Haar measure of d INTER band [a,b], 0 < a < b, is finite and > 0:     *)
(* if the part of the band in d were null, the band would be null, but it    *)
(* contains a nonempty open set.                                             *)
(* ------------------------------------------------------------------------- *)
let IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE = prove
 (`!(k:A ring) m d a b.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
     &0 < a /\ a < b
     ==> d INTER {x | ring_unit (adele_ring k) x /\
                      a <= idele_norm k x /\ idele_norm k x <= b}
         IN measure_finite m /\
         &0 < measure_value m
               (d INTER {x | ring_unit (adele_ring k) x /\
                             a <= idele_norm k x /\ idele_norm k x <= b})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE];
    DISCH_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ ~(x = &0) ==> &0 < x`) THEN
  REWRITE_TAC[MEASURE_VALUE_POS] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL IDELE_FUNDAMENTAL_DOMAIN_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC
   `{x | ring_unit (adele_ring(k:A ring)) x /\
         a < idele_norm k x /\ idele_norm k x < b}` o
   MATCH_MP (REWRITE_RULE[IMP_CONJ] HAAR_MEASURE_OPEN_POS)) THEN
  REWRITE_TAC[NOT_IMP] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`idele_norm(k:A ring)`; `idele_topology(k:A ring)`;
                   `euclideanreal`; `real_interval(a,b)`]
      OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_IDELE_NORM; TOPSPACE_IDELE_TOPOLOGY;
      GSYM REAL_OPEN_IN; REAL_OPEN_REAL_INTERVAL; IN_ELIM_THM;
      IN_REAL_INTERVAL];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`k:A ring`; `(a + b) / &2`]
      EXISTS_IDELE_NORM_EQ_AND_SND_EQ_ONE) THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC MEASURE_NULL_SUBSET THEN
    EXISTS_TAC
     `{x | ring_unit (adele_ring(k:A ring)) x /\
           a <= idele_norm k x /\ idele_norm k x <= b}` THEN
    SIMP_TAC[SUBSET; IN_ELIM_THM; REAL_LT_IMP_LE] THEN
    MP_TAC(SPEC_ALL(ISPECL
     [`{x | ring_unit (adele_ring(k:A ring)) x /\
            a <= idele_norm k x /\ idele_norm k x <= b}`;
      `unit_group(adele_ring(k:A ring))`; `principal_ideles(k:A ring)`]
     FUNDAMENTAL_DOMAIN_INVARIANT_SET)) THEN
    ASM_SIMP_TAC[UNIT_GROUP; IN_ELIM_THM; SUBSET; RING_UNIT_MUL; IDELE_NORM_MUL;
      REAL_MUL_LID; measure_null]]);;

(* ------------------------------------------------------------------------- *)
(* The measure of d pushed forward to the real line by log N: it is          *)
(* invariant under translation, defined on the Borel sets and finite on      *)
(* the compact sets, hence a positive multiple of Lebesgue measure on the    *)
(* Borel sets.                                                               *)
(* ------------------------------------------------------------------------- *)
let IDELE_LOG_NORM_PUSHFORWARD_LEFT_INVARIANT = prove
 (`!(k:A ring) m d.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d
     ==> left_invariant_measure
          (group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x + y)))
          (pushforward_measure (\x. lift(log(idele_norm k x))) (:real^1)
            (restrict_measure m d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_FUNDAMENTAL_DOMAIN_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_carrier
     (group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x + y))) =
    (:real^1) /\
    group_mul(group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x + y))) =
    (\x y:real^1. x + y)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(fst(EQ_IMP_RULE(ISPEC
     `((:real^1),(vec 0:real^1),(\x:real^1. --x),(\x y:real^1. x + y))`
     (CONJUNCT2 group_tybij)))) THEN
    REWRITE_TAC[IN_UNIV] THEN
    ANTS_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[group_carrier; group_mul];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o lhand o lhand o rand)
    PUSHFORWARD_RESTRICT_MEASURE o rand o snd) THEN
  ASM_REWRITE_TAC[IN_UNIV; SUBSET_UNIV] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[left_invariant_measure; IN_UNIV] THEN
  X_GEN_TAC `a:real^1` THEN MATCH_MP_TAC MEASURE_SPACE_EQ THEN
  W(MP_TAC o PART_MATCH (rand o lhand o lhand o rand) PUSHFORWARD_MEASURE o
    rand o lhand o lhand o snd) THEN
  ASM_REWRITE_TAC[IN_UNIV] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; SUBSET_UNIV] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM] THEN
  SUBGOAL_THEN
   `!t. {x | x IN d /\ a + lift(log(idele_norm (k:A ring) x)) IN t} =
        d INTER {x | ring_unit (adele_ring k) x /\
                     exp(drop a) * idele_norm k x IN
                     {y | &0 < y /\ lift(log y) IN t}} /\
        {x | x IN d /\ lift(log(idele_norm k x)) IN t} =
        d INTER {x | ring_unit (adele_ring k) x /\
                     idele_norm k x IN {y | &0 < y /\ lift(log y) IN t}}`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN CONJ_TAC THEN
    MATCH_MP_TAC(SET_RULE
     `(!x. x IN d ==> (P x <=> x IN s))
      ==> {x:B | x IN d /\ P x} = d INTER s`) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; IDELE_NORM_POS; REAL_LT_MUL; REAL_EXP_POS_LT;
                 LOG_MUL; LOG_EXP; LIFT_ADD; LIFT_DROP];
    ASM_SIMP_TAC[IDELE_FUNDAMENTAL_DOMAIN_NORM_SCALE_EQ; REAL_EXP_POS_LT]]);;

let IDELE_LOG_NORM_PUSHFORWARD_BOREL = prove
 (`!(k:A ring) m d s.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
     borel_in (euclidean:(real^1)topology) s
     ==> s IN measure_sets
              (pushforward_measure (\x. lift(log(idele_norm k x))) (:real^1)
                (restrict_measure m d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PUSHFORWARD_RESTRICT_MEASURE; IN_UNIV; SUBSET_UNIV;
    IDELE_FUNDAMENTAL_DOMAIN_BASICS] THEN
  MP_TAC(SPEC_ALL(ISPECL
   [`k:A ring`; `lift o log o idele_norm (k:A ring)`;
    `euclidean:(real^1)topology`; `s:real^1->bool`]
   IDELE_FUNDAMENTAL_DOMAIN_PREIMAGE_BOREL)) THEN
  ASM_REWRITE_TAC[o_THM; GSYM CONTINUOUS_MAP_EQ_LIFT] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_IDELE_NORM_COMPOSE; REAL_CONTINUOUS_ON_LOG]);;

let IDELE_LOG_NORM_PUSHFORWARD_COMPACT_FINITE = prove
 (`!(k:A ring) m d s.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d /\
     compact_in (euclidean:(real^1)topology) s
     ==> s IN measure_finite
              (pushforward_measure (\x. lift(log(idele_norm k x))) (:real^1)
                (restrict_measure m d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_FUNDAMENTAL_DOMAIN_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PUSHFORWARD_RESTRICT_MEASURE; IN_UNIV; SUBSET_UNIV] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED o
    REWRITE_RULE[COMPACT_IN_EUCLIDEAN]) THEN
  REWRITE_TAC[BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
  EXISTS_TAC
   `d INTER {x | ring_unit (adele_ring(k:A ring)) x /\
                 exp(--B) <= idele_norm k x /\ idele_norm k x <= exp B}` THEN
  ASM_SIMP_TAC[IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_FINITE; REAL_EXP_POS_LT] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC_ALL IDELE_LOG_NORM_PUSHFORWARD_BOREL) THEN
    ASM_SIMP_TAC[PUSHFORWARD_RESTRICT_MEASURE; IN_UNIV; BOREL_IN_EUCLIDEAN;
      CLOSED_IMP_BOREL; COMPACT_IMP_CLOSED;
                 GSYM COMPACT_IN_EUCLIDEAN];
    ALL_TAC] THEN
  ASM_SMT_TAC[NORM_LIFT; EXP_LOG; IDELE_NORM_POS;
    REAL_EXP_MONO_LE]);;

let IDELE_LOG_NORM_PUSHFORWARD_LEBESGUE_MULTIPLE = prove
 (`!(k:A ring) m d.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d
     ==> ?c. &0 < c /\
             !s. borel s
                 ==> (s IN measure_finite
                        (pushforward_measure (\x. lift(log(idele_norm k x)))
                           (:real^1) (restrict_measure m d)) <=>
                      measurable s) /\
                     measure_value
                        (pushforward_measure (\x. lift(log(idele_norm k x)))
                           (:real^1) (restrict_measure m d)) s =
                     c * measure_value lebesgue_measure s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x + y))`;
    `euclidean:(real^1)topology`; `lebesgue_measure:(real^1)measure_space`;
    `pushforward_measure (\x. lift(log(idele_norm (k:A ring) x)))
       (:real^1) (restrict_measure m d)`]
   LEFT_INVARIANT_MEASURE_HAAR_MULTIPLE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LEBESGUE_MEASURE_HAAR; SECOND_COUNTABLE_EUCLIDEAN;
      IDELE_LOG_NORM_PUSHFORWARD_LEFT_INVARIANT;
      IDELE_LOG_NORM_PUSHFORWARD_COMPACT_FINITE;
      IDELE_LOG_NORM_PUSHFORWARD_BOREL];
    REWRITE_TAC[BOREL_IN_EUCLIDEAN; LEBESGUE_MEASURE_FINITE]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN STRIP_TAC THEN
  ASM_CASES_TAC `c = &0` THENL
   [ALL_TAC; CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]]] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (TAUT `(p ==> q /\ r) ==> p ==> r`) o
    SPEC `interval[lift(log(&1)),lift(log(&2))]`) THEN
  MP_TAC(SPEC_ALL IDELE_FUNDAMENTAL_DOMAIN_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CLOSED_IMP_BOREL; CLOSED_INTERVAL; REAL_MUL_LZERO; IN_UNIV;
               PUSHFORWARD_RESTRICT_MEASURE; SUBSET_UNIV; REAL_LT_REFL] THEN
  SUBGOAL_THEN
   `{x | x IN d /\ lift(log(idele_norm (k:A ring) x)) IN
                   interval[lift(log(&1)),lift(log(&2))]} =
    d INTER {x | ring_unit (adele_ring k) x /\
                 &1 <= idele_norm k x /\ idele_norm k x <= &2}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(!x. x IN d ==> (P x <=> x IN s))
      ==> {x:B | x IN d /\ P x} = d INTER s`) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP; LOG_MONO_LE;
                 IDELE_NORM_POS; REAL_OF_NUM_LT; ARITH];
    ASM_SIMP_TAC[REAL_LT_IMP_NZ; IDELE_FUNDAMENTAL_DOMAIN_NORM_BAND_POS_FINITE;
      REAL_OF_NUM_LT; ARITH]]);;

let MEASURE_LEBESGUE_MULTIPLE_EXTEND = prove
 (`!(nu:(real^N)measure_space) c.
     measure_carrier nu = (:real^N) /\
     (!s. borel s ==> s IN measure_sets nu) /\
     (!s. borel s
          ==> (s IN measure_finite nu <=> measurable s) /\
              measure_value nu s = c * measure_value lebesgue_measure s)
     ==> !s. lebesgue_measurable s
             ==> s IN measure_sets nu /\
                 (s IN measure_finite nu <=> measurable s) /\
                 measure_value nu s = c * measure_value lebesgue_measure s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `s:real^N->bool` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEBESGUE_MEASURABLE_ALMOST_FSIGMA) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`f:real^N->bool`; `n:real^N->bool`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP LEBESGUE_MEASURABLE_ALMOST_GDELTA) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:real^N->bool`; `n':real^N->bool`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `borel(f:real^N->bool) /\ borel(g DIFF f:real^N->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FSIGMA_IMP_BOREL; GDELTA_IMP_BOREL; BOREL_DIFF]; ALL_TAC]
       THEN
  SUBGOAL_THEN `negligible(g DIFF f:real^N->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `n UNION n':real^N->bool` THEN
    ASM_REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `f DIFF (g DIFF f) = s DIFF (g DIFF f:real^N->bool)`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_NULL_DIFF_EQ; LEBESGUE_MEASURE_SETS;
    LEBESGUE_MEASURE_CARRIER; LEBESGUE_MEASURE_FINITE; measure_null;
      NEGLIGIBLE_IMP_MEASURABLE; LEBESGUE_MEASURE_VALUE;
      MEASURE_EQ_0]);;

let MEASURE_REAL_INTEGRAL_LEBESGUE_MULTIPLE = prove
 (`!(nu:(real^N)measure_space) c h.
     measure_carrier nu = (:real^N) /\
     (!s. lebesgue_measurable s
          ==> s IN measure_sets nu /\
              (s IN measure_finite nu <=> measurable s) /\
              measure_value nu s = c * measure_value lebesgue_measure s) /\
     (!x. &0 <= h x) /\ measure_real_integrable lebesgue_measure h
     ==> measure_real_integrable nu h /\
         measure_real_integral nu h =
         c * measure_real_integral lebesgue_measure h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!t. lebesgue_measurable {x:real^N | t < h x}) /\
    (!t. &0 < t ==> measurable {x:real^N | t < h x}) /\
    (\t. measure_value lebesgue_measure {x:real^N | t < h x})
    real_integrable_on {t | &0 < t}`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `measure_real_integrable lebesgue_measure (h:real^N->real)`
    THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS; MEASURE_MEASURABLE_REAL;
                 LEBESGUE_MEASURE_CARRIER; LEBESGUE_MEASURE_SETS;
                 LEBESGUE_MEASURE_FINITE; IN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS; MEASURE_MEASURABLE_REAL; IN_UNIV;
    REAL_INTEGRABLE_LMUL; MEASURE_REAL_INTEGRAL_POS; LEBESGUE_MEASURE_CARRIER;
    REAL_INTEGRAL_LMUL]);;

let REAL_INTEGRAL_EXP_CHANGE_OF_VARIABLES = prove
 (`!f. (!y. &0 < y ==> &0 <= f y) /\
       (\y. f y * inv y) real_integrable_on {y | &0 < y}
       ==> (lift o (\u. f(exp(drop u)))) absolutely_integrable_on (:real^1) /\
           drop(integral (:real^1) (lift o (\u. f(exp(drop u))))) =
           real_integral {y | &0 < y} (\y. f y * inv y)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`lift o (\y. f y * inv y) o drop`;
                 `\u:real^1. lift(exp(drop u))`; `exp`; `(:real^1)`;
                 `integral (IMAGE lift {y | &0 < y})
                    (lift o (\y. f y * inv y) o drop)`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_UNIV; IN_UNIV; LIFT_EQ; REAL_EXP_INJ;
              DROP_EQ] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:real^1` THEN REWRITE_TAC[WITHIN_UNIV] THEN
    MP_TAC(SPEC `drop x` HAS_REAL_DERIVATIVE_EXP) THEN
    REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; LIFT_DROP; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\u:real^1. lift(exp(drop u))) (:real^1) = IMAGE lift {y | &0 < y}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV; IN_ELIM_THM] THEN
    X_GEN_TAC `v:real^1` THEN EQ_TAC THENL
     [ASM_SMT_TAC[REAL_EXP_POS_LT];
      DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `lift(log t)` THEN ASM_SIMP_TAC[LIFT_DROP; EXP_LOG]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. abs(exp(drop x)) %
         (lift o (\y. f y * inv y) o drop) (lift(exp(drop x)))) =
    lift o (\u. f(exp(drop u)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; REAL_ABS_EXP; GSYM LIFT_CMUL;
                LIFT_EQ] THEN
    X_GEN_TAC `x:real^1` THEN MP_TAC(SPEC `drop x` REAL_EXP_NZ) THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTELY_REAL_INTEGRABLE_ON;
    NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE; REAL_LE_MUL;
    REAL_LE_INV_EQ; REAL_INTEGRAL]);;

(* ------------------------------------------------------------------------- *)
(* Integration over d against the norm: there is V > 0 such that for         *)
(* f >= 0 with f(y) / y integrable on (0,inf) the integral of f(N x) over    *)
(* d is V times that integral (the pushforward of m on d under log N is      *)
(* a Haar measure of R, hence V times Lebesgue measure; change of            *)
(* variables y = exp t).                                                     *)
(* ------------------------------------------------------------------------- *)
let EXISTS_IDELE_FUNDAMENTAL_DOMAIN_NORM_INTEGRAL_EQ_MUL =
  prove
 (`!(k:A ring) m d.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) m /\
     fundamental_domain (principal_ideles k) (ring_mul (adele_ring k)) m d
     ==> ?V. &0 < V /\
             !f. (!y. &0 < y ==> &0 <= f y) /\
                 (\y. f y * inv y) real_integrable_on {y | &0 < y}
                 ==> measure_real_integrable (restrict_measure m d)
                       (\x. f(idele_norm k x)) /\
                     measure_real_integral (restrict_measure m d)
                       (\x. f(idele_norm k x)) =
                     V * real_integral {y | &0 < y} (\y. f y * inv y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_FUNDAMENTAL_DOMAIN_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IDELE_LOG_NORM_PUSHFORWARD_LEBESGUE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `c:real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `f:real->real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`pushforward_measure (\x. lift(log(idele_norm (k:A ring) x)))
       (:real^1) (restrict_measure m d)`;
    `c:real`; `\u:real^1. (f:real->real)(exp(drop u))`]
   MEASURE_REAL_INTEGRAL_LEBESGUE_MULTIPLE) THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_LEBESGUE; MEASURE_REAL_INTEGRAL_LEBESGUE;
               REAL_EXP_POS_LT; MEASURE_REAL_INTEGRAL_PUSHFORWARD; IN_UNIV;
                 REAL_INTEGRAL_EXP_CHANGE_OF_VARIABLES] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[PUSHFORWARD_RESTRICT_MEASURE; IN_UNIV]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_LEBESGUE_MULTIPLE_EXTEND THEN
    ASM_SIMP_TAC[IDELE_LOG_NORM_PUSHFORWARD_BOREL; BOREL_IN_EUCLIDEAN;
      PUSHFORWARD_RESTRICT_MEASURE; IN_UNIV];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON; RESTRICT_MEASURE; o_THM; LIFT_DROP;
    EXP_LOG; IDELE_NORM_POS]);;

(* ------------------------------------------------------------------------- *)
(* General: the restriction of a Radon measure to an open set is a Radon     *)
(* measure for the subspace topology.                                        *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_RESTRICT_OPEN_IN = prove
 (`!(top:A topology) (m:A measure_space) (h:A->bool).
     radon_measure top m /\ open_in top h
     ==> radon_measure (subtopology top h) (restrict_measure m h)`,
  MATCH_ACCEPT_TAC RADON_MEASURE_RESTRICT_OPEN);;

(* ------------------------------------------------------------------------- *)
(* General: on a locally compact second countable Hausdorff space, the       *)
(* density measure of a Radon measure for a continuous positive density      *)
(* is a Radon measure.                                                       *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_DENSITY_CONTINUOUS_POS = prove
 (`!(top:A topology) (m:A measure_space) (f:A->real).
        radon_measure top m /\ locally_compact_space top /\
        hausdorff_space top /\ second_countable top /\
        continuous_map (top,euclideanreal) f /\
        (!x. x IN topspace top ==> &0 < f x)
        ==> radon_measure top (density_measure m f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier (m:A measure_space) = topspace top`
  ASSUME_TAC THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `!s:A->bool. borel_in top s ==> s IN measure_sets m`
  (LABEL_TAC "bor") THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable (m:A measure_space) (lift o f)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[measure_measurable] THEN
    ASM_SMT_TAC[OPEN_IMP_BOREL_IN; OPEN_IN_CONTINUOUS_MAP_PREIMAGE; OPEN_IN;
      CONTINUOUS_MAP_EQ_LIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:A->bool. s IN measure_sets m
                ==> measure_measurable (restrict_measure m s) (lift o f)`
  (LABEL_TAC "rmeas") THENL
   [X_GEN_TAC `s:A->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `measure_measurable (m:A measure_space) (lift o f)` THEN
    ASM_SIMP_TAC[measure_measurable; RESTRICT_MEASURE; IN_ELIM_THM] THEN
    DISCH_TAC THEN X_GEN_TAC `w:real^1->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `s SUBSET topspace (top:A topology)` ASSUME_TAC THENL
     [ASM_MESON_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; SET_TAC[]] THEN
    SUBGOAL_THEN `{x:A | x IN s /\ (lift o f) x IN w} =
                  s INTER {x | x IN topspace top /\ (lift o f) x IN w}`
    SUBST1_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_SETS_INTER THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (density_measure (m:A measure_space) f) = topspace top /\
    measure_sets (density_measure m f) = measure_sets m /\
    (!s. s IN measure_sets m /\
         measure_real_integrable (restrict_measure m s) f
         ==> s IN measure_finite (density_measure m f)) /\
    (!s. s IN measure_finite (density_measure m f)
         ==> s IN measure_sets m /\
             measure_real_integrable (restrict_measure m s) f) /\
    (!s. s IN measure_finite (density_measure m f)
         ==> measure_value (density_measure m f) s =
             measure_real_integral (restrict_measure m s) f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DENSITY_MEASURE; REAL_LT_IMP_LE; IN_ELIM_THM; EXTENSION] THEN
    ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER;
                  SET_RULE `(s:A->bool) SUBSET t ==> s INTER t = s`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:A->bool. compact_in top c ==> c IN measure_finite (density_measure m f)`
  (LABEL_TAC "cpt") THENL
   [X_GEN_TAC `c:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:A->bool) IN measure_finite m` ASSUME_TAC THENL
     [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS] THEN
    MP_TAC(ISPECL [`top:A topology`; `euclideanreal`; `f:A->real`; `c:A->bool`]
      IMAGE_COMPACT_IN) THEN
    ASM_SIMP_TAC[COMPACT_IN_EUCLIDEANREAL; MBOUNDED_REAL_EUCLIDEAN_METRIC;
      real_bounded; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:real` o CONJUNCT1) THEN
    MP_TAC(ISPECL [`restrict_measure m (c:A->bool)`; `f:A->real`;
      `\x:A. B:real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL;
      MEASURE_FINITE_IMP_SETS; MEASURE_REAL_INTEGRAL_CONST] THEN
    ASM_MESON_TAC[COMPACT_IN_SUBSET_TOPSPACE; SUBSET; REAL_LT_IMP_LE;
      REAL_ARITH `abs x <= B ==> x <= B`];
    ALL_TAC] THEN
  MATCH_MP_TAC RADON_MEASURE_OUTER_REGULAR THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!j:num. &0 < &j + &1:real` (LABEL_TAC "pos1") THENL
     [GEN_TAC THEN REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT] THEN ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `V = \j:num. {x:A | x IN topspace top /\
                   f x IN real_interval(inv(&j + &1),&j + &1)}` THEN
    SUBGOAL_THEN `!j. open_in top ((V:num->A->bool) j)` (LABEL_TAC "Vo") THENL
     [ASM_SMT_TAC[OPEN_IN_CONTINUOUS_MAP_PREIMAGE; REAL_OPEN_IN;
        REAL_OPEN_REAL_INTERVAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. (V:num->A->bool) j IN measure_sets m` (LABEL_TAC "Vm")
      THENL
     [ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x:A. x IN topspace top ==> ?j. x IN (V:num->A->bool) j`
    (LABEL_TAC "Vcov") THENL
     [X_GEN_TAC `x:A` THEN DISCH_TAC THEN EXPAND_TAC "V" THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      SUBGOAL_THEN `&0 < (f:A->real) x` ASSUME_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC `(f:A->real) x` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n1:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPEC `(f:A->real) x` REAL_ARCH_LT) THEN
      DISCH_THEN(X_CHOOSE_TAC `n2:num`) THEN
      EXISTS_TAC `n1 + n2:num` THEN CONJ_TAC THENL
       [TRANS_TAC REAL_LET_TRANS `inv(&n1:real)` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
        REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
        ASM_ARITH_TAC;
        ASM_SMT_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j a. a IN measure_sets m /\ a SUBSET (V:num->A->bool) j /\
            a IN measure_finite (density_measure (m:A measure_space) f) ==> a
              IN measure_finite m`
    (LABEL_TAC "fin1") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `measure_real_integrable (restrict_measure m a) (f:A->real)`
      MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[measure_real_integrable] THEN
      DISCH_THEN(MP_TAC o SPEC `inv(&j + &1:real)` o CONJUNCT1 o CONJUNCT2)
          THEN
      USE_THEN "pos1" (fun th -> REWRITE_TAC[REAL_LT_INV_EQ; th]) THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM] THEN
      SUBGOAL_THEN `{x:A | x IN a /\ inv(&j + &1) < abs((f:A->real) x)} = a`
      SUBST1_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      UNDISCH_TAC `(a:A->bool) SUBSET V(j:num)` THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[SUBSET; EXTENSION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      USE_THEN "pos1" (ASSUME_TAC o MATCH_MP REAL_LT_INV o SPEC `j:num`) THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j a. a IN measure_finite m /\ a SUBSET (V:num->A->bool) j
            ==> a IN measure_finite (density_measure (m:A measure_space) f) /\
                measure_value (density_measure (m:A measure_space) f) a <= (&j
                  + &1) * measure_value m a`
    (LABEL_TAC "fin2") THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN `(a:A->bool) IN measure_sets m` ASSUME_TAC THENL
       [ASM_SMT_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
      SUBGOAL_THEN `!x:A. x IN a ==> &0 < (f:A->real) x /\ f x < &j + &1`
          ASSUME_TAC
        THENL
       [UNDISCH_TAC `(a:A->bool) SUBSET V(j:num)` THEN EXPAND_TAC "V" THEN
        ASM_SIMP_TAC[SUBSET; IN_ELIM_THM; IN_REAL_INTERVAL];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`restrict_measure m (a:A->bool)`; `(&j + &1):real`]
        MEASURE_REAL_INTEGRAL_CONST) THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; SUBSET_REFL] THEN
      STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      MP_TAC(ISPECL [`restrict_measure m (a:A->bool)`; `f:A->real`;
        `\x:A. &j + &1`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
      ASM_SIMP_TAC[RESTRICT_MEASURE; IN_ELIM_THM; REAL_LT_IMP_LE] THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. ?w. open_in top w /\ s INTER (V:num->A->bool) j SUBSET w /\
              w IN measure_finite m /\
              measure_value m w < measure_value m (s INTER V j) +
                                  e / &4 * inv(&2) pow j * inv(&j + &1)`
    MP_TAC THENL
     [ASM_SMT_TAC[MEASURE_SETS_INTER; INTER_SUBSET; MEASURE_FINITE_SUBSET;
        radon_measure; REAL_LT_MUL; REAL_LT_INV_EQ; REAL_POW_LT];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `oo:num->A->bool` (LABEL_TAC "oo")) THEN
    SUBGOAL_THEN
     `!j. (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s INTER V j))
       IN measure_finite (density_measure (m:A measure_space) f) /\
          measure_value (density_measure (m:A measure_space) f)
            (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s INTER V
              j)) <= e / &4 * inv(&2) pow j`
    (LABEL_TAC "dj") THENL
     [X_GEN_TAC `j:num` THEN
      USE_THEN "oo" (STRIP_ASSUME_TAC o SPEC `j:num`) THEN
      SUBGOAL_THEN `s INTER (V:num->A->bool) j IN measure_sets m` ASSUME_TAC
      THENL [ASM_SIMP_TAC[MEASURE_SETS_INTER]; ALL_TAC] THEN
      SUBGOAL_THEN `(oo:num->A->bool) j INTER V j IN measure_finite m`
      ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
        ASM_SMT_TAC[INTER_SUBSET; MEASURE_SETS_INTER; MEASURE_FINITE_IMP_SETS];
        ALL_TAC] THEN
      SUBGOAL_THEN `(((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s
        INTER V j)) IN measure_finite m` ASSUME_TAC THENL
       [MATCH_MP_TAC MEASURE_FINITE_SUBSET THEN
        EXISTS_TAC `(oo:num->A->bool) j INTER V j` THEN
        ASM_SIMP_TAC[SUBSET_DIFF; MEASURE_SETS_DIFF; MEASURE_FINITE_IMP_SETS];
        ALL_TAC] THEN
      SUBGOAL_THEN `(((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s
        INTER V j)) SUBSET V(j:num)` ASSUME_TAC
      THENL [SET_TAC[]; ALL_TAC] THEN
      USE_THEN "fin2" (MP_TAC o SPECL [`j:num`; `(((oo:num->A->bool) j INTER
        (V:num->A->bool) j) DIFF (s INTER V j))`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      TRANS_TAC REAL_LE_TRANS `(&j + &1) * measure_value m (((oo:num->A->bool)
        j INTER (V:num->A->bool) j) DIFF (s INTER V j))` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`m:A measure_space`; `s INTER (V:num->A->bool) j`;
        `(oo:num->A->bool) j INTER V j`] MEASURE_VALUE_DIFF_SUBSET) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      MP_TAC(ISPECL [`m:A measure_space`; `(oo:num->A->bool) j INTER V j`;
        `(oo:num->A->bool) j`] MEASURE_VALUE_MONO) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS; INTER_SUBSET]; ALL_TAC] THEN
      USE_THEN "pos1" (ASSUME_TAC o SPEC `j:num`) THEN
      SUBGOAL_THEN `(&j + &1) * e / &4 * inv(&2) pow j * inv(&j + &1) =
                    e / &4 * inv(&2) pow j`
      (fun th -> REWRITE_TAC[GSYM th]) THENL
       [UNDISCH_TAC `&0 < &j + &1:real` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `real_summable (from 0) (\j. measure_value (density_measure
      (m:A measure_space) f) (((oo:num->A->bool) j INTER (V:num->A->bool) j)
        DIFF (s INTER V j)))`
    (LABEL_TAC "summ") THENL
     [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC `\j:num. e / &4 * inv(&2) pow j` THEN CONJ_TAC THENL
       [REWRITE_TAC[real_summable] THEN
        EXISTS_TAC `e / &4 * (inv(&2) pow 0 / (&1 - inv(&2)))` THEN
        MATCH_MP_TAC REAL_SERIES_LMUL THEN MATCH_MP_TAC REAL_SUMS_GP THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        EXISTS_TAC `0` THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        REWRITE_TAC[] THEN
        USE_THEN "dj" (STRIP_ASSUME_TAC o SPEC `j:num`) THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) /\ x <= y ==> abs x <= y`) THEN
        ASM_REWRITE_TAC[MEASURE_VALUE_POS]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`density_measure (m:A measure_space) f`;
      `\j:num. (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s INTER V
        j))`; `real_infsum (from 0) (\j. measure_value (density_measure (m:A
          measure_space) f) (((oo:num->A->bool) j INTER (V:num->A->bool) j)
            DIFF (s INTER V j)))`]
      MEASURE_VALUE_COUNTABLE_SUBADDITIVE) THEN
    REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_SUMS_INFSUM];
      STRIP_TAC] THEN
    SUBGOAL_THEN
     `real_infsum (from 0) (\j. measure_value (density_measure (m:A
       measure_space) f) (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF
         (s INTER V j))) <= e / &2`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SERIES_LE THEN
      MAP_EVERY EXISTS_TAC [`\j. measure_value (density_measure (m:A
        measure_space) f) (((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF
          (s INTER V j))`;
        `\j:num. e / &4 * inv(&2) pow j`; `from 0`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[REAL_SUMS_INFSUM];
        SUBGOAL_THEN `e / &2 = e / &4 * (inv(&2) pow 0 / (&1 - inv(&2)))`
        SUBST1_TAC THENL
         [CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_SERIES_LMUL THEN MATCH_MP_TAC REAL_SUMS_GP THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        REWRITE_TAC[] THEN ASM_SMT_TAC[]];
      ALL_TAC] THEN
    EXISTS_TAC `UNIONS {(oo:num->A->bool) j INTER V j | j IN (:num)}` THEN
    SUBGOAL_THEN
     `open_in top (UNIONS {(oo:num->A->bool) j INTER V j | j IN (:num)})`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[OPEN_IN_UNIONS; FORALL_IN_GSPEC; OPEN_IN_INTER];
      ALL_TAC] THEN
    SUBGOAL_THEN `(s:A->bool) SUBSET topspace top` ASSUME_TAC THENL
     [ASM_SMT_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(s:A->bool) SUBSET UNIONS {(oo:num->A->bool) j INTER V j | j IN (:num)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_INTER] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      USE_THEN "Vcov" (MP_TAC o SPEC `x:A`) THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "oo" (MP_TAC o SPEC `j:num`) THEN
      ASM SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `UNIONS {(oo:num->A->bool) j INTER V j | j IN (:num)} SUBSET
      s UNION UNIONS {(((oo:num->A->bool) j INTER (V:num->A->bool) j) DIFF (s
        INTER V j)) | j IN (:num)}`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM; IN_UNIV; IN_UNION;
                  IN_INTER; IN_DIFF] THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `UNIONS {(oo:num->A->bool) j INTER V j | j IN (:num)} IN
      measure_sets (density_measure (m:A measure_space) f)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[OPEN_IMP_BOREL_IN];
      ALL_TAC] THEN
    SUBGOAL_THEN `s UNION UNIONS {(((oo:num->A->bool) j INTER (V:num->A->bool)
      j) DIFF (s INTER V j)) | j IN (:num)} IN measure_finite (density_measure
        (m:A measure_space) f)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC MEASURE_FINITE_UNION THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[MEASURE_FINITE_SUBSET];
      ALL_TAC] THEN
    TRANS_TAC REAL_LET_TRANS `measure_value (density_measure (m:A
      measure_space) f) (s UNION UNIONS {(((oo:num->A->bool) j INTER
      (V:num->A->bool) j) DIFF (s INTER V j)) | j IN (:num)})` THEN
    ASM_SMT_TAC[MEASURE_VALUE_MONO; MEASURE_VALUE_SUBADDITIVE]]);;

(* ------------------------------------------------------------------------- *)
(* General: scaling a measure by c > 0 keeps measurability and integrability *)
(* and multiplies real integrals by c.                                       *)
(* ------------------------------------------------------------------------- *)

let MEASURE_SCALE_MEASURABLE_INTEGRAL =
    prove
     (`!(m:A measure_space) (c:real).
          &0 < c
          ==> (!g:A->real^1.
                 measure_measurable (measure_scale c m) g <=>
                 measure_measurable m g) /\
              (!f:A->real.
                 (measure_real_integrable (measure_scale c m) f <=>
                  measure_real_integrable m f) /\
                 measure_real_integral (measure_scale c m) f =
                 c * measure_real_integral m f)`,
      MATCH_ACCEPT_TAC
       HAAR_QUOTIENT_DENSITY_INTEGRAL_MUL_RIGHT_SCALE_SCALE_INT);;

(* ------------------------------------------------------------------------- *)
(* General: if f pushes m forward to c m and g o f = c g on an invariant     *)
(* measurable set e, the integrals of g times the indicators of {x IN e | f  *)
(* x IN t} and of t agree for t SUBSET e.                                    *)
(* ------------------------------------------------------------------------- *)

let PUSHFORWARD_SCALE_INDICATOR_INTEGRAL_INVARIANT = prove
 (`!(m:B measure_space) (f:B->B) (h:B->B) (e:B->bool) (g:B->real) (c:real).
     pushforward_measure f (measure_carrier m) m = measure_scale c m /\
     &0 < c /\
     (!x. x IN measure_carrier m
          ==> f x IN measure_carrier m /\ h x IN measure_carrier m /\
              f(h x) = x /\ h(f x) = x) /\
     e IN measure_sets m /\
     (!x. x IN e ==> f x IN e /\ h x IN e) /\
     (!x. x IN e ==> &0 < g x /\ g(f x) = c * g x)
     ==> !t. t SUBSET e
             ==> ({x | x IN e /\ f x IN t} IN measure_sets m <=>
                  t IN measure_sets m) /\
                 (measure_real_integrable m
                   (\x. if x IN {x | x IN e /\ f x IN t} then g x else &0) <=>
                  measure_real_integrable m
                    (\x. if x IN t then g x else &0)) /\
                 measure_real_integral m
                   (\x. if x IN {x | x IN e /\ f x IN t} then g x else &0) =
                 measure_real_integral m (\x. if x IN t then g x else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `t:B->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(e:B->bool) SUBSET measure_carrier m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_SETS_SUBSET_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `{x | x IN measure_carrier m /\ (f:B->B) x IN t} =
    {x | x IN e /\ f x IN t}` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN measure_sets m <=>
        s SUBSET measure_carrier m /\
        {x | x IN measure_carrier m /\ (f:B->B) x IN s} IN measure_sets m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[PUSHFORWARD_MEASURE; MEASURE_SCALE_COMPONENTS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:B->bool`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(t:B->bool) SUBSET measure_carrier m`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o SYM) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k:B->real.
      (measure_real_integrable m (\x. c * k x) <=>
       measure_real_integrable m k) /\
      measure_real_integral m (\x. c * k x) = c * measure_real_integral m k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    ASM_CASES_TAC `measure_real_integrable m (k:B->real)` THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN
    SUBGOAL_THEN `~measure_real_integrable m (\x. c * (k:B->real) x)`
    ASSUME_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `inv c:real` o
        MATCH_MP MEASURE_REAL_INTEGRAL_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
                   REAL_MUL_LID; ETA_AX];
      ASM_REWRITE_TAC[measure_real_integral; REAL_MUL_RZERO]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B->B`; `measure_carrier(m:B measure_space)`;
                 `m:B measure_space`;
                 `\x:B. if x IN t then (g:B->real) x else &0`]
    MEASURE_REAL_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_SCALE_MEASURABLE_INTEGRAL] THEN
  MP_TAC(ISPECL [`m:B measure_space`;
                 `(\x:B. if x IN t then (g:B->real) x else &0) o (f:B->B)`;
                 `\x:B. c * (if x IN {x | x IN e /\ (f:B->B) x IN t}
                             then (g:B->real) x else &0)`]
    MEASURE_REAL_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[o_THM; IN_ELIM_THM] THEN
    ASM_CASES_TAC `(f:B->B) x IN t` THEN ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
    SUBGOAL_THEN `(x:B) IN e` (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_MESON_TAC[SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_EQ_MUL_LCANCEL]);;

(* ------------------------------------------------------------------------- *)
(* General: under the same hypotheses with g > 0 measurable on e, the        *)
(* density measure of m restricted to e with density g is invariant under f. *)
(* ------------------------------------------------------------------------- *)

let PUSHFORWARD_DENSITY_RESTRICT_INVARIANT = prove
 (`!(m:B measure_space) (f:B->B) (h:B->B) (e:B->bool) (g:B->real) (c:real).
  pushforward_measure f (measure_carrier m) m = measure_scale c m /\ &0 < c /\
  (!x. x IN measure_carrier m
       ==> f x IN measure_carrier m /\ h x IN measure_carrier m /\
           f(h x) = x /\ h(f x) = x) /\
  e IN measure_sets m /\
  (!x. x IN e ==> f x IN e /\ h x IN e) /\
  (!x. x IN e ==> &0 < g x /\ g(f x) = c * g x) /\
  measure_measurable (restrict_measure m e) (lift o g)
  ==> pushforward_measure f e (density_measure (restrict_measure m e) g) =
      density_measure (restrict_measure m e) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL PUSHFORWARD_SCALE_INDICATOR_INTEGRAL_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. s IN measure_sets m /\ s SUBSET e
        ==> (measure_real_integrable
              (restrict_measure (restrict_measure m e) s) (g:B->real) <=>
             measure_real_integrable m (\x. if x IN s then g x else &0)) /\
            measure_real_integral
              (restrict_measure (restrict_measure m e) s) g =
            measure_real_integral m (\x. if x IN s then g x else &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:B->bool` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT; RESTRICT_MEASURE;
      IN_ELIM_THM] THEN
    ASM_SMT_TAC[FUN_EQ_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:B measure_space`; `e:B->bool`] RESTRICT_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`restrict_measure m (e:B->bool)`; `g:B->real`]
    DENSITY_MEASURE_POS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`f:B->B`; `e:B->bool`;
                 `density_measure (restrict_measure m e) (g:B->real)`]
    PUSHFORWARD_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SMT_TAC[]; STRIP_TAC] THEN
  MATCH_MP_TAC MEASURE_SPACE_EQ THEN ASM_REWRITE_TAC[FUN_EQ_THM;
    IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let HAAR_MEASURE_INFINITE_IDELE_DENSITY_HOMEO = prove
 (`!(r:A ring) top a.
        topological_ring r top /\ ring_unit r a
        ==> homeomorphic_map (top,top) (ring_mul r a)`,
  MATCH_ACCEPT_TAC TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP);;

(* ------------------------------------------------------------------------- *)
(* The setting of the density dz / |z|: for an additive Haar measure mi on   *)
(* the infinite adeles, the units are measurable, mi restricted to them is   *)
(* a Radon measure for the idele topology, and z |-> inv(|z|) is continuous  *)
(* and measurable there.                                                     *)
(* ------------------------------------------------------------------------- *)

let INFINITE_IDELE_DENSITY_RADON_MEASURABLE = prove
 (`!(k:A ring) (mi:((A->complex)->complex)measure_space).
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi
     ==> {z | ring_unit (infinite_adele_ring k) z} IN measure_sets mi /\
         radon_measure (infinite_idele_topology k)
           (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z}) /\
         continuous_map (infinite_idele_topology k,euclideanreal)
           (\z. inv(infinite_idele_norm k z)) /\
         measure_measurable
           (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
           (lift o (\z. inv(infinite_idele_norm k z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `U = {z:(A->complex)->complex | ring_unit
      (infinite_adele_ring k) z}` THEN
  ABBREV_TAC `h = \z:(A->complex)->complex. inv(infinite_idele_norm k z)`
      THEN
  SUBGOAL_THEN `(U:((A->complex)->complex)->bool) IN measure_sets mi`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[radon_measure; OPEN_IMP_BOREL_IN; OPEN_IN_INFINITE_IDELES;
      haar_measure];
      ALL_TAC] THEN
  SUBGOAL_THEN `radon_measure (infinite_idele_topology k)
                 (restrict_measure mi (U:((A->complex)->complex)->bool))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[infinite_idele_topology; RADON_MEASURE_RESTRICT_OPEN_IN;
      OPEN_IN_INFINITE_IDELES; haar_measure];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `continuous_map (infinite_idele_topology k,euclideanreal)
      (h:((A->complex)->complex)->real) /\
    (!z. z IN topspace (infinite_idele_topology k) ==> &0 < h z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY;
                                   IN_ELIM_THM] THEN
    UNDISCH_TAC `number_field (k:A ring)` THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_INV;
      CONTINUOUS_MAP_INFINITE_IDELE_NORM; ETA_AX;
      TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM; INFINITE_IDELE_NORM_POS;
      REAL_LT_IMP_NZ; REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_measurable
      (restrict_measure mi (U:((A->complex)->complex)->bool)) (lift o h)`
  ASSUME_TAC THENL
   [REWRITE_TAC[measure_measurable] THEN
    SUBGOAL_THEN
     `measure_carrier
        (restrict_measure mi (U:((A->complex)->complex)->bool)) =
      topspace (infinite_idele_topology k)`
    SUBST1_TAC THENL [ASM_SMT_TAC[radon_measure];
      ALL_TAC] THEN
    X_GEN_TAC `w:real^1->bool` THEN DISCH_TAC THEN
    UNDISCH_TAC `radon_measure (infinite_idele_topology k)
                 (restrict_measure mi (U:((A->complex)->complex)->bool))`
                THEN
    REWRITE_TAC[radon_measure] THEN
    ASM_SMT_TAC[OPEN_IMP_BOREL_IN; OPEN_IN_CONTINUOUS_MAP_PREIMAGE; OPEN_IN;
      CONTINUOUS_MAP_EQ_LIFT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let HAAR_MEASURE_INFINITE_IDELE_DENSITY_INVL = prove
 (`!(k:A ring) (mi:((A->complex)->complex)measure_space).
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     {z | ring_unit (infinite_adele_ring k) z} IN measure_sets mi /\
     measure_measurable
       (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
       (lift o (\z. inv(infinite_idele_norm k z)))
     ==> left_invariant_measure (unit_group(infinite_adele_ring k))
           (density_measure
             (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
             (\z. inv(infinite_idele_norm k z)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier(restrict_measure mi
      {z:(A->complex)->complex | ring_unit (infinite_adele_ring k) z}) =
    {z:(A->complex)->complex | ring_unit (infinite_adele_ring k) z}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RESTRICT_MEASURE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:(A->complex)->complex.
      ring_unit (infinite_adele_ring k) z
      ==> &0 < inv(infinite_idele_norm k z)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV_EQ; INFINITE_IDELE_NORM_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier(density_measure
      (restrict_measure mi
        {z:(A->complex)->complex | ring_unit (infinite_adele_ring k) z})
      (\z. inv(infinite_idele_norm k z))) =
    {z:(A->complex)->complex | ring_unit (infinite_adele_ring k) z}`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[DENSITY_MEASURE_POS; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (mi:((A->complex)->complex)measure_space) =
    ring_carrier (infinite_adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure; topological_group;
                  RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[left_invariant_measure; UNIT_GROUP; IN_ELIM_THM] THEN
  X_GEN_TAC `a:(A->complex)->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(a:(A->complex)->complex) IN ring_carrier (infinite_adele_ring k) /\
    ring_inv (infinite_adele_ring k) a IN
    ring_carrier (infinite_adele_ring k) /\
    ring_mul (infinite_adele_ring k) (ring_inv (infinite_adele_ring k) a) a =
    ring_1 (infinite_adele_ring k) /\
    ring_mul (infinite_adele_ring k) a (ring_inv (infinite_adele_ring k) a) =
    ring_1 (infinite_adele_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit; RING_INV; RING_MUL_LINV; RING_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:(A->complex)->complex.
      x IN ring_carrier (infinite_adele_ring k)
      ==> ring_mul (infinite_adele_ring k) a
           (ring_mul (infinite_adele_ring k)
             (ring_inv (infinite_adele_ring k) a) x) = x /\
          ring_mul (infinite_adele_ring k)
           (ring_inv (infinite_adele_ring k) a)
           (ring_mul (infinite_adele_ring k) a x) = x`
  ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_MUL_LID]; ALL_TAC] THEN
  MATCH_MP_TAC PUSHFORWARD_DENSITY_RESTRICT_INVARIANT THEN
  MAP_EVERY EXISTS_TAC
   [`ring_mul (infinite_adele_ring k)
      (ring_inv (infinite_adele_ring k) (a:(A->complex)->complex))`;
    `inv(infinite_idele_norm k (a:(A->complex)->complex))`] THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`ring_additive_group(infinite_adele_ring (k:A ring))`;
      `infinite_adele_topology (k:A ring)`;
      `mi:((A->complex)->complex)measure_space`;
      `ring_mul (infinite_adele_ring k) (a:(A->complex)->complex)`;
      `ring_mul (infinite_adele_ring k)
        (ring_inv (infinite_adele_ring k) (a:(A->complex)->complex))`]
      HAAR_MEASURE_PUSHFORWARD_AUTOMORPHISM_SCALE) THEN
    ASM_SIMP_TAC[RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM;
      HAAR_MEASURE_INFINITE_IDELE_DENSITY_HOMEO; RING_UNIT_INV;
                 RING_ADDITIVE_GROUP;
                 TOPOLOGICAL_RING_INFINITE_ADELE_RING;
                 SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                 HAAR_MODULUS_INFINITE_ADELE_MUL];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[RING_MUL];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[IN_ELIM_THM; RING_UNIT_MUL; RING_UNIT_INV];
    ASM_SMT_TAC[INFINITE_IDELE_NORM_MUL; REAL_INV_MUL];
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helper: an additive Haar measure mi on the infinite adeles gives the      *)
(* Haar measure dz / |z| on the infinite ideles: the density measure of mi   *)
(* restricted to the units with density inv(infinite_idele_norm k z).        *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_INFINITE_IDELE_DENSITY =
  prove
   (`!(k:A ring) (mi:((A->complex)->complex)measure_space).
       number_field k /\
       haar_measure (ring_additive_group(infinite_adele_ring k))
                    (infinite_adele_topology k) mi
       ==> haar_measure (unit_group(infinite_adele_ring k))
             (infinite_idele_topology k)
             (density_measure
               (restrict_measure mi {z | ring_unit (infinite_adele_ring k) z})
               (\z. inv(infinite_idele_norm k z)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL INFINITE_IDELE_DENSITY_RADON_MEASURABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!z. z IN topspace (infinite_idele_topology k)
          ==> &0 < inv(infinite_idele_norm (k:A ring) z)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM;
                   REAL_LT_INV_EQ; INFINITE_IDELE_NORM_POS];
      ALL_TAC] THEN
    ABBREV_TAC `U = {z:(A->complex)->complex |
                     ring_unit (infinite_adele_ring k) z}` THEN
    ABBREV_TAC `h = \z:(A->complex)->complex. inv(infinite_idele_norm k z)`
        THEN
    SUBGOAL_THEN
     `!z. z IN topspace (infinite_idele_topology k)
          ==> &0 < (h:((A->complex)->complex)->real) z`
    ASSUME_TAC THENL [EXPAND_TAC "h" THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `open_in (infinite_adele_topology k)
                   (U:((A->complex)->complex)->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "U" THEN ASM_SIMP_TAC[OPEN_IN_INFINITE_IDELES]; ALL_TAC] THEN
    ASM_SIMP_TAC[haar_measure; TOPOLOGICAL_GROUP_INFINITE_IDELES;
      LOCALLY_COMPACT_SPACE_INFINITE_IDELE_TOPOLOGY;
      HAUSDORFF_SPACE_INFINITE_IDELE_TOPOLOGY;
      RADON_MEASURE_DENSITY_CONTINUOUS_POS;
      SECOND_COUNTABLE_INFINITE_IDELE_TOPOLOGY; UNIT_GROUP] THEN CONJ_TAC THENL
     [UNDISCH_TAC `{z:(A->complex)->complex |
                    ring_unit (infinite_adele_ring k) z} = U` THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      UNDISCH_TAC `(\z:(A->complex)->complex.
                      inv(infinite_idele_norm k z)) = h` THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      MATCH_MP_TAC HAAR_MEASURE_INFINITE_IDELE_DENSITY_INVL THEN
        ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`restrict_measure mi (U:((A->complex)->complex)->bool)`;
        `h:((A->complex)->complex)->real`;
        `U:((A->complex)->complex)->bool`] MEASURE_NULL_DENSITY_POS) THEN
      ANTS_TAC THENL
       [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[MEASURE_NULL_RESTRICT; SUBSET_REFL] THEN
      MATCH_MP_TAC HAAR_MEASURE_OPEN_POS THEN
      MAP_EVERY EXISTS_TAC
       [`ring_additive_group(infinite_adele_ring (k:A ring))`;
        `infinite_adele_topology (k:A ring)`] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "U" THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `ring_1 (infinite_adele_ring (k:A ring))` THEN
      REWRITE_TAC[TOPSPACE_INFINITE_IDELE_TOPOLOGY; IN_ELIM_THM;
                  RING_UNIT_1]]);;
