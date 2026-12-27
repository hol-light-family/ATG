(* ========================================================================= *)
(* Lemmas for the Euler factorization of integrals over the ideles of a      *)
(* number field k (Langlands-Tunnell): the congruence unit ideles and        *)
(* multiplicative functions of the ideles.                                   *)
(*                                                                           *)
(* The congruence unit ideles of an integral finite idele d are the unit     *)
(* ideles (units at every finite prime) whose finite part is 1 modulo d.     *)
(* They are an open subgroup of finite index n(d) of the unit ideles         *)
(* (compactness of the integral finite unit ideles), and a function of the   *)
(* infinite part has n(d) times the integral over them as its integral for   *)
(* the s-part measure of the empty set                                       *)
(* (S_PART_MEASURE_EMPTY_INTEGRAL_CONGRUENCE). A multiplicative function chi *)
(* of the ideles that is 1 on the unit ideles outside s with trivial s-part  *)
(* is, at an idele u with nonnegative valuations outside s, chi of the       *)
(* s-part of u times the product over the primes P outside s of              *)
(* chi(uniformizer at P)^(v_P(u)) (IDELE_MULTIPLICATIVE_FACTORIZATION;       *)
(* RSZT_MULT_FACTOR for functions that are 1 on the congruence unit ideles   *)
(* with infinite part 1). RSZT_FAMILY_HYPS gives the two hypotheses on the   *)
(* functions of the valuation of S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT  *)
(* (FLT/cbd_rs_euler.ml).                                                    *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is restored  *)
(* at the end; type_invention_error is on for the text.                      *)
(*                                                                           *)
(* PART 1 (up to INTEGRAL_FINITE_ADELE_CONGRUENCE_LOCAL_GLOBAL) holds the    *)
(* general lemmas, in library form and without prefix; PART 2 the lemmas     *)
(* with the prefix RSZT_ (one more general lemma is there:                   *)
(* S_PART_MEASURE_EMPTY_INTEGRAL_CONGRUENCE, after the lemmas on the         *)
(* congruence unit ideles that it uses).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 50 of the 122 theorems of this file are kept. *)

let cbd_rs_torusintegrals_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/idelefundomain.ml";;
type_invention_error := false;;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/ideles.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/automorphic.ml";;
needs "Algebra/linear_groups.ml";;
needs "FLT/adele_ring.ml";;
needs "ANT/regulator.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/cauchy.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/measureintegral.ml";;
needs "Library/rstc.ml";;
needs "Library/grouptheory.ml";;
needs "Library/isum.ml";;
needs "Library/iter.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Algebra/matrix_modules.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/finite_fields.ml";;
needs "FLT/haarmeasure.ml";;
needs "Library/galois.ml";;
needs "Algebra/field_modules.ml";;
needs "FLT/fundomain.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/prime_split.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/adelicfourier.ml";;
needs "FLT/idele_content.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/adelichaar.ml";;
needs "ANT/places.ml";;
needs "Library/ring_det.ml";;
needs "FLT/adelicpoisson.ml";;
needs "FLT/archsplitmatch.ml";;
needs "Algebra/cup_products.ml";;
needs "Algebra/linear_algebra.ml";;
needs "ANT/ring_of_integers.ml";;
needs "FLT/adeles_topology.ml";;
needs "FLT/haarquotient.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_defs.ml";;
type_invention_error := false;;

type_invention_error := false;;

type_invention_error := false;;

type_invention_error := false;;
needs "FLT/cuspunfold.ml";;
type_invention_error := false;;
needs "FLT/ideleclass_haar.ml";;
type_invention_error := false;;
needs "FLT/measureproduct.ml";;
type_invention_error := false;;
needs "Multivariate/lpspaces.ml";;
type_invention_error := false;;
needs "FLT/idelespart3.ml";;
type_invention_error := false;;
needs "Multivariate/zeta.ml";;
type_invention_error := false;;

type_invention_error := false;;
needs "Modular/hecke_mean_square.ml";;
type_invention_error := false;;
needs "ANT/frobenius_density.ml";;
type_invention_error := false;;

type_invention_error := false;;
needs "FLT/thetawhittaker.ml";;
type_invention_error := false;;
needs "FLT/mf_newform_level.ml";;
type_invention_error := false;;

type_invention_error := false;;

type_invention_error := false;;
needs "FLT/adeliclevelhecke.ml";;
type_invention_error := false;;
needs "FLT/heckecharartin.ml";;
type_invention_error := false;;
needs "FLT/cbd_defs.ml";;
type_invention_error := false;;
needs "Multivariate/family_sums.ml";;
(* CBDRSP_S_PART_MEASURE_INTEGRAL_PART.                                      *)
type_invention_error := false;;
needs "FLT/cbd_rs_euler.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_whittaker.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_unramified.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_localseries.ml";;
type_invention_error := false;;
needs "Multivariate/euler_factors.ml";;
type_invention_error := false;;
needs "FLT/cbd_rs_eisenstein.ml";;
type_invention_error := true;;

let cbd_rs_torusintegrals_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* ========================================================================= *)
(* PART 1. General lemmas (measure spaces, Haar measure, finite adeles,      *)
(* ideles, Euler products), in standard form.                                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A nonzero complex multiple is integrable iff the function is.             *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_COMPLEX_LMUL_EQ = prove
 (`!(m:A measure_space) (f:A->complex) a.
        ~(a = Cx(&0))
        ==> (measure_integrable m (\x. a * f x) <=> measure_integrable m f)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. a * (f:A->complex) x`;
                   `inv(a:complex)`] MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    UNDISCH_TAC `~(a = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a left translate a c of a measurable set c, for a       *)
(* function that is invariant under the translation on c.                    *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_INDICATOR = prove
 (`!(G:A group) (m:A measure_space) (c:A->bool) (f:A->complex) a.
        left_invariant_measure G m /\ c IN measure_sets m /\
        c SUBSET group_carrier G /\ a IN group_carrier G /\
        (!x. x IN c ==> f(group_mul G a x) = f x)
        ==> {x | x IN group_carrier G /\
                 group_mul G (group_inv G a) x IN c} IN measure_sets m /\
            (measure_integrable m
               (\x. if x IN group_carrier G /\
                       group_mul G (group_inv G a) x IN c
                    then f x else Cx(&0)) <=>
             measure_integrable m (\x. if x IN c then f x else Cx(&0))) /\
            measure_integral m
               (\x. if x IN group_carrier G /\
                       group_mul G (group_inv G a) x IN c
                    then f x else Cx(&0)) =
            measure_integral m (\x. if x IN c then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `e = {x:A | x IN group_carrier G /\
               group_mul G (group_inv G a) x IN c}` THEN
  SUBGOAL_THEN `(e:A->bool) IN measure_sets m` ASSUME_TAC THENL
   [SUBGOAL_THEN `e = left_coset G (a:A) c` SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_LEFT_COSET; LEFT_COSET];
      ASM_SMT_TAC[LEFT_INVARIANT_MEASURE_TRANSLATE]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:A. x IN group_carrier G /\ group_mul G (group_inv G a) x IN c <=>
          x IN e`
   (fun th -> REWRITE_TAC[th])
  THENL [EXPAND_TAC "e" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; GSYM MEASURE_INTEGRAL_RESTRICT] THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `e:A->bool`;
                 `c:A->bool`; `f:A->complex`]
    LEFT_INVARIANT_RESTRICT_INTEGRAL_TRANSLATE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    EXPAND_TAC "e" THEN ASM_SMT_TAC[GROUP_MUL; GROUP_INV;
      GROUP_MUL_ASSOC; GROUP_MUL_LINV; GROUP_MUL_LID];
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (SUBST1_TAC o SYM))] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_ON THEN
  ASM_SIMP_TAC[RESTRICT_MEASURE]);;

(* An integrable function cut off to a measurable set.                       *)

let MEASURE_INTEGRABLE_ON_MEASURABLE_SET = prove
 (`!(m:A measure_space) (e:A->bool) (f:A->complex).
        e IN measure_sets m /\ measure_integrable m f
        ==> measure_integrable m (\x. if x IN e then f x else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
  ASM_SMT_TAC[MEASURE_INTEGRAL_RESTRICT;
    MEASURE_INTEGRABLE_RESTRICT_MEASURE_OF_INTEGRABLE]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a set u that is the disjoint union of n left translates *)
(* r i c (i < n) of a measurable set c, for a function that is invariant     *)
(* under these translations on c: n times the integral over c.               *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_FINITE_TRANSLATES = prove
 (`!(G:A group) (m:A measure_space) (c:A->bool) (u:A->bool) (f:A->complex)
    (r:num->A) n.
        left_invariant_measure G m /\ c IN measure_sets m /\
        c SUBSET u /\ u SUBSET group_carrier G /\
        (!i. i < n ==> r i IN group_carrier G) /\
        (!x. x IN u
             ==> ?i. i < n /\ group_mul G (group_inv G (r i)) x IN c) /\
        (!x i j. x IN group_carrier G /\ i < n /\ j < n /\
                 group_mul G (group_inv G (r i)) x IN c /\
                 group_mul G (group_inv G (r j)) x IN c
                 ==> i = j) /\
        (!x i. x IN group_carrier G /\ i < n /\
               group_mul G (group_inv G (r i)) x IN c
               ==> x IN u) /\
        (!x i. x IN c /\ i < n ==> f(group_mul G (r i) x) = f x)
        ==> (measure_integrable m (\x. if x IN u then f x else Cx(&0)) <=>
             measure_integrable m (\x. if x IN c then f x else Cx(&0))) /\
            measure_integral m (\x. if x IN u then f x else Cx(&0)) =
            Cx(&n) *
            measure_integral m (\x. if x IN c then f x else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ex")
       (CONJUNCTS_THEN2 (LABEL_TAC "un") (CONJUNCTS_THEN2 (LABEL_TAC "in")
         (LABEL_TAC "inv"))))))))) THEN
  SUBGOAL_THEN `(c:A->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT
   `(q ==> p /\ e) /\ (p ==> q) /\ (~p /\ ~q ==> e) ==> (p <=> q) /\ e`) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\x:A. if x IN u then (f:A->complex) x else Cx(&0)`;
      `\x:A. vsum {i:num | i < n}
               (\i. if x IN group_carrier G /\
                       group_mul G (group_inv G (r i)) x IN c
                    then (f:A->complex) x else Cx(&0))`]
      MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN
      ASM_CASES_TAC `(x:A) IN u` THEN ASM_REWRITE_TAC[] THENL
       [USE_THEN "ex" (MP_TAC o SPEC `x:A`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
        TRANS_TAC EQ_TRANS `vsum {i:num | i < n} (\i. if i = i0 then
          (f:A->complex) x else vec 0)` THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC[VSUM_DELTA; IN_ELIM_THM];
          ASM_SMT_TAC[VSUM_EQ]];
        ASM_SMT_TAC[VSUM_EQ_0]];
      DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)] THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `\(i:num) (x:A). if x IN group_carrier G /\
                          group_mul G (group_inv G (r i)) x IN c
                       then (f:A->complex) x else Cx(&0)`;
      `{i:num | i < n}`] MEASURE_INTEGRAL_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_INDICATOR];
      DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) SUBST1_TAC)] THEN
    TRANS_TAC EQ_TRANS `vsum {i:num | i < n} (\i. measure_integral m (\x:A. if
      x IN c then (f:A->complex) x else Cx(&0)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN
      ASM_SIMP_TAC[IN_ELIM_THM;
                   LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_INDICATOR];
      SIMP_TAC[VSUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; COMPLEX_CMUL]];
    DISCH_THEN(MP_TAC o SPEC `c:A->bool` o MATCH_MP
     (REWRITE_RULE[IMP_CONJ_ALT] MEASURE_INTEGRABLE_ON_MEASURABLE_SET)) THEN
    ASM_SMT_TAC[FUN_EQ_THM];
    SIMP_TAC[measure_integral; COMPLEX_VEC_0; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Finite adeles: 1 + y has valuation 0 at a prime where y has positive      *)
(* valuation; so has 1 + d z for integral z where d has positive valuation.  *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_VALUATION_ONE_ADD = prove
 (`!(r:A ring) P (y:finite_adele).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        y IN ring_carrier(finite_adele_ring r) /\
        &0 < finite_adele_valuation r P y
        ==> finite_adele_valuation r P
              (ring_add (finite_adele_ring r)
                 (ring_1(finite_adele_ring r)) y) = &0`,
  ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; field_of_fractions;
    ADELICGL2_FINITE_ADELE_EVAL; finite_adele_valuation;
    FINITE_ADELE_RING_EVAL; DEDEKIND_VALUATION_ADD_STRICT; RING_1;
    FIELD_NONTRIVIAL; DEDEKIND_VALUATION_1]);;

let FINITE_ADELE_VALUATION_ONE_ADD_MUL = prove
 (`!(r:A ring) P d (z:finite_adele).
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        ring_unit (finite_adele_ring r) d /\
        &0 < finite_adele_valuation r P d /\
        z IN integral_finite_adeles r
        ==> finite_adele_valuation r P
              (ring_add (finite_adele_ring r) (ring_1(finite_adele_ring r))
                 (ring_mul (finite_adele_ring r) d z)) = &0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ASM_CASES_TAC
   `(z:finite_adele) P = ring_0(fraction_ring(adic_completion_ring r P))`
  THENL
   [ASM_SMT_TAC[FINITE_ADELE_VALUATION_EQ_COMPONENT; FINITE_ADELE_RING_EVAL;
     RING_MUL_RZERO; RING_ADD_RZERO; FINITE_ADELE_VALUATION_1;
     INTEGRAL_FINITE_ADELES_SUBRING; subring_of];
    ASM_SMT_TAC[FINITE_ADELE_VALUATION_ONE_ADD; RING_MUL;
      FINITE_ADELE_VALUATION_MUL; FINITE_IDELE_COMPONENT_NONZERO;
      FINITE_ADELE_VALUATION_INTEGRAL_NONNEG; INTEGRAL_FINITE_ADELES_SUBRING;
        subring_of]]);;

(* ------------------------------------------------------------------------- *)
(* The congruence units have finite index in the integral finite unit        *)
(* ideles (an open subgroup of a compact group): representatives w i, i < n, *)
(* of the cosets, each finite idele lying in at most one coset.              *)
(* ------------------------------------------------------------------------- *)

let RING_UNIT_QUOTIENT_CANCEL = prove
 (`!r (a:A) b v vi.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        v IN ring_carrier r /\ vi IN ring_carrier r /\
        ring_mul r v vi = ring_1 r
        ==> ring_mul r (ring_mul r a v) (ring_mul r b vi) = ring_mul r a b`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let INTEGRAL_FINITE_UNIT_CONGRUENCE_COSETS = prove
 (`!(r:A ring) d.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P))) /\
        ring_unit (finite_adele_ring (r:A ring)) d /\ d IN
            (integral_finite_adeles (r:A ring))
        ==> ?n (w:num->finite_adele).
              0 < n /\
              (!i. i < n ==> w i IN {w:finite_adele | ring_unit
                  (subring_generated (finite_adele_ring
                  (r:A ring)) (integral_finite_adeles (r:A ring))) w}) /\
              (!v. v IN {w:finite_adele |
                  ring_unit (subring_generated (finite_adele_ring (r:A ring))
                  (integral_finite_adeles (r:A ring))) w}
                   ==> ?i. i < n /\
                           ring_mul (finite_adele_ring (r:A ring)) (ring_inv
                            (finite_adele_ring (r:A ring)) (w i)) v IN
                           {w:finite_adele |
                            ring_unit (subring_generated (finite_adele_ring
                            (r:A ring)) (integral_finite_adeles (r:A ring))) w
                            /\ ?z. z IN (integral_finite_adeles (r:A ring)) /\
                            w = ring_add (finite_adele_ring (r:A ring)) (ring_1
                            (finite_adele_ring (r:A ring))) (ring_mul
                            (finite_adele_ring (r:A ring)) (d) z)}) /\
              (!i j. i < n /\ j < n /\
                     ring_mul (finite_adele_ring (r:A ring)) (ring_inv
                         (finite_adele_ring (r:A ring)) (w i)) (w j) IN
                     {w:finite_adele |
                         ring_unit (subring_generated (finite_adele_ring (r:A
                         ring)) (integral_finite_adeles (r:A ring))) w /\ ?z. z
                         IN (integral_finite_adeles (r:A ring)) /\ w = ring_add
                         (finite_adele_ring (r:A ring)) (ring_1
                         (finite_adele_ring (r:A ring))) (ring_mul
                         (finite_adele_ring (r:A ring)) (d) z)}
                     ==> i = j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL INTEGRAL_FINITE_UNIT_CONGRUENCE_SUBGROUP) THEN
  MP_TAC(SPEC_ALL OPEN_IN_INTEGRAL_FINITE_UNIT_CONGRUENCE) THEN
  MP_TAC(SPEC_ALL COMPACT_IN_INTEGRAL_FINITE_IDELES) THEN
  MP_TAC(ISPECL [`r:A ring`; `{}:(A->bool)->bool`]
    FINITE_UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
  ASM_SIMP_TAC[FINITE_UNIT_IDELES_OUTSIDE_EMPTY] THEN
  ABBREV_TAC
   `iu = {w | ring_unit (subring_generated (finite_adele_ring (r:A ring))
                (integral_finite_adeles r)) w}` THEN
  ABBREV_TAC
   `cu = {w | ring_unit (subring_generated (finite_adele_ring (r:A ring))
                (integral_finite_adeles r)) w /\
              ?z. z IN integral_finite_adeles r /\
                  w = ring_add (finite_adele_ring r)
                       (ring_1 (finite_adele_ring r))
                       (ring_mul (finite_adele_ring r) d z)}` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(cu:finite_adele->bool) SUBSET iu` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["cu"; "iu"] THEN SIMP_TAC[SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`subgroup_generated (unit_group (finite_adele_ring (r:A ring))) iu`;
    `cu:finite_adele->bool`] LEFT_COSET_REPRESENTATIVES) THEN
  ASM_SIMP_TAC[SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC COMPACT_TOPOLOGICAL_GROUP_FINITE_LEFT_COSETS THEN
    EXISTS_TAC `subtopology (finite_idele_topology (r:A ring)) iu` THEN
    ASM_SMT_TAC[TOPOLOGICAL_GROUP_SUBGROUP; TOPOLOGICAL_GROUP_FINITE_IDELES;
      SUBGROUP_OF_SUBGROUP_GENERATED_SUBGROUP_EQ; COMPACT_SPACE_SUBTOPOLOGY;
      OPEN_IN_SUBTOPOLOGY];
    ALL_TAC] THEN
  ASM_SMT_TAC[CARRIER_SUBGROUP_GENERATED_SUBGROUP; SUBGROUP_GENERATED;
    UNIT_GROUP]);;

let INTEGRAL_FINITE_UNIT_CONGRUENCE_REPRESENTATIVES = prove
 (`!(r:A ring) d.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P))) /\
        ring_unit (finite_adele_ring (r:A ring)) d /\ d IN
            (integral_finite_adeles (r:A ring))
        ==> ?n (w:num->finite_adele).
              0 < n /\
              (!i. i < n ==> ring_unit (subring_generated (finite_adele_ring
                  (r:A ring)) (integral_finite_adeles (r:A ring))) (w i)) /\
              (!v. ring_unit (subring_generated (finite_adele_ring (r:A ring))
                  (integral_finite_adeles (r:A ring))) v
                   ==> ?i. i < n /\
                           ring_mul (finite_adele_ring (r:A ring)) (ring_inv
                            (finite_adele_ring (r:A ring)) (w i)) v IN
                           {w:finite_adele |
                            ring_unit (subring_generated (finite_adele_ring
                            (r:A ring)) (integral_finite_adeles (r:A ring))) w
                            /\ ?z. z IN (integral_finite_adeles (r:A ring)) /\
                            w = ring_add (finite_adele_ring (r:A ring)) (ring_1
                            (finite_adele_ring (r:A ring))) (ring_mul
                            (finite_adele_ring (r:A ring)) (d) z)}) /\
              (!v i j. ring_unit (finite_adele_ring (r:A ring)) v /\ i < n /\ j
                  < n /\
                       ring_mul (finite_adele_ring (r:A ring)) (ring_inv
                           (finite_adele_ring (r:A ring)) (w i)) v IN
                       {w:finite_adele |
                           ring_unit (subring_generated (finite_adele_ring (r:A
                           ring)) (integral_finite_adeles (r:A ring))) w /\ ?z.
                           z IN (integral_finite_adeles (r:A ring)) /\ w =
                           ring_add (finite_adele_ring (r:A ring)) (ring_1
                           (finite_adele_ring (r:A ring))) (ring_mul
                           (finite_adele_ring (r:A ring)) (d) z)} /\
                       ring_mul (finite_adele_ring (r:A ring)) (ring_inv
                           (finite_adele_ring (r:A ring)) (w j)) v IN
                       {w:finite_adele |
                           ring_unit (subring_generated (finite_adele_ring (r:A
                           ring)) (integral_finite_adeles (r:A ring))) w /\ ?z.
                           z IN (integral_finite_adeles (r:A ring)) /\ w =
                           ring_add (finite_adele_ring (r:A ring)) (ring_1
                           (finite_adele_ring (r:A ring))) (ring_mul
                           (finite_adele_ring (r:A ring)) (d) z)}
                       ==> i = j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_FINITE_UNIT_CONGRUENCE_COSETS) THEN
  REWRITE_TAC[SET_RULE `x IN {w:B | ring_unit r w} <=> ring_unit r x`] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring (r:A ring)) (ring_inv (finite_adele_ring (r:A
       ring)) ((w:num->finite_adele) i)) (w
       j) =
    ring_mul (finite_adele_ring (r:A ring)) (ring_mul (finite_adele_ring (r:A
        ring)) (ring_inv (finite_adele_ring (r:A ring)) (w i)) v)
      (ring_inv (finite_adele_ring (r:A ring)) (ring_mul (finite_adele_ring
          (r:A ring)) (ring_inv (finite_adele_ring (r:A ring)) (w j)) v))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_INV_MUL; RING_INV; RING_UNIT_IN_CARRIER; RING_INV_INV;
     RING_UNIT_QUOTIENT_CANCEL; RING_MUL_RINV;
       RING_UNIT_INTEGRAL_FINITE_ADELES_ALT];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP INTEGRAL_FINITE_UNIT_CONGRUENCE_SUBGROUP o
    last o CONJUNCTS) THEN
  ASM_SIMP_TAC[subgroup_of; UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Ideles: the unit ideles outside the empty set. (The integral for the      *)
(* s-part measure of a complex function is                                   *)
(* CBDRSP_S_PART_MEASURE_INTEGRAL_PART of FLT/cbd_rs_euler.ml.)              *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_EMPTY = prove
 (`!(k:A ring) u.
        number_field k
        ==> (u IN unit_ideles_outside k {} <=>
             ring_unit (adele_ring k) u /\ ring_unit (subring_generated
                 (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers k))) (SND u))`,
  ASM_SIMP_TAC[unit_ideles_outside; IN_ELIM_THM;
    FINITE_UNIT_IDELES_OUTSIDE_EMPTY; DEDEKIND_RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* Three small general lemmas (ideles, finite adeles, measure spaces).       *)
(* ------------------------------------------------------------------------- *)

(* The part of an idele at the empty set of primes.                          *)

let IDELE_PART_AT_EMPTY = prove
 (`!(k:A ring) (x:adele).
        idele_part_at k {} x = (FST
            x,(ring_1(finite_adele_ring(ring_of_integers k))))`,
  REWRITE_TAC[idele_part_at; FINITE_ADELE_RING; NOT_IN_EMPTY]);;

(* A finite adele with nonnegative valuations is integral.                   *)

let INTEGRAL_FINITE_ADELES_NONNEG_VALUATION = prove
 (`!(r:A ring) (x:finite_adele).
        dedekind_domain r /\ x IN ring_carrier (finite_adele_ring (r:A ring))
            /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> x P = ring_0 (fraction_ring(adic_completion_ring (r:A ring)
                 P)) \/ &0 <= finite_adele_valuation r P x)
        ==> x IN (integral_finite_adeles (r:A ring))`,
  ASM_SMT_TAC[ADELICGL2_FINITE_ADELE_CARTESIAN; integral_finite_adeles;
    IN_CARTESIAN_PRODUCT; FINITE_ADELE_VALUATION_INTEGRAL]);;

(* ------------------------------------------------------------------------- *)
(* A unit idele outside s is its s-part times a unit idele outside s with    *)
(* trivial s-part; dividing an idele by a uniformizer idele lowers one       *)
(* valuation by 1.                                                           *)
(* ------------------------------------------------------------------------- *)

let IDELE_PART_AT_SPLIT = prove
 (`!(k:A ring) (s:(A->bool)->bool)
     (u:adele).
        number_field k /\ u IN unit_ideles_outside k s
        ==> ?w. w IN unit_ideles_outside k s /\
                idele_part_at k s w = ring_1(adele_ring k) /\
                ring_mul (adele_ring k) w (idele_part_at k s u) = u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UNIT_IDELES_OUTSIDE_IMP_UNIT) THEN
  ABBREV_TAC `p = idele_part_at (k:A ring) s u` THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) p` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDELE_PART_AT_UNIT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. prime_ideal (ring_of_integers (k:A ring)) q /\ ~(q = {ring_0 k}) /\
        ~(q IN s)
        ==> SND(p:adele) q =
            ring_1(fraction_ring(adic_completion_ring
              (ring_of_integers k) q))`
  ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN
    SIMP_TAC[idele_part_at; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN `p IN unit_ideles_outside (k:A ring) s` ASSUME_TAC THENL
   [MATCH_MP_TAC UNIT_IDELES_OUTSIDE_TRIVIAL_OFF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `idele_part_at (k:A ring) s p = p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IDELE_PART_AT_EQ_SELF; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `s:(A->bool)->bool`]
    UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
  ASM_REWRITE_TAC[subgroup_of; CONJUNCT2 UNIT_GROUP] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring (k:A ring))
      (ring_mul (adele_ring k) u (ring_inv (adele_ring k) p)) /\
    ring_mul (adele_ring k) u (ring_inv (adele_ring k) p) IN
    unit_ideles_outside k s /\
    ring_mul (adele_ring k)
      (ring_mul (adele_ring k) u (ring_inv (adele_ring k) p)) p = u`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_ASSOC;
     RING_UNIT_IN_CARRIER; RING_MUL_LINV; RING_MUL_RID];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_mul (adele_ring (k:A ring)) u (ring_inv (adele_ring k) p)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_MUL_RCANCEL THEN
  MAP_EVERY EXISTS_TAC [`adele_ring (k:A ring)`; `p:adele`] THEN
  ASM_SMT_TAC[RING_1; RING_UNIT_IN_CARRIER; IDELE_PART_AT_UNIT;
    RING_UNIT_IMP_REGULAR; RING_MUL_LID; IDELE_PART_AT_MUL]);;

let IDELE_UNIFORMIZER_DIV = prove
 (`!(k:A ring) P (u:adele).
        number_field k /\ prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ ring_unit (adele_ring k) u
        ==> ring_unit (adele_ring k) (ring_mul (adele_ring k) ((ring_inv
            (adele_ring k) ((uniformizer_idele k P)))) (u)) /\
            (ring_mul (adele_ring k) ((uniformizer_idele k P)) ((ring_mul
                (adele_ring k) ((ring_inv (adele_ring k) ((uniformizer_idele k
                P)))) (u)))) = u /\
            (!Q. prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
                 ==> finite_adele_valuation (ring_of_integers k) Q
                     (SND((ring_mul (adele_ring k) ((ring_inv (adele_ring k)
                     ((uniformizer_idele k P)))) (u)))) =
                     finite_adele_valuation (ring_of_integers k) Q (SND(u)) -
                         (if Q = P then &1 else &0))`,
  ASM_SMT_TAC[UNIFORMIZER_IDELE_VALUATION; RING_UNIT_MUL; RING_UNIT_INV;
    RING_MUL_RINV_CANCEL; RING_UNIT_IN_CARRIER;
    IDELE_FINITE_VALUATION_MUL_INV]);;

(* ------------------------------------------------------------------------- *)
(* A multiplicative function chi of the ideles that is 1 on the unit ideles  *)
(* outside s with trivial s-part is, at an idele u with nonnegative          *)
(* valuations outside s, chi of the s-part of u times the product over the   *)
(* primes P outside s of chi(uniformizer at P)^(v_P(u)).                     *)
(* First the case of a unit idele outside s, then one more prime (induction  *)
(* on its valuation), then finitely many primes.                             *)
(* ------------------------------------------------------------------------- *)

let IDELE_MULTIPLICATIVE_FACTORIZATION_BASE = prove
 (`!(k:A ring) (s:(A->bool)->bool)
     (chi:adele->complex) u.
        number_field k /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit
            (adele_ring k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi
            y) /\
        (!w. w IN unit_ideles_outside k s /\
             idele_part_at k s w = ring_1(adele_ring k)
             ==> chi w = Cx(&1)) /\
        u IN unit_ideles_outside k s
        ==> chi u = chi(idele_part_at k s u)`,
  ASM_SMT_TAC[IDELE_PART_AT_SPLIT; COMPLEX_MUL_LID; IDELE_PART_AT_UNIT;
    UNIT_IDELES_OUTSIDE_IMP_UNIT]);;

let IDELE_MULTIPLICATIVE_FACTORIZATION_STEP = prove
 (`!(k:A ring) (s:(A->bool)->bool)
     (chi:adele->complex) t P0.
        number_field k /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit
            (adele_ring k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi
            y) /\ FINITE t /\
        (!P. P IN t ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\
        prime_ideal (ring_of_integers k) P0 /\ ~(P0 = {ring_0 k}) /\ ~(P0 IN s)
            /\ ~(P0 IN t) /\
        (!u. ring_unit (adele_ring k) (u) /\ (!P. prime_ideal (ring_of_integers
            k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s) ==> &0 <=
            finite_adele_valuation (ring_of_integers k) P (SND(u))) /\ (!P.
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            s) /\ ~(P IN (t)) ==> finite_adele_valuation (ring_of_integers k) P
            (SND(u)) = &0) ==> chi (u) = chi(idele_part_at k s (u)) * cproduct
            (t) (\P. chi(uniformizer_idele k P) pow
            num_of_int(finite_adele_valuation (ring_of_integers k) P
            (SND(u)))))
        ==> !n u. (ring_unit (adele_ring k) (u) /\ (!P. prime_ideal
            (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN s) ==> &0 <=
            finite_adele_valuation (ring_of_integers k) P (SND(u))) /\ (!P.
            prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            s) /\ ~(P IN (P0 INSERT t)) ==> finite_adele_valuation
            (ring_of_integers k) P (SND(u)) = &0)) /\ finite_adele_valuation
            (ring_of_integers k) P0 (SND(u)) = &n
                  ==> chi (u) = chi(idele_part_at k s (u)) * cproduct (P0
                      INSERT t) (\P. chi(uniformizer_idele k P) pow
                      num_of_int(finite_adele_valuation (ring_of_integers k) P
                      (SND(u))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mult")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "tp")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `P0:A->bool`] UNIFORMIZER_IDELE_UNIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
  INDUCT_TAC THENL
   [ASM_SMT_TAC[NUM_OF_INT_OF_NUM; complex_pow; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "ihn") THEN
  X_GEN_TAC `u:adele` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nn")
     (LABEL_TAC "zo"))) (LABEL_TAC "un")) THEN
  MP_TAC(INST [`P0:A->bool`,`P:A->bool`] (SPEC_ALL IDELE_UNIFORMIZER_DIV)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `v = ring_mul (adele_ring (k:A ring))
         (ring_inv (adele_ring k) (uniformizer_idele k P0)) u` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "uv")
   (LABEL_TAC "vv"))) THEN
  SUBGOAL_THEN
   `finite_adele_valuation (ring_of_integers (k:A ring)) P0
     (SND(v:adele)) = &n /\
    !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P = P0)
        ==> finite_adele_valuation (ring_of_integers k) P (SND v) =
            finite_adele_valuation (ring_of_integers k) P
             (SND(u:adele))`
  (CONJUNCTS_THEN2 (LABEL_TAC "vn") (LABEL_TAC "vo")) THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "ihn" (MP_TAC o SPEC `v:adele`) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(LABEL_TAC "iv")] THEN
  SUBGOAL_THEN
   `(chi u:complex) = chi(uniformizer_idele (k:A ring) P0) * chi v`
  SUBST1_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `idele_part_at (k:A ring) s u = idele_part_at k s v`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IDELE_PART_AT_UNIFORMIZER_MUL; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  USE_THEN "iv" SUBST1_TAC THEN
  REWRITE_TAC[NUM_OF_INT_OF_NUM; complex_pow] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `(cu:complex) = cv ==> p * a * x * cv = a * (p * x) * cu`) THEN
  ASM_SMT_TAC[CPRODUCT_EQ]);;

let IDELE_MULTIPLICATIVE_FACTORIZATION_FINITE = prove
 (`!(k:A ring) (s:(A->bool)->bool)
     (chi:adele->complex).
        number_field k /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit
            (adele_ring k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi
            y) /\
        (!w. w IN unit_ideles_outside k s /\
             idele_part_at k s w = ring_1(adele_ring k)
             ==> chi w = Cx(&1))
        ==> !t. FINITE t
                ==> (!P. P IN t ==> (prime_ideal (ring_of_integers k) P /\ ~(P
                    = {ring_0 k})) /\ ~(P IN s))
                    ==> !u. ring_unit (adele_ring k) (u) /\ (!P. prime_ideal
                        (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
                        s) ==> &0 <= finite_adele_valuation (ring_of_integers
                        k) P (SND(u))) /\ (!P. prime_ideal (ring_of_integers k)
                        P /\ ~(P = {ring_0 k}) /\ ~(P IN s) /\ ~(P IN (t)) ==>
                        finite_adele_valuation (ring_of_integers k) P (SND(u))
                        = &0) ==> chi (u) = chi(idele_part_at k s (u)) *
                        cproduct (t) (\P. chi(uniformizer_idele k P) pow
                        num_of_int(finite_adele_valuation (ring_of_integers k)
                        P (SND(u))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CPRODUCT_CLAUSES; COMPLEX_MUL_RID;
     IDELE_MULTIPLICATIVE_FACTORIZATION_BASE; UNIT_IDELES_OUTSIDE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P0:A->bool`; `t:(A->bool)->bool`] THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "iht") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "tp")) THEN
  REMOVE_THEN "iht" MP_TAC THEN
  ANTS_TAC THENL [USE_THEN "tp" ACCEPT_TAC; DISCH_THEN(LABEL_TAC "ih")] THEN
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "nn") (LABEL_TAC "zo"))) THEN
  USE_THEN "nn" (MP_TAC o SPEC `P0:A->bool`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[GSYM INT_OF_NUM_EXISTS]] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (LABEL_TAC "un")) THEN
  MP_TAC(SPEC_ALL IDELE_MULTIPLICATIVE_FACTORIZATION_STEP) THEN
  ASM_SMT_TAC[]);;

let IDELE_MULTIPLICATIVE_FACTORIZATION = prove
 (`!(k:A ring) (s:(A->bool)->bool)
     (chi:adele->complex) u.
        number_field k /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit
            (adele_ring k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi
            y) /\
        (!w. w IN unit_ideles_outside k s /\
             idele_part_at k s w = ring_1(adele_ring k)
             ==> chi w = Cx(&1)) /\
        ring_unit (adele_ring k) u /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            s) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(u)))
        ==> chi u =
            chi(idele_part_at k s u) *
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
                k}) /\ ~(P IN s) /\ ~(finite_adele_valuation (ring_of_integers
                k) P (SND(u)) = &0)}
              (\P. chi(uniformizer_idele k P) pow
                  num_of_int(finite_adele_valuation (ring_of_integers k) P
                  (SND(u))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP; RIGHT_IMP_FORALL_THM]
    IDELE_MULTIPLICATIVE_FACTORIZATION_FINITE) THEN
  ASM_SIMP_TAC[CBDRSP_UNIT_IDELES_OUTSIDE_SUPPORT; IN_ELIM_THM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The partial Euler products of the Dedekind zeta function at real x > 1    *)
(* are bounded (by Re zeta_k(x)).                                            *)
(* ------------------------------------------------------------------------- *)

let NUMBER_FIELD_EULER_PRODUCT_PARTIAL_BOUND = prove
 (`!(k:A ring) x.
        number_field k /\ &1 < x
        ==> ?b. !u. FINITE u /\ (!q. q IN u ==> prime_ideal (ring_of_integers
            k) q /\ ~(q = {ring_0 k}))
                    ==> product u
                          (\q. inv(&1 - inv(&(ideal_norm (ring_of_integers k)
                            q) rpow x))) <= b`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `Re(dedekind_zeta (k:A ring) (Cx x))` THEN ASM_SIMP_TAC
   [ARTIN_ABELIAN_LSERIES_SUMMABLE_NONZERO_EULER_PRODUCT_B2A_ZETA_PARTIAL_PRODUCT_LE]);;

(* ------------------------------------------------------------------------- *)
(* The local-global rule for the coset 1 + d OHAT: a finite adele w that is  *)
(* 1 + d z at the primes of sb (z integral) and integral at the other        *)
(* primes, where d is a unit, lies in 1 + d OHAT.                            *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_FINITE_ADELE_CONGRUENCE_LOCAL_GLOBAL = prove
 (`!(r:A ring) (sb:(A->bool)->bool)
     (d:finite_adele)
     (z:finite_adele)
     (w:finite_adele).
        dedekind_domain r /\ ring_unit (finite_adele_ring (r:A ring)) d /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r}) /\ ~(P IN sb)
             ==> finite_adele_valuation r P d = &0) /\
        z IN (integral_finite_adeles (r:A ring)) /\ w IN ring_carrier
            (finite_adele_ring (r:A ring)) /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r}) /\ P IN sb
             ==> w P = (ring_add (finite_adele_ring (r:A ring)) (ring_1
                 (finite_adele_ring (r:A ring)))
                          (ring_mul (finite_adele_ring (r:A ring)) d z)) P) /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r}) /\ ~(P IN sb)
             ==> w P IN (IMAGE (ring_fractionate (adic_completion_ring (r:A
                 ring) P) {a | ring_regular (adic_completion_ring r P) a})
                 (ring_carrier(adic_completion_ring r P))))
        ==> ?z'. z' IN (integral_finite_adeles (r:A ring)) /\
                 w = ring_add (finite_adele_ring (r:A ring)) (ring_1
                     (finite_adele_ring (r:A ring))) (ring_mul
                     (finite_adele_ring (r:A ring)) d z')`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dv") (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ws")
       (LABEL_TAC "wo"))))))) THEN
  SUBGOAL_THEN
   `d IN ring_carrier (finite_adele_ring (r:A ring)) /\
    ring_inv (finite_adele_ring r) d IN ring_carrier (finite_adele_ring r) /\
    ring_mul (finite_adele_ring r) (ring_inv (finite_adele_ring r) d)
     (ring_sub (finite_adele_ring r) w (ring_1 (finite_adele_ring r))) IN
    ring_carrier (finite_adele_ring r)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_INV; RING_MUL; RING_SUB;
                 RING_1];
    ALL_TAC] THEN
  ABBREV_TAC
   `z' = RESTRICTION {P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})}
          (\P. if P IN sb
               then (z:finite_adele) P
               else ring_mul (finite_adele_ring r)
                     (ring_inv (finite_adele_ring r) d)
                     (ring_sub (finite_adele_ring r) w
                       (ring_1 (finite_adele_ring r))) P)` THEN
  SUBGOAL_THEN `z' IN integral_finite_adeles (r:A ring)` ASSUME_TAC THENL
   [EXPAND_TAC "z'" THEN
    REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT;
                REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
    ASM_SMT_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT;
      FINITE_ADELE_RING_EVAL; FINITE_ADELE_RING_SUB_EVAL; IN_SUBRING_MUL;
      SUBRING_ADIC_COMPLETION_INTEGERS; FINITE_ADELE_VALUATION_INTEGRAL;
      FINITE_ADELE_VALUATION_INV; IN_SUBRING_SUB; IN_SUBRING_1];
    ALL_TAC] THEN
  EXISTS_TAC `z':finite_adele` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `z' IN ring_carrier (finite_adele_ring (r:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of];
    ALL_TAC] THEN
  MATCH_MP_TAC CARTESIAN_PRODUCT_EQ_MEMBERS THEN
  MAP_EVERY EXISTS_TAC
   [`{P | prime_ideal (r:A ring) P /\ ~(P = {ring_0 r})}`; `\P:A->bool.
       ring_carrier (fraction_ring(adic_completion_ring (r:A ring) P))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ADELICGL2_FINITE_ADELE_CARTESIAN THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ADELICGL2_FINITE_ADELE_CARTESIAN; RING_ADD; RING_MUL; RING_1];
    ALL_TAC] THEN
  X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING_EVAL] THEN EXPAND_TAC "z'" THEN
  ASM_REWRITE_TAC[RESTRICTION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[FINITE_ADELE_RING_EVAL; RING_CONGRUENCE_ONE_RECOVER;
    RING_MUL_RINV]);;

(* ========================================================================= *)
(* PART 2. The lemmas with the prefix RSZT_.                                 *)
(* ========================================================================= *)

(* ========================================================================= *)
(* The congruence unit ideles: the unit ideles (units at every finite prime) *)
(* whose finite part is 1 modulo a finite idele d.                           *)
(* ========================================================================= *)

let RSZT_IN_CD = prove
 (`!(k:A ring) d u.
        number_field k
        ==> (u IN {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} <=>
             ring_unit (adele_ring k) u /\ SND u IN
                 {w:finite_adele | ring_unit
                 (subring_generated (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers k))) w /\ ?z. z IN
                 (integral_finite_adeles(ring_of_integers k)) /\ w = ring_add
                 (finite_adele_ring(ring_of_integers k))
                 (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                 (finite_adele_ring(ring_of_integers k)) (d) z)})`,
  ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_EMPTY]);;

let RSZT_CD_OPEN = prove
 (`!(k:A ring) d.
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
        ==> open_in (idele_topology k)
            {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `!t. s = t /\ open_in top t ==> open_in (top:B topology) s`) THEN
  EXISTS_TAC
   `{u | u IN topspace(idele_topology (k:A ring)) /\
         SND u IN
         {w | ring_unit
               (subring_generated (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers k))) w /\
              ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                  w = ring_add (finite_adele_ring(ring_of_integers k))
                       (ring_1(finite_adele_ring(ring_of_integers k)))
                       (ring_mul (finite_adele_ring(ring_of_integers k))
                         d z)}}` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[EXTENSION; RSZT_IN_CD; IN_ELIM_THM; TOPSPACE_IDELE_TOPOLOGY];
    ALL_TAC] THEN
  ASM_SMT_TAC[OPEN_IN_CONTINUOUS_MAP_PREIMAGE;
    OPEN_IN_INTEGRAL_FINITE_UNIT_CONGRUENCE; DEDEKIND_RING_OF_INTEGERS;
    idele_topology; CONTINUOUS_MAP_SND]);;

let RSZT_CD_MEASURABLE = prove
 (`!(k:A ring) d (mi:adele measure_space).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi
        ==> {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} IN measure_sets
            mi`,
  ASM_SMT_TAC[haar_measure; radon_measure; OPEN_IMP_BOREL_IN; RSZT_CD_OPEN]);;

(* The translate of an idele by the inverse of (1,w0) lies in the congruence *)
(* unit ideles iff its finite part divided by w0 is a congruence unit.       *)

let RSZT_CD_TRANSLATE_MEM = prove
 (`!(k:A ring) d (x:adele) (w0:finite_adele).
        number_field k /\ ring_unit (adele_ring k) x /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) w0
        ==> (ring_mul (adele_ring k)
               (ring_inv (adele_ring k) ((ring_1(infinite_adele_ring k)),w0)) x
                   IN {u:adele | u IN unit_ideles_outside k {} /\ ?z.
                   z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
                   ring_add (finite_adele_ring(ring_of_integers k))
                   (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                   (finite_adele_ring(ring_of_integers k)) (d) z)} <=>
             ring_mul (finite_adele_ring(ring_of_integers k)) (ring_inv
                 (finite_adele_ring(ring_of_integers k)) w0) (SND x) IN
                 {w:finite_adele | ring_unit
                 (subring_generated (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers k))) w /\ ?z. z IN
                 (integral_finite_adeles(ring_of_integers k)) /\ w = ring_add
                 (finite_adele_ring(ring_of_integers k))
                 (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                 (finite_adele_ring(ring_of_integers k)) (d) z)})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ring_unit (adele_ring (k:A ring)) ((ring_1(infinite_adele_ring
      k)),(w0:finite_adele))` ASSUME_TAC
  THENL
   [ASM_SIMP_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RSZT_IN_CD; RING_UNIT_MUL; RING_UNIT_INV] THEN
  ASM_SMT_TAC[ADELE_RING_FST_SND; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_INV;
    RING_INV; RING_UNIT_IN_CARRIER]);;

(* ------------------------------------------------------------------------- *)
(* Coset representatives of the congruence unit ideles in the unit ideles,   *)
(* with infinite part 1.                                                     *)
(* ------------------------------------------------------------------------- *)

let RSZT_CD_COSETS = prove
 (`!(k:A ring) d.
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ d IN (integral_finite_adeles(ring_of_integers k))
        ==> ?n (r:num->adele).
              0 < n /\
              (!i. i < n
                   ==> ring_unit (adele_ring k) (r i) /\
                       FST(r i) = (ring_1(infinite_adele_ring k)) /\
                       r i IN unit_ideles_outside k {}) /\
              (!x. x IN unit_ideles_outside k {}
                   ==> ?i. i < n /\
                           ring_mul (adele_ring k)
                             (ring_inv (adele_ring k) (r i)) x IN
                            {u:adele | u IN
                            unit_ideles_outside k {} /\ ?z. z IN
                            (integral_finite_adeles(ring_of_integers k)) /\ SND
                            u = ring_add (finite_adele_ring(ring_of_integers
                            k)) (ring_1(finite_adele_ring(ring_of_integers k)))
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                            (d) z)}) /\
              (!x i j. ring_unit (adele_ring k) x /\ i < n /\ j < n /\
                       ring_mul (adele_ring k)
                         (ring_inv (adele_ring k) (r i)) x IN
                            {u:adele | u IN
                            unit_ideles_outside k {} /\ ?z. z IN
                            (integral_finite_adeles(ring_of_integers k)) /\ SND
                            u = ring_add (finite_adele_ring(ring_of_integers
                            k)) (ring_1(finite_adele_ring(ring_of_integers k)))
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                            (d) z)} /\
                       ring_mul (adele_ring k)
                         (ring_inv (adele_ring k) (r j)) x IN
                            {u:adele | u IN
                            unit_ideles_outside k {} /\ ?z. z IN
                            (integral_finite_adeles(ring_of_integers k)) /\ SND
                            u = ring_add (finite_adele_ring(ring_of_integers
                            k)) (ring_1(finite_adele_ring(ring_of_integers k)))
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                            (d) z)}
                       ==> i = j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `d:finite_adele`]
    INTEGRAL_FINITE_UNIT_CONGRUENCE_REPRESENTATIVES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS;
                 RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `w:num->finite_adele`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "wu")
     (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un")))))) THEN
  SUBGOAL_THEN `!i. i < n ==> ring_unit (finite_adele_ring(ring_of_integers
      (k:A ring))) ((w:num->finite_adele) i)` (LABEL_TAC "wf") THENL
   [ASM_SMT_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `\i:num. ((ring_1(infinite_adele_ring (k:A
      ring))),(w:num->finite_adele) i)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1;
     UNIT_IDELES_OUTSIDE_EMPTY];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:adele` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `x:adele`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "ex" (MP_TAC o SPEC `SND(x:adele)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RSZT_CD_TRANSLATE_MEM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "un" MATCH_MP_TAC THEN EXISTS_TAC `SND(x:adele)` THEN
    ASM_SIMP_TAC[IDELE_FINITE_PART; GSYM RSZT_CD_TRANSLATE_MEM]]);;

(* ------------------------------------------------------------------------- *)
(* The comparison of the s-part measure of the empty set with the Haar       *)
(* measure on the congruence unit ideles: a function of the infinite part    *)
(* has n times the integral over the congruence unit ideles as its integral  *)
(* for the s-part measure (n = the index).                                   *)
(* ------------------------------------------------------------------------- *)

let S_PART_MEASURE_EMPTY_INTEGRAL_CONGRUENCE = prove
 (`!(k:A ring) (mi:adele measure_space) d.
        number_field k /\
        haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
        ring_unit (finite_adele_ring(ring_of_integers k)) d /\ d IN
            (integral_finite_adeles(ring_of_integers k))
        ==> ?n. 0 < n /\
                !h:adele->complex.
                  (measure_integrable (s_part_measure k {} mi) h <=>
                   measure_integrable mi
                     (\u. if u IN {u:adele | u IN
                         unit_ideles_outside k {} /\ ?z. z IN
                         (integral_finite_adeles(ring_of_integers k)) /\ SND u
                         = ring_add (finite_adele_ring(ring_of_integers k))
                         (ring_1(finite_adele_ring(ring_of_integers k)))
                         (ring_mul (finite_adele_ring(ring_of_integers k)) (d)
                         z)} then h(idele_part_at k {} u)
                          else Cx(&0))) /\
                  measure_integral (s_part_measure k {} mi) h =
                  Cx(&n) *
                  measure_integral mi
                    (\u. if u IN {u:adele | u IN
                        unit_ideles_outside k {} /\ ?z. z IN
                        (integral_finite_adeles(ring_of_integers k)) /\ SND u =
                        ring_add (finite_adele_ring(ring_of_integers k))
                        (ring_1(finite_adele_ring(ring_of_integers k)))
                        (ring_mul (finite_adele_ring(ring_of_integers k)) (d)
                        z)} then h(idele_part_at k {} u)
                         else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CBDRSP_S_PART_MEASURE_INTEGRAL_PART] THEN
  MP_TAC(SPEC_ALL RSZT_CD_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(X_CHOOSE_THEN `r:num->adele`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ru")
     (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un"))))) THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_FINITE_TRANSLATES THEN
  MAP_EVERY EXISTS_TAC
   [`unit_group(adele_ring (k:A ring))`; `r:num->adele`] THEN
  REWRITE_TAC[UNIT_GROUP;
    SET_RULE `x IN {x:B | ring_unit r x} <=> ring_unit r x`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN SIMP_TAC[];
    MATCH_MP_TAC RSZT_CD_MEASURABLE THEN ASM_REWRITE_TAC[];
    SIMP_TAC[SUBSET; IN_ELIM_THM];
    SIMP_TAC[SUBSET; unit_ideles_outside; IN_ELIM_THM];
    ASM_SIMP_TAC[];
    USE_THEN "ex" ACCEPT_TAC;
    USE_THEN "un" ACCEPT_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
      UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
    ASM_REWRITE_TAC[subgroup_of; CONJUNCT2 UNIT_GROUP] THEN
    ASM_SMT_TAC[RING_MUL_RINV_CANCEL; RING_UNIT_IN_CARRIER];
    REWRITE_TAC[IN_ELIM_THM; unit_ideles_outside] THEN
    ASM_SMT_TAC[IDELE_PART_AT_MUL; IDELE_PART_AT_EMPTY; adele_ring; PROD_RING;
      RING_MUL_LID; RING_UNIT_IN_CARRIER]]);;

(* ========================================================================= *)
(* Bounds for the local sums of Euler products.                              *)
(* ========================================================================= *)

(* Products of factors that are below a power of the Euler factor.           *)

let RSZT_EULER_POWER_BOUND = prove
 (`!(k:A ring) x m.
        number_field k /\ &1 < x
        ==> ?b. !u (h:(A->bool)->real).
                  FINITE u /\
                  (!q. q IN u
                       ==> (prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0
                           k})) /\ &0 <= h q /\
                           h q <= inv(&1 - inv(&(ideal_norm (ring_of_integers
                            k) q) rpow x)) pow m)
                  ==> product u h <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NUMBER_FIELD_EULER_PRODUCT_PARTIAL_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  EXISTS_TAC `(b0:real) pow m` THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h")) THEN
  TRANS_TAC REAL_LE_TRANS `product u (\q:A->bool. inv(&1 - inv(&(ideal_norm
    (ring_of_integers (k:A ring)) q) rpow x)) pow m)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[PRODUCT_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_POW] THEN ASM_SMT_TAC[REAL_POW_LE2; PRODUCT_POS_LE;
    NUMBER_FIELD_PRIME_NORM_RPOW_NEG; REAL_LE_INV]);;

(* The geometric series of a complex number of norm < 1, with norms.         *)

let RSZT_GEOMETRIC_LOCAL = prove
 (`!w:complex.
        norm w < &1
        ==> real_summable (from 0) (\n. norm(w pow n)) /\
            real_infsum (from 0) (\n. norm(w pow n)) = inv(&1 - norm w) /\
            ((\n. w pow n) sums inv(Cx(&1) - w)) (from 0)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_POW] THEN
  ASM_SMT_TAC[REAL_SUMS_GP; SUMS_GP; REAL_ABS_NORM; complex_pow;
    real_div; complex_div; COMPLEX_MUL_LID; REAL_SUMS_SUMMABLE;
    REAL_INFSUM_UNIQUE]);;

(* ========================================================================= *)
(* One-sided functions of the valuation:                                     *)
(* ph j = c(num_of_int j) for j >= 0 and 0 for j < 0, with c 0 = 1.          *)
(* ========================================================================= *)

let RSZT_ONE_SIDED = prove
 (`!(c:num->complex) (ph:int->complex).
        (!j:int. ph j = if &0 <= j then c(num_of_int j) else Cx(&0)) /\
        c 0 = Cx(&1) /\ real_summable (from 0) (\n. norm(c n))
        ==> ph(&0) = Cx(&1) /\
            real_summable (from 0) (\n. norm(ph(&n))) /\
            real_summable (from 1) (\n. norm(ph(--(&n)))) /\
            real_infsum (from 0) (\n. norm(ph(&n))) +
            real_infsum (from 1) (\n. norm(ph(--(&n)))) =
            real_infsum (from 0) (\n. norm(c n)) /\
            infsum (from 0) (\n. ph(&n)) + infsum (from 1) (\n. ph(--(&n))) =
            infsum (from 0) c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ph") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. (ph:int->complex)(&n) = c n` (LABEL_TAC "pos") THENL
   [ASM_SIMP_TAC[INT_POS; NUM_OF_INT_OF_NUM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. n IN from 1 ==> (ph:int->complex)(--(&n)) = Cx(&0)`
  (LABEL_TAC "neg") THENL
   [ASM_SMT_TAC[IN_FROM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. norm((ph:int->complex)(--(&n)))) real_sums &0) (from 1) /\
    ((\n. (ph:int->complex)(--(&n))) sums Cx(&0)) (from 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMS_EQ THEN EXISTS_TAC `\n:num. &0` THEN
      ASM_SMT_TAC[REAL_SERIES_0; COMPLEX_NORM_0];
      MATCH_MP_TAC SUMS_EQ THEN ASM_SMT_TAC[COMPLEX_VEC_0; SERIES_0]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_SUMS_SUMMABLE; REAL_INFSUM_UNIQUE; REAL_ADD_RID; ETA_AX;
    INFSUM_UNIQUE; COMPLEX_ADD_RID]);;

(* The s-part of an idele: unit, infinite part, components, valuations.      *)

let RSZT_PART_AT_FACTS = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (u:adele).
        number_field k /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P
            /\ ~(P = {ring_0 k})) /\ ring_unit (adele_ring k) u
        ==> ring_unit (adele_ring k) (idele_part_at k (sb) (u)) /\
            FST (idele_part_at k (sb) (u)) = FST u /\
            (!P. P IN sb ==> SND (idele_part_at k (sb) (u)) P = SND u P) /\
            (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P
                IN sb) ==> finite_adele_valuation (ring_of_integers k) P
                (SND((idele_part_at k (sb) (u)))) = &0) /\
            (idele_part_at k {} ((idele_part_at k (sb) (u)))) = (idele_part_at
                k {} (u))`,
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[IDELE_PART_AT_UNIT];
    REWRITE_TAC[idele_part_at];
    ASM_SIMP_TAC[idele_part_at; RESTRICTION; IN_ELIM_THM; RING_OF_INTEGERS];
    TRANS_TAC EQ_TRANS `finite_adele_valuation (ring_of_integers (k:A ring)) P
      (ring_1(finite_adele_ring(ring_of_integers k)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_ADELE_VALUATION_EQ_COMPONENT THEN
      ASM_SIMP_TAC[idele_part_at; RESTRICTION; FINITE_ADELE_RING];
      MATCH_MP_TAC FINITE_ADELE_VALUATION_1 THEN
      ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]];
    ASM_SIMP_TAC[IDELE_PART_AT_EMPTY; idele_part_at]]);;

(* From the congruence at the primes of sb to the congruence of the finite   *)
(* part, when the valuations outside sb are nonnegative.                     *)

let RSZT_CONG_IMP_INDICATOR = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (d:finite_adele)
     (u:adele).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P =
            {ring_0 k})) /\
        ring_unit (adele_ring k) u /\ (?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==>
            SND(u) P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) P) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(u)))
        ==> (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "sbp")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `z:finite_adele` (CONJUNCTS_THEN2 ASSUME_TAC
          (LABEL_TAC "cg"))) (LABEL_TAC "nn"))))))) THEN
  MATCH_MP_TAC INTEGRAL_FINITE_ADELE_CONGRUENCE_LOCAL_GLOBAL THEN
  ASM_SMT_TAC[DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS; IDELE_FINITE_PART;
    RING_UNIT_IN_CARRIER; FINITE_ADELE_VALUATION_INTEGRAL]);;

(* An idele with valuation 0 outside sb is a congruence unit idele iff it is *)
(* 1 modulo d at the primes of sb.                                           *)

let RSZT_CONG_CD = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (d:finite_adele)
     (u:adele).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ ring_unit (adele_ring k) u /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> finite_adele_valuation (ring_of_integers k) P (SND(u)) =
            &0)
        ==> (u IN {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} <=> (?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==>
            SND(u) P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) P))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "dp")
     (CONJUNCTS_THEN2 (LABEL_TAC "sbp") (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "uz"))))))) THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL RSZT_CONG_IMP_INDICATOR) THEN
  ASM_SMT_TAC[UNIT_IDELES_OUTSIDE; FINITE_ADELE_VALUATION_ONE_ADD_MUL;
    DEDEKIND_RING_OF_INTEGERS; RING_OF_INTEGERS]);;

let RSZT_FORALL_EQ_LEMMA = prove
 (`!(s:A->bool) (f:A->B) f'.
        (!x. x IN s ==> f x = f' x)
        ==> !h. (!x. x IN s ==> f x = h x) <=> (!x. x IN s ==> f' x = h x)`,
  MESON_TAC[]);;

(* The s-part of an idele is a congruence unit idele iff the idele is 1      *)
(* modulo d at the primes of sb; for unit ideles outside sb, iff the idele   *)
(* is a congruence unit idele.                                               *)

let RSZT_PART_CD = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (d:finite_adele)
     (u:adele).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ ring_unit (adele_ring k) u
        ==> ((idele_part_at k (sb) (u)) IN
            {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} <=> (?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ !P. P IN sb ==>
            SND(u) P = ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z) P))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RSZT_PART_AT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (LABEL_TAC "pc") (CONJUNCTS_THEN2 (LABEL_TAC "pv")
     (K ALL_TAC))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `d:finite_adele`;
                 `(idele_part_at (k:A ring) (sb)
                     (u:adele))`] RSZT_CONG_CD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "pc" (fun th ->
    REWRITE_TAC[MATCH_MP RSZT_FORALL_EQ_LEMMA th]));;

let RSZT_PART_CD_UNITS = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (d:finite_adele)
     (u:adele).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ u IN unit_ideles_outside k sb
        ==> ((idele_part_at k (sb) (u)) IN
            {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} <=> u IN
            {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)})`,
  ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_IMP_UNIT; RSZT_PART_CD; RSZT_CONG_CD;
    UNIT_IDELES_OUTSIDE]);;

(* For an idele with nonnegative valuations outside sb the finite part is    *)
(* 1 modulo d iff the s-part is a congruence unit idele; an idele whose      *)
(* finite part is 1 modulo an integral d has nonnegative valuations.         *)

let RSZT_INDICATOR_CD = prove
 (`!(k:A ring) (sb:(A->bool)->bool)
     (d:finite_adele)
     (u:adele).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ ring_unit (adele_ring k) u /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(u)))
        ==> ((?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)) <=> (idele_part_at
            k (sb) (u)) IN {u:adele | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)})`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[RSZT_PART_CD] THEN
  EQ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC RSZT_CONG_IMP_INDICATOR THEN
    EXISTS_TAC `sb:(A->bool)->bool` THEN ASM_REWRITE_TAC[]]);;

let RSZT_INDICATOR_NONNEG = prove
 (`!(k:A ring) (d:finite_adele)
     (u:adele).
        number_field k /\ d IN (integral_finite_adeles(ring_of_integers k)) /\
            ring_unit (adele_ring k) u /\
        (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z))
        ==> !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) ==> &0
            <= finite_adele_valuation (ring_of_integers k) P (SND(u))`,
  ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of;
    FINITE_ADELE_VALUATION_INTEGRAL_NONNEG; DEDEKIND_RING_OF_INTEGERS;
    RING_OF_INTEGERS; FINITE_IDELE_COMPONENT_NONZERO; IDELE_FINITE_PART]);;

(* ========================================================================= *)
(* Facts on the congruence unit ideles: the infinite part, the idele norm.   *)
(* ========================================================================= *)

let RSZT_CD_FACTS = prove
 (`!(k:A ring) (d:finite_adele)
     (u:adele).
        number_field k /\ u IN {u:adele | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> ring_unit (adele_ring k) u /\
            u IN unit_ideles_outside k {} /\
            SND u IN (integral_finite_adeles(ring_of_integers k)) /\ ring_unit
                (finite_adele_ring(ring_of_integers k)) (SND u) /\
            ring_inv (finite_adele_ring(ring_of_integers k)) (SND u) IN
                (integral_finite_adeles(ring_of_integers k)) /\
            ring_unit (subring_generated (finite_adele_ring(ring_of_integers
                k)) (integral_finite_adeles(ring_of_integers k))) (SND u) /\
            (?z. z IN (integral_finite_adeles(ring_of_integers k)) /\ SND(u) =
                ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d) z))`,
  ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_EMPTY;
    RING_UNIT_INTEGRAL_FINITE_ADELES_ALT]);;

let RSZT_ONE_IN_CD = prove
 (`!(k:A ring) (d:finite_adele).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
        ==> (ring_1(adele_ring k)) IN
            {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST
            (ring_1(adele_ring k)) = (ring_1(infinite_adele_ring k))`,
  ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_SUBGROUP; subgroup_of;
    UNIT_GROUP; ADELE_RING_FST_SND; RING_MUL_RZERO; RING_ADD_RZERO; RING_1;
    RING_UNIT_IN_CARRIER; IN_SUBRING_0; INTEGRAL_FINITE_ADELES_SUBRING]);;

(* A congruence unit idele is its infinite part times a congruence unit      *)
(* idele with infinite part 1.                                               *)

let RSZT_CD_SPLIT = prove
 (`!(k:A ring) (d:finite_adele)
     (t:adele).
        number_field k /\ t IN {u:adele | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> ring_unit (adele_ring k) (idele_part_at k {} (t)) /\
            ((ring_1(infinite_adele_ring k)),SND t) IN
                {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
                (integral_finite_adeles(ring_of_integers k)) /\ SND u =
                ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
                (finite_adele_ring(ring_of_integers k)) (d) z)} /\
            ring_mul (adele_ring k) (idele_part_at k {} (t))
                ((ring_1(infinite_adele_ring k)),SND t) = t`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cd")) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:finite_adele`; `t:adele`] RSZT_CD_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
   (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "z"))))))) THEN
  MP_TAC(ISPECL [`k:A ring`; `t:adele`] IDELE_FINITE_PART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC IDELE_PART_AT_UNIT THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_EMPTY; adele_ring;
      RING_UNIT_PROD_RING; RING_UNIT_1];
    ASM_SIMP_TAC[IDELE_PART_AT_EMPTY; adele_ring; PROD_RING; RING_MUL_RID;
      RING_MUL_LID; RING_UNIT_IN_CARRIER]]);;

(* The idele norm of a congruence unit idele with infinite part 1 is 1; the  *)
(* idele norm of a congruence unit idele is that of its infinite part.       *)

let RSZT_CD_NORM = prove
 (`!(k:A ring) (d:finite_adele)
     (u:adele).
        number_field k /\ u IN {u:adele | u IN unit_ideles_outside k {} /\ ?z.
            z IN (integral_finite_adeles(ring_of_integers k)) /\ SND u =
            ring_add (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST u =
            (ring_1(infinite_adele_ring k))
        ==> idele_norm k u = &1`,
  ASM_SMT_TAC[IDELE_NORM_INTEGRAL_UNITS; RSZT_CD_FACTS]);;

(* Facts about a Hecke character: it does not vanish on the ideles, it is    *)
(* multiplicative there, and it is continuous.                               *)

let RSZT_HECKE_FACTS = prove
 (`!(k:A ring) (chi:(adele->complex)).
        hecke_character k chi
        ==> (!x. ring_unit (adele_ring k) x ==> ~(chi x = Cx(&0))) /\
            (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring k) y
                   ==> chi(ring_mul (adele_ring k) x y) = chi x * chi y) /\
            continuous_map (idele_topology k,euclidean) chi`,
  ASM_SIMP_TAC[HECKE_CHARACTER; UNIT_GROUP; IN_ELIM_THM]);;

(* A unit idele outside sb whose part at sb is 1 is a congruence unit idele  *)
(* with infinite part 1.                                                     *)

let RSZT_TRIVIAL_PART_CD = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (d:finite_adele)
     (w:adele).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ w IN unit_ideles_outside k sb /\ (idele_part_at k (sb) (w))
            = (ring_1(adele_ring k))
        ==> w IN {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k))`,
  ASM_SMT_TAC[RSZT_PART_CD_UNITS; RSZT_ONE_IN_CD; idele_part_at]);;

(* ========================================================================= *)
(* Transfer between the measures: a function of the infinite part, cut off   *)
(* to the congruence unit ideles, for the s-part measure of sb and for the   *)
(* Haar measure, against the function for the s-part measure of {}.          *)
(* ========================================================================= *)

let RSZT_SPART_CONG = prove
 (`!(k:A ring) (mi:adele measure_space) (sb:((A->bool)->bool))
     (d:finite_adele).
        number_field k /\ haar_measure (unit_group(adele_ring k))
            (idele_topology k) mi /\ ring_unit
            (finite_adele_ring(ring_of_integers k)) d /\ d IN
            (integral_finite_adeles(ring_of_integers k)) /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> finite_adele_valuation (ring_of_integers k) P (d) = &0) /\
            (!P. P IN sb ==> &0 < finite_adele_valuation (ring_of_integers k) P
            (d)) /\ (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P
            = {ring_0 k}))
        ==> ?n. 0 < n /\ (!h:adele->complex. (measure_integrable
            (s_part_measure k sb mi) (\a. if a IN
            {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ (measure_integrable mi (\a. if a IN
            {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)) <=> measure_integrable
            (s_part_measure k {} mi) h) /\ measure_integral (s_part_measure k
            {} mi) h = Cx(&(n)) * measure_integral (s_part_measure k sb mi)
            (\a. if a IN {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} then h
            (idele_part_at k {} (a)) else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "dp")
       (LABEL_TAC "sbp"))))))) THEN
  MP_TAC(SPEC_ALL S_PART_MEASURE_EMPTY_INTEGRAL_CONGRUENCE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun th -> REWRITE_TAC[th])) THEN
  ASM_SIMP_TAC[CBDRSP_S_PART_MEASURE_INTEGRAL_PART] THEN GEN_TAC THEN
  MATCH_MP_TAC(MESON[]
   `(f:A->B) = g ==> (P f <=> P g) /\ (c:complex) * j g = c * j f`) THEN
  GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `x:adele` THEN
  ASM_CASES_TAC `x IN unit_ideles_outside (k:A ring) sb` THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(ASSUME_TAC o MATCH_MP UNIT_IDELES_OUTSIDE_IMP_UNIT) THEN
    ASM_SIMP_TAC[RSZT_PART_CD_UNITS] THEN ASM_SMT_TAC[RSZT_PART_AT_FACTS];
    ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_MONO]]);;

(* ========================================================================= *)
(* Multiplicative functions of the ideles that are 1 on the congruence unit  *)
(* ideles with infinite part 1: the value at an idele whose part at sb is a  *)
(* congruence unit is the value at the infinite part times the product of    *)
(* the powers of the values at the uniformizers outside sb.                  *)
(* ========================================================================= *)

let RSZT_OUTP_FINITE = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (u:adele).
        number_field k /\ ring_unit (adele_ring k) u
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
            /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers k) P
            (SND(u)) = &0)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  ASM_SMT_TAC[FINITE_ADELE_VALUATION_FINITE; DEDEKIND_RING_OF_INTEGERS;
    IDELE_FINITE_PART; RING_OF_INTEGERS]);;

let RSZT_PRODUCT_ZERO = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (u:adele) (ph:(A->bool)->complex).
        number_field k /\ ring_unit (adele_ring k) u /\
        ~(!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(u)))
        ==> cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers k)
            P (SND(u)) = &0)}
              (\q. if &0 <= finite_adele_valuation (ring_of_integers k) q
                  (SND(u)) then ph q else Cx(&0)) = Cx(&0)`,
  ASM_SMT_TAC[RSZT_OUTP_FINITE; CPRODUCT_EQ_0]);;

let RSZT_CD_MULT_PART = prove
 (`!(k:A ring) (d:finite_adele)
     (chi:(adele->complex)) (a:adele).
        number_field k /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit
            (adele_ring k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi
            y) /\
        (!w. w IN {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k)) ==> chi w = Cx(&1)) /\
        a IN {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> chi a = chi (idele_part_at k {} (a))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mu")
   (CONJUNCTS_THEN2 (LABEL_TAC "tr") ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`k:A ring`; `d:finite_adele`; `a:adele`] RSZT_CD_SPLIT) THEN
  ASM_SMT_TAC[RSZT_CD_FACTS; COMPLEX_MUL_RID]);;

let RSZT_MULT_FACTOR = prove
 (`!(k:A ring) (sb:((A->bool)->bool))
     (d:finite_adele)
     (chi:(adele->complex)) (u:adele).
        number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) d
            /\ (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            ~(P IN sb) ==> finite_adele_valuation (ring_of_integers k) P (d) =
            &0) /\ (!P. P IN sb ==> &0 < finite_adele_valuation
            (ring_of_integers k) P (d)) /\
        (!P. P IN sb ==> prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
            k})) /\ (!x y. ring_unit (adele_ring k) x /\ ring_unit (adele_ring
            k) y ==> chi(ring_mul (adele_ring k) x y) = chi x * chi y) /\
        (!w. w IN {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)} /\ FST w =
            (ring_1(infinite_adele_ring k)) ==> chi w = Cx(&1)) /\
        ring_unit (adele_ring k) u /\
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\ ~(P IN
            sb) ==> &0 <= finite_adele_valuation (ring_of_integers k) P
            (SND(u))) /\
        (idele_part_at k (sb) (u)) IN
            {u:adele | u IN unit_ideles_outside k {} /\ ?z. z IN
            (integral_finite_adeles(ring_of_integers k)) /\ SND u = ring_add
            (finite_adele_ring(ring_of_integers k))
            (ring_1(finite_adele_ring(ring_of_integers k))) (ring_mul
            (finite_adele_ring(ring_of_integers k)) (d) z)}
        ==> chi u =
            chi (idele_part_at k {} ((idele_part_at k (sb) (u)))) *
            cproduct {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0
                k}) /\ ~(P IN sb) /\ ~(finite_adele_valuation (ring_of_integers
                k) P (SND(u)) = &0)}
              (\P. chi(uniformizer_idele k P) pow
                  num_of_int(finite_adele_valuation (ring_of_integers k) P
                  (SND(u))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "dz") (CONJUNCTS_THEN2 (LABEL_TAC "dp")
     (CONJUNCTS_THEN2 (LABEL_TAC "sbp") (CONJUNCTS_THEN2 (LABEL_TAC "mu")
       (CONJUNCTS_THEN2 (LABEL_TAC "tr") (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "nn") ASSUME_TAC))))))))) THEN
  MP_TAC(INST [`sb:(A->bool)->bool`,`s:(A->bool)->bool`]
    (SPEC_ALL IDELE_MULTIPLICATIVE_FACTORIZATION)) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RSZT_TRIVIAL_PART_CD];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[RSZT_CD_MULT_PART]);;

(* ========================================================================= *)
(* The local series of a geometric Euler product: the one-sided function of  *)
(* the valuation, its sums and the bound of the sums of norms.               *)
(* ========================================================================= *)

let RSZT_GEOMETRIC_SIDED = prove
 (`!(w:complex) (ph:int->complex).
        norm w < &1 /\
        (!j. ph j = if &0 <= j then w pow (num_of_int j) else Cx(&0))
        ==> ph(&0) = Cx(&1) /\ real_summable (from 0) (\n. norm(ph(&n))) /\
            real_summable (from 1) (\n. norm(ph(--(&n)))) /\
            (real_infsum (from 0) (\n. norm(ph(&n))) + real_infsum (from 1)
                (\n. norm(ph(--(&n))))) = inv(&1 - norm w) /\
            (infsum (from 0) (\n. ph(&n)) + infsum (from 1) (\n. ph(--(&n)))) =
                inv(Cx(&1) - w)`,
  ASM_SMT_TAC[RSZT_GEOMETRIC_LOCAL; INFSUM_UNIQUE; RSZT_ONE_SIDED;
    complex_pow]);;

(* From the local facts to the two hypotheses on the functions of the        *)
(* valuation of S_PART_MEASURE_INTEGRAL_MUL_FAMILY_PRODUCT (the integral of  *)
(* a product over the primes).                                               *)

let RSZT_FAMILY_HYPS = prove
 (`!(k:A ring) (sb:((A->bool)->bool)) x m (phv:(A->bool)->int->complex).
        number_field k /\ &1 < x /\
        (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\ ~(q IN
            sb)
             ==> phv q(&0) = Cx(&1) /\ real_summable (from 0) (\n. norm(phv
                 q(&n))) /\ real_summable (from 1) (\n. norm(phv q(--(&n)))) /\
                 &0 <= (real_infsum (from 0) (\n. norm(phv q(&n))) +
                 real_infsum (from 1) (\n. norm(phv q(--(&n))))) /\
                 (real_infsum (from 0) (\n. norm(phv q(&n))) + real_infsum
                     (from 1) (\n. norm(phv q(--(&n))))) <= inv(&1 -
                     inv(&(ideal_norm (ring_of_integers k) q) rpow x)) pow m)
        ==> (!q. prime_ideal (ring_of_integers k) q /\ ~(q = {ring_0 k}) /\ ~(q
            IN sb) ==> phv q(&0) = Cx(&1) /\ real_summable (from 0) (\n.
            norm(phv q(&n))) /\ real_summable (from 1) (\n. norm(phv
            q(--(&n))))) /\
            (?b. !u. FINITE u /\ (!q. q IN u ==> prime_ideal (ring_of_integers
                k) q /\ ~(q = {ring_0 k}) /\ ~(q IN sb))
                     ==> product u (\q. (real_infsum (from 0) (\n. norm(phv
                         q(&n))) + real_infsum (from 1) (\n. norm(phv
                         q(--(&n)))))) <= b)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "loc"))) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RSZT_EULER_POWER_BOUND) THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Restore the interface and the type invention flag.                        *)
(* ------------------------------------------------------------------------- *)

the_interface := cbd_rs_torusintegrals_saved_interface;;
type_invention_error := cbd_rs_torusintegrals_saved_tie;;
