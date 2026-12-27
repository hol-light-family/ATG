(* ========================================================================= *)
(* Tate's global zeta integral for the standard functions of a Hecke         *)
(* character: the dual side.                                                 *)
(*                                                                           *)
(* k is a number field, psi an additive character of the adeles of k that is *)
(* trivial on k and has the standard infinite part x |-> e(sum of Re(x_e)),  *)
(* psi_fin its restriction to the finite adeles, O^ the integral finite      *)
(* adeles, d a finite idele. The standard function and its dual are          *)
(*                                                                           *)
(*   f0 x = exp(-pi sum_e |x_e|^2) * [x_fin IN 1 + d O^]                     *)
(*   g0 x = exp(-pi sum_e |x_e|^2) * psi_fin(-x_fin) *                       *)
(*          [psi_fin is trivial on (d x_fin) O^]                             *)
(*                                                                           *)
(* (the second bracket says that x_fin lies in the dual lattice of d O^).    *)
(*                                                                           *)
(* PART 1: integrals for a left invariant measure (a function that a         *)
(* translation multiplies by c <> 1 has integral 0; the integral over a      *)
(* finite disjoint union of translates), sets of ideles that are stable      *)
(* under an open set around 1 are open, and the norm of a finite idele whose *)
(* valuations are those of an ideal.                                         *)
(*                                                                           *)
(* PART 2: the dual lattice {w | psi_fin trivial on w O^} is e^-1 O^ for     *)
(* every finite idele e whose valuations are those of the different, and     *)
(* such an e has norm 1 / |disc k| (FINITE_ADELE_CHARACTER_DUAL_DIFFERENT,   *)
(* FINITE_IDELE_NORM_DIFFERENT).                                             *)
(*                                                                           *)
(* PART 3: for a Hecke character chi whose conductor exponents are the       *)
(* valuations of d, the zeta integral of g0 is a constant times              *)
(* (|disc k| / |d|)^s times the zeta integral of f0, at every s where the    *)
(* integrand of g0 is integrable (TATE_ZETA_STANDARD_DUAL). The proof        *)
(* translates by a generator of the dual lattice of d O^; the integral over  *)
(* the ideles that a prime of d divides vanishes, by a translation with a    *)
(* local unit on which chi is not trivial (HECKE_GAUSS_INTEGRAL_VANISH,      *)
(* IDELE_INTEGRAL_VANISH_PRIMES); the rest is a finite union of translates   *)
(* of the support of f0 (STANDARD_SUPPORT_COSETS,                            *)
(* IDELE_INTEGRAL_UNIT_COSETS), and psi_fin is constant on each              *)
(* (TATE_DUAL_COSET_VALUE).                                                  *)
(*                                                                           *)
(* PART 4: the Fourier transforms of the Gaussian tensor of a coset          *)
(* p0 + d O^ and of its dual (FINITE_ADELE_COSET_INDICATOR_FOURIER): the     *)
(* transform of a Gaussian tensor is the Gaussian times the finite           *)
(* transform (GAUSSIAN_TENSOR_FOURIER_FINITE), and the finite transforms are *)
(* integrals of a character over a lattice y O^                              *)
(* (FINITE_ADELE_CHARACTER_LATTICE_INTEGRAL): the measure of the lattice or  *)
(* 0. No Fourier inversion is used.                                          *)
(*                                                                           *)
(* Numeral priorities are pinned for the text and the interface is           *)
(* restored at the end; type_invention_error is on for the text.             *)
(* ========================================================================= *)

let tateglobal_standard_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/cbd_rs_torusintegrals.ml";;
type_invention_error := false;;
needs "FLT/idele_haarexist.ml";;
type_invention_error := true;;

let tateglobal_standard_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* The types of the adeles and of the finite adeles of a field of type A.    *)

(* ========================================================================= *)
(* PART 1. General lemmas.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* A function that a left translation multiplies by a constant other than 1  *)
(* has integral 0 for a left invariant measure.                              *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_TRANSLATE_EIGEN_ZERO = prove
 (`!(G:A group) (m:A measure_space) a c (f:A->complex).
        left_invariant_measure G m /\ a IN group_carrier G /\
        ~(c = Cx(&1)) /\
        (!x. x IN group_carrier G ==> f(group_mul G a x) = c * f x)
        ==> measure_integral m f = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `measure_integrable m (f:A->complex)` THENL
   [ALL_TAC; ASM_SIMP_TAC[measure_integral; COMPLEX_VEC_0]] THEN
  SUBGOAL_THEN
   `measure_integral m (f:A->complex) = c * measure_integral m f`
  MP_TAC THENL
   [ALL_TAC; UNDISCH_TAC `~(c = Cx(&1))` THEN CONV_TAC COMPLEX_FIELD] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `f:A->complex`; `c:complex`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`; `f:A->complex`]
    CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
  ASM_SMT_TAC[APSB_INTEQ; left_invariant_measure]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a left translate a c of a set c, as an integral over c. *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_SET = prove
 (`!(G:A group) (m:A measure_space) (c:A->bool) (f:A->complex) a.
        left_invariant_measure G m /\ c SUBSET group_carrier G /\
        a IN group_carrier G
        ==> (measure_integrable m
               (\x. if x IN group_carrier G /\
                       group_mul G (group_inv G a) x IN c
                    then f x else Cx(&0)) <=>
             measure_integrable m
               (\x. if x IN c then f(group_mul G a x) else Cx(&0))) /\
            measure_integral m
               (\x. if x IN group_carrier G /\
                       group_mul G (group_inv G a) x IN c
                    then f x else Cx(&0)) =
            measure_integral m
               (\x. if x IN c then f(group_mul G a x) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:A group`; `m:A measure_space`; `a:A`;
    `\x:A. if x IN group_carrier G /\ group_mul G (group_inv G a) x IN c
           then (f:A->complex) x else Cx(&0)`]
    CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
  ASM_SMT_TAC[MEASURE_INTEGRAL_EQ_ON; GROUP_MUL; GROUP_INV; GROUP_MUL_ASSOC;
    GROUP_MUL_LINV; GROUP_MUL_LID; left_invariant_measure]);;

(* ------------------------------------------------------------------------- *)
(* The integral over a set u that is the disjoint union of n left translates *)
(* r i c (i < n) of a set c: the sum of the integrals over c of the          *)
(* translated functions.                                                     *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_FINITE_TRANSLATES_SUM = prove
 (`!(G:A group) (m:A measure_space) (c:A->bool) (u:A->bool) (f:A->complex)
    (r:num->A) n.
        left_invariant_measure G m /\ c IN measure_sets m /\
        c SUBSET group_carrier G /\ u SUBSET group_carrier G /\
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
        measure_integrable m (\x. if x IN u then f x else Cx(&0))
        ==> measure_integral m (\x. if x IN u then f x else Cx(&0)) =
            vsum {i | i < n}
                 (\i. measure_integral m
                        (\x. if x IN c then f(group_mul G (r i) x)
                             else Cx(&0)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ex")
       (CONJUNCTS_THEN2 (LABEL_TAC "un") (CONJUNCTS_THEN2 (LABEL_TAC "in")
         (LABEL_TAC "int"))))))))) THEN
  SUBGOAL_THEN
   `!x:A. x IN measure_carrier m
          ==> (if x IN u then (f:A->complex) x else Cx(&0)) =
              vsum {i:num | i < n}
                   (\i. if x IN group_carrier G /\
                           group_mul G (group_inv G (r i)) x IN c
                        then f x else Cx(&0))`
  (LABEL_TAC "dec") THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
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
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i < n
        ==> measure_integrable m
              (\x:A. if x IN group_carrier G /\
                        group_mul G (group_inv G (r i)) x IN c
                     then (f:A->complex) x else Cx(&0))`
  (LABEL_TAC "pi") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `c:A->bool`;
                   `(\x. Cx(&0)):A->complex`; `(r:num->A) i`]
      LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_INDICATOR) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
    MP_TAC(ISPECL
     [`m:A measure_space`;
      `{x:A | x IN group_carrier G /\
              group_mul G (group_inv G (r (i:num))) x IN c}`;
      `\x:A. if x IN u then (f:A->complex) x else Cx(&0)`]
      MEASURE_INTEGRABLE_ON_MEASURABLE_SET) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. if x IN u then (f:A->complex) x else Cx(&0)`;
    `\x:A. vsum {i:num | i < n}
             (\i. if x IN group_carrier G /\
                     group_mul G (group_inv G (r i)) x IN c
                  then (f:A->complex) x else Cx(&0))`]
    MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN USE_THEN "dec" ACCEPT_TAC;
    DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\(i:num) (x:A). if x IN group_carrier G /\
                        group_mul G (group_inv G (r i)) x IN c
                     then (f:A->complex) x else Cx(&0)`;
    `{i:num | i < n}`] MEASURE_INTEGRAL_VSUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  ASM_SMT_TAC[VSUM_EQ; LEFT_INVARIANT_MEASURE_INTEGRAL_TRANSLATE_SET]);;

(* ------------------------------------------------------------------------- *)
(* A set of ideles that is stable under multiplication by the elements of an *)
(* open set v that contains 1 is open in the idele topology, hence           *)
(* measurable for a Haar measure of the ideles.                              *)
(* ------------------------------------------------------------------------- *)

let IDELE_STABLE_MEASURABLE = prove
 (`!(k:A ring) mi (v:adele->bool) (ee:adele->bool).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     open_in (idele_topology k) v /\ ring_1(adele_ring k) IN v /\
     (!x. x IN ee ==> ring_unit (adele_ring k) x) /\
     (!x u. x IN ee /\ u IN v ==> ring_mul (adele_ring k) u x IN ee)
     ==> open_in (idele_topology k) ee /\ ee IN measure_sets mi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[haar_measure; radon_measure; OPEN_IMP_BOREL_IN]] THEN
  ONCE_REWRITE_TAC[OPEN_IN_SUBOPEN] THEN X_GEN_TAC `x:adele` THEN
  DISCH_TAC THEN
  EXISTS_TAC `right_coset (unit_group(adele_ring (k:A ring))) v (x:adele)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[OPEN_IN_TOPOLOGICAL_GROUP_TRANSLATES;
     TOPOLOGICAL_GROUP_IDELES; UNIT_GROUP; IN_ELIM_THM];
    ASM_SMT_TAC[RIGHT_COSET_AS_IMAGE; IN_IMAGE; UNIT_GROUP; RING_MUL_LID;
      RING_UNIT_IN_CARRIER];
    ASM_SIMP_TAC[RIGHT_COSET_AS_IMAGE; SUBSET; FORALL_IN_IMAGE; UNIT_GROUP]]);;

(* ------------------------------------------------------------------------- *)
(* 1 is a unit idele.                                                        *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELES_OUTSIDE_RING_1 = prove
 (`!(k:A ring) s.
     number_field k ==> ring_1(adele_ring k) IN unit_ideles_outside k s`,
  ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_SUBGROUP; IN_SUBGROUP_ID; UNIT_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* For a nonzero ideal J of a Dedekind domain and x <> 0 in its field of     *)
(* fractions: x J is integral iff v_P(J) + v_P(x) >= 0 at every prime (the   *)
(* converse of DEDEKIND_IDEAL_MUL_INTEGRAL of ANT/dedekind_valuation.ml).    *)
(* ------------------------------------------------------------------------- *)

let DEDEKIND_IDEAL_MUL_INTEGRAL_EQ = prove
 (`!r k (h:A->B) J x.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        ring_ideal r J /\ ~(J = {ring_0 r}) /\
        x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> ((!c. c IN J
                  ==> ring_mul k (h c) x IN IMAGE h (ring_carrier r)) <=>
             (!P. prime_ideal r P /\ ~(P = {ring_0 r})
                  ==> &0 <= &(ideal_valuation r P J) +
                            dedekind_valuation (r,k) h P x))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[DEDEKIND_IDEAL_MUL_INTEGRAL]] THEN
  DISCH_TAC THEN X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `J:A->bool`;
                 `SUC(ideal_valuation r (P:A->bool) J)`]
    DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(SUC n <= n)`; SUBSET; NOT_FORALL_THM;
                  NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `J:A->bool`;
                 `ideal_valuation r (P:A->bool) J`]
    DEDEKIND_IDEAL_SUBSET_POW_VALUATION) THEN
  ASM_REWRITE_TAC[LE_REFL; SUBSET] THEN
  DISCH_THEN(MP_TAC o SPEC `c:A`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(h:A->B) c IN ring_carrier k /\ ~(h c = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[IN_RING_IDEAL_0;
      RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A ring`; `k:B ring`; `h:A->B`;
                 `ring_mul k ((h:A->B) c) x`] DEDEKIND_VALUATION_INTEGRAL) THEN
  ASM_SMT_TAC[RING_MUL; FIELD_MUL_EQ_0; DEDEKIND_VALUATION_MUL;
    DEDEKIND_VALUATION_IMAGE; DEDEKIND_IN_IDEAL_POW_VALUATION; IN_RING_IDEAL_0;
      RING_IDEAL_IDEAL_POW; RING_IDEAL_IMP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The ring of integers of a number field: what the proofs below use of it.  *)
(* ------------------------------------------------------------------------- *)

let RING_OF_INTEGERS_BASICS = prove
 (`!k:A ring.
        number_field k
        ==> ring_monomorphism (ring_of_integers k,k) I /\
            dedekind_domain (ring_of_integers k) /\
            field_of_fractions (ring_of_integers k,k) I /\
            ring_0(ring_of_integers k) = ring_0 k`,
  SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD; RING_OF_INTEGERS]);;

(* ------------------------------------------------------------------------- *)
(* The norm of a finite idele whose valuations are those of a nonzero ideal  *)
(* J of the ring of integers: 1 / N(J).                                      *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_NORM_IDEAL = prove
 (`!(k:A ring) J (e:finite_adele).
     number_field k /\
     ring_ideal (ring_of_integers k) J /\ ~(J = {ring_0 k}) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P e =
              &(ideal_valuation (ring_of_integers k) P J))
     ==> finite_idele_norm (ring_of_integers k) e =
         inv(&(ideal_norm (ring_of_integers k) J))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_BASICS) THEN
  ASM_SIMP_TAC[IDEAL_NORM_FACTORIZATION; RING_OF_INTEGERS_FINITE_QUOTIENT] THEN
  SUBGOAL_THEN
   `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
         ~(P = {ring_0 k}) /\ J SUBSET P} =
    {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(finite_adele_valuation (ring_of_integers k) P (e:finite_adele) =
           &0)}` SUBST1_TAC THENL
   [ASM_SMT_TAC[IDEAL_VALUATION_EQ_0];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[finite_idele_norm] THEN
  SUBGOAL_THEN
   `FINITE {P | prime_ideal (ring_of_integers (k:A ring)) P /\
                ~(P = {ring_0 k}) /\
                ~(finite_adele_valuation (ring_of_integers k) P
                    (e:finite_adele) = &0)}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `e:finite_adele`]
      FINITE_ADELE_VALUATION_FINITE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_OF_NUM_NPRODUCT; PRODUCT_INV; PRODUCT_EQ; REAL_ZPOW_NEG;
    REAL_ZPOW_NUM; REAL_OF_NUM_POW]);;

(* ========================================================================= *)
(* PART 2. The dual lattice of the integral finite adeles.                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The finite part of an adelic character is additive.                       *)
(* ------------------------------------------------------------------------- *)

let ADELIC_CHARACTER_FINITE_ADDITIVE = prove
 (`!(k:A ring) (psi:adele->complex) a b.
     adelic_additive_character k psi /\
     a IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     b IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> psi(ring_0(infinite_adele_ring k),
             ring_add (finite_adele_ring(ring_of_integers k)) a b) =
         psi(ring_0(infinite_adele_ring k),a) *
         psi(ring_0(infinite_adele_ring k),b)`,
  REWRITE_TAC[adelic_additive_character] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(ring_0(infinite_adele_ring (k:A ring)),a):adele`;
    `(ring_0(infinite_adele_ring (k:A ring)),b):adele`]) THEN
  ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_ADD_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* For a finite idele e and q <> 0 in k: e q is integral iff                 *)
(* v_P(e) + v_P(q) >= 0 at every prime P.                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_MAP_MUL_INTEGRAL = prove
 (`!(k:A ring) (e:finite_adele) q.
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     q IN ring_carrier k /\ ~(q = ring_0 k)
     ==> (ring_mul (finite_adele_ring(ring_of_integers k)) e
            (finite_adele_map (ring_of_integers k,k) I q) IN
          integral_finite_adeles(ring_of_integers k) <=>
          !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
              ==> &0 <= finite_adele_valuation (ring_of_integers k) P e +
                        dedekind_valuation (ring_of_integers k,k) I P q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_BASICS) THEN
  ABBREV_TAC `a:finite_adele = finite_adele_map (ring_of_integers k,k) I
    (q:A)` THEN
  SUBGOAL_THEN `ring_unit (finite_adele_ring(ring_of_integers k))
    (a:finite_adele)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`]
      GROUP_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
    ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE;
                    UNIT_GROUP; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `q:A` o CONJUNCT1) THEN
    ASM_SIMP_TAC[FIELD_UNIT; NUMBER_FIELD_IMP_FIELD];
    ALL_TAC] THEN
  ASM_SMT_TAC[FINITE_IDELE_COMPONENT_NONZERO; FINITE_ADELE_VALUATION_MUL;
    RING_UNIT_IN_CARRIER; FINITE_ADELE_VALUATION_MAP;
    FINITE_ADELE_VALUATION_INTEGRAL; integral_finite_adeles;
    IN_CARTESIAN_PRODUCT; INTEGRAL_FINITE_ADELES_NONNEG_VALUATION;
      RING_UNIT_MUL]);;

(* ------------------------------------------------------------------------- *)
(* For q in k and a finite idele e with the valuations of the different:     *)
(* e q is integral iff q lies in the codifferent.                            *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_MAP_MUL_DIFFERENT = prove
 (`!(k:A ring) (e:finite_adele) q.
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P e =
              &(ideal_valuation (ring_of_integers k) P
                 (number_field_different (subfield_generated k {},k) I))) /\
     q IN ring_carrier k
     ==> (ring_mul (finite_adele_ring(ring_of_integers k)) e
            (finite_adele_map (ring_of_integers k,k) I q) IN
          integral_finite_adeles(ring_of_integers k) <=>
          q IN number_field_codifferent (subfield_generated k {},k) I)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_BASICS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_CODIFFERENT_DIFFERENT; IN_ELIM_THM;
    FIELD_SUBFIELD_GENERATED; RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
    RING_HOMOMORPHISM_I] THEN
  ABBREV_TAC
   `D = number_field_different (subfield_generated (k:A ring) {},k) I` THEN
  ASM_CASES_TAC `q:A = ring_0 k` THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP; RING_HOMOMORPHISM_0;
     RING_MUL_RZERO; RING_UNIT_IN_CARRIER; RING_MUL_LZERO;
     INTEGRAL_FINITE_ADELES_SUBRING; subring_of; RING_IDEAL_IMP_SUBSET; RING_0;
       RING_OF_INTEGERS; RING_IDEAL_NUMBER_FIELD_DIFFERENT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FINITE_ADELE_MAP_MUL_INTEGRAL] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `k:A ring`; `I:A->A`;
                 `D:A->bool`; `q:A`] DEDEKIND_IDEAL_MUL_INTEGRAL_EQ) THEN
  ASM_SMT_TAC[I_THM; IMAGE_I; RING_MUL_SYM; RING_IDEAL_IMP_SUBSET;
    RING_OF_INTEGERS_SUBSET; RING_IDEAL_NUMBER_FIELD_DIFFERENT;
      NUMBER_FIELD_DIFFERENT_NONZERO; FIELD_SUBFIELD_GENERATED;
        RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED; RING_HOMOMORPHISM_I]);;

(* ------------------------------------------------------------------------- *)
(* Four ring identities for the approximation argument.                      *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_1 = prove
 (`!r (e:A) w z q.
        e IN ring_carrier r /\ w IN ring_carrier r /\
        z IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_mul r e q =
            ring_sub r (ring_mul r (ring_mul r e w) z)
                       (ring_mul r e (ring_sub r (ring_mul r w z) q))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_2 = prove
 (`!r (a:A) q.
        a IN ring_carrier r /\ q IN ring_carrier r
        ==> a = ring_add r q (ring_sub r a q)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_3 = prove
 (`!r (w:A) q z.
        w IN ring_carrier r /\ q IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_mul r q z =
            ring_add r (ring_mul r w z)
                       (ring_neg r (ring_mul r (ring_sub r w q) z))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_4 = prove
 (`!r (e:A) w q.
        e IN ring_carrier r /\ w IN ring_carrier r /\ q IN ring_carrier r
        ==> ring_mul r e w =
            ring_add r (ring_mul r e q) (ring_mul r e (ring_sub r w q))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The dual lattice of the integral finite adeles under a character with     *)
(* standard infinite part is e^-1 O^ for every finite idele e with the       *)
(* valuations of the different: w O^ lies in the kernel of psi_fin iff e w   *)
(* is integral. (Approximate w, or w z, by q in k modulo O^, on which        *)
(* psi_fin is trivial; for q in k the statement is                           *)
(* ADELIC_CHARACTER_FINITE_PART_CODIFFERENT of FLT/adelicdual.ml.)           *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_CHARACTER_DUAL_DIFFERENT = prove
 (`!(k:A ring) (psi:adele->complex) (e:finite_adele) (w:finite_adele).
     number_field k /\ adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P e =
              &(ideal_valuation (ring_of_integers k) P
                 (number_field_different (subfield_generated k {},k) I))) /\
     w IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> ((!z. z IN integral_finite_adeles(ring_of_integers k)
               ==> psi(ring_0(infinite_adele_ring k),
                       ring_mul (finite_adele_ring(ring_of_integers k)) w z) =
                   Cx(&1)) <=>
          ring_mul (finite_adele_ring(ring_of_integers k)) e w IN
          integral_finite_adeles(ring_of_integers k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC
   `io:A->finite_adele = finite_adele_map (ring_of_integers k,k) I` THEN
  SUBGOAL_THEN `ring_homomorphism(k:A ring,fa:finite_adele ring) io`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_FINITE_ADELE_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(oo:finite_adele->bool) subring_of fa` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oo"; "fa"] THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:finite_adele. z IN oo ==> z IN ring_carrier fa` ASSUME_TAC
    THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  (* cod: the statement for q in k *)
  SUBGOAL_THEN
   `!q. q IN ring_carrier k
        ==> ((!z. z IN oo
                  ==> (psi:adele->complex)
                      (ring_0(infinite_adele_ring k),
                       ring_mul fa ((io:A->finite_adele) q) z) = Cx(&1)) <=>
             q IN number_field_codifferent (subfield_generated k {},k) I)`
  (LABEL_TAC "cod") THENL
   [ASM_SMT_TAC[ADELIC_CHARACTER_FINITE_PART_CODIFFERENT;
     MIXED_SPACE_TRACE_EMBEDDING_SUM];
    ALL_TAC] THEN
  (* gen: the statement of the idele e for q in k *)
  SUBGOAL_THEN
   `!q. q IN ring_carrier k
        ==> (ring_mul fa (e:finite_adele) ((io:A->finite_adele) q) IN oo <=>
             q IN number_field_codifferent (subfield_generated k {},k) I)`
  (LABEL_TAC "gen") THENL
   [ASM_SMT_TAC[FINITE_ADELE_MAP_MUL_DIFFERENT];
    ALL_TAC] THEN
  (* add: additivity of the finite part *)
  SUBGOAL_THEN
   `!a b. a IN ring_carrier fa /\ b IN ring_carrier fa
          ==> (psi:adele->complex)
              (ring_0(infinite_adele_ring k),ring_add fa a b) =
              psi(ring_0(infinite_adele_ring k),a) *
              psi(ring_0(infinite_adele_ring k),b)`
  (LABEL_TAC "add") THENL
   [ASM_SMT_TAC[ADELIC_CHARACTER_FINITE_ADDITIVE];
    ALL_TAC] THEN
  (* int: psi_fin is trivial on the integral adeles *)
  SUBGOAL_THEN
   `!z. z IN oo
        ==> (psi:adele->complex)(ring_0(infinite_adele_ring k),z) = Cx(&1)`
  (LABEL_TAC "int") THENL
   [ASM_SMT_TAC[RING_1; RING_HOMOMORPHISM_1;
     RING_OF_INTEGERS_SUBSET_CODIFFERENT; FIELD_SUBFIELD_GENERATED;
     NUMBER_FIELD_IMP_FIELD; RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
     RING_HOMOMORPHISM_I; RING_OF_INTEGERS; RING_MUL_LID];
    ALL_TAC] THEN
  (* e is integral *)
  SUBGOAL_THEN `(e:finite_adele) IN oo` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_NONNEG_VALUATION; RING_UNIT_IN_CARRIER;
     RING_OF_INTEGERS];
    ALL_TAC] THEN
  (* apx: approximation by elements of k modulo the integral adeles *)
  SUBGOAL_THEN
   `!a:finite_adele. a IN ring_carrier fa
        ==> ?q. q IN ring_carrier k /\ ring_sub fa a ((io:A->finite_adele) q)
          IN oo` (LABEL_TAC "apx") THENL
   [ASM_SMT_TAC[FINITE_ADELE_APPROXIMATION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q:A. q IN ring_carrier k ==> (io:A->finite_adele) q IN ring_carrier fa`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [(* w in the dual lattice ==> e w integral *)
    USE_THEN "apx" (MP_TAC o SPEC `w:finite_adele`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `q IN number_field_codifferent (subfield_generated (k:A ring) {},k) I`
    ASSUME_TAC THENL
     [REMOVE_THEN "cod" (MP_TAC o SPEC `q:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      X_GEN_TAC `z:finite_adele` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `ring_mul fa ((io:A->finite_adele) q) z =
        ring_add fa (ring_mul fa w z)
          (ring_neg fa (ring_mul fa (ring_sub fa w (io q)) z))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC TGS_RING_3 THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[IN_SUBRING_NEG; IN_SUBRING_MUL; RING_MUL; COMPLEX_MUL_LID];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_mul fa (e:finite_adele) w =
      ring_add fa (ring_mul fa e ((io:A->finite_adele) q))
                  (ring_mul fa e (ring_sub fa w (io q)))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC TGS_RING_4 THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL];
    (* e w integral ==> w in the dual lattice *)
    X_GEN_TAC `z:finite_adele` THEN DISCH_TAC THEN
    USE_THEN "apx" (MP_TAC o SPEC `ring_mul fa w z:finite_adele`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `q IN number_field_codifferent (subfield_generated (k:A ring) {},k) I`
    ASSUME_TAC THENL
     [REMOVE_THEN "gen" (MP_TAC o SPEC `q:A`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       `ring_mul fa (e:finite_adele) ((io:A->finite_adele) q) =
        ring_sub fa (ring_mul fa (ring_mul fa e w) z)
                    (ring_mul fa e (ring_sub fa (ring_mul fa w z) (io q)))`
      SUBST1_TAC THENL
       [MATCH_MP_TAC TGS_RING_1 THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL];
      ALL_TAC] THEN
    ASM_SMT_TAC[TGS_RING_2; RING_MUL; COMPLEX_MUL_RID; RING_MUL_RID;
      IN_SUBRING_1]]);;

(* ------------------------------------------------------------------------- *)
(* A finite idele with the valuations of the different exists, and its norm  *)
(* is 1 / |disc k|.                                                          *)
(* ------------------------------------------------------------------------- *)

let FINITE_IDELE_DIFFERENT_EXISTS = prove
 (`!k:A ring.
     number_field k
     ==> ?e:finite_adele.
           ring_unit (finite_adele_ring(ring_of_integers k)) e /\
           !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
               ==> finite_adele_valuation (ring_of_integers k) P e =
                   &(ideal_valuation (ring_of_integers k) P
                      (number_field_different (subfield_generated k {},k) I))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ring_of_integers (k:A ring)`;
    `\P. ideal_valuation (ring_of_integers (k:A ring)) P
           (number_field_different (subfield_generated k {},k) I)`]
    FINITE_IDELE_PRESCRIBED_VALUATIONS) THEN
  ASM_SMT_TAC[RING_OF_INTEGERS; RING_OF_INTEGERS_FRACTION_FIELD;
    IDEAL_VALUATION_FINITE_SUPPORT; RING_IDEAL_NUMBER_FIELD_DIFFERENT;
    NUMBER_FIELD_DIFFERENT_NONZERO; FIELD_SUBFIELD_GENERATED;
    NUMBER_FIELD_IMP_FIELD; RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
    RING_HOMOMORPHISM_I]);;

let FINITE_IDELE_NORM_DIFFERENT = prove
 (`!(k:A ring) (e:finite_adele).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P e =
              &(ideal_valuation (ring_of_integers k) P
                 (number_field_different (subfield_generated k {},k) I)))
     ==> finite_idele_norm (ring_of_integers k) e =
         inv(abs(real_of_int(number_field_discriminant k)))`,
  ASM_SMT_TAC[FINITE_IDELE_NORM_IDEAL; RING_IDEAL_NUMBER_FIELD_DIFFERENT;
    NUMBER_FIELD_DIFFERENT_NONZERO; FIELD_SUBFIELD_GENERATED;
    NUMBER_FIELD_IMP_FIELD; RING_HOMOMORPHISM_FROM_SUBFIELD_GENERATED;
    RING_HOMOMORPHISM_I; NUMBER_FIELD_IDEAL_NORM_DIFFERENT; int_abs_th;
    INT_OF_NUM_OF_INT; INT_ABS_POS; int_of_num_th]);;

(* ========================================================================= *)
(* PART 3. The dual side of the zeta integral of the standard function.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The idele that is a unit t of U_P^(n) at P and 1 elsewhere is a unit      *)
(* idele.                                                                    *)
(* ------------------------------------------------------------------------- *)

let LOCAL_HIGHER_UNIT_IDELE = prove
 (`!(k:A ring) P n (t:adic_number).
     number_field k /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     t IN higher_units_at (ring_of_integers k) P n
     ==> (ring_1(infinite_adele_ring k),
          RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                           ~(Q = {ring_0 k})}
           (\Q. if Q = P then t
                else ring_1(fraction_ring(adic_completion_ring
                                           (ring_of_integers k) Q))))
         IN unit_ideles_outside k {}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_BASICS) THEN
  SUBGOAL_THEN `(t:adic_number) IN higher_units_at (ring_of_integers k) P 0`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[HIGHER_UNITS_AT_ANTIMONO];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HCA_LOCAL_IDELE_HIGHER_UNITS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tt:finite_adele =
    RESTRICTION {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
                     ~(Q = {ring_0 k})}
     (\Q. if Q = P then t
          else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q)))` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `t:adic_number`]
    LOCAL_IDELES_UNIT) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_EMPTY] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SND]) THEN
  ASM_SIMP_TAC[GSYM FINITE_ADELE_VALUATION_EQ_0] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `Q:A->bool = P` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `Q:A->bool`]
    FINITE_ADELE_VALUATION_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[finite_adele_valuation] THEN AP_TERM_TAC THEN
  EXPAND_TAC "tt" THEN
  ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION]);;

(* ------------------------------------------------------------------------- *)
(* For a unit t of U_P^(n) at P, d of valuation n + 1 at P and a finite      *)
(* idele y of positive valuation at P: (t - 1) y / d is integral (t the      *)
(* finite idele that is t at P and 1 elsewhere).                             *)
(* ------------------------------------------------------------------------- *)

let HECKE_GAUSS_SHIFT_INTEGRAL = prove
 (`!(k:A ring) (d:finite_adele) P n t (y:finite_adele).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     finite_adele_valuation (ring_of_integers k) P d = &(SUC n) /\
     t IN higher_units_at (ring_of_integers k) P n /\
     ring_unit (finite_adele_ring(ring_of_integers k)) y /\
     &0 < finite_adele_valuation (ring_of_integers k) P y
     ==> ring_mul (finite_adele_ring(ring_of_integers k))
           (ring_inv (finite_adele_ring(ring_of_integers k)) d)
           (ring_mul (finite_adele_ring(ring_of_integers k))
              (ring_sub (finite_adele_ring(ring_of_integers k))
                 (RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                                   ~(Q = {ring_0 k})}
                   (\Q. if Q = P then t
                        else ring_1(fraction_ring(adic_completion_ring
                                                   (ring_of_integers k) Q))))
                 (ring_1(finite_adele_ring(ring_of_integers k))))
              y) IN
         integral_finite_adeles(ring_of_integers k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_BASICS) THEN
  MP_TAC(SPEC_ALL LOCAL_HIGHER_UNIT_IDELE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `tt:finite_adele =
    RESTRICTION {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
                     ~(Q = {ring_0 k})}
     (\Q. if Q = P then t
          else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q)))` THEN
  ASM_SIMP_TAC[UNIT_IDELES_OUTSIDE_EMPTY] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND o CONJUNCT1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SND]) THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `m:finite_adele = ring_sub fa tt (ring_1 fa)` THEN
  SUBGOAL_THEN
   `(m:finite_adele) IN ring_carrier fa /\ y IN ring_carrier fa /\
    ring_inv fa (d:finite_adele) IN ring_carrier fa /\
    ring_unit fa (ring_inv fa d)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_1; RING_UNIT_IN_CARRIER; RING_UNIT_INV];
    ALL_TAC] THEN
  EXPAND_TAC "fa" THEN
  MATCH_MP_TAC INTEGRAL_FINITE_ADELES_NONNEG_VALUATION THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  X_GEN_TAC `Q:A->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `Q:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[field_of_fractions] THEN STRIP_TAC THEN
  ABBREV_TAC
   `kq = fraction_ring(adic_completion_ring (ring_of_integers (k:A ring))
                         Q)` THEN
  SUBGOAL_THEN
   `(m:finite_adele) Q IN ring_carrier kq /\ (y:finite_adele) Q IN
     ring_carrier kq /\ ring_inv fa (d:finite_adele) Q IN ring_carrier kq`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ADELICGL2_FINITE_ADELE_CARTESIAN; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `Q:A->bool`]
    FINITE_ADELE_RING_COMPONENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th] THEN
    ASSUME_TAC th) THEN
  ASM_CASES_TAC `(m:finite_adele) Q = ring_0 kq` THENL
   [DISJ1_TAC THEN ASM_SIMP_TAC[RING_MUL_LZERO; RING_MUL_RZERO]; ALL_TAC] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `Q:A->bool = P` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    UNDISCH_TAC `~((m:finite_adele) Q = ring_0 kq)` THEN
    EXPAND_TAC "m" THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "tt" THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_SUB_REFL; RING_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `finite_adele_valuation (ring_of_integers (k:A ring)) P
      (ring_mul fa (ring_inv fa (d:finite_adele)) (ring_mul fa m y)) =
    --(&(SUC n)) +
    finite_adele_valuation (ring_of_integers k) P m +
    finite_adele_valuation (ring_of_integers k) P y`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[FINITE_ADELE_VALUATION_MUL; FINITE_ADELE_VALUATION_INV;
     RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
       FINITE_IDELE_COMPONENT_NONZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`; `n:num`;
                 `tt:finite_adele`] HIGHER_UNITS_AT_FINITE_ADELE_VALUATION)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `(tt:finite_adele) P = (t:adic_number)` SUBST1_TAC THENL
   [EXPAND_TAC "tt" THEN ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_TAC o CONJUNCT2) THENL
   [UNDISCH_TAC `~((m:finite_adele) P = ring_0 kq)` THEN
    EXPAND_TAC "m" THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "tt" THEN
    ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM; RING_SUB_REFL; RING_1];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Two ring identities for the translation by a local unit.                  *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_5 = prove
 (`!r (y:A) t x.
        y IN ring_carrier r /\ t IN ring_carrier r /\ x IN ring_carrier r
        ==> ring_neg r (ring_mul r y (ring_mul r t x)) =
            ring_add r (ring_neg r (ring_mul r y x))
              (ring_neg r (ring_mul r y
                 (ring_mul r (ring_sub r t (ring_1 r)) x)))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_6 = prove
 (`!r (e:A) d y di m.
        e IN ring_carrier r /\ d IN ring_carrier r /\
        y IN ring_carrier r /\ di IN ring_carrier r /\
        m IN ring_carrier r /\
        ring_mul r (ring_mul r e d) y = ring_1 r /\
        ring_mul r d di = ring_1 r
        ==> ring_mul r e (ring_neg r (ring_mul r y m)) =
            ring_neg r (ring_mul r di m)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* A character of K_P^* whose conductor exponent is n + 1 is not trivial on  *)
(* U_P^(n).                                                                  *)
(* ------------------------------------------------------------------------- *)

let LOCAL_CHARACTER_CONDUCTOR_NONTRIVIAL = prove
 (`!(r:A ring) P (chi:adic_number->complex) n.
     local_character_conductor r P chi = SUC n
     ==> ?t. t IN higher_units_at r P n /\ ~(chi t = Cx(&1))`,
  ASM_SMT_TAC[local_character_conductor; MINIMAL]);;

(* ------------------------------------------------------------------------- *)
(* The vanishing of the Gauss integral. e generates the inverse of the dual  *)
(* lattice (psi_fin is trivial on e^-1 O^), the conductor exponent of chi at *)
(* P is the valuation of d and is positive, and E is a set of ideles of      *)
(* positive valuation at P that is stable under the unit ideles: then        *)
(* x |-> exp(-pi |x|^2) psi_fin(-(x / (e d))) chi(x) |x|^s has integral 0    *)
(* over E. (Translate by a unit t of U_P^(n), n + 1 the conductor exponent,  *)
(* with chi_P(t) <> 1: the character psi_fin does not change, by             *)
(* HECKE_GAUSS_SHIFT_INTEGRAL, and chi is multiplied by chi_P(t).)           *)
(* ------------------------------------------------------------------------- *)

let HECKE_GAUSS_INTEGRAL_VANISH = prove
 (`!(k:A ring) mi (psi:adele->complex) (chi:adele->complex) (d:finite_adele)
    (e:finite_adele) P (ee:adele->bool) s.
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     adelic_additive_character k psi /\
     hecke_character k chi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!w. w IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
          ring_mul (finite_adele_ring(ring_of_integers k)) e w IN
          integral_finite_adeles(ring_of_integers k)
          ==> psi(ring_0(infinite_adele_ring k),w) = Cx(&1)) /\
     prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
     finite_adele_valuation (ring_of_integers k) P d =
     &(local_character_conductor (ring_of_integers k) P
         (hecke_local_character k chi P)) /\
     &0 < finite_adele_valuation (ring_of_integers k) P d /\
     (!x. x IN ee
          ==> ring_unit (adele_ring k) x /\
              &0 < finite_adele_valuation (ring_of_integers k) P (SND x)) /\
     (!x u. x IN ee /\ u IN unit_ideles_outside k {}
            ==> ring_mul (adele_ring k) u x IN ee)
     ==> measure_integral mi
          (\x. if x IN ee
               then Cx(exp(--pi * sum (complex_embeddings k)
                                      (\e. norm(FST x e) pow 2))) *
                    psi(ring_0(infinite_adele_ring k),
                        ring_neg (finite_adele_ring(ring_of_integers k))
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                           (ring_inv (finite_adele_ring(ring_of_integers k))
                             (ring_mul
                               (finite_adele_ring(ring_of_integers k)) e d))
                           (SND x))) *
                    chi x * Cx(idele_norm k x) cpow s
               else Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the local unit *)
  SUBGOAL_THEN
   `?n. local_character_conductor (ring_of_integers (k:A ring)) P
          (hecke_local_character k (chi:adele->complex) P) = SUC n`
  (X_CHOOSE_TAC `n:num`) THENL
   [ASM_SMT_TAC[num_CASES];
    ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `t:adic_number`
    STRIP_ASSUME_TAC o MATCH_MP LOCAL_CHARACTER_CONDUCTOR_NONTRIVIAL) THEN
  ABBREV_TAC
   `tt:finite_adele =
    RESTRICTION {Q | prime_ideal (ring_of_integers (k:A ring)) Q /\
                     ~(Q = {ring_0 k})}
     (\Q. if Q = P then t
          else ring_1(fraction_ring(adic_completion_ring
                                     (ring_of_integers k) Q)))` THEN
  ABBREV_TAC
   `a:adele = (ring_1(infinite_adele_ring (k:A ring)),tt:finite_adele)` THEN
  SUBGOAL_THEN `(a:adele) IN unit_ideles_outside k {}` ASSUME_TAC THENL
   [ASM_SMT_TAC[LOCAL_HIGHER_UNIT_IDELE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(chi:adele->complex) a = hecke_local_character k chi P t`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "tt"] THEN REWRITE_TAC[hecke_local_character];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `a:adele`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `idele_norm k (a:adele) = &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[IDELE_NORM_INTEGRAL_UNITS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(a:adele) = ring_1(infinite_adele_ring (k:A ring)) /\
    SND a = (tt:finite_adele)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "a" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_unit (finite_adele_ring(ring_of_integers (k:A ring)))
     (tt:finite_adele)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `a:adele`] ADELE_RING_UNIT_SND) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSZT_HECKE_FACTS) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_TRANSLATE_EIGEN_ZERO THEN
  MAP_EVERY EXISTS_TAC [`unit_group(adele_ring (k:A ring))`; `a:adele`;
    `(chi:adele->complex) a`] THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[haar_measure];
    ALL_TAC] THEN
  X_GEN_TAC `x:adele` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:adele) IN ee` THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(ring_mul (adele_ring k) (a:adele) x IN ee)`
     (fun th -> ASM_REWRITE_TAC[th; COMPLEX_MUL_RZERO]) THEN
    DISCH_TAC THEN UNDISCH_TAC `~((x:adele) IN ee)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `x = ring_mul (adele_ring k) (ring_inv (adele_ring k) (a:adele))
                   (ring_mul (adele_ring k) a x)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_UNIT_IN_CARRIER;
                   RING_MUL_LINV; RING_MUL_LID];
      ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_SUBGROUP; IN_SUBGROUP_INV;
        UNIT_GROUP]]] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (x:adele) /\
    &0 < finite_adele_valuation (ring_of_integers (k:A ring)) P (SND x)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND) THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; REAL_MUL_LID; CBDRST_ADELE_PARTS;
    RING_MUL_LID] THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN
   `ring_inv fa (ring_mul fa (e:finite_adele) d) IN ring_carrier fa /\
    tt IN ring_carrier fa /\
    ring_inv fa (d:finite_adele) IN ring_carrier fa /\
    e IN ring_carrier fa /\ d IN ring_carrier fa /\
    ring_mul fa (ring_mul fa e d) (ring_inv fa (ring_mul fa e d)) =
    ring_1 fa /\
    ring_mul fa d (ring_inv fa d) = ring_1 fa`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                 RING_UNIT_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `y1:finite_adele = ring_inv fa (ring_mul fa e d)` THEN
  ASM_SIMP_TAC[TGS_RING_5] THEN
  ABBREV_TAC
   `mm:finite_adele = ring_mul fa (ring_sub fa tt (ring_1 fa)) (SND(x:adele))`
     THEN
  SUBGOAL_THEN `(mm:finite_adele) IN ring_carrier fa` ASSUME_TAC THENL
   [EXPAND_TAC "mm" THEN ASM_SIMP_TAC[RING_MUL; RING_SUB; RING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `psi:adele->complex`;
    `ring_neg fa (ring_mul fa (y1:finite_adele) (SND(x:adele)))`;
    `ring_neg fa (ring_mul fa (y1:finite_adele) mm)`]
    ADELIC_CHARACTER_FINITE_ADDITIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(psi:adele->complex)
     (ring_0(infinite_adele_ring k),
      ring_neg fa (ring_mul fa (y1:finite_adele) mm)) = Cx(&1)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[TGS_RING_6] THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (REWRITE_RULE[IMP_CONJ] IN_SUBRING_NEG)) THEN
    MP_TAC(ISPECL [`k:A ring`; `d:finite_adele`; `P:A->bool`; `n:num`;
      `t:adic_number`; `SND(x:adele)`] HECKE_GAUSS_SHIFT_INTEGRAL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `gx = Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                           (\e'. norm(FST(x:adele) e') pow 2)))` THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* An integral finite idele has valuations >= 0.                             *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_FINITE_IDELE_VALUATION_POS = prove
 (`!(r:A ring) P (y:finite_adele).
     dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
     ring_unit (finite_adele_ring r) y /\ y IN integral_finite_adeles r
     ==> &0 <= finite_adele_valuation r P y`,
  ASM_SMT_TAC[FINITE_ADELE_VALUATION_INTEGRAL; RING_UNIT_IN_CARRIER;
    FINITE_IDELE_COMPONENT_NONZERO; integral_finite_adeles;
    IN_CARTESIAN_PRODUCT]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication by a unit idele keeps the valuations of the finite part    *)
(* and its integrality.                                                      *)
(* ------------------------------------------------------------------------- *)

let UNIT_IDELE_MUL_VALUATION = prove
 (`!(k:A ring) (u:adele) (x:adele).
     number_field k /\ u IN unit_ideles_outside k {} /\
     ring_unit (adele_ring k) x
     ==> ring_unit (adele_ring k) (ring_mul (adele_ring k) u x) /\
         (SND x IN integral_finite_adeles(ring_of_integers k)
          ==> SND(ring_mul (adele_ring k) u x) IN
              integral_finite_adeles(ring_of_integers k)) /\
         (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
              ==> finite_adele_valuation (ring_of_integers k) P
                    (SND(ring_mul (adele_ring k) u x)) =
                  finite_adele_valuation (ring_of_integers k) P (SND x))`,
  ASM_SMT_TAC[RING_OF_INTEGERS_BASICS; UNIT_IDELES_OUTSIDE_EMPTY;
    RING_UNIT_INTEGRAL_FINITE_ADELES_ALT; RING_UNIT_MUL; CBDRST_ADELE_PARTS;
    ADELE_RING_UNIT_SND; IN_SUBRING_MUL; INTEGRAL_FINITE_ADELES_SUBRING;
    FINITE_IDELE_VALUATION_MUL; FINITE_ADELE_VALUATION_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* If the integral of hh vanishes over every unit-stable set of ideles of    *)
(* positive valuation at P, for each prime P of a finite set t, then it      *)
(* vanishes over every unit-stable set E of ideles with integral finite part *)
(* that some prime of t divides. (Induction on t: E splits by the valuation  *)
(* at one prime.)                                                            *)
(* ------------------------------------------------------------------------- *)

let IDELE_INTEGRAL_VANISH_PRIMES = prove
 (`!(k:A ring) mi (hh:adele->complex).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     measure_integrable mi
      (\x. if ring_unit (adele_ring k) x /\
              SND x IN integral_finite_adeles(ring_of_integers k)
           then hh x else Cx(&0))
     ==> !t. FINITE t
             ==> (!P. P IN t
                      ==> prime_ideal (ring_of_integers k) P /\
                          ~(P = {ring_0 k})) /\
                 (!P ee. P IN t /\
                        (!x. x IN ee
                             ==> ring_unit (adele_ring k) x /\
                                 &0 < finite_adele_valuation
                                        (ring_of_integers k) P (SND x)) /\
                        (!x u. x IN ee /\ u IN unit_ideles_outside k {}
                               ==> ring_mul (adele_ring k) u x IN ee)
                        ==> measure_integral mi
                              (\x. if x IN ee then hh x else Cx(&0)) = Cx(&0))
                 ==> !ee. (!x. x IN ee
                              ==> ring_unit (adele_ring k) x /\
                                  SND x IN integral_finite_adeles
                                            (ring_of_integers k)) /\
                         (!x u. x IN ee /\ u IN unit_ideles_outside k {}
                                ==> ring_mul (adele_ring k) u x IN ee)
                         ==> measure_integral mi
                              (\x. if x IN ee /\
                                      (?P. P IN t /\
                                           ~(finite_adele_valuation
                                              (ring_of_integers k) P
                                              (SND x) = &0))
                                   then hh x else Cx(&0)) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_BASICS) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:A->bool`; `t:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pr") (LABEL_TAC "van")) THEN
  REMOVE_THEN "ih" MP_TAC THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(LABEL_TAC "ih")] THEN
  X_GEN_TAC `ee:adele->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eint") (LABEL_TAC "estab")) THEN
  SUBGOAL_THEN
   `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  ABBREV_TAC
   `E1 = {x:adele | x IN ee /\
                     ~(finite_adele_valuation (ring_of_integers (k:A ring)) P
                         (SND x) = &0)}` THEN
  ABBREV_TAC
   `E0 = {x:adele | x IN ee /\
                     finite_adele_valuation (ring_of_integers (k:A ring)) P
                         (SND x) = &0}` THEN
  ABBREV_TAC
   `E2 = {x:adele | x IN E0 /\
                     ?Q. Q IN t /\
                         ~(finite_adele_valuation (ring_of_integers (k:A ring))
                             Q (SND x) = &0)}` THEN
  (* stability of the three sets under the unit ideles *)
  SUBGOAL_THEN
   `!xx. xx = E1 \/ xx = E0 \/ xx = E2
        ==> (!x:adele. x IN xx
                 ==> x IN ee) /\
            (!x u. x IN xx /\ u IN unit_ideles_outside k {}
                   ==> ring_mul (adele_ring (k:A ring)) u x IN xx)`
  (LABEL_TAC "stab") THENL
   [GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    MAP_EVERY EXPAND_TAC ["E2"; "E0"; "E1"] THEN
    ASM_SMT_TAC[UNIT_IDELE_MUL_VALUATION];
    ALL_TAC] THEN
  (* measurability, and the integrability of hh on the three sets *)
  SUBGOAL_THEN
   `!xx. xx = E1 \/ xx = E0 \/ xx = E2
        ==> measure_integrable mi
              (\x:adele. if x IN xx then (hh:adele->complex) x else Cx(&0))`
  (LABEL_TAC "integ") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "stab" (MP_TAC o SPEC `xx:adele->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`;
                   `unit_ideles_outside (k:A ring) {}`; `xx:adele->bool`]
      IDELE_STABLE_MEASURABLE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[OPEN_IN_UNIT_IDELES_OUTSIDE; UNIT_IDELES_OUTSIDE_RING_1];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`mi:adele measure_space`; `xx:adele->bool`;
      `\x:adele. if ring_unit (adele_ring k) x /\
                     SND x IN integral_finite_adeles(ring_of_integers k)
                  then (hh:adele->complex) x else Cx(&0)`]
      MEASURE_INTEGRABLE_ON_MEASURABLE_SET) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  (* the decomposition *)
  SUBGOAL_THEN
   `(\x:adele. if x IN ee /\
                   (?Q. (Q = P \/ Q IN t) /\
                        ~(finite_adele_valuation (ring_of_integers (k:A ring))
                            Q (SND x) = &0))
                then (hh:adele->complex) x else Cx(&0)) =
    (\x. (if x IN E1 then hh x else Cx(&0)) +
         (if x IN E2 then hh x else Cx(&0)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:adele` THEN
    REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["E2"; "E0"; "E1"] THEN
    REWRITE_TAC[IN_ELIM_THM; TAUT `(p \/ q) /\ r <=> p /\ r \/ q /\ r`;
      EXISTS_OR_THM; UNWIND_THM2] THEN
    ASM_SMT_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mi:adele measure_space`;
    `\x:adele. if x IN E1 then (hh:adele->complex) x else Cx(&0)`;
    `\x:adele. if x IN E2 then (hh:adele->complex) x else Cx(&0)`]
    MEASURE_INTEGRAL_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN USE_THEN "integ" MATCH_MP_TAC THEN REWRITE_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `a = Cx(&0) /\ b = Cx(&0) ==> a + b = Cx(&0)`) THEN
  CONJ_TAC THENL
   [USE_THEN "van" MATCH_MP_TAC THEN EXISTS_TAC `P:A->bool` THEN
    REWRITE_TAC[] THEN
    USE_THEN "stab" (MP_TAC o SPEC `E1:adele->bool`) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k) (x:adele) /\
      SND x IN integral_finite_adeles(ring_of_integers (k:A ring))`
    STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `P:A->bool`;
                   `SND(x:adele)`] INTEGRAL_FINITE_IDELE_VALUATION_POS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(x:adele) IN E1` THEN EXPAND_TAC "E1" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN INT_ARITH_TAC;
    USE_THEN "ih" (MP_TAC o SPEC `E0:adele->bool`) THEN ANTS_TAC THENL
     [ASM_SMT_TAC[];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      X_GEN_TAC `x:adele` THEN EXPAND_TAC "E2" THEN
      REWRITE_TAC[IN_ELIM_THM]]]);;

(* ------------------------------------------------------------------------- *)
(* An idele with integral finite part that is a unit at the primes of d (an  *)
(* integral finite idele) lies in r (1 + d O^) for a unit idele r.           *)
(* ------------------------------------------------------------------------- *)

let INTEGRAL_IDELE_UNIT_CONGRUENCE = prove
 (`!(k:A ring) (d:finite_adele) (x:adele).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> &0 <= finite_adele_valuation (ring_of_integers k) P d) /\
     ring_unit (adele_ring k) x /\
     SND x IN integral_finite_adeles(ring_of_integers k) /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          &0 < finite_adele_valuation (ring_of_integers k) P d
          ==> finite_adele_valuation (ring_of_integers k) P (SND x) = &0)
     ==> ?r. r IN unit_ideles_outside k {} /\
             ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                 SND(ring_mul (adele_ring k) (ring_inv (adele_ring k) r) x) =
                 ring_add (finite_adele_ring(ring_of_integers k))
                  (ring_1(finite_adele_ring(ring_of_integers k)))
                  (ring_mul (finite_adele_ring(ring_of_integers k)) d z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_BASICS) THEN
  ABBREV_TAC
   `sb = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 k}) /\
              &0 < finite_adele_valuation (ring_of_integers k) P
                     (d:finite_adele)}` THEN
  ABBREV_TAC `r:adele = idele_part_at k sb (x:adele)` THEN
  MP_TAC(ISPECL [`k:A ring`; `sb:(A->bool)->bool`; `x:adele`]
    RSZT_PART_AT_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "sb" THEN SIMP_TAC[IN_ELIM_THM];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  MAP_EVERY (fun t -> ASSUME_TAC(MATCH_MP ADELE_RING_UNIT_SND (ASSUME t)))
   [`ring_unit (adele_ring k) (r:adele)`;
    `ring_unit (adele_ring k) (x:adele)`] THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> finite_adele_valuation (ring_of_integers k) P (SND(r:adele)) =
            &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(P:A->bool) IN sb` THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    TRANS_TAC EQ_TRANS
     `finite_adele_valuation (ring_of_integers (k:A ring)) P
        (SND(x:adele))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[finite_adele_valuation];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(P:A->bool) IN sb` THEN EXPAND_TAC "sb" THEN
      SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:adele) IN unit_ideles_outside k {}` ASSUME_TAC THENL
   [ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_EMPTY; FINITE_ADELE_VALUATION_EQ_0];
    ALL_TAC] THEN
  EXISTS_TAC `r:adele` THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `u:adele = ring_mul (adele_ring k) (ring_inv (adele_ring k) r) x` THEN
  SUBGOAL_THEN
   `ring_unit (adele_ring k) (u:adele) /\
    ring_mul (adele_ring k) (r:adele) u = x` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_UNIT_MUL; RING_UNIT_INV; RING_MUL_ASSOC;
     RING_UNIT_IN_CARRIER; RING_MUL_RINV; RING_MUL_LID];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ADELE_RING_UNIT_SND) THEN
  SUBGOAL_THEN
   `ring_mul (finite_adele_ring(ring_of_integers (k:A ring)))
      (SND(r:adele)) (SND(u:adele)) = SND(x:adele)` ASSUME_TAC THENL
   [ASM_SMT_TAC[CBDRST_ADELE_PARTS];
    ALL_TAC] THEN
  MATCH_MP_TAC RSZT_CONG_IMP_INDICATOR THEN
  EXISTS_TAC `sb:(A->bool)->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN EXPAND_TAC "sb" THEN
    ASM_SMT_TAC[];
    EXPAND_TAC "sb" THEN SIMP_TAC[IN_ELIM_THM];
    EXISTS_TAC
     `ring_0(finite_adele_ring(ring_of_integers (k:A ring)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; IN_SUBRING_0];
      ALL_TAC] THEN
    X_GEN_TAC `P:A->bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(P:A->bool) IN sb` THEN EXPAND_TAC "sb" THEN
      SIMP_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_MUL_RZERO; RING_ADD_RZERO; RING_1;
                 RING_UNIT_IN_CARRIER] THEN
    ASM_SMT_TAC[FINITE_ADELE_RING_COMPONENTS;
      DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD; field_of_fractions;
      ADELICGL2_FINITE_ADELE_CARTESIAN; RING_UNIT_IN_CARRIER;
      IN_CARTESIAN_PRODUCT; FINITE_IDELE_COMPONENT_NONZERO;
      INTEGRAL_DOMAIN_MUL_LCANCEL; FIELD_IMP_INTEGRAL_DOMAIN; RING_1;
      RING_MUL_RID];
    ASM_SMT_TAC[FINITE_IDELE_VALUATION_MUL;
      INTEGRAL_FINITE_IDELE_VALUATION_POS]]);;

(* ------------------------------------------------------------------------- *)
(* Two more ring identities.                                                 *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_7 = prove
 (`!r (a:A) b bi x.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        bi IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r b bi = ring_1 r
        ==> ring_mul r (ring_mul r a b) (ring_mul r bi x) = ring_mul r a x`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_8 = prove
 (`!r (u:A) d z z'.
        u IN ring_carrier r /\ d IN ring_carrier r /\
        z IN ring_carrier r /\ z' IN ring_carrier r /\
        ring_mul r u (ring_add r (ring_1 r) (ring_mul r d z')) =
        ring_add r (ring_1 r) (ring_mul r d z)
        ==> u = ring_add r (ring_1 r)
                  (ring_mul r d (ring_sub r z (ring_mul r u z')))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The ideles with integral finite part that are units at the primes of an   *)
(* integral finite idele d are the disjoint union of finitely many           *)
(* translates, by unit ideles r i with infinite part 1, of the ideles with   *)
(* finite part in 1 + d O^.                                                  *)
(* ------------------------------------------------------------------------- *)

let STANDARD_SUPPORT_COSETS = prove
 (`!(k:A ring) (d:finite_adele).
     number_field k /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> &0 <= finite_adele_valuation (ring_of_integers k) P d)
     ==> ?n (r:num->adele).
          (!i. i < n
               ==> r i IN unit_ideles_outside k {} /\
                   FST(r i) = ring_1(infinite_adele_ring k)) /\
          (!x. ring_unit (adele_ring k) x /\
               SND x IN integral_finite_adeles(ring_of_integers k) /\
               (!P. prime_ideal (ring_of_integers k) P /\
                    ~(P = {ring_0 k}) /\
                    &0 < finite_adele_valuation (ring_of_integers k) P d
                    ==> finite_adele_valuation (ring_of_integers k) P
                          (SND x) = &0)
               ==> ?i. i < n /\
                       ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                           SND(ring_mul (adele_ring k)
                                 (ring_inv (adele_ring k) (r i)) x) =
                           ring_add (finite_adele_ring(ring_of_integers k))
                            (ring_1(finite_adele_ring(ring_of_integers k)))
                            (ring_mul
                              (finite_adele_ring(ring_of_integers k)) d z)) /\
          (!x i j z z'.
               ring_unit (adele_ring k) x /\ i < n /\ j < n /\
               z IN integral_finite_adeles(ring_of_integers k) /\
               z' IN integral_finite_adeles(ring_of_integers k) /\
               SND(ring_mul (adele_ring k)
                     (ring_inv (adele_ring k) (r i)) x) =
               ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k)))
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z) /\
               SND(ring_mul (adele_ring k)
                     (ring_inv (adele_ring k) (r j)) x) =
               ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k)))
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z')
               ==> i = j) /\
          (!x i z.
               ring_unit (adele_ring k) x /\ i < n /\
               z IN integral_finite_adeles(ring_of_integers k) /\
               SND(ring_mul (adele_ring k)
                     (ring_inv (adele_ring k) (r i)) x) =
               ring_add (finite_adele_ring(ring_of_integers k))
                (ring_1(finite_adele_ring(ring_of_integers k)))
                (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
               ==> SND x IN integral_finite_adeles(ring_of_integers k) /\
                   !P. prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k}) /\
                       &0 < finite_adele_valuation (ring_of_integers k) P d
                       ==> finite_adele_valuation (ring_of_integers k) P
                             (SND x) = &0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_BASICS) THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN `(oo:finite_adele->bool) subring_of fa` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oo"; "fa"] THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:finite_adele. z IN oo ==> z IN ring_carrier fa` ASSUME_TAC
    THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN `(d:finite_adele) IN oo` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_FINITE_ADELES_NONNEG_VALUATION; RING_UNIT_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL RSZT_CD_COSETS) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:num->adele` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ru")
    (CONJUNCTS_THEN2 (LABEL_TAC "ex") (LABEL_TAC "un")))) THEN
  MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
    UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "sg") THEN
  (* facts on the members of the unit ideles *)
  SUBGOAL_THEN
   `!u:adele. u IN unit_ideles_outside k {}
        ==> ring_unit (adele_ring k) u /\
            u IN ring_carrier(adele_ring k) /\
            ring_inv (adele_ring k) u IN ring_carrier(adele_ring k) /\
            ring_unit (adele_ring k) (ring_inv (adele_ring k) u) /\
            ring_inv (adele_ring k) u IN unit_ideles_outside k {} /\
            ring_mul (adele_ring k) u (ring_inv (adele_ring k) u) =
            ring_1(adele_ring k) /\
            SND u IN oo /\ SND u IN ring_carrier fa`
  (LABEL_TAC "wf") THENL
   [ASM_SMT_TAC[UNIT_IDELES_OUTSIDE_EMPTY;
     RING_UNIT_INTEGRAL_FINITE_ADELES_ALT; RING_UNIT_IN_CARRIER; RING_MUL_RINV;
       IN_SUBGROUP_INV; UNIT_GROUP];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    (* existence *)
    X_GEN_TAC `x:adele` THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL INTEGRAL_IDELE_UNIT_CONGRUENCE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r0:adele` (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z:finite_adele` STRIP_ASSUME_TAC))) THEN
    USE_THEN "ex" (MP_TAC o SPEC `r0:adele`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `z':finite_adele` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN
    ASSUME_TAC(MATCH_MP RING_UNIT_IN_CARRIER (ASSUME
      `ring_unit (adele_ring k) (x:adele)`)) THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) (ring_inv (adele_ring k) ((r:num->adele) i)) x =
      ring_mul (adele_ring k)
        (ring_mul (adele_ring k) (ring_inv (adele_ring k) (r i)) r0)
        (ring_mul (adele_ring k) (ring_inv (adele_ring k) r0) x)`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC TGS_RING_7 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[CBDRST_ADELE_PARTS] THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC
     `ring_add fa (ring_add fa z' z)
                  (ring_mul fa d (ring_mul fa (z':finite_adele) z))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]; ALL_TAC] THEN
    MATCH_MP_TAC RING_CONGRUENCE_ONE_MUL THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1];
    (* uniqueness *)
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    ASSUME_TAC(MATCH_MP RING_UNIT_IN_CARRIER (ASSUME
      `ring_unit (adele_ring k) (x:adele)`)) THEN
    USE_THEN "un" (MATCH_MP_TAC o SPEC `(r:num->adele) j`) THEN
    ASM_SIMP_TAC[] THEN
    ABBREV_TAC
     `w:adele = ring_mul (adele_ring k)
                   (ring_inv (adele_ring k) ((r:num->adele) i)) (r j)` THEN
    SUBGOAL_THEN `(w:adele) IN unit_ideles_outside k {}` ASSUME_TAC THENL
     [ASM_SMT_TAC[IN_SUBGROUP_MUL; UNIT_GROUP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_SMT_TAC[RING_MUL_LINV; IN_SUBGROUP_ID; UNIT_GROUP; adele_ring;
        PROD_RING; RING_MUL_RZERO; RING_ADD_RZERO; IN_SUBRING_0]]
    THEN
    SUBGOAL_THEN
     `ring_mul (adele_ring k) (w:adele)
        (ring_mul (adele_ring k) (ring_inv (adele_ring k) (r (j:num))) x) =
      ring_mul (adele_ring k) (ring_inv (adele_ring k) (r (i:num))) x`
    MP_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC TGS_RING_7 THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `SND:adele->finite_adele`) THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [CBDRST_ADELE_PARTS] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXISTS_TAC `ring_sub fa z (ring_mul fa (SND(w:adele)) z'):finite_adele`
      THEN
    ASM_SMT_TAC[IN_SUBRING_SUB; IN_SUBRING_MUL; TGS_RING_8];
    (* the translates lie in the set *)
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASSUME_TAC(MATCH_MP RING_UNIT_IN_CARRIER (ASSUME
      `ring_unit (adele_ring k) (x:adele)`)) THEN
    ABBREV_TAC
     `a:adele = ring_mul (adele_ring k)
                   (ring_inv (adele_ring k) ((r:num->adele) i)) x` THEN
    SUBGOAL_THEN
     `ring_unit (adele_ring k) (a:adele) /\
      x = ring_mul (adele_ring k) ((r:num->adele) i) a` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN
      ASM_SIMP_TAC[RING_UNIT_MUL; RING_MUL_ASSOC; RING_MUL_LID];
      ALL_TAC] THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    SUBGOAL_THEN `SND(a:adele) IN (oo:finite_adele->bool)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL; IN_SUBRING_1];
      ALL_TAC] THEN
    ASM_SMT_TAC[UNIT_IDELE_MUL_VALUATION;
      FINITE_ADELE_VALUATION_ONE_ADD_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Three more ring identities.                                               *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_9 = prove
 (`!r (e:A) d y x.
        e IN ring_carrier r /\ d IN ring_carrier r /\
        y IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r (ring_mul r e d) y = ring_1 r
        ==> ring_mul r e (ring_mul r d (ring_mul r y x)) = x`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_10 = prove
 (`!r (y:A) t d z.
        y IN ring_carrier r /\ t IN ring_carrier r /\
        d IN ring_carrier r /\ z IN ring_carrier r
        ==> ring_neg r (ring_mul r y
              (ring_mul r t (ring_add r (ring_1 r) (ring_mul r d z)))) =
            ring_add r (ring_neg r (ring_mul r y t))
              (ring_neg r (ring_mul r y (ring_mul r t (ring_mul r d z))))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_11 = prove
 (`!r (e:A) d y t z.
        e IN ring_carrier r /\ d IN ring_carrier r /\
        y IN ring_carrier r /\ t IN ring_carrier r /\ z IN ring_carrier r /\
        ring_mul r (ring_mul r e d) y = ring_1 r
        ==> ring_mul r e (ring_neg r (ring_mul r y
              (ring_mul r t (ring_mul r d z)))) =
            ring_neg r (ring_mul r t z)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral over the ideles with integral finite part of a function hh   *)
(* whose integral vanishes over the unit-stable sets of ideles divisible by  *)
(* a prime of d, and which on the translates r i (1 + d O^) is tau i times a *)
(* function ff supported on 1 + d O^: the sum of the tau i times the         *)
(* integral of ff. (n, r as in STANDARD_SUPPORT_COSETS.)                     *)
(* ------------------------------------------------------------------------- *)

let IDELE_INTEGRAL_UNIT_COSETS = prove
 (`!(k:A ring) mi (d:finite_adele) (hh:adele->complex) (fz:adele->complex)
    n (r:num->adele) (tw:num->complex).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> &0 <= finite_adele_valuation (ring_of_integers k) P d) /\
     (!i. i < n
          ==> r i IN unit_ideles_outside k {} /\
              FST(r i) = ring_1(infinite_adele_ring k)) /\
     (!x. ring_unit (adele_ring k) x /\
          SND x IN integral_finite_adeles(ring_of_integers k) /\
          (!P. prime_ideal (ring_of_integers k) P /\
               ~(P = {ring_0 k}) /\
               &0 < finite_adele_valuation (ring_of_integers k) P d
               ==> finite_adele_valuation (ring_of_integers k) P
                     (SND x) = &0)
          ==> ?i. i < n /\
                  ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      SND(ring_mul (adele_ring k)
                            (ring_inv (adele_ring k) (r i)) x) =
                      ring_add (finite_adele_ring(ring_of_integers k))
                       (ring_1(finite_adele_ring(ring_of_integers k)))
                       (ring_mul
                         (finite_adele_ring(ring_of_integers k)) d z)) /\
     (!x i j z z'.
          ring_unit (adele_ring k) x /\ i < n /\ j < n /\
          z IN integral_finite_adeles(ring_of_integers k) /\
          z' IN integral_finite_adeles(ring_of_integers k) /\
          SND(ring_mul (adele_ring k)
                (ring_inv (adele_ring k) (r i)) x) =
          ring_add (finite_adele_ring(ring_of_integers k))
           (ring_1(finite_adele_ring(ring_of_integers k)))
           (ring_mul (finite_adele_ring(ring_of_integers k)) d z) /\
          SND(ring_mul (adele_ring k)
                (ring_inv (adele_ring k) (r j)) x) =
          ring_add (finite_adele_ring(ring_of_integers k))
           (ring_1(finite_adele_ring(ring_of_integers k)))
           (ring_mul (finite_adele_ring(ring_of_integers k)) d z')
          ==> i = j) /\
     (!x i z.
          ring_unit (adele_ring k) x /\ i < n /\
          z IN integral_finite_adeles(ring_of_integers k) /\
          SND(ring_mul (adele_ring k)
                (ring_inv (adele_ring k) (r i)) x) =
          ring_add (finite_adele_ring(ring_of_integers k))
           (ring_1(finite_adele_ring(ring_of_integers k)))
           (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
          ==> SND x IN integral_finite_adeles(ring_of_integers k) /\
              !P. prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k}) /\
                  &0 < finite_adele_valuation (ring_of_integers k) P d
                  ==> finite_adele_valuation (ring_of_integers k) P
                        (SND x) = &0) /\
     (!P ee. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            &0 < finite_adele_valuation (ring_of_integers k) P d /\
            (!x. x IN ee
                 ==> ring_unit (adele_ring k) x /\
                     &0 < finite_adele_valuation (ring_of_integers k) P
                            (SND x)) /\
            (!x u. x IN ee /\ u IN unit_ideles_outside k {}
                   ==> ring_mul (adele_ring k) u x IN ee)
            ==> measure_integral mi (\x. if x IN ee then hh x else Cx(&0)) =
                Cx(&0)) /\
     (!i x z. i < n /\ ring_unit (adele_ring k) x /\
              z IN integral_finite_adeles(ring_of_integers k) /\
              SND x =
              ring_add (finite_adele_ring(ring_of_integers k))
               (ring_1(finite_adele_ring(ring_of_integers k)))
               (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
              ==> hh(ring_mul (adele_ring k) (r i) x) = tw i * fz x) /\
     (!x. ring_unit (adele_ring k) x /\
          ~(?z. z IN integral_finite_adeles(ring_of_integers k) /\
                SND x =
                ring_add (finite_adele_ring(ring_of_integers k))
                 (ring_1(finite_adele_ring(ring_of_integers k)))
                 (ring_mul (finite_adele_ring(ring_of_integers k)) d z))
          ==> fz x = Cx(&0)) /\
     measure_integrable mi
      (\x. if ring_unit (adele_ring k) x /\
              SND x IN integral_finite_adeles(ring_of_integers k)
           then hh x else Cx(&0))
     ==> measure_integral mi
          (\x. if ring_unit (adele_ring k) x /\
                  SND x IN integral_finite_adeles(ring_of_integers k)
               then hh x else Cx(&0)) =
         vsum {i | i < n} tw * measure_integral mi fz`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "dpos")
    (CONJUNCTS_THEN2 (LABEL_TAC "ru") (CONJUNCTS_THEN2 (LABEL_TAC "ex")
     (CONJUNCTS_THEN2 (LABEL_TAC "un") (CONJUNCTS_THEN2 (LABEL_TAC "in")
      (CONJUNCTS_THEN2 (LABEL_TAC "van") (CONJUNCTS_THEN2 (LABEL_TAC "tr")
       (CONJUNCTS_THEN2 (LABEL_TAC "ff0") (LABEL_TAC "int")))))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_BASICS) THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN
   `left_invariant_measure (unit_group(adele_ring (k:A ring)))
      (mi:adele measure_space) /\
    measure_carrier mi = {x | ring_unit (adele_ring k) x}`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC
     `haar_measure (unit_group(adele_ring (k:A ring))) (idele_topology k)
                   (mi:adele measure_space)` THEN
    SIMP_TAC[haar_measure; left_invariant_measure; UNIT_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC
   `sb = {P | prime_ideal (ring_of_integers (k:A ring)) P /\
              ~(P = {ring_0 k}) /\
              &0 < finite_adele_valuation (ring_of_integers k) P
                     (d:finite_adele)}` THEN
  ABBREV_TAC
   `D0 = {x:adele | ring_unit (adele_ring (k:A ring)) x /\ SND x IN oo}` THEN
  ABBREV_TAC
   `DB = {x:adele | x IN D0 /\
                     ?P. P IN sb /\
                         ~(finite_adele_valuation (ring_of_integers (k:A ring))
                             P (SND x) = &0)}` THEN
  ABBREV_TAC
   `DA = {x:adele | x IN D0 /\
                     ~(?P. P IN sb /\
                           ~(finite_adele_valuation
                               (ring_of_integers (k:A ring)) P (SND x) =
                             &0))}` THEN
  ABBREV_TAC
   `A1 = {x:adele | ring_unit (adele_ring (k:A ring)) x /\
                     ?z. z IN oo /\
                         SND x = ring_add fa (ring_1 fa)
                                   (ring_mul fa (d:finite_adele) z)}` THEN
  SUBGOAL_THEN `FINITE(sb:(A->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{P | prime_ideal (ring_of_integers (k:A ring)) P /\
           ~(P = {ring_0 (ring_of_integers k)}) /\
           ~(finite_adele_valuation (ring_of_integers k) P (d:finite_adele) =
             &0)}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_ADELE_VALUATION_FINITE THEN
      EXPAND_TAC "fa" THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      EXPAND_TAC "sb" THEN ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_SMT_TAC[INT_LT_REFL]];
    ALL_TAC] THEN
  (* stability under the unit ideles, and measurability *)
  SUBGOAL_THEN
   `!xx. xx = D0 \/ xx = DB \/ xx = DA
        ==> (!x:adele. x IN xx ==> x IN D0) /\
            (!x u. x IN xx /\ u IN unit_ideles_outside k {}
                   ==> ring_mul (adele_ring (k:A ring)) u x IN xx)`
  (LABEL_TAC "stab") THENL
   [SUBGOAL_THEN
     `!x:adele u. x IN D0 /\ u IN unit_ideles_outside k {}
          ==> ring_mul (adele_ring (k:A ring)) u x IN D0 /\
              !P. P IN sb
                  ==> finite_adele_valuation (ring_of_integers k) P
                        (SND(ring_mul (adele_ring k) u x)) =
                      finite_adele_valuation (ring_of_integers k) P (SND x)`
    ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["D0"; "sb"; "oo"] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `u:adele`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REMOVE_THEN "un" (K ALL_TAC) THEN ASM_SIMP_TAC[RING_UNIT_MUL] THEN
      ASM_SMT_TAC[UNIT_IDELE_MUL_VALUATION];
      ALL_TAC] THEN
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
    MAP_EVERY EXPAND_TAC ["DA"; "DB"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[] THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!xx. xx = D0 \/ xx = DB \/ xx = DA
        ==> measure_integrable mi
              (\x:adele. if x IN xx then (hh:adele->complex) x else Cx(&0))`
  (LABEL_TAC "integ") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "stab" (MP_TAC o SPEC `xx:adele->bool`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`;
                   `unit_ideles_outside (k:A ring) {}`; `xx:adele->bool`]
      IDELE_STABLE_MEASURABLE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[OPEN_IN_UNIT_IDELES_OUTSIDE;
                   UNIT_IDELES_OUTSIDE_RING_1] THEN
      X_GEN_TAC `x:adele` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:adele) IN D0` MP_TAC THENL
       [ASM_SMT_TAC[]; EXPAND_TAC "D0" THEN SIMP_TAC[IN_ELIM_THM]];
      DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
    MP_TAC(ISPECL [`mi:adele measure_space`; `xx:adele->bool`;
      `\x:adele. if ring_unit (adele_ring k) x /\ SND x IN oo
                  then (hh:adele->complex) x else Cx(&0)`]
      MEASURE_INTEGRABLE_ON_MEASURABLE_SET) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:adele` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(x:adele) IN D0` MP_TAC THENL
     [ASM_SMT_TAC[];
      EXPAND_TAC "D0" THEN SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  (* the decomposition into the part without and with a prime of d *)
  SUBGOAL_THEN
   `(\x:adele. if ring_unit (adele_ring (k:A ring)) x /\ SND x IN oo
                then (hh:adele->complex) x else Cx(&0)) =
    (\x. (if x IN DA then hh x else Cx(&0)) +
         (if x IN DB then hh x else Cx(&0)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `x:adele` THEN
    REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["DA"; "DB"; "D0"] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_CASES_TAC
     `ring_unit (adele_ring (k:A ring)) (x:adele) /\ SND x IN oo` THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID] THEN
    ASM_CASES_TAC
     `?P. P IN sb /\
          ~(finite_adele_valuation (ring_of_integers (k:A ring)) P
              (SND(x:adele)) = &0)` THEN
    ASM_REWRITE_TAC[COMPLEX_ADD_LID; COMPLEX_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mi:adele measure_space`;
    `\x:adele. if x IN DA then (hh:adele->complex) x else Cx(&0)`;
    `\x:adele. if x IN DB then (hh:adele->complex) x else Cx(&0)`]
    MEASURE_INTEGRAL_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN USE_THEN "integ" MATCH_MP_TAC THEN REWRITE_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN
   `measure_integral mi
     (\x:adele. if x IN DB then (hh:adele->complex) x else Cx(&0)) =
    Cx(&0)`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`;
                   `hh:adele->complex`] IDELE_INTEGRAL_VANISH_PRIMES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `sb:(A->bool)->bool`) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "sb" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`P:A->bool`; `ee:adele->bool`] THEN STRIP_TAC THEN
      USE_THEN "van" MATCH_MP_TAC THEN EXISTS_TAC `P:A->bool` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(P:A->bool) IN sb` THEN
      EXPAND_TAC "sb" THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN(MP_TAC o SPEC `D0:adele->bool`) THEN ANTS_TAC THENL
       [USE_THEN "stab" (MP_TAC o SPEC `D0:adele->bool`) THEN
        REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "D0" THEN SIMP_TAC[IN_ELIM_THM];
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
        EXPAND_TAC "DB" THEN REWRITE_TAC[IN_ELIM_THM]]];
    REWRITE_TAC[COMPLEX_ADD_RID]] THEN
  (* facts on the representatives *)
  SUBGOAL_THEN
   `!i. i < n
        ==> ring_unit (adele_ring (k:A ring)) ((r:num->adele) i) /\
            ring_unit (adele_ring k) (ring_inv (adele_ring k) (r i))`
  (LABEL_TAC "runit") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `(r:num->adele) i`]
      UNIT_IDELES_OUTSIDE_EMPTY) THEN
    ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A1:adele->bool) IN measure_sets mi` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`;
      `{u:adele | u IN unit_ideles_outside k {} /\
                   ?z. z IN oo /\
                       SND u = ring_add fa (ring_1 fa)
                                 (ring_mul fa (d:finite_adele) z)}`;
      `A1:adele->bool`] IDELE_STABLE_MEASURABLE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`k:A ring`; `d:finite_adele`] RSZT_CD_OPEN) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`k:A ring`; `{}:(A->bool)->bool`]
          UNIT_IDELES_OUTSIDE_SUBGROUP) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o MATCH_MP IN_SUBGROUP_ID) THEN
        REWRITE_TAC[UNIT_GROUP];
        EXISTS_TAC `ring_0 fa:finite_adele` THEN
        REWRITE_TAC[adele_ring; PROD_RING] THEN ASM_REWRITE_TAC[] THEN
        EXPAND_TAC "oo" THEN
        MP_TAC(ISPEC `ring_of_integers (k:A ring)`
          INTEGRAL_FINITE_ADELES_SUBRING) THEN
        ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[IN_SUBRING_0; RING_MUL_RZERO; RING_ADD_RZERO; RING_1;
                     RING_UNIT_IN_CARRIER]];
      EXPAND_TAC "A1" THEN SIMP_TAC[IN_ELIM_THM];
      EXPAND_TAC "A1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY X_GEN_TAC [`x:adele`; `u:adele`] THEN
      DISCH_THEN(CONJUNCTS_THEN2
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `z:finite_adele` STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `z':finite_adele` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`k:A ring`; `u:adele`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[RING_UNIT_MUL] THEN
      REWRITE_TAC[CBDRST_ADELE_PARTS] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPEC `ring_of_integers (k:A ring)`
        INTEGRAL_FINITE_ADELES_SUBRING) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `(d:finite_adele) IN ring_carrier fa /\ z IN ring_carrier fa /\
        z' IN ring_carrier fa`
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "fa" THEN ASM_SIMP_TAC[RING_UNIT_IN_CARRIER] THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP SUBRING_OF_IMP_SUBSET) THEN
        REWRITE_TAC[SUBSET] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]);
        ALL_TAC] THEN
      SUBGOAL_THEN `(d:finite_adele) IN oo` ASSUME_TAC THENL
       [EXPAND_TAC "oo" THEN
        MATCH_MP_TAC INTEGRAL_FINITE_ADELES_NONNEG_VALUATION THEN
        ASM_SIMP_TAC[] THEN EXPAND_TAC "fa" THEN
        ASM_SIMP_TAC[RING_UNIT_IN_CARRIER];
        ALL_TAC] THEN
      EXISTS_TAC
       `ring_add fa (ring_add fa z' z)
                    (ring_mul fa d (ring_mul fa (z':finite_adele) z))` THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC[IN_SUBRING_ADD; IN_SUBRING_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC RING_CONGRUENCE_ONE_MUL THEN
      ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_1]];
    ALL_TAC] THEN
  (* the part without a prime of d: the translates of 1 + d O^ *)
  MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `mi:adele measure_space`;
    `A1:adele->bool`; `DA:adele->bool`; `hh:adele->complex`;
    `r:num->adele`; `n:num`] MEASURE_INTEGRAL_FINITE_TRANSLATES_SUM) THEN
  REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM; SUBSET] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      EXPAND_TAC "A1" THEN SIMP_TAC[IN_ELIM_THM];
      MAP_EVERY EXPAND_TAC ["DA"; "D0"] THEN SIMP_TAC[IN_ELIM_THM];
      ASM_SIMP_TAC[];
      X_GEN_TAC `x:adele` THEN MAP_EVERY EXPAND_TAC ["DA"; "D0"; "sb"] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      USE_THEN "ex" (MP_TAC o SPEC `x:adele`) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `i:num` THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `z:finite_adele` STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "A1" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[RING_UNIT_MUL];
        EXISTS_TAC `z:finite_adele` THEN ASM_REWRITE_TAC[]];
      EXPAND_TAC "A1" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN USE_THEN "un" MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`x:adele`; `z:finite_adele`; `z':finite_adele`]
        THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`x:adele`; `i:num`] THEN EXPAND_TAC "A1" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
         (X_CHOOSE_THEN `z:finite_adele` STRIP_ASSUME_TAC)))) THEN
      USE_THEN "in" (MP_TAC o SPECL [`x:adele`; `i:num`; `z:finite_adele`])
        THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
      MAP_EVERY EXPAND_TAC ["DA"; "D0"; "sb"] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[];
      USE_THEN "integ" MATCH_MP_TAC THEN REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!i:num. i < n
        ==> measure_integral mi
             (\x:adele. if x IN A1
                         then (hh:adele->complex)
                              (ring_mul (adele_ring (k:A ring))
                                 ((r:num->adele) i) x)
                         else Cx(&0)) =
            (tw:num->complex) i * measure_integral mi (fz:adele->complex)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS
     `measure_integral mi (\x:adele. (tw:num->complex) i * fz x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `x:adele` THEN DISCH_TAC THEN EXPAND_TAC "A1" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THENL
       [FIRST_X_ASSUM(X_CHOOSE_THEN `z:finite_adele` STRIP_ASSUME_TAC) THEN
        USE_THEN "tr" MATCH_MP_TAC THEN EXISTS_TAC `z:finite_adele` THEN
        ASM_REWRITE_TAC[];
        CONV_TAC SYM_CONV THEN REWRITE_TAC[COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
        USE_THEN "ff0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum {i:num | i < n}
         (\i. tw i * measure_integral mi (fz:adele->complex))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN REMOVE_THEN "un" (K ALL_TAC) THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_NUMSEG_LT] THEN REWRITE_TAC[ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the dual side on a translate r (1 + d O^), r a unit      *)
(* idele with infinite part 1: psi_fin(-(r x / (e d))) = psi_fin(-(r / (e    *)
(* d))) there, since e generates the inverse of the dual lattice.            *)
(* ------------------------------------------------------------------------- *)

let TATE_DUAL_COSET_VALUE = prove
 (`!(k:A ring) (psi:adele->complex) (chi:adele->complex) (d:finite_adele)
    (e:finite_adele) (r:adele) (x:adele) z s.
     number_field k /\ adelic_additive_character k psi /\
     hecke_character k chi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!w. w IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
          ring_mul (finite_adele_ring(ring_of_integers k)) e w IN
          integral_finite_adeles(ring_of_integers k)
          ==> psi(ring_0(infinite_adele_ring k),w) = Cx(&1)) /\
     r IN unit_ideles_outside k {} /\
     FST r = ring_1(infinite_adele_ring k) /\
     ring_unit (adele_ring k) x /\
     z IN integral_finite_adeles(ring_of_integers k) /\
     SND x = ring_add (finite_adele_ring(ring_of_integers k))
               (ring_1(finite_adele_ring(ring_of_integers k)))
               (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
     ==> Cx(exp(--pi * sum (complex_embeddings k)
                 (\e. norm(FST(ring_mul (adele_ring k) r x) e) pow 2))) *
         psi(ring_0(infinite_adele_ring k),
             ring_neg (finite_adele_ring(ring_of_integers k))
              (ring_mul (finite_adele_ring(ring_of_integers k))
                (ring_inv (finite_adele_ring(ring_of_integers k))
                  (ring_mul (finite_adele_ring(ring_of_integers k)) e d))
                (SND(ring_mul (adele_ring k) r x)))) *
         chi(ring_mul (adele_ring k) r x) *
         Cx(idele_norm k (ring_mul (adele_ring k) r x)) cpow s =
         (chi r *
          psi(ring_0(infinite_adele_ring k),
              ring_neg (finite_adele_ring(ring_of_integers k))
               (ring_mul (finite_adele_ring(ring_of_integers k))
                 (ring_inv (finite_adele_ring(ring_of_integers k))
                   (ring_mul (finite_adele_ring(ring_of_integers k)) e d))
                 (SND r)))) *
         (Cx(exp(--pi * sum (complex_embeddings k)
                              (\e. norm(FST x e) pow 2))) * Cx(&1)) *
         chi x * Cx(idele_norm k x) cpow s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `r:adele`] UNIT_IDELES_OUTSIDE_EMPTY) THEN
  ASM_REWRITE_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSZT_HECKE_FACTS) THEN
  ASSUME_TAC(MATCH_MP RING_UNIT_IN_CARRIER (ASSUME
    `ring_unit (adele_ring k) (x:adele)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; REAL_MUL_LID; CBDRST_ADELE_PARTS;
    RING_MUL_LID; IDELE_NORM_INTEGRAL_UNITS;
      RING_UNIT_INTEGRAL_FINITE_ADELES_ALT] THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN `(oo:finite_adele->bool) subring_of fa` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["oo"; "fa"] THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv fa (ring_mul fa (e:finite_adele) d) IN ring_carrier fa /\
    SND(r:adele) IN ring_carrier fa /\
    e IN ring_carrier fa /\ d IN ring_carrier fa /\ z IN ring_carrier fa /\
    ring_mul fa (ring_mul fa e d) (ring_inv fa (ring_mul fa e d)) =
    ring_1 fa`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_INV; RING_UNIT_IN_CARRIER; RING_MUL_RINV; RING_UNIT_MUL;
     subring_of];
    ALL_TAC] THEN
  ABBREV_TAC `y1:finite_adele = ring_inv fa (ring_mul fa e d)` THEN
  ASM_SIMP_TAC[TGS_RING_10] THEN
  SUBGOAL_THEN
   `ring_mul fa (SND(r:adele)) (ring_mul fa (d:finite_adele) z) IN
     ring_carrier fa` ASSUME_TAC THENL [ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `psi:adele->complex`;
    `ring_neg fa (ring_mul fa (y1:finite_adele) (SND(r:adele)))`;
    `ring_neg fa (ring_mul fa (y1:finite_adele)
       (ring_mul fa (SND(r:adele)) (ring_mul fa d z)))`]
    ADELIC_CHARACTER_FINITE_ADDITIVE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_NEG; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[RING_NEG; RING_MUL; TGS_RING_11; IN_SUBRING_NEG;
    IN_SUBRING_MUL] THEN
  ABBREV_TAC
   `gx = Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                           (\e'. norm(FST(x:adele) e') pow 2)))` THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The integrand of the dual side after the translation by the idele         *)
(* (1,1/(e d)): the dual lattice of d O^ becomes O^.                         *)
(* ------------------------------------------------------------------------- *)

let TATE_DUAL_TRANSLATE_VALUE = prove
 (`!(k:A ring) (psi:adele->complex) (chi:adele->complex) (d:finite_adele)
    (e:finite_adele) (x:adele) s.
     number_field k /\ hecke_character k chi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!w. w IN ring_carrier(finite_adele_ring(ring_of_integers k))
          ==> ((!z. z IN integral_finite_adeles(ring_of_integers k)
                    ==> psi(ring_0(infinite_adele_ring k),
                            ring_mul (finite_adele_ring(ring_of_integers k))
                              w z) = Cx(&1)) <=>
               ring_mul (finite_adele_ring(ring_of_integers k)) e w IN
               integral_finite_adeles(ring_of_integers k))) /\
     ring_unit (adele_ring k) x
     ==> (Cx(exp(--pi * sum (complex_embeddings k)
           (\e'. norm(FST(ring_mul (adele_ring k)
                  (ring_1(infinite_adele_ring k),
                   ring_inv (finite_adele_ring(ring_of_integers k))
                    (ring_mul (finite_adele_ring(ring_of_integers k)) e d))
                  x) e') pow 2))) *
          (if !z. z IN integral_finite_adeles(ring_of_integers k)
                  ==> psi(ring_0(infinite_adele_ring k),
                          ring_mul (finite_adele_ring(ring_of_integers k))
                           (ring_mul (finite_adele_ring(ring_of_integers k))
                             d
                             (SND(ring_mul (adele_ring k)
                               (ring_1(infinite_adele_ring k),
                                ring_inv
                                 (finite_adele_ring(ring_of_integers k))
                                 (ring_mul
                                   (finite_adele_ring(ring_of_integers k))
                                   e d))
                               x))) z) = Cx(&1)
           then psi(ring_0(infinite_adele_ring k),
                    ring_neg (finite_adele_ring(ring_of_integers k))
                     (SND(ring_mul (adele_ring k)
                       (ring_1(infinite_adele_ring k),
                        ring_inv (finite_adele_ring(ring_of_integers k))
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                           e d))
                       x)))
           else Cx(&0))) *
         chi(ring_mul (adele_ring k)
              (ring_1(infinite_adele_ring k),
               ring_inv (finite_adele_ring(ring_of_integers k))
                (ring_mul (finite_adele_ring(ring_of_integers k)) e d))
              x) *
         Cx(idele_norm k
             (ring_mul (adele_ring k)
               (ring_1(infinite_adele_ring k),
                ring_inv (finite_adele_ring(ring_of_integers k))
                 (ring_mul (finite_adele_ring(ring_of_integers k)) e d))
               x)) cpow s =
         (chi(ring_1(infinite_adele_ring k),
              ring_inv (finite_adele_ring(ring_of_integers k))
               (ring_mul (finite_adele_ring(ring_of_integers k)) e d)) *
          Cx(idele_norm k
              (ring_1(infinite_adele_ring k),
               ring_inv (finite_adele_ring(ring_of_integers k))
                (ring_mul (finite_adele_ring(ring_of_integers k)) e d)))
          cpow s) *
         (if ring_unit (adele_ring k) x /\
             SND x IN integral_finite_adeles(ring_of_integers k)
          then Cx(exp(--pi * sum (complex_embeddings k)
                                 (\e'. norm(FST x e') pow 2))) *
               psi(ring_0(infinite_adele_ring k),
                   ring_neg (finite_adele_ring(ring_of_integers k))
                    (ring_mul (finite_adele_ring(ring_of_integers k))
                      (ring_inv (finite_adele_ring(ring_of_integers k))
                        (ring_mul (finite_adele_ring(ring_of_integers k))
                          e d))
                      (SND x))) *
               chi x * Cx(idele_norm k x) cpow s
          else Cx(&0))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN
   `ring_inv fa (ring_mul fa (e:finite_adele) d) IN ring_carrier fa /\
    ring_unit fa (ring_inv fa (ring_mul fa e d)) /\
    e IN ring_carrier fa /\ d IN ring_carrier fa /\
    ring_mul fa (ring_mul fa e d) (ring_inv fa (ring_mul fa e d)) =
    ring_1 fa`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                 RING_UNIT_MUL; RING_UNIT_INV];
    ALL_TAC] THEN
  ABBREV_TAC `y1:finite_adele = ring_inv fa (ring_mul fa e d)` THEN
  ABBREV_TAC
   `a1:adele = (ring_1(infinite_adele_ring (k:A ring)),y1:finite_adele)` THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (a1:adele)` ASSUME_TAC THENL
   [ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FST(a1:adele) = ring_1(infinite_adele_ring (k:A ring)) /\
    SND a1 = (y1:finite_adele)`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "a1" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSZT_HECKE_FACTS) THEN
  ASSUME_TAC(MATCH_MP RING_UNIT_IN_CARRIER (ASSUME
    `ring_unit (adele_ring k) (x:adele)`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THEN
  SUBGOAL_THEN `SND(x:adele) IN ring_carrier fa` ASSUME_TAC THENL
   [EXPAND_TAC "fa" THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[IDELE_NORM_MUL; CX_MUL; CPOW_MUL_REAL; REAL_CX; RE_CX;
    REAL_LT_IMP_LE; IDELE_NORM_POS; CBDRST_ADELE_PARTS; RING_MUL_LID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `ring_mul fa (d:finite_adele) (ring_mul fa y1 (SND(x:adele)))`) THEN
  ASM_SIMP_TAC[RING_MUL] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[TGS_RING_9] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `gx = Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                           (\e'. norm(FST(x:adele) e') pow 2)))` THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The dual side: for a Hecke character chi whose conductor exponents are    *)
(* the valuations of the finite idele d, the zeta integral of the dual       *)
(* standard function is a constant times (|disc k| / |d|)^s times the zeta   *)
(* integral of the standard function, at every s where the dual integrand is *)
(* integrable.                                                               *)
(* ------------------------------------------------------------------------- *)

let TATE_ZETA_STANDARD_DUAL = prove
 (`!(k:A ring) mi (psi:adele->complex) (chi:adele->complex) (d:finite_adele).
     number_field k /\
     haar_measure (unit_group(adele_ring k)) (idele_topology k) mi /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     hecke_character k chi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P d =
              &(local_character_conductor (ring_of_integers k) P
                  (hecke_local_character k chi P)))
     ==> ?c. !s. measure_integrable mi
                  (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                          (\e. norm(FST x e) pow 2))) *
                        (if !z. z IN integral_finite_adeles
                                      (ring_of_integers k)
                                ==> psi(ring_0(infinite_adele_ring k),
                                        ring_mul
                                         (finite_adele_ring
                                           (ring_of_integers k))
                                         (ring_mul
                                           (finite_adele_ring
                                             (ring_of_integers k))
                                           d (SND x)) z) = Cx(&1)
                         then psi(ring_0(infinite_adele_ring k),
                                  ring_neg
                                   (finite_adele_ring(ring_of_integers k))
                                   (SND x))
                         else Cx(&0))) *
                       chi x * Cx(idele_norm k x) cpow s)
                 ==> measure_integral mi
                      (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                              (\e. norm(FST x e) pow 2))) *
                            (if !z. z IN integral_finite_adeles
                                          (ring_of_integers k)
                                    ==> psi(ring_0(infinite_adele_ring k),
                                            ring_mul
                                             (finite_adele_ring
                                               (ring_of_integers k))
                                             (ring_mul
                                               (finite_adele_ring
                                                 (ring_of_integers k))
                                               d (SND x)) z) = Cx(&1)
                             then psi(ring_0(infinite_adele_ring k),
                                      ring_neg
                                       (finite_adele_ring
                                         (ring_of_integers k))
                                       (SND x))
                             else Cx(&0))) *
                           chi x * Cx(idele_norm k x) cpow s) =
                     c *
                     Cx(abs(real_of_int(number_field_discriminant k)) /
                        finite_idele_norm (ring_of_integers k) d) cpow s *
                     measure_integral mi
                      (\x. (Cx(exp(--pi * sum (complex_embeddings k)
                                              (\e. norm(FST x e) pow 2))) *
                            (if ?z. z IN integral_finite_adeles
                                          (ring_of_integers k) /\
                                    SND x =
                                    ring_add
                                     (finite_adele_ring(ring_of_integers k))
                                     (ring_1
                                       (finite_adele_ring
                                         (ring_of_integers k)))
                                     (ring_mul
                                       (finite_adele_ring
                                         (ring_of_integers k)) d z)
                             then Cx(&1) else Cx(&0))) *
                           chi x * Cx(idele_norm k x) cpow s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_OF_INTEGERS_BASICS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:finite_adele` STRIP_ASSUME_TAC o
    MATCH_MP FINITE_IDELE_DIFFERENT_EXISTS) THEN
  MP_TAC(ISPECL [`k:A ring`; `psi:adele->complex`; `e:finite_adele`]
    FINITE_ADELE_CHARACTER_DUAL_DIFFERENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dual") THEN
  MP_TAC(SPEC_ALL FINITE_IDELE_NORM_DIFFERENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!P. prime_ideal (ring_of_integers (k:A ring)) P /\ ~(P = {ring_0 k})
        ==> &0 <= finite_adele_valuation (ring_of_integers k) P
          (d:finite_adele)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[INT_POS]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL STANDARD_SUPPORT_COSETS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `r:num->adele`
   (CONJUNCTS_THEN2 (LABEL_TAC "ru") (CONJUNCTS_THEN2 (LABEL_TAC "ex")
     (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "in")))))) THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  DISCH_THEN(fun cun ->
  SUBGOAL_THEN
   `ring_inv fa (ring_mul fa (e:finite_adele) d) IN ring_carrier fa /\
    ring_unit fa (ring_inv fa (ring_mul fa e d)) /\
    e IN ring_carrier fa /\ d IN ring_carrier fa /\
    ring_unit fa (ring_mul fa e d) /\
    ring_mul fa (ring_mul fa e d) (ring_inv fa (ring_mul fa e d)) =
    ring_1 fa`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                 RING_UNIT_MUL; RING_UNIT_INV];
    ALL_TAC] THEN
  ABBREV_TAC `y1:finite_adele = ring_inv fa (ring_mul fa e d)` THEN
  ABBREV_TAC
   `a1:adele = (ring_1(infinite_adele_ring (k:A ring)),y1:finite_adele)` THEN
  EXISTS_TAC
   `(chi:adele->complex) a1 *
    vsum {i:num | i < n}
         (\i. chi((r:num->adele) i) *
              (psi:adele->complex)
              (ring_0(infinite_adele_ring k),
               ring_neg fa (ring_mul fa y1 (SND(r i)))))` THEN
  X_GEN_TAC `s:complex` THEN DISCH_THEN(LABEL_TAC "gint") THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RSZT_HECKE_FACTS) THEN
  SUBGOAL_THEN
   `left_invariant_measure (unit_group(adele_ring (k:A ring)))
      (mi:adele measure_space) /\
    measure_carrier mi = {x | ring_unit (adele_ring k) x}`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure; UNIT_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit (adele_ring k) (a1:adele)` ASSUME_TAC THENL
   [ASM_SMT_TAC[adele_ring; RING_UNIT_PROD_RING; RING_UNIT_1];
    ALL_TAC] THEN
  (* the norm of the translating idele *)
  SUBGOAL_THEN
   `idele_norm k (a1:adele) =
    abs(real_of_int(number_field_discriminant (k:A ring))) /
    finite_idele_norm (ring_of_integers k) (d:finite_adele)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `infinite_idele_norm k (ring_1(infinite_adele_ring (k:A ring))) = &1`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL
       [`k:A ring`; `(ring_1(infinite_adele_ring (k:A ring)),ring_1 fa):adele`]
        IDELE_NORM_INTEGRAL_UNITS) THEN
      ASM_SMT_TAC[FINITE_IDELE_NORM_INTEGRAL_UNITS;
        INTEGRAL_FINITE_ADELES_SUBRING; idele_norm;
        RING_UNIT_INTEGRAL_FINITE_ADELES_ALT; IN_SUBRING_1; RING_UNIT_1;
        RING_INV_1];
      ALL_TAC] THEN
    EXPAND_TAC "a1" THEN ASM_SIMP_TAC[idele_norm; REAL_MUL_LID] THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`;
                   `ring_mul fa (e:finite_adele) d`; `y1:finite_adele`]
      FINITE_IDELE_NORM_MUL) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `e:finite_adele`;
      `d:finite_adele`] FINITE_IDELE_NORM_MUL) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `ring_1 fa:finite_adele`]
      FINITE_IDELE_NORM_INTEGRAL_UNITS) THEN
    MP_TAC(ISPECL [`ring_of_integers (k:A ring)`; `d:finite_adele`]
      FINITE_IDELE_NORM_POS) THEN
    MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      INTEGRAL_FINITE_ADELES_SUBRING) THEN
    ASM_SIMP_TAC[RING_UNIT_INTEGRAL_FINITE_ADELES_ALT;
      RING_OF_INTEGERS_FINITE_QUOTIENT; PRIME_IMP_RING_IDEAL] THEN
    DISCH_TAC THEN
    ASM_SIMP_TAC[IN_SUBRING_1; RING_UNIT_1; RING_INV_1] THEN
    DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC
     `&0 < finite_idele_norm (ring_of_integers (k:A ring)) (d:finite_adele)`
       THEN
    ASM_CASES_TAC
     `abs(real_of_int(number_field_discriminant (k:A ring))) = &0`
    THENL
     [ASM_SIMP_TAC[REAL_INV_0; REAL_MUL_LZERO; REAL_OF_NUM_EQ; ARITH_EQ];
      POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  (* the translation by a1 *)
  ABBREV_TAC
   `rr = \x:adele.
      if ring_unit (adele_ring (k:A ring)) x /\ SND x IN oo
      then Cx(exp(--pi * sum (complex_embeddings k)
                             (\e'. norm(FST x e') pow 2))) *
           (psi:adele->complex)
           (ring_0(infinite_adele_ring k),
            ring_neg fa (ring_mul fa y1 (SND x))) *
           (chi:adele->complex) x * Cx(idele_norm k x) cpow s
      else Cx(&0)` THEN
  ABBREV_TAC `q1 = (chi:adele->complex) a1 * Cx(idele_norm k a1) cpow s` THEN
  SUBGOAL_THEN `~(q1 = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_ENTIRE; CPOW_EQ_0; CX_INJ; IDELE_NORM_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`unit_group(adele_ring (k:A ring))`; `mi:adele measure_space`;
    `a1:adele`;
    `\x:adele.
       (Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e. norm(FST x e) pow 2))) *
        (if !z. z IN oo
                ==> (psi:adele->complex)
                    (ring_0(infinite_adele_ring k),
                     ring_mul fa (ring_mul fa d (SND x)) z) = Cx(&1)
         then psi(ring_0(infinite_adele_ring k),ring_neg fa (SND x))
         else Cx(&0))) *
       (chi:adele->complex) x * Cx(idele_norm k x) cpow s`]
    CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
  ASM_REWRITE_TAC[UNIT_GROUP; IN_ELIM_THM] THEN
  MP_TAC(ISPECL [`mi:adele measure_space`;
    `\x:adele.
       (Cx(exp(--pi * sum (complex_embeddings (k:A ring))
            (\e. norm(FST(ring_mul (adele_ring k) a1 x) e) pow 2))) *
        (if !z. z IN oo
                ==> (psi:adele->complex)
                    (ring_0(infinite_adele_ring k),
                     ring_mul fa
                      (ring_mul fa d (SND(ring_mul (adele_ring k) a1 x)))
                      z) = Cx(&1)
         then psi(ring_0(infinite_adele_ring k),
                  ring_neg fa (SND(ring_mul (adele_ring k) a1 x)))
         else Cx(&0))) *
       (chi:adele->complex) (ring_mul (adele_ring k) a1 x) *
       Cx(idele_norm k (ring_mul (adele_ring k) a1 x)) cpow s`;
    `\x:adele. q1 * (rr:adele->complex) x`] MEASURE_INTEGRAL_EQ_ON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:adele` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["rr"; "q1"; "a1"; "y1"; "oo"; "fa"] THEN
    MATCH_MP_TAC TATE_DUAL_TRANSLATE_VALUE THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC) THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN;
    MEASURE_INTEGRABLE_COMPLEX_LMUL_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  (* psi_fin is trivial on e^-1 O^ *)
  SUBGOAL_THEN
   `!w:finite_adele. w IN ring_carrier fa /\ ring_mul fa e w IN oo
        ==> (psi:adele->complex)(ring_0(infinite_adele_ring k),w) = Cx(&1)`
  (LABEL_TAC "eprop") THENL
   [ASM_SMT_TAC[RING_MUL_RID; INTEGRAL_FINITE_ADELES_SUBRING; IN_SUBRING_1];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `mi:adele measure_space`; `d:finite_adele`;
    `\x:adele.
        Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                          (\e'. norm(FST x e') pow 2))) *
        (psi:adele->complex)
        (ring_0(infinite_adele_ring k),
         ring_neg fa (ring_mul fa y1 (SND x))) *
        (chi:adele->complex) x * Cx(idele_norm k x) cpow s`;
    `\x:adele.
        (Cx(exp(--pi * sum (complex_embeddings (k:A ring))
                           (\e. norm(FST x e) pow 2))) *
         (if ?z. z IN oo /\
                 SND x = ring_add fa (ring_1 fa) (ring_mul fa (d:finite_adele)
                   z) then Cx(&1) else Cx(&0))) *
        (chi:adele->complex) x * Cx(idele_norm k x) cpow s`;
    `n:num`; `r:num->adele`;
    `\i. (chi:adele->complex)((r:num->adele) i) *
         (psi:adele->complex)
         (ring_0(infinite_adele_ring (k:A ring)),
          ring_neg fa (ring_mul fa y1 (SND(r i))))`]
    IDELE_INTEGRAL_UNIT_COSETS) THEN
  ASM_REWRITE_TAC[cun] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN
      MAP_EVERY EXPAND_TAC ["y1"; "fa"] THEN
      MATCH_MP_TAC HECKE_GAUSS_INTEGRAL_VANISH THEN
      EXISTS_TAC `P:A->bool` THEN ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `?z. z IN oo /\
            SND(x:adele) =
            ring_add fa (ring_1 fa) (ring_mul fa (d:finite_adele) z)`
       (fun th -> REWRITE_TAC[th])
      THENL [EXISTS_TAC `z:finite_adele` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXPAND_TAC ["y1"; "fa"] THEN
      MATCH_MP_TAC TATE_DUAL_COSET_VALUE THEN EXISTS_TAC `z:finite_adele` THEN
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO]];
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "q1" THEN
    CONV_TAC COMPLEX_RING]));;

(* ========================================================================= *)
(* PART 4. The Fourier transforms of the standard functions.                 *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The transform of the tensor of the Gaussian with parameter pi and a       *)
(* Schwartz-Bruhat function h of the finite adeles, for a character with     *)
(* standard infinite part: a constant times the same Gaussian times the      *)
(* finite transform of h for a Haar measure nu of the finite adeles.         *)
(* ------------------------------------------------------------------------- *)

let GAUSSIAN_TENSOR_FOURIER_FINITE = prove
 (`!(k:A ring) m (psi:adele->complex).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e)))))
     ==> ?cm nu.
           &0 < cm /\
           haar_measure
            (ring_additive_group(finite_adele_ring(ring_of_integers k)))
            (finite_adele_topology(ring_of_integers k)) nu /\
           !h w. schwartz_bruhat (finite_adele_topology (ring_of_integers k))
                                 h /\
                 w IN ring_carrier(adele_ring k)
                 ==> measure_integral m
                      (\v. psi(ring_neg (adele_ring k)
                                 (ring_mul (adele_ring k) v w)) *
                           Cx(exp(--pi * sum (complex_embeddings k)
                                             (\e. norm(FST v e) pow 2))) *
                           h(SND v)) =
                     Cx cm *
                     Cx(exp(--pi * sum (complex_embeddings k)
                                       (\e. norm(FST w e) pow 2))) *
                     measure_integral nu
                      (\v. psi(ring_0 (infinite_adele_ring k),
                               ring_neg (finite_adele_ring(ring_of_integers k))
                                (ring_mul
                                  (finite_adele_ring(ring_of_integers k))
                                  v (SND w))) *
                           h v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `mi:((A->complex)->complex)measure_space` o
    MATCH_MP INFINITE_ADELE_RING_HAAR) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `nu:finite_adele measure_space`
    (ASSUME_TAC o CONJUNCT1) o MATCH_MP FINITE_ADELE_RING_HAAR) THEN
  MP_TAC(SPEC_ALL APSB_MSI_PT_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c0:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pt"))) THEN
  MP_TAC(SPEC_ALL APSB_MSI_MU_HAAR) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `mq = pushforward_measure (mixed_space_map (k:A ring))
           (ring_carrier(mixed_space_ring k))
           (mi:((A->complex)->complex)measure_space)` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`real_infinite_places (k:A ring)`; `complex_infinite_places (k:A ring)`;
    `mq:mixed_space_point measure_space`] CBDRST_MSI_FT_GAU_C) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NUMBER_FIELD_MIXED_SHAPE; GSYM MIXED_SPACE_RING_SHAPE;
                 GSYM MIXED_SPACE_TOPOLOGY_SHAPE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MIXED_SPACE_RING_SHAPE] THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ga"))) THEN
  MAP_EVERY EXISTS_TAC [`c0 * c1:real`; `nu:finite_adele measure_space`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `measure_integral m (\v:adele. (psi:adele->complex)
    (ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
    (\x:mixed_space_point. Cx(exp(--(pi * (sum
    (real_infinite_places k) (\v. FST x v pow 2) + sum (complex_infinite_places
    k) (\v. &2 * norm(SND x v) pow 2)))))) (mixed_space_map k (FST v)) *
    (h:finite_adele->complex)(SND v))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[APSB_INTEQ; CBDRST_HAAR_MEASURE_CARRIER;
     INFINITE_ADELE_NORM_SUM_MIXED; CBDRST_ADELE_PARTS];
    ALL_TAC] THEN
  USE_THEN "pt" (MP_TAC o SPECL
   [`\x:mixed_space_point.
       Cx(exp(--(pi * (sum (real_infinite_places (k:A ring))
                           (\v. FST x v pow 2) +
                       sum (complex_infinite_places k)
                           (\v. &2 * norm(SND x v) pow 2)))))`;
    `h:finite_adele->complex`; `w:adele`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`k:A ring`; `pi`; `&2 * pi`] MIXED_SCHWARTZ_GAUSSIAN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[PI_POS] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  USE_THEN "ga" (MP_TAC o SPEC `mixed_space_map k (FST(w:adele))`) THEN
  SUBGOAL_THEN `FST(w:adele) IN ring_carrier(infinite_adele_ring k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CBDRST_ADELE_PARTS];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[GSYM INFINITE_ADELE_NORM_SUM_MIXED; REAL_MUL_LNEG; CX_MUL;
    COMPLEX_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The lattice y O^ of the finite adeles, y a finite idele: it is open and   *)
(* has finite positive Haar measure.                                         *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_LATTICE_MEASURE = prove
 (`!(k:A ring) nu (y:finite_adele).
     number_field k /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     ring_unit (finite_adele_ring(ring_of_integers k)) y
     ==> {v | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                  v = ring_mul (finite_adele_ring(ring_of_integers k)) y z}
         IN measure_finite nu /\
         &0 < measure_value nu
               {v | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                        v = ring_mul (finite_adele_ring(ring_of_integers k))
                              y z}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  FIRST_ASSUM(ASSUME_TAC o
    MATCH_MP RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    TOPSPACE_FINITE_ADELE_TOPOLOGY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  REWRITE_TAC[subring_of] THEN STRIP_TAC THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `fat = finite_adele_topology(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  MP_TAC(ISPECL [`fa:finite_adele ring`; `fat:finite_adele topology`;
    `y:finite_adele`] CBDRST_TOPOLOGICAL_RING_MUL_UNIT) THEN
  ASM_REWRITE_TAC[homeomorphic_maps] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  ABBREV_TAC
   `lam = {v:finite_adele | ?z. z IN oo /\ v = ring_mul fa (y:finite_adele)
     z}` THEN
  SUBGOAL_THEN `compact_in fat (lam:finite_adele->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `lam = IMAGE (\a:finite_adele. ring_mul fa (y:finite_adele) a) oo`
    SUBST1_TAC THENL
     [EXPAND_TAC "lam" THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      MESON_TAC[];
      ASM_SMT_TAC[IMAGE_COMPACT_IN; COMPACT_IN_INTEGRAL_FINITE_ADELES]];
    ALL_TAC] THEN
  SUBGOAL_THEN `open_in fat (lam:finite_adele->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `lam = {v:finite_adele | v IN topspace fat /\
                        (\a. ring_mul fa (ring_inv fa (y:finite_adele)) a) v
                          IN oo}` SUBST1_TAC THENL
     [EXPAND_TAC "lam" THEN ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
      ASM_SMT_TAC[RING_MUL];
      ASM_SMT_TAC[OPEN_IN_CONTINUOUS_MAP_PREIMAGE;
        OPEN_IN_INTEGRAL_FINITE_ADELES]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN `(lam:finite_adele->bool) IN measure_finite nu` ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL
   [`ring_additive_group (fa:finite_adele ring)`; `fat:finite_adele topology`;
    `nu:finite_adele measure_space`; `lam:finite_adele->bool`]
      HAAR_MEASURE_OPEN_POS) THEN
  ASM_REWRITE_TAC[haar_measure; measure_null] THEN
  MP_TAC(ISPECL [`nu:finite_adele measure_space`; `lam:finite_adele->bool`]
    MEASURE_VALUE_POS) THEN
  MATCH_MP_TAC(TAUT
   `p /\ (a /\ b ==> c) ==> a ==> (p ==> b) ==> c`) THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  EXISTS_TAC `ring_0 fa:finite_adele` THEN EXPAND_TAC "lam" THEN
  ASM_SMT_TAC[RING_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities for the integral of a character over a lattice.           *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_12 = prove
 (`!r (y:A) z u.
        y IN ring_carrier r /\ z IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_neg r (ring_mul r (ring_mul r y z) u) =
            ring_mul r (ring_mul r y u) (ring_neg r z) /\
            ring_mul r (ring_mul r y z) u = ring_mul r (ring_mul r y u) z`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_13 = prove
 (`!r (y:A) z0 z x u.
        y IN ring_carrier r /\ z0 IN ring_carrier r /\ z IN ring_carrier r /\
        x IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_add r (ring_mul r y z0) (ring_mul r y z) =
            ring_mul r y (ring_add r z0 z) /\
            (ring_add r (ring_mul r y z0) x = ring_mul r y z
             ==> x = ring_mul r y (ring_sub r z z0)) /\
            ring_neg r (ring_mul r (ring_add r (ring_mul r y z0) x) u) =
            ring_add r (ring_neg r (ring_mul r (ring_mul r y z0) u))
                       (ring_neg r (ring_mul r x u))`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral of the character v |-> psi_fin(-(v u)) over the lattice y O^ *)
(* is the measure of the lattice if psi_fin is trivial on (y u) O^, and 0    *)
(* otherwise.                                                                *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_CHARACTER_LATTICE_INTEGRAL = prove
 (`!(k:A ring) nu (psi:adele->complex) (y:finite_adele) (u:finite_adele).
     number_field k /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     adelic_additive_character k psi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) y /\
     u IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> measure_integral nu
          (\v. if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      v = ring_mul (finite_adele_ring(ring_of_integers k)) y z
               then psi(ring_0(infinite_adele_ring k),
                        ring_neg (finite_adele_ring(ring_of_integers k))
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                            v u))
               else Cx(&0)) =
         if !z. z IN integral_finite_adeles(ring_of_integers k)
                ==> psi(ring_0(infinite_adele_ring k),
                        ring_mul (finite_adele_ring(ring_of_integers k))
                         (ring_mul (finite_adele_ring(ring_of_integers k))
                            y u) z) = Cx(&1)
         then Cx(measure_value nu
                  {v | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                           v = ring_mul
                                (finite_adele_ring(ring_of_integers k)) y z})
         else Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_LATTICE_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN `!z:finite_adele. z IN oo ==> z IN ring_carrier fa` ASSUME_TAC
    THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  SUBGOAL_THEN
   `!a b. a IN ring_carrier fa /\ b IN ring_carrier fa
          ==> (psi:adele->complex)
              (ring_0(infinite_adele_ring k),ring_add fa a b) =
              psi(ring_0(infinite_adele_ring k),a) *
              psi(ring_0(infinite_adele_ring k),b)`
  (LABEL_TAC "add") THENL
   [ASM_SMT_TAC[ADELIC_CHARACTER_FINITE_ADDITIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(psi:adele->complex)(ring_0(infinite_adele_ring k),ring_0 fa) = Cx(&1)`
  (LABEL_TAC "zero") THENL
   [UNDISCH_TAC `adelic_additive_character k (psi:adele->complex)` THEN
    ASM_SIMP_TAC[adelic_additive_character; adele_ring; PROD_RING];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [SUBGOAL_THEN
     `(\v:finite_adele.
         if ?z. z IN oo /\ v = ring_mul fa (y:finite_adele) z
         then (psi:adele->complex)
              (ring_0(infinite_adele_ring k),ring_neg fa (ring_mul fa v u))
         else Cx(&0)) =
      (\v. if v IN {v | ?z. z IN oo /\ v = ring_mul fa y z}
           then Cx(&1) else Cx(&0))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[TGS_RING_12; IN_SUBRING_NEG];
      ASM_SIMP_TAC[GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_INDICATOR_CONST;
        COMPLEX_CMUL; COMPLEX_MUL_RID]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:finite_adele` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `a:finite_adele = ring_mul fa y z0` THEN
  SUBGOAL_THEN `(a:finite_adele) IN ring_carrier fa` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_TRANSLATE_EIGEN_ZERO THEN
  MAP_EVERY EXISTS_TAC
   [`ring_additive_group (fa:finite_adele ring)`; `a:finite_adele`;
    `(psi:adele->complex)
     (ring_0(infinite_adele_ring k),ring_neg fa (ring_mul fa a u))`] THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[haar_measure];
    ASM_SMT_TAC[RING_NEG; RING_MUL; RING_ADD_LNEG; COMPLEX_MUL_LID;
      TGS_RING_12];
    ALL_TAC] THEN
  X_GEN_TAC `x:finite_adele` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(?z. z IN oo /\ ring_add fa (a:finite_adele) x = ring_mul fa y z) <=>
    (?z. z IN oo /\ x = ring_mul fa (y:finite_adele) z)` SUBST1_TAC THENL
   [EXPAND_TAC "a" THEN EQ_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `z:finite_adele` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `ring_sub fa z z0:finite_adele` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
      MP_TAC(ISPECL [`fa:finite_adele ring`; `y:finite_adele`;
        `z0:finite_adele`; `z:finite_adele`;
                     `x:finite_adele`; `u:finite_adele`] TGS_RING_13) THEN
      ASM_SIMP_TAC[];
      EXISTS_TAC `ring_add fa z0 z:finite_adele` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[IN_SUBRING_ADD]; ALL_TAC] THEN
      MP_TAC(ISPECL [`fa:finite_adele ring`; `y:finite_adele`;
        `z0:finite_adele`; `z:finite_adele`;
                     `x:finite_adele`; `u:finite_adele`] TGS_RING_13) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  MP_TAC(ISPECL [`fa:finite_adele ring`; `y:finite_adele`; `z0:finite_adele`;
    `z0:finite_adele`; `x:finite_adele`; `u:finite_adele`] TGS_RING_13) THEN
  ASM_SIMP_TAC[RING_NEG; RING_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Ring identities for the two finite transforms.                            *)
(* ------------------------------------------------------------------------- *)

let TGS_RING_14 = prove
 (`!r (p:A) v u.
        p IN ring_carrier r /\ v IN ring_carrier r /\ u IN ring_carrier r
        ==> ring_neg r (ring_mul r (ring_add r p v) u) =
            ring_add r (ring_neg r (ring_mul r p u))
                       (ring_neg r (ring_mul r v u)) /\
            ring_add r (ring_neg r (ring_mul r v u))
                       (ring_neg r (ring_mul r p v)) =
            ring_neg r (ring_mul r v (ring_add r u p)) /\
            u = ring_add r (ring_neg r p) (ring_add r u p)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_15 = prove
 (`!r (e:A) d y v.
        e IN ring_carrier r /\ d IN ring_carrier r /\
        y IN ring_carrier r /\ v IN ring_carrier r /\
        ring_mul r (ring_mul r e d) y = ring_1 r
        ==> ring_mul r y (ring_mul r e (ring_mul r d v)) = v /\
            ring_mul r d (ring_mul r e (ring_mul r y v)) = v /\
            ring_mul r e (ring_mul r y (ring_mul r d v)) = v`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let TGS_RING_16 = prove
 (`!r (p:A) t.
        p IN ring_carrier r /\ t IN ring_carrier r
        ==> ring_add r (ring_add r (ring_neg r p) t) p = t`,
  REPEAT STRIP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The finite transform of the indicator of the coset p0 + d O^.             *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_COSET_INDICATOR_FINITE_FOURIER = prove
 (`!(k:A ring) nu (psi:adele->complex) (d:finite_adele) (p0:finite_adele)
   (u:finite_adele). number_field k /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     adelic_additive_character k psi /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     u IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> measure_integral nu
          (\v. psi(ring_0(infinite_adele_ring k),
                   ring_neg (finite_adele_ring(ring_of_integers k))
                    (ring_mul (finite_adele_ring(ring_of_integers k)) v u)) *
               (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                       v = ring_add (finite_adele_ring(ring_of_integers k))
                             p0
                             (ring_mul
                               (finite_adele_ring(ring_of_integers k)) d z)
                then Cx(&1) else Cx(&0))) =
         Cx(measure_value nu
             {v | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      v = ring_mul (finite_adele_ring(ring_of_integers k))
                            d z}) *
         (if !z. z IN integral_finite_adeles(ring_of_integers k)
                 ==> psi(ring_0(infinite_adele_ring k),
                         ring_mul (finite_adele_ring(ring_of_integers k))
                          (ring_mul (finite_adele_ring(ring_of_integers k))
                             d u) z) = Cx(&1)
          then psi(ring_0(infinite_adele_ring k),
                   ring_neg (finite_adele_ring(ring_of_integers k))
                    (ring_mul (finite_adele_ring(ring_of_integers k)) p0 u))
          else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `nu:finite_adele measure_space`;
                 `psi:adele->complex`; `d:finite_adele`; `u:finite_adele`]
    FINITE_ADELE_CHARACTER_LATTICE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `left_invariant_measure
      (ring_additive_group(finite_adele_ring(ring_of_integers (k:A ring))))
      (nu:finite_adele measure_space) /\
    measure_carrier nu =
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_UNIT_IN_CARRIER) THEN
  DISCH_THEN(LABEL_TAC "ch") THEN
  MP_TAC(ISPECL
   [`ring_additive_group (fa:finite_adele ring)`; `nu:finite_adele
     measure_space`; `p0:finite_adele`;
    `\v:finite_adele.
        (psi:adele->complex)
        (ring_0(infinite_adele_ring k),ring_neg fa (ring_mul fa v u)) *
        (if ?z. z IN oo /\ v = ring_add fa p0 (ring_mul fa (d:finite_adele) z)
         then Cx(&1) else Cx(&0))`]
    CBDRST_LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
  ASM_SIMP_TAC[RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  TRANS_TAC EQ_TRANS
   `measure_integral nu
     (\v:finite_adele.
        (psi:adele->complex)
        (ring_0(infinite_adele_ring k),ring_neg fa (ring_mul fa p0 u)) *
        (if ?z. z IN oo /\ v = ring_mul fa (d:finite_adele) z
         then psi(ring_0(infinite_adele_ring k),
                  ring_neg fa (ring_mul fa v u))
         else Cx(&0)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `v:finite_adele` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(?z. z IN oo /\
           ring_add fa p0 v = ring_add fa p0 (ring_mul fa (d:finite_adele) z))
             <=> (?z. z IN oo /\ (v:finite_adele) = ring_mul fa d z)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_ADD_LCANCEL; RING_MUL; subring_of];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`fa:finite_adele ring`; `p0:finite_adele`;
      `v:finite_adele`; `u:finite_adele`] TGS_RING_14) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    MP_TAC(ISPECL [`k:A ring`; `psi:adele->complex`;
      `ring_neg fa (ring_mul fa (p0:finite_adele) u)`;
      `ring_neg fa (ring_mul fa (v:finite_adele) u)`]
      ADELIC_CHARACTER_FINITE_ADDITIVE) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_NEG; RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    COND_CASES_TAC THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_GEN] THEN
    USE_THEN "ch" SUBST1_TAC THEN
    COND_CASES_TAC THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The finite transform of the dual function y |-> psi_fin(-(p0 y)) on the   *)
(* dual lattice of d O^ (which is (e d)^-1 O^, e a finite idele with the     *)
(* valuations of the different).                                             *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_DUAL_INDICATOR_FINITE_FOURIER = prove
 (`!(k:A ring) nu (psi:adele->complex) (d:finite_adele) (e:finite_adele)
   (p0:finite_adele) (u:finite_adele).
     number_field k /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> finite_adele_valuation (ring_of_integers k) P e =
              &(ideal_valuation (ring_of_integers k) P
                 (number_field_different (subfield_generated k {},k) I))) /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
     u IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> measure_integral nu
          (\v. psi(ring_0(infinite_adele_ring k),
                   ring_neg (finite_adele_ring(ring_of_integers k))
                    (ring_mul (finite_adele_ring(ring_of_integers k)) v u)) *
               (if !z. z IN integral_finite_adeles(ring_of_integers k)
                       ==> psi(ring_0(infinite_adele_ring k),
                               ring_mul
                                (finite_adele_ring(ring_of_integers k))
                                (ring_mul
                                  (finite_adele_ring(ring_of_integers k))
                                  d v) z) = Cx(&1)
                then psi(ring_0(infinite_adele_ring k),
                         ring_neg (finite_adele_ring(ring_of_integers k))
                          (ring_mul (finite_adele_ring(ring_of_integers k))
                             p0 v))
                else Cx(&0))) =
         Cx(measure_value nu
             {v | ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      v = ring_mul (finite_adele_ring(ring_of_integers k))
                           (ring_inv (finite_adele_ring(ring_of_integers k))
                             (ring_mul
                               (finite_adele_ring(ring_of_integers k)) e d))
                           z}) *
         (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                 u = ring_add (finite_adele_ring(ring_of_integers k))
                      (ring_neg (finite_adele_ring(ring_of_integers k)) p0)
                      (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
          then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `psi:adele->complex`; `e:finite_adele`]
    FINITE_ADELE_CHARACTER_DUAL_DIFFERENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dual") THEN
  MP_TAC(ISPEC `ring_of_integers (k:A ring)`
    INTEGRAL_FINITE_ADELES_SUBRING) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `measure_carrier (nu:finite_adele measure_space) =
    ring_carrier(finite_adele_ring(ring_of_integers (k:A ring)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  ABBREV_TAC `fa = finite_adele_ring(ring_of_integers (k:A ring))` THEN
  ABBREV_TAC `oo = integral_finite_adeles(ring_of_integers (k:A ring))` THEN
  SUBGOAL_THEN `!z:finite_adele. z IN oo ==> z IN ring_carrier fa` ASSUME_TAC
    THENL
   [ASM_SMT_TAC[subring_of]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv fa (ring_mul fa (e:finite_adele) d) IN ring_carrier fa /\
    ring_unit fa (ring_inv fa (ring_mul fa e d)) /\
    e IN ring_carrier fa /\ d IN ring_carrier fa /\
    ring_add fa u p0 IN ring_carrier fa /\
    ring_mul fa (ring_mul fa e d) (ring_inv fa (ring_mul fa e d)) =
    ring_1 fa`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                 RING_UNIT_MUL; RING_UNIT_INV; RING_ADD];
    ALL_TAC] THEN
  ABBREV_TAC `y1:finite_adele = ring_inv fa (ring_mul fa e d)` THEN
  MP_TAC(ISPECL [`k:A ring`; `nu:finite_adele measure_space`;
                 `psi:adele->complex`; `y1:finite_adele`;
                 `ring_add fa u p0:finite_adele`]
    FINITE_ADELE_CHARACTER_LATTICE_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ch") THEN
  TRANS_TAC EQ_TRANS
   `measure_integral nu
     (\v:finite_adele.
        if ?z. z IN oo /\ v = ring_mul fa (y1:finite_adele) z
        then (psi:adele->complex)
             (ring_0(infinite_adele_ring k),
              ring_neg fa (ring_mul fa v (ring_add fa u p0)))
        else Cx(&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC APSB_INTEQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:finite_adele` THEN DISCH_TAC THEN
    USE_THEN "dual" (MP_TAC o SPEC `ring_mul fa (d:finite_adele) v`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[TGS_RING_15; TGS_RING_9; COMPLEX_MUL_RZERO; TGS_RING_14;
      ADELIC_CHARACTER_FINITE_ADDITIVE; RING_NEG; RING_MUL];
    ALL_TAC] THEN
  USE_THEN "ch" SUBST1_TAC THEN
  USE_THEN "dual" (MP_TAC o SPEC
   `ring_mul fa (y1:finite_adele) (ring_add fa u p0)`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `ring_mul fa (e:finite_adele) (ring_mul fa y1 (ring_add fa u p0)) IN oo <=>
    (?z. z IN oo /\
         u = ring_add fa (ring_neg fa p0) (ring_mul fa (d:finite_adele) z))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TGS_RING_15; TGS_RING_14; TGS_RING_16; RING_MUL];
    ALL_TAC] THEN
  COND_CASES_TAC THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transforms of the Gaussian tensor of the coset p0 + d O^ and  *)
(* of its dual, for a character with standard infinite part: the transform   *)
(* of the first is c1 times the second, and the transform of the second is   *)
(* c2 times the Gaussian tensor of the coset -p0 + d O^ (c1, c2 > 0; no      *)
(* Fourier inversion is used).                                               *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_COSET_INDICATOR_FOURIER = prove
 (`!(k:A ring) m (psi:adele->complex) d (p0:finite_adele).
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\e. Re(z e))))) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) d /\
     p0 IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> ?c1 c2.
          &0 < c1 /\ &0 < c2 /\
          (!w. w IN ring_carrier(adele_ring k)
               ==> measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v w)) *
                         Cx(exp(--pi * sum (complex_embeddings k)
                                           (\e. norm(FST v e) pow 2))) *
                         (if ?z. z IN integral_finite_adeles
                                       (ring_of_integers k) /\
                                 SND v =
                                 ring_add
                                  (finite_adele_ring(ring_of_integers k)) p0
                                  (ring_mul
                                    (finite_adele_ring(ring_of_integers k))
                                    d z)
                          then Cx(&1) else Cx(&0))) =
                   Cx c1 *
                   Cx(exp(--pi * sum (complex_embeddings k)
                                     (\e. norm(FST w e) pow 2))) *
                   (if !z. z IN integral_finite_adeles(ring_of_integers k)
                           ==> psi(ring_0(infinite_adele_ring k),
                                   ring_mul
                                    (finite_adele_ring(ring_of_integers k))
                                    (ring_mul
                                      (finite_adele_ring(ring_of_integers k))
                                      d (SND w)) z) = Cx(&1)
                    then psi(ring_0(infinite_adele_ring k),
                             ring_neg (finite_adele_ring(ring_of_integers k))
                              (ring_mul
                                (finite_adele_ring(ring_of_integers k))
                                p0 (SND w)))
                    else Cx(&0))) /\
          (!w. w IN ring_carrier(adele_ring k)
               ==> measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v w)) *
                         Cx(exp(--pi * sum (complex_embeddings k)
                                           (\e. norm(FST v e) pow 2))) *
                         (if !z. z IN integral_finite_adeles
                                       (ring_of_integers k)
                                 ==> psi(ring_0(infinite_adele_ring k),
                                         ring_mul
                                          (finite_adele_ring
                                            (ring_of_integers k))
                                          (ring_mul
                                            (finite_adele_ring
                                              (ring_of_integers k))
                                            d (SND v)) z) = Cx(&1)
                          then psi(ring_0(infinite_adele_ring k),
                                   ring_neg
                                    (finite_adele_ring(ring_of_integers k))
                                    (ring_mul
                                      (finite_adele_ring(ring_of_integers k))
                                      p0 (SND v)))
                          else Cx(&0))) =
                   Cx c2 *
                   Cx(exp(--pi * sum (complex_embeddings k)
                                     (\e. norm(FST w e) pow 2))) *
                   (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                           SND w =
                           ring_add (finite_adele_ring(ring_of_integers k))
                            (ring_neg
                              (finite_adele_ring(ring_of_integers k)) p0)
                            (ring_mul
                              (finite_adele_ring(ring_of_integers k)) d z)
                    then Cx(&1) else Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL GAUSSIAN_TENSOR_FOURIER_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `cm:real` (X_CHOOSE_THEN `nu:finite_adele
    measure_space` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "g3"))))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `dd:finite_adele` STRIP_ASSUME_TAC o
    MATCH_MP FINITE_IDELE_DIFFERENT_EXISTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DEDEKIND_RING_OF_INTEGERS) THEN
  MP_TAC(ISPECL [`k:A ring`; `nu:finite_adele measure_space`; `d:finite_adele`]
    FINITE_ADELE_LATTICE_MEASURE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `n1 = measure_value (nu:finite_adele measure_space)
          {v | ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
                   v = ring_mul (finite_adele_ring(ring_of_integers k))
                         (d:finite_adele) z}` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`k:A ring`; `nu:finite_adele measure_space`;
    `ring_inv (finite_adele_ring(ring_of_integers (k:A ring)))
       (ring_mul (finite_adele_ring(ring_of_integers k)) (dd:finite_adele) d)`]
    FINITE_ADELE_LATTICE_MEASURE) THEN
  ASM_SIMP_TAC[RING_UNIT_INV; RING_UNIT_MUL] THEN
  ABBREV_TAC
   `n2 = measure_value (nu:finite_adele measure_space)
          {v | ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
                   v = ring_mul (finite_adele_ring(ring_of_integers k))
                         (ring_inv (finite_adele_ring(ring_of_integers k))
                           (ring_mul (finite_adele_ring(ring_of_integers k))
                              (dd:finite_adele) d)) z}` THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`cm * n1:real`; `cm * n2:real`] THEN
  ASM_SIMP_TAC[REAL_LT_MUL] THEN
  SUBGOAL_THEN
   `schwartz_bruhat (finite_adele_topology (ring_of_integers (k:A ring)))
     (\y:finite_adele.
        if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
               y = ring_add (finite_adele_ring(ring_of_integers k)) p0
                     (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
        then Cx(&1) else Cx(&0))`
  (LABEL_TAC "sb1") THENL
   [ASM_SIMP_TAC[SCHWARTZ_BRUHAT_FINITE_ADELE_COSET_INDICATOR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `schwartz_bruhat (finite_adele_topology (ring_of_integers (k:A ring)))
     (\y:finite_adele.
        if !z. z IN integral_finite_adeles(ring_of_integers k)
               ==> (psi:adele->complex)
                   (ring_0(infinite_adele_ring k),
                    ring_mul (finite_adele_ring(ring_of_integers k))
                     (ring_mul (finite_adele_ring(ring_of_integers k)) d y)
                     z) = Cx(&1)
        then psi(ring_0(infinite_adele_ring k),
                 ring_neg (finite_adele_ring(ring_of_integers k))
                  (ring_mul (finite_adele_ring(ring_of_integers k)) p0 y))
        else Cx(&0))`
  (LABEL_TAC "sb2") THENL
   [MATCH_MP_TAC SCHWARTZ_BRUHAT_EQ_ON THEN
    EXISTS_TAC
     `\y:finite_adele.
        inv(Cx n1) *
        measure_integral (nu:finite_adele measure_space)
         (\v. (psi:adele->complex)
              (ring_0(infinite_adele_ring (k:A ring)),
               ring_neg (finite_adele_ring(ring_of_integers k))
                (ring_mul (finite_adele_ring(ring_of_integers k)) v y)) *
              (if ?z. z IN integral_finite_adeles(ring_of_integers k) /\
                      v = ring_add (finite_adele_ring(ring_of_integers k))
                            p0
                            (ring_mul
                              (finite_adele_ring(ring_of_integers k)) d z)
               then Cx(&1) else Cx(&0)))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY] THEN
      X_GEN_TAC `y:finite_adele` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[FINITE_ADELE_COSET_INDICATOR_FINITE_FOURIER] THEN
      MATCH_MP_TAC(COMPLEX_FIELD
       `~(a = Cx(&0)) ==> inv a * a * x = x`) THEN
      ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ];
      ASM_SIMP_TAC[SCHWARTZ_BRUHAT_POSTCOMPOSE; COMPLEX_MUL_RZERO;
        FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT]];
    ALL_TAC] THEN
  CONJ_TAC THEN X_GEN_TAC `w:adele` THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CBDRST_ADELE_PARTS]) THENL
   [USE_THEN "g3" (MP_TAC o SPECL
     [`\y:finite_adele.
         if ?z. z IN integral_finite_adeles(ring_of_integers (k:A ring)) /\
                y = ring_add (finite_adele_ring(ring_of_integers k)) p0
                      (ring_mul (finite_adele_ring(ring_of_integers k)) d z)
         then Cx(&1) else Cx(&0)`; `w:adele`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[FINITE_ADELE_COSET_INDICATOR_FINITE_FOURIER; CX_MUL;
      COMPLEX_MUL_AC];
    USE_THEN "g3" (MP_TAC o SPECL
     [`\y:finite_adele.
         if !z. z IN integral_finite_adeles(ring_of_integers (k:A ring))
                ==> (psi:adele->complex)
                    (ring_0(infinite_adele_ring k),
                     ring_mul (finite_adele_ring(ring_of_integers k))
                      (ring_mul (finite_adele_ring(ring_of_integers k)) d y)
                      z) = Cx(&1)
         then psi(ring_0(infinite_adele_ring k),
                  ring_neg (finite_adele_ring(ring_of_integers k))
                   (ring_mul (finite_adele_ring(ring_of_integers k)) p0 y))
         else Cx(&0)`; `w:adele`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `nu:finite_adele measure_space`;
                   `psi:adele->complex`; `d:finite_adele`; `dd:finite_adele`;
                   `p0:finite_adele`; `SND(w:adele)`]
      FINITE_ADELE_DUAL_INDICATOR_FINITE_FOURIER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CX_MUL; COMPLEX_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* Remove the type abbreviations; restore the interface and the type         *)
(* invention flag.                                                           *)
(* ------------------------------------------------------------------------- *)

the_interface := tateglobal_standard_saved_interface;;
type_invention_error := tateglobal_standard_saved_tie;;
