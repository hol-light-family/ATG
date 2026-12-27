(* ========================================================================= *)
(* Integrals over restrictions of a left-invariant measure on a group: the   *)
(* integral of a left translate of a function over a measurable set is the   *)
(* integral of the function over the translated set (real and complex        *)
(* forms).                                                                   *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority is      *)
(* pinned, and the saved interface is restored at the end.                   *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 98 theorems of this file are kept.   *)

needs "Multivariate/measure.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/complexes.ml";;
needs "100/inclusion_exclusion.ml";;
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
needs "FLT/exactfundomain.ml";;
needs "FLT/heckechar.ml";;

let spectralcuspintegral_saved_interface = !the_interface;;
prioritize_real();;

let LEFT_INVARIANT_RESTRICT_REAL_INTEGRAL_TRANSLATE = prove
   (`!(G:A group) (m:A measure_space) (a:A) (s:A->bool) (t:A->bool)
      (f:A->real).
       left_invariant_measure G m /\ a IN group_carrier G /\
       s IN measure_sets m /\ t IN measure_sets m /\
       (!x. x IN group_carrier G ==> (group_mul G a x IN s <=> x IN t))
       ==> (measure_real_integrable (restrict_measure m t)
              (\x. f(group_mul G a x)) <=>
            measure_real_integrable (restrict_measure m s) f) /\
           measure_real_integral (restrict_measure m t)
              (\x. f(group_mul G a x)) =
           measure_real_integral (restrict_measure m s) f`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_RESTRICT] THEN
    MP_TAC(ISPECL [`G:A group`; `m:A measure_space`; `a:A`;
                   `\x:A. if x IN s then (f:A->real) x else &0`]
      LEFT_INVARIANT_MEASURE_REAL_INTEGRAL) THEN
    ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_EQ_ON; left_invariant_measure]);;

let LEFT_INVARIANT_RESTRICT_INTEGRAL_TRANSLATE = prove
 (`!(G:A group) (m:A measure_space) (a:A) (s:A->bool) (t:A->bool)
    (f:A->complex).
     left_invariant_measure G m /\ a IN group_carrier G /\
     s IN measure_sets m /\ t IN measure_sets m /\
     (!x. x IN group_carrier G ==> (group_mul G a x IN s <=> x IN t))
     ==> (measure_integrable (restrict_measure m t)
            (\x. f(group_mul G a x)) <=>
          measure_integrable (restrict_measure m s) f) /\
         measure_integral (restrict_measure m t)
            (\x. f(group_mul G a x)) =
         measure_integral (restrict_measure m s) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_EQ_COMPONENTWISE THEN
  ASM_SMT_TAC[LEFT_INVARIANT_RESTRICT_REAL_INTEGRAL_TRANSLATE]);;

the_interface := spectralcuspintegral_saved_interface;;
