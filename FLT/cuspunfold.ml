(* ========================================================================= *)
(* General lemmas on integrals over abstract measure spaces: the integral    *)
(* over a restricted measure and integrability on a measurable subset,       *)
(* measurability of an integrable function, and right invariance of a left   *)
(* invariant measure on an abelian group.                                    *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: the             *)
(* interface is saved right after the needs block, the real priority         *)
(* is pinned, and the saved interface is restored at the end.                *)
(* ========================================================================= *)
(* Pruned for this repository: 4 of the 40 theorems of this file are kept.   *)

needs "Multivariate/measure.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/complex_field.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Library/ring_groups.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "ANT/integral.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/integrality.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Library/rstc.ml";;
needs "Algebra/vectorspaces.ml";;
needs "Algebra/linear_groups.ml";;
needs "Library/fieldtheory.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "Library/sl2z.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/regulator.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/dedekind_criteria.ml";;
needs "ANT/s_integers.ml";;
needs "ANT/sunits.ml";;
needs "Algebra/cup_products.ml";;
needs "Algebra/linear_algebra.ml";;
needs "ANT/absolute_values.ml";;
needs "ANT/places.ml";;
needs "Library/agm.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/measureintegral.ml";;
needs "FLT/haarmeasure.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/measurel2hilbert.ml";;
needs "FLT/mf_analysis.ml";;
needs "FLT/adele_ring.ml";;
needs "FLT/adelic_box.ml";;
needs "FLT/adelicgl2.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/automorphic.ml";;
needs "FLT/adelichaar.ml";;
needs "FLT/ideleclass_haar.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/fundomain.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/automorphic.ml";;
needs "Library/grouptheory.ml";;
needs "Library/iter.ml";;
needs "Algebra/matrix_modules.ml";;
needs "Algebra/field_modules.ml";;
needs "Multivariate/complexes.ml";;
needs "FLT/adeles_topology.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/cauchy.ml";;
needs "FLT/ideles.ml";;
needs "FLT/measureconv.ml";;
needs "FLT/adelicpoisson.ml";;
needs "FLT/spectralcuspintegral.ml";;
needs "FLT/spectralcuspliftconv.ml";;
needs "FLT/adelicfourier.ml";;
needs "FLT/idele_content.ml";;
needs "Library/ring_det.ml";;
needs "FLT/archsplitmatch.ml";;
needs "FLT/exactfundomain.ml";;
needs "FLT/heckechar.ml";;

let cuspunfold_saved_interface = !the_interface;;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The integral over a restricted measure is the integral of the             *)
(* function cut off outside the set.                                         *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRAL_RESTRICT_MEASURE_IF = prove
 (`!(m:A measure_space) (e:A->bool) (g:A->real^N).
        e IN measure_sets m
        ==> (measure_integrable (restrict_measure m e) g <=>
             measure_integrable m (\x. if x IN e then g x else vec 0)) /\
            measure_integral (restrict_measure m e) g =
            measure_integral m (\x. if x IN e then g x else vec 0)`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRAL_RESTRICT);;

(* ------------------------------------------------------------------------- *)
(* An integrable function is measurable.                                     *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_IMP_MEASURABLE = prove
 (`!m (f:A->real^N). measure_integrable m f ==> measure_measurable m f`,
  MATCH_ACCEPT_TAC MEASURE_MEASURABLE_OF_INTEGRABLE);;

(* ------------------------------------------------------------------------- *)
(* On an abelian group a left invariant measure is right invariant.          *)
(* ------------------------------------------------------------------------- *)

let LEFT_INVARIANT_ABELIAN_IMP_RIGHT_INVARIANT_MEASURE = prove
 (`!(G:A group) (m:A measure_space).
        abelian_group G /\ left_invariant_measure G m
        ==> right_invariant_measure G m`,
  ASM_SMT_TAC[left_invariant_measure; right_invariant_measure;
    PUSHFORWARD_MEASURE_COMPOSE; GROUP_MUL; abelian_group;
    PUSHFORWARD_MEASURE_ID]);;

(* ------------------------------------------------------------------------- *)
(* An integrable function is integrable on a measurable subset.              *)
(* ------------------------------------------------------------------------- *)

let MEASURE_INTEGRABLE_RESTRICT_MEASURE_OF_INTEGRABLE = prove
 (`!(m:A measure_space) (e:A->bool) (g:A->real^N).
        e IN measure_sets m /\ measure_integrable m g
        ==> measure_integrable (restrict_measure m e) g`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_RESTRICT_MEASURE_IF] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[measure_integrable; COND_COMPONENT; VEC_COMPONENT] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o
    GEN_REWRITE_RULE I [MEASURE_REAL_INTEGRABLE_ABS_EQ]) THEN
  ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL_CASES_ZERO] THEN
  MP_TAC(ISPECL
   [`m:A measure_space`;
    `\x:A. abs(if x IN e then (g:A->real^N) x$i else &0)`;
    `\x:A. abs((g:A->real^N) x$i)`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ASM_SMT_TAC[MEASURE_MEASURABLE_REAL_ABS;
              MEASURE_MEASURABLE_REAL_CASES_ZERO]);;

the_interface := cuspunfold_saved_interface;;
