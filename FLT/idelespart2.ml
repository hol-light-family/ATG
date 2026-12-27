(* ========================================================================= *)
(* General lemmas and a helper for integrals over the ideles at the infinite *)
(* places: the real line is second countable                                 *)
(* (SECOND_COUNTABLE_EUCLIDEANREAL), Lebesgue measure pushed to the reals by *)
(* drop is a Haar measure of the additive group of the reals                 *)
(* (HAAR_MEASURE_REAL_LEBESGUE), the log of a positive continuous real map   *)
(* is continuous (CONTINUOUS_MAP_REAL_LOG), and the unit ideles whose        *)
(* components at the infinite places all have norm 1 lie in a compact set    *)
(* (IDELE_LOG_NORMS_KERNEL_COMPACT).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 24 theorems of this file are kept.   *)

type_invention_error := false;;
needs "100/inclusion_exclusion.ml";;
needs "Library/card.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Probability/measure.ml";;
needs "Multivariate/lpspaces.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/metric.ml";;
needs "Library/ring_groups.ml";;
needs "Library/grouptheory.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/classgroup_group.ml";;
needs "ANT/integral.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/minkowski_theory.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Library/floor.ml";;
needs "Library/galois.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "ANT/sunits.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/fingen_group.ml";;
needs "ANT/unit_theorem.ml";;
needs "ANT/valuation_ring.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "Library/pocklington.ml";;
needs "ANT/ramification_groups.ml";;
needs "ANT/unramified_outside.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_split.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "Multivariate/measure.ml";;
needs "ANT/places.ml";;
needs "FLT/measurespace.ml";;
needs "FLT/unit_ideles.ml";;
needs "FLT/cft_descent.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/haarconstruct.ml";;
needs "FLT/haaropensub.ml";;
needs "FLT/idelespart.ml";;
type_invention_error := true;;

let idelespart2_saved_interface = !the_interface;;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* General: the real line is second countable.                               *)
(* ------------------------------------------------------------------------- *)

let SECOND_COUNTABLE_EUCLIDEANREAL = prove
 (`second_countable euclideanreal`,
  MATCH_ACCEPT_TAC EUCLIDEANREAL_SECOND_COUNTABLE);;

(* ------------------------------------------------------------------------- *)
(* General: Lebesgue measure, pushed to the reals by drop, is a Haar         *)
(* measure of the additive group of the reals.                               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_REAL_LEBESGUE = prove
 (`haar_measure (ring_additive_group real_ring) euclideanreal
    (pushforward_measure (drop:real^1->real) (:real)
      (lebesgue_measure:(real^1)measure_space))`,
  MATCH_ACCEPT_TAC HAAR_MEASURE_REAL_PUSHFORWARD_LEBESGUE);;

(* ------------------------------------------------------------------------- *)
(* General: log of a positive continuous real map is continuous.             *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_REAL_LOG = prove
 (`!(top:A topology) (f:A->real).
        continuous_map (top,euclideanreal) f /\
        (!x. x IN topspace top ==> &0 < f x)
        ==> continuous_map (top,euclideanreal) (\x. log(f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (subtopology euclideanreal {x:real | &0 < x},
                    euclideanreal) log`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `{x:real | &0 < x}` REAL_CONTINUOUS_ON_LOG) THEN
    REWRITE_TAC[IN_ELIM_THM; GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC;
      GSYM MTOPOLOGY_SUBMETRIC; METRIC_CONTINUOUS_MAP; real_continuous_on;
      SUBMETRIC; REAL_EUCLIDEAN_METRIC; IN_UNIV; IN_INTER] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:A. log(f x)) = log o f` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
  EXISTS_TAC `subtopology euclideanreal {x:real | &0 < x}` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE;
                  IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Helper: the unit ideles whose components at the infinite places all have  *)
(* norm 1 (the kernel of the log-norm map) lie in a compact set.             *)
(* ------------------------------------------------------------------------- *)

let IDELE_LOG_NORMS_KERNEL_COMPACT = prove
 (`!(k:A ring) n (e:num->A->real).
     number_field k /\
     (!w. w IN infinite_places k ==> ?j. j <= n /\ e j = w)
     ==> ?d. compact_in (idele_topology k) d /\
             d SUBSET unit_ideles_outside k {} /\
             !x. x IN unit_ideles_outside k {} /\
                 RESTRICTION (0..n)
                   (\j. log(norm(FST x (infinite_place_embedding k (e j))))) =
                 RESTRICTION (0..n) (\j. &0)
                 ==> x IN d`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `{z | ring_unit (adele_ring k) z /\
         FST z IN {z | z IN ring_carrier(infinite_adele_ring k) /\
                       !g. g IN complex_embeddings k
                           ==> &1 <= norm(z g) /\ norm(z g) <= &1} /\
         !P. P IN {} ==> SND z P IN (\P:A->bool. {}) P} INTER
    unit_ideles_outside (k:A ring) {}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPACT_IN_IDELE_BOX_UNIT_IDELES_OUTSIDE THEN
    ASM_SMT_TAC[FINITE_EMPTY; COMPACT_IN_INFINITE_IDELE_ANNULUS];
    REWRITE_TAC[INTER_SUBSET];
    ALL_TAC] THEN
  X_GEN_TAC `x:adele` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UNIT_IDELES_OUTSIDE_IMP_UNIT) THEN
  MP_TAC(ISPECL [`k:A ring`; `x:adele`] IDELE_FINITE_PART) THEN
  ASM_REWRITE_TAC[RING_UNIT_INFINITE_ADELE_RING] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_LE_ANTISYM] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\y:A. norm((g:A->complex) y)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[infinite_places; IN_IMAGE] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `j:num`) THEN
  ASM_SMT_TAC[RESTRICTION; IN_NUMSEG; LE_0; INFINITE_PLACE_EMBEDDING_CASES;
    EXP_LOG; REAL_EXP_0; COMPLEX_NORM_NZ; INFINITE_ADELE_CNJ;
    COMPLEX_NORM_CNJ]);;

(* ------------------------------------------------------------------------- *)
(* General: two measures with the same Borel sets that differ by a factor a  *)
(* > 0 on them give real integrals of nonnegative g with Borel level sets    *)
(* that differ by a.                                                         *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_LEVEL_SCALED_MEASURE_NONNEG =
  prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
    (g:A->real).
     &0 < a /\ measure_carrier m = topspace top /\
     measure_carrier m' = topspace top /\
     (!s. borel_in top s
          ==> s IN measure_sets m /\ s IN measure_sets m' /\
              (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     (!t. borel_in top {x | x IN topspace top /\ t < g x}) /\
     (!x. x IN topspace top ==> &0 <= g x)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "rel")
    STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `~((a:real) = &0)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_real_integrable m' (g:A->real) <=> measure_real_integrable m g`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_POS; MEASURE_MEASURABLE_REAL;
      REAL_INTEGRABLE_LMUL_EQ];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `measure_real_integrable m (g:A->real)` THENL
   [ALL_TAC;
    ASM_SIMP_TAC[measure_real_integral; REAL_MUL_RZERO]] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
  MP_TAC(ISPECL [`m:A measure_space`; `g:A->real`]
    MEASURE_REAL_INTEGRABLE_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* General: the same for any Borel measurable real g (positive and           *)
(* negative parts).                                                          *)
(* ------------------------------------------------------------------------- *)

let MEASURE_REAL_INTEGRAL_BOREL_SCALED_MEASURE_SIGNED = prove
 (`!(top:A topology) (m:A measure_space) (m':A measure_space) (a:real)
    (g:A->real).
     &0 < a /\ measure_carrier m = topspace top /\
     measure_carrier m' = topspace top /\
     (!s. borel_in top s
          ==> s IN measure_sets m /\ s IN measure_sets m' /\
              (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     borel_measurable_map (top,euclidean) (lift o g)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:real. borel_in top {x:A | x IN topspace top /\ t < (g:A->real) x} /\
             borel_in top {x:A | x IN topspace top /\ g x < t}`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    UNDISCH_TAC `borel_measurable_map (top,euclidean) (lift o (g:A->real))`
        THEN
    REWRITE_TAC[BOREL_MEASURABLE_MAP_OPEN_IN] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `{y:real^1 | t < drop y}`) THEN
      REWRITE_TAC[o_THM; IN_ELIM_THM; LIFT_DROP; GSYM OPEN_IN] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
      FIRST_X_ASSUM(MP_TAC o SPEC `{y:real^1 | drop y < t}`) THEN
      REWRITE_TAC[o_THM; IN_ELIM_THM; LIFT_DROP; GSYM OPEN_IN] THEN
      ASM_SIMP_TAC[drop; OPEN_HALFSPACE_COMPONENT_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t:real.
      borel_in top {x:A | x IN topspace top /\ t < max ((g:A->real) x) (&0)} /\
      borel_in top {x:A | x IN topspace top /\ t < max (--(g x)) (&0)}`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `(t:real) < &0` THENL
     [SUBGOAL_THEN
       `{x:A | x IN topspace top /\ (t:real) < max ((g:A->real) x) (&0)} =
        topspace top /\
        {x:A | x IN topspace top /\ t < max (--(g x)) (&0)} = topspace top`
       (fun th -> REWRITE_TAC[th; BOREL_IN_TOPSPACE]) THEN
      ASM_SMT_TAC[];
      SUBGOAL_THEN
       `{x:A | x IN topspace top /\ (t:real) < max ((g:A->real) x) (&0)} =
        {x | x IN topspace top /\ t < g x} /\
        {x:A | x IN topspace top /\ t < max (--(g x)) (&0)} =
        {x | x IN topspace top /\ g x < --t}`
       (fun th -> ASM_REWRITE_TAC[th]) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `m':A measure_space`;
                 `a:real`; `\x:A. max ((g:A->real) x) (&0)`]
    MEASURE_REAL_INTEGRAL_LEVEL_SCALED_MEASURE_NONNEG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`top:A topology`; `m:A measure_space`; `m':A measure_space`;
                 `a:real`; `\x:A. max (--((g:A->real) x)) (&0)`]
    MEASURE_REAL_INTEGRAL_LEVEL_SCALED_MEASURE_NONNEG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!mm:A measure_space.
      measure_real_integrable mm g <=>
      measure_real_integrable mm (\x. max (g x) (&0)) /\
      measure_real_integrable mm (\x. max (--(g x)) (&0))`
  (LABEL_TAC "iff") THENL
   [GEN_TAC THEN EQ_TAC THENL
     [ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POSNEG];
      STRIP_TAC THEN
      MP_TAC(ISPECL [`mm:A measure_space`; `\x:A. max ((g:A->real) x) (&0)`;
                     `\x:A. max (--((g:A->real) x)) (&0)`]
        MEASURE_REAL_INTEGRAL_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN
       `(\x:A. max ((g:A->real) x) (&0) - max (--(g x)) (&0)) = g`
       SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_POSNEG; measure_real_integral]);;

the_interface := idelespart2_saved_interface;;
