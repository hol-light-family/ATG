(* ========================================================================= *)
(* Adelic Poisson summation for Schwartz-Bruhat functions on a number field  *)
(* k.                                                                        *)
(* For a Haar measure m on the adeles of k, a nontrivial adelic additive     *)
(* character psi (trivial on k) and f in the Schwartz-Bruhat space (the      *)
(* span of the adelic pure tensors): the translates of f are summable over   *)
(* k; the Fourier transform w |-> integral of psi(-(v * w)) * f v is again   *)
(* Schwartz-Bruhat; and the sum over k of f(x + a) equals the inverse of     *)
(* m(adelic box of a Z-basis w) times the sum over k of the Fourier          *)
(* transform at a times psi(a * x) (also the forms with the box measure 1    *)
(* and for pure tensors). Proof: reduce psi                                  *)
(* to a character that is standard at infinity (multiplication by a nonzero  *)
(* element of k), rescale the Haar measure, and induct over the span, from   *)
(* the pure-tensor Poisson summation of FLT/adelicpoissonsum.ml. Theorems    *)
(* that restate a lemma of that file are proved by citing it; copies of      *)
(* theorems or local lets of other files carry their sources in comments.    *)
(* ========================================================================= *)
(* Pruned for this repository: 39 of the 71 theorems of this file are kept.  *)

needs "Library/binomial.ml";;
needs "Library/iter.ml";;
needs "Library/frag.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/prime.ml";;
needs "Library/grouptheory.ml";;
needs "Library/products.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Multivariate/metric.ml";;
needs "Multivariate/homology.ml";;
needs "Library/matroids.ml";;
needs "Multivariate/vectors.ml";;
needs "Library/permutations.ml";;
needs "Multivariate/determinants.ml";;
needs "Multivariate/topology.ml";;
needs "Multivariate/convex.ml";;
needs "Multivariate/paths.ml";;
needs "Multivariate/polytope.ml";;
needs "Multivariate/degree.ml";;
needs "Multivariate/derivatives.ml";;
needs "Multivariate/integration.ml";;
needs "Multivariate/measure.ml";;
needs "Multivariate/complex_algebra.ml";;
needs "Multivariate/complexes.ml";;
needs "Multivariate/canal.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/moretop.ml";;
needs "Multivariate/cauchy.ml";;
needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "100/inclusion_exclusion.ml";;
needs "Probability/measure.ml";;
needs "Library/symmetric_group.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/ring_det.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/algmisc.ml";;
needs "Library/fieldtheory.ml";;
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
needs "Multivariate/complex_ring.ml";;
needs "Multivariate/complex_field.ml";;
needs "ANT/complex_embeddings.ml";;
needs "ANT/infinite_places.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;
needs "ANT/product_formula.ml";;
needs "ANT/linear_forms.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/quadratic.ml";;
needs "ANT/minkowski_theory.ml";;
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "ANT/valuation_residue.ml";;
needs "Library/agm.ml";;
needs "Library/multiplicative.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "100/fourier.ml";;
needs "FLT/adelicpoissonsum.ml";;
needs "FLT/adelicinversion.ml";;

let adelicpoissonsb_saved_interface = !the_interface;;
prioritize_real();;

let SCHWARTZ_BRUHAT_ZERO = prove
 (`!top:A topology. schwartz_bruhat top (\x. Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[schwartz_bruhat] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:complex->bool` THEN ASM_CASES_TAC `Cx(&0) IN s` THEN
    ASM_REWRITE_TAC[SET_RULE `{x:A | x IN t} = t`; EMPTY_GSPEC;
                    OPEN_IN_TOPSPACE; OPEN_IN_EMPTY];
    REWRITE_TAC[EMPTY_GSPEC; CLOSURE_OF_EMPTY; COMPACT_IN_EMPTY]]);;

let MIXED_SCHWARTZ_ZERO = prove
 (`!k:A ring. mixed_schwartz k (\x. Cx(&0))`,
  GEN_TAC THEN REWRITE_TAC[mixed_schwartz] THEN
  EXISTS_TAC `\(l:mixed_space_point list) (x:mixed_space_point). Cx(&0)` THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST; NORM_0;
              REAL_MUL_RZERO] THEN
  REPEAT GEN_TAC THEN EXISTS_TAC `&0:real` THEN REWRITE_TAC[REAL_LE_REFL]);;

let ADELIC_SCHWARTZ_BRUHAT_EQ_ON_ASBE_ZERO = prove
 (`!(k:A ring) f.
     (!x. x IN ring_carrier(adele_ring k) ==> f x = Cx(&0))
     ==> f IN adelic_schwartz_bruhat k`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(el 0 (CONJUNCTS(SPEC_ALL
    ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
  REWRITE_TAC[adelic_pure_tensor] THEN
  ASM_SMT_TAC[MIXED_SCHWARTZ_ZERO; SCHWARTZ_BRUHAT_ZERO; COMPLEX_MUL_LZERO]);;

let ADELIC_SCHWARTZ_BRUHAT_EQ_ON =
  prove
   (`!(k:A ring) f f'.
       f IN adelic_schwartz_bruhat k /\
       (!x. x IN ring_carrier(adele_ring k) ==> f' x = f x)
       ==> f' IN adelic_schwartz_bruhat k`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\x. f x + (f' x - f x)) IN adelic_schwartz_bruhat (k:A ring)`
    MP_TAC THENL
     [MATCH_MP_TAC(el 2 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
      ASM_SMT_TAC[ADELIC_SCHWARTZ_BRUHAT_EQ_ON_ASBE_ZERO; COMPLEX_SUB_REFL];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING]);;

let ADELIC_SCHWARTZ_BRUHAT_TRANSLATE = prove
 (`!(k:A ring) y f.
     number_field k /\ y IN ring_carrier(adele_ring k) /\
     f IN adelic_schwartz_bruhat k
     ==> (\x. f(ring_add (adele_ring k) x y)) IN adelic_schwartz_bruhat k`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    GEN_TAC THEN
  DISCH_TAC THEN MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN
  ASM_SMT_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES; ADELIC_PURE_TENSOR_TRANSLATE]);;

let APSB_USUMMABLE_EQ_ON = prove
 (`!s f g:A->complex.
        family_summable s f /\ (!x. x IN s ==> f x = g x)
            ==> family_summable s g`,
  MESON_TAC[FAMILY_SUMMABLE_EQ]);;

let APSB_ADELE_MAP_CARRIER = prove
 (`!(k:A ring) a. number_field k /\ a IN ring_carrier k
                  ==> adele_map k a IN ring_carrier(adele_ring k)`,
  SIMP_TAC[ADELE_MAP_IN_CARRIERS]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of FLT/adelicpoissonsum.ml under the names of this file: each      *)
(* theorem below that is proved by MATCH_ACCEPT_TAC restates one of them.    *)
(* ------------------------------------------------------------------------- *)

let APSB_ADH_L198_MEAS = prove
 (`!(top:A topology) m (q:A->real^N).
     radon_measure top m /\ continuous_map (top,euclidean) q
     ==> measure_measurable m q`,
  MATCH_ACCEPT_TAC RADON_MEASURE_CONTINUOUS_MAP_MEASURABLE);;

let APSB_ADH_L198_SUPF = prove
 (`!(k:A ring) (y:mixed_space_point).
     number_field k
     ==> &0 <= sup({abs(FST y v) | v IN real_infinite_places k} UNION
                   {norm(SND y w) | w IN complex_infinite_places k}) /\
         (!v. v IN real_infinite_places k
              ==> abs(FST y v) <= sup({abs(FST y v) | v IN
                real_infinite_places k} UNION
                                      {norm(SND y w) | w IN
                                        complex_infinite_places k})) /\
         (!w. w IN complex_infinite_places k
              ==> norm(SND y w) <= sup({abs(FST y v) | v IN
                real_infinite_places k} UNION
                                       {norm(SND y w) | w IN
                                         complex_infinite_places k}))`,
  MATCH_ACCEPT_TAC MIXED_SPACE_SUP_NORM_BOUNDS);;

let APSB_AP_MIXED_CONTINUOUS = prove
 (`!(k:A ring) (g:mixed_space_point->complex).
     number_field k /\ mixed_schwartz k g
     ==> continuous_map (mixed_space_topology k,euclidean) g`,
  MATCH_ACCEPT_TAC MIXED_SCHWARTZ_CONTINUOUS);;

let APSB_AP_MIXED_SUP_DECAY = prove
 (`!(k:A ring) (g:mixed_space_point->complex) n.
     number_field k /\ mixed_schwartz k g
     ==> ?C. !y. y IN topspace(mixed_space_topology k)
                 ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k}
                   UNION
                               {norm(SND y w) | w IN complex_infinite_places
                                 k}))
                     pow n * norm(g y) <= C`,
  MATCH_ACCEPT_TAC MIXED_SCHWARTZ_SUP_DECAY);;

let APSB_MSI_TR_SUM = prove
 (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> sum (complex_embeddings k) (\g. Re(z g)) =
         sum (real_infinite_places k) (\v. FST(mixed_space_map k z) v) +
         sum (complex_infinite_places k)
             (\v. &2 * Re(SND(mixed_space_map k z) v))`,
  MATCH_ACCEPT_TAC INFINITE_ADELE_TRACE_SUM_MIXED_SPACE);;

let APSB_MSI_MU_HAAR = prove
 (`!(k:A ring) mi.
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi
     ==> haar_measure (ring_additive_group(mixed_space_ring k))
                      (mixed_space_topology k)
           (pushforward_measure (mixed_space_map k)
                                (ring_carrier(mixed_space_ring k)) mi)`,
  MATCH_ACCEPT_TAC HAAR_MEASURE_MIXED_SPACE_PUSHFORWARD);;

let APSB_MSI_FT_PUSH = prove
 (`!(k:A ring) psi mi g u.
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              = cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     u IN ring_carrier(infinite_adele_ring k)
     ==> measure_integral mi
          (\v. psi(ring_neg (infinite_adele_ring k)
                     (ring_mul (infinite_adele_ring k) v u),
                   ring_0 (finite_adele_ring (ring_of_integers k))) *
               g(mixed_space_map k v)) =
         measure_integral
          (pushforward_measure (mixed_space_map k)
                               (ring_carrier(mixed_space_ring k)) mi)
          (\z. cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum (real_infinite_places k)
                      (\v. FST z v * FST (mixed_space_map k u) v) +
                    sum (complex_infinite_places k)
                      (\v. &2 * Re(SND z v * SND (mixed_space_map k u) v)))))
               * g z)`,
  MATCH_ACCEPT_TAC INFINITE_ADELE_FOURIER_MIXED_PUSHFORWARD);;

let APSB_MSI_MS_COMP = prove
 (`!(k:A ring) mi (g:mixed_space_point->complex).
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     mixed_schwartz k g
     ==> continuous_map (infinite_adele_topology k,euclidean)
                        (\u. g(mixed_space_map k u)) /\
         measure_integrable mi (\u. g(mixed_space_map k u))`,
  MATCH_ACCEPT_TAC MIXED_SCHWARTZ_INFINITE_ADELE_INTEGRABLE);;

let APSB_MSI_PT_INNER = prove
 (`!(k:A ring) m mi nu psi.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
              = cexp(Cx(&2 * pi) * ii *
                     Cx(sum (complex_embeddings k) (\g. Re(z g)))))
     ==> ?c. &0 < c /\
             !g h w.
               mixed_schwartz k g /\
               schwartz_bruhat (finite_adele_topology(ring_of_integers k)) h
                 /\
               w IN ring_carrier(adele_ring k)
               ==> measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v w)) *
                         g(mixed_space_map k (FST v)) * h(SND v)) =
                   Cx c *
                   measure_integral
                    (pushforward_measure (mixed_space_map k)
                                         (ring_carrier(mixed_space_ring k))
                            mi)
                    (\z. cexp(--(Cx(&2 * pi) * ii *
                           Cx(sum (real_infinite_places k)
                                (\v. FST z v *
                                     FST (mixed_space_map k (FST w)) v) +
                              sum (complex_infinite_places k)
                                (\v. &2 * Re(SND z v *
                                     SND (mixed_space_map k (FST w)) v))))) *
                         g z) *
                   measure_integral nu
                    (\v. psi(ring_0 (infinite_adele_ring k),
                             ring_neg (finite_adele_ring(ring_of_integers k))
                               (ring_mul (finite_adele_ring(ring_of_integers
                            k))
                                  v (SND w))) *
                         h v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` ADELIC_FOURIER_PURE_TENSOR)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FST w IN ring_carrier(infinite_adele_ring(k:A ring)) /\
    SND w IN ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[adele_ring; PROD_RING; IN_CROSS];
    ALL_TAC] THEN
  ASM_SMT_TAC[APSB_MSI_MS_COMP; APSB_MSI_FT_PUSH]);;

let APSB_INTEGRABLE_IMP_MEASURABLE = prove
 (`!m (f:A->real^N). measure_integrable m f ==> measure_measurable m f`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRABLE_MEASURABLE);;

let APSB_MEASURABLE_COMPLEX_MUL = prove
 (`!(m:X measure_space) (a:X->complex) (b:X->complex).
     measure_measurable m a /\ measure_measurable m b
     ==> measure_measurable m (\z. a z * b z)`,
  MATCH_ACCEPT_TAC MEASURE_MEASURABLE_COMPLEX_PRODUCT);;

let ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE = prove
 (`!(k:A ring) m psi f w.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\ f IN adelic_schwartz_bruhat k /\
     w IN ring_carrier(adele_ring k)
     ==> measure_integrable m
           (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                f v)`,
  MATCH_ACCEPT_TAC ADELIC_SCHWARTZ_BRUHAT_CHARACTER_INTEGRABLE);;

let APSB_INTEQ = prove
 (`!(m:B measure_space) (f:B->complex) g.
     (!x. x IN measure_carrier m ==> f x = g x)
     ==> measure_integral m f = measure_integral m g`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let MIXED_SPACE_TRACE_EMBEDDING_SUM = prove
 (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> algebra_trace(real_ring,mixed_space_ring k)
           (\a. RESTRICTION (real_infinite_places k) (\v. a),
                RESTRICTION (complex_infinite_places k) (\v. Cx a))
           (mixed_space_map k z) =
         sum (complex_embeddings k) (\g. Re(z g))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[APSB_MSI_TR_SUM] THEN
  MATCH_MP_TAC MIXED_SPACE_ALGEBRA_TRACE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let ADELIC_FOURIER_PURE_TENSOR_STANDARD_SB = prove
 (`!(k:A ring) m psi f.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0 (finite_adele_ring (ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum (complex_embeddings k) (\g. Re(z g))))) /\
     adelic_pure_tensor k f
     ==> (\w. measure_integral m
                (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w))
                  *
                     f v)) IN adelic_schwartz_bruhat k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL INFINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `mi:((A->real^2)->real^2)measure_space`) THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_RING_HAAR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `nu:finite_adele measure_space` STRIP_ASSUME_TAC)
    THEN
  MP_TAC(SPEC_ALL(ISPEC `k:A ring` APSB_MSI_PT_INNER)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (LABEL_TAC "ft" o CONJUNCT2)) THEN
  SUBGOAL_THEN `measure_carrier m = ring_carrier(adele_ring(k:A ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
    ALL_TAC] THEN
  UNDISCH_TAC `adelic_pure_tensor (k:A ring) f` THEN
  REWRITE_TAC[adelic_pure_tensor] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:mixed_space_point->complex`
   (X_CHOOSE_THEN `h:finite_adele->complex` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!w. measure_integral m
         (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
              (f v:complex)) =
        measure_integral m
         (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
              g(mixed_space_map (k:A ring) (FST v)) * h(SND v))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC APSB_INTEQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
  REMOVE_THEN "ft" (MP_TAC o SPECL [`g:mixed_space_point->complex`;
    `h:finite_adele->complex`]) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ_ALT]
    ADELIC_SCHWARTZ_BRUHAT_EQ_ON)) THEN
  MATCH_MP_TAC(el 3 (CONJUNCTS(SPEC_ALL ADELIC_SCHWARTZ_BRUHAT_RULES))) THEN
  ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_TENSOR; MIXED_SPACE_FOURIER_SCHWARTZ;
    FINITE_ADELE_FOURIER_SCHWARTZ_BRUHAT; APSB_MSI_MU_HAAR]);;

let ADELIC_FOURIER_SCHWARTZ_BRUHAT_STANDARD = prove
 (`!(k:A ring) m psi f.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     (!x. x IN ring_carrier(infinite_adele_ring k)
          ==> psi(x,ring_0(finite_adele_ring(ring_of_integers k))) =
              cexp(Cx(&2 * pi) * ii *
                   Cx(algebra_trace(real_ring,mixed_space_ring k)
                       (\a. RESTRICTION (real_infinite_places k) (\v. a),
                            RESTRICTION (complex_infinite_places k) (\v. Cx a))
                       (mixed_space_map k x)))) /\
     f IN adelic_schwartz_bruhat k
     ==> (\w. measure_integral m
                (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w))
                  *
                     f v)) IN adelic_schwartz_bruhat k`,
  MAP_EVERY X_GEN_TAC [`k:A ring`; `m:adele measure_space`;
                      `psi:adele->complex`; `f0:adele->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!f. f IN adelic_schwartz_bruhat (k:A ring)
        ==> f IN adelic_schwartz_bruhat k /\
            (\w. measure_integral m
                   (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v
                     w)) *
                        f v)) IN adelic_schwartz_bruhat k`
   (fun th -> ASM_SMT_TAC[th]) THEN
  MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN
  REWRITE_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES;
     ADELIC_FOURIER_PURE_TENSOR_STANDARD_SB; MIXED_SPACE_TRACE_EMBEDDING_SUM];
    REWRITE_TAC[COMPLEX_MUL_RZERO; GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0] THEN
    REWRITE_TAC[COMPLEX_VEC_0; ADELIC_SCHWARTZ_BRUHAT_RULES];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_EQ_ON THEN
    EXISTS_TAC `\w:adele. measure_integral m (\v. psi(ring_neg (adele_ring k)
      (ring_mul (adele_ring k) v w)) * f v) + measure_integral m (\v.
      psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) * g
      v)` THEN ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES; COMPLEX_ADD_LDISTRIB;
        MEASURE_INTEGRAL_ADD; ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_EQ_ON THEN
    EXISTS_TAC `\w:adele. c * measure_integral m (\v. psi(ring_neg (adele_ring
      k) (ring_mul (adele_ring k) v w)) * f v)` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES];
      X_GEN_TAC `w:adele` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[COMPLEX_RING `a * c * b:complex = c * a * b`] THEN
      ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL;
                   ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE]]]);;

let ADELIC_ADDITIVE_CHARACTER_FIELD_MUL = prove
 (`!(k:A ring) psi a.
     number_field k /\ adelic_additive_character k psi /\ a IN ring_carrier k
     ==> adelic_additive_character k
           (\y. psi(ring_mul (adele_ring k) (adele_map k a) y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[adelic_additive_character] THEN
    STRIP_TAC THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
    FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_ADD_LDISTRIB; RING_MUL];
    ASM_SIMP_TAC[RING_MUL_RZERO];
    ASM_SMT_TAC[RING_MUL];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE_LAMBDA THEN
    EXISTS_TAC `adele_topology (k:A ring)` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_RING_MUL; TOPOLOGICAL_RING_ADELE_RING;
      CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; TOPSPACE_ADELE_TOPOLOGY]]);;

let APSB_FIELD_MUL_CHAR_INFINITE = prove
 (`!(k:A ring)
    (psi:adele
         ->complex) a z.
     number_field k /\ a IN ring_carrier k /\
     z IN ring_carrier(infinite_adele_ring k)
     ==> (\y. psi(ring_mul (adele_ring k) (adele_map k a) y))
           (z,ring_0 (finite_adele_ring (ring_of_integers k))) =
         psi(ring_mul (infinite_adele_ring k) (FST(adele_map k a)) z,
             ring_0 (finite_adele_ring (ring_of_integers k)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `adele_map k (a:A) IN ring_carrier(adele_ring k)` MP_TAC THENL
   [MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_SIMP_TAC[ring_monomorphism; ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[adele_ring; adele_map; PROD_RING; IN_CROSS; RING_MUL_RZERO]);;

let RING_MUL_NEG_MUL_INVERSE_CANCEL = prove
 (`!(r:B ring) c d v w.
     c IN ring_carrier r /\ d IN ring_carrier r /\
     v IN ring_carrier r /\ w IN ring_carrier r /\
     ring_mul r c d = ring_1 r
     ==> ring_mul r c (ring_neg r (ring_mul r v (ring_mul r d w))) =
         ring_neg r (ring_mul r v w)`,
  RING_TAC);;

let ADELIC_FOURIER_INTEGRAL_CHAR_FIELD_MUL =
  prove
   (`!(k:A ring) m
      (psi:adele->complex)
      (f:adele->complex) a w.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       a IN ring_carrier k /\ ~(a = ring_0 k) /\
       w IN ring_carrier(adele_ring k)
       ==> measure_integral m
             (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                  f v) =
           measure_integral m
             (\v. psi(ring_mul (adele_ring k) (adele_map k a)
                       (ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v
                           (ring_mul (adele_ring k)
                             (adele_map k (ring_inv k a)) w)))) * f v)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RING_INV; FIELD_MUL_RINV;
        NUMBER_FIELD_IMP_FIELD; haar_measure; radon_measure;
        TOPSPACE_ADELE_TOPOLOGY; APSB_INTEQ; RING_MUL_NEG_MUL_INVERSE_CANCEL]);;

let ADELIC_FOURIER_SCHWARTZ_BRUHAT =
  prove
   (`!(k:A ring) m psi f.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       adelic_additive_character k psi /\
       ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
       f IN adelic_schwartz_bruhat k
       ==> (\w. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v w)) *
                       f v)) IN adelic_schwartz_bruhat k`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
    ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
      FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:adele measure_space`;
      `\y:adele.
        (psi:adele->complex) (ring_mul
        (adele_ring k) (adele_map k a) y)`; `f:adele->complex`]
      ADELIC_FOURIER_SCHWARTZ_BRUHAT_STANDARD) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_FIELD_MUL;
                   APSB_FIELD_MUL_CHAR_INFINITE;
                   MIXED_SPACE_TRACE_EMBEDDING_SUM];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!g. g IN adelic_schwartz_bruhat k
          ==> (\x. g(ring_mul (adele_ring k)
                       (adele_map k (ring_inv k (a:A))) x))
              IN adelic_schwartz_bruhat k`
      (fun lem -> DISCH_THEN(MP_TAC o BETA_RULE o MATCH_MP lem)) THENL
     [REWRITE_TAC[IN] THEN GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_MUL_UNIT THEN
      ASM_SMT_TAC[ring_unit; RING_MUL_SYM; RING_INV; FIELD_MUL_RINV;
        NUMBER_FIELD_IMP_FIELD];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_EQ_ON THEN
    POP_ASSUM(fun th -> EXISTS_TAC(lhand(concl th)) THEN REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[ADELIC_FOURIER_INTEGRAL_CHAR_FIELD_MUL]);;

let USUM_FIELD_MUL_REINDEX = prove
 (`!(k:A ring) b (g:A->real^N).
     field k /\ b IN ring_carrier k /\ ~(b = ring_0 k)
     ==> (family_summable (ring_carrier k) (\x. g(ring_mul k b x)) <=>
          family_summable (ring_carrier k) g) /\
         family_sum (ring_carrier k) (\x. g(ring_mul k b x)) =
         family_sum (ring_carrier k) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (ring_mul k b) (ring_carrier k) = ring_carrier (k:A ring)`
    ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `y:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN ASM_SIMP_TAC[RING_MUL];
      DISCH_TAC THEN EXISTS_TAC `ring_mul k (ring_inv k b) (y:A)` THEN
      ASM_SIMP_TAC[RING_MUL; RING_INV; RING_MUL_ASSOC; FIELD_MUL_RINV;
                   RING_MUL_LID]];
    ALL_TAC] THEN
  ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL; FIELD_IMP_INTEGRAL_DOMAIN;
    FAMILY_SUM_REINDEX; FAMILY_SUMMABLE_REINDEX; o_DEF]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_BOX_ONE = prove
 (`!(k:A ring) (w:num->A) m
    (psi:adele->complex)
    (f:adele->complex).
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     measure_value m (adelic_box k w) = &1 /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     adelic_pure_tensor k f
     ==> family_summable (ring_carrier k) (\a. f(adele_map k a)) /\
         family_summable (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v)) /\
         family_sum (ring_carrier k) (\a. f(adele_map k a)) =
         family_sum (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`; `m:adele measure_space`;
    `\y:adele.
      (psi:adele->complex) (ring_mul
      (adele_ring k) (adele_map k c) y)`; `f:adele->complex`]
    ADELIC_PURE_TENSOR_POISSON_SUMMATION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_FIELD_MUL;
                 APSB_FIELD_MUL_CHAR_INFINITE;
                 MIXED_SPACE_TRACE_EMBEDDING_SUM];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
    FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier k ==> measure_integral m (\v. psi(ring_neg (adele_ring
     k) (ring_mul (adele_ring k) v (adele_map k b))) * (f:adele-> complex) v) =
     measure_integral m (\v. psi(ring_mul (adele_ring k) (adele_map k c)
     (ring_neg (adele_ring k) (ring_mul (adele_ring k) v (adele_map k (ring_mul
     k (ring_inv k c) b))))) * f v)`
   (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUM_EQ th;
                          MATCH_MP FAMILY_SUMMABLE_IFF th]) THENL
   [ASM_SIMP_TAC[RING_INV; ADELIC_FOURIER_INTEGRAL_CHAR_FIELD_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[USUM_FIELD_MUL_REINDEX; NUMBER_FIELD_IMP_FIELD; RING_INV;
    FIELD_INV_EQ_0]);;

let APSB_AFP_VSCALE = prove
 (`!(m:B measure_space) m' a (f:B->real^N).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m f /\ measure_measurable m' f
     ==> (measure_integrable m' f <=> measure_integrable m f) /\
         measure_integral m' f = a % measure_integral m f`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRAL_SCALED);;

let USUM_COMPLEX_LMUL_EQ_ON = prove
 (`!s (f:A->complex) g c.
     family_summable s f /\ (!x. x IN s ==> g x = c * f x)
     ==> family_summable s g /\ family_sum s g = c * family_sum s f`,
  ASM_SMT_TAC[FAMILY_SUM_EQ; FAMILY_SUMMABLE_IFF; FAMILY_SUMMABLE_COMPLEX_LMUL;
    FAMILY_SUM_COMPLEX_LMUL]);;

let ADELIC_PURE_TENSOR_POISSON_SUMMATION_HAAR = prove
 (`!(k:A ring) (w:num->A) m
    (psi:adele->complex)
    (f:adele->complex).
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     adelic_pure_tensor k f
     ==> family_summable (ring_carrier k) (\a. f(adele_map k a)) /\
         family_summable (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v)) /\
         family_sum (ring_carrier k) (\a. f(adele_map k a)) =
         inv(Cx(measure_value m (adelic_box k w))) *
         family_sum (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADELIC_BOX_HAAR_MEASURE_NORMALIZED)
    THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:adele measure_space` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `m0:adele measure_space`; `m:adele measure_space`]
    ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!m':adele measure_space.
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m' ==>
     adelic_box k w IN measure_sets m'`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[haar_measure; radon_measure; BOREL_IN_ADELIC_BOX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_MUL_RID; ADELIC_PURE_TENSOR_POISSON_SUMMATION_BOX_ONE] THEN
  SUBGOAL_THEN
   `!b. b IN ring_carrier k
        ==> measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k b))) *
                   f v) =
            Cx c *
            measure_integral m0
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map (k:A ring) b))) *
                   f v)`
    ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`m0:adele measure_space`;
       `m:adele measure_space`; `c:real`; rand(lhs w)] APSB_AFP_VSCALE)) THEN
    ASM_SIMP_TAC[] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC APSB_INTEGRABLE_IMP_MEASURABLE THEN
      MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE THEN
      ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN
      MP_TAC(SPEC `k:A ring` RING_MONOMORPHISM_ADELE_MAP) THEN
      ASM_SIMP_TAC[ring_monomorphism; ring_homomorphism; SUBSET;
        FORALL_IN_IMAGE];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[USUM_COMPLEX_LMUL_EQ_ON; COMPLEX_MUL_ASSOC; CX_INJ;
    COMPLEX_MUL_LINV; COMPLEX_MUL_LID;
      ADELIC_PURE_TENSOR_POISSON_SUMMATION_BOX_ONE]);;

let ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION =
  prove
   (`!(k:A ring) (w:num->A) m
      (psi:adele->complex)
      (f:adele->complex).
       number_field k /\
       free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
         (extension_degree (subfield_generated k {},k) I) w /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       adelic_additive_character k psi /\
       ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
       f IN adelic_schwartz_bruhat k
       ==> family_summable (ring_carrier k) (\a. f(adele_map k a)) /\
           family_summable (ring_carrier k)
             (\a. measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v (adele_map k a))) *
                         f v)) /\
           family_sum (ring_carrier k) (\a. f(adele_map k a)) =
           inv(Cx(measure_value m (adelic_box k w))) *
           family_sum (ring_carrier k)
             (\a. measure_integral m
                    (\v. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) v (adele_map k a))) *
                         f v))`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(!f:A->B. P f ==> P f /\ Q f) ==> (!f. P f ==> Q f)`) THEN
    MATCH_MP_TAC ADELIC_SCHWARTZ_BRUHAT_INDUCT THEN
    REWRITE_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES;
       ADELIC_PURE_TENSOR_POISSON_SUMMATION_HAAR];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[COMPLEX_MUL_RZERO; GSYM COMPLEX_VEC_0; MEASURE_INTEGRAL_0;
        FAMILY_SUM_0; FAMILY_SUMMABLE_0] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO];
      ALL_TAC] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_RULES] THENL
     [SUBGOAL_THEN
       `!b. b IN ring_carrier k
            ==> measure_integral m
                 (\v. psi(ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v (adele_map (k:A ring) b))) *
                      (f v + g v:complex)) =
                measure_integral m
                 (\v. psi(ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v (adele_map k b))) * f v) +
                measure_integral m
                 (\v. psi(ring_neg (adele_ring k)
                        (ring_mul (adele_ring k) v (adele_map k b))) * g v)`
       (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUM_EQ th;
                              MATCH_MP FAMILY_SUMMABLE_IFF th])
      THENL
       [ASM_SIMP_TAC[COMPLEX_ADD_LDISTRIB; MEASURE_INTEGRAL_ADD;
          ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE; APSB_ADELE_MAP_CARRIER];
        ASM_SIMP_TAC[FAMILY_SUMMABLE_ADD; FAMILY_SUM_ADD] THEN
        CONV_TAC COMPLEX_RING];
      SUBGOAL_THEN
       `!b. b IN ring_carrier k ==> measure_integral m (\v. psi(ring_neg
         (adele_ring k) (ring_mul (adele_ring k) v (adele_map (k:A ring) b))) *
         c * f v) = c * measure_integral m (\v. psi(ring_neg (adele_ring k)
         (ring_mul (adele_ring k) v (adele_map k b))) * f v)`
       (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUM_EQ th;
                              MATCH_MP FAMILY_SUMMABLE_IFF th])
      THENL
       [REPEAT STRIP_TAC THEN
        ONCE_REWRITE_TAC[COMPLEX_RING `a * c * b:complex = c * a * b`] THEN
        ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL;
                     ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE;
                     APSB_ADELE_MAP_CARRIER];
        ASM_SIMP_TAC[FAMILY_SUMMABLE_COMPLEX_LMUL; FAMILY_SUM_COMPLEX_LMUL] THEN
        CONV_TAC COMPLEX_RING]]);;

let APSB_USUM_DELETE_POINT = prove
 (`!s (u:A->real^N) a.
        family_summable s u /\ a IN s
        ==> family_summable (s DELETE a) u /\
            family_sum s u = u a + family_sum (s DELETE a) u`,
  SIMP_TAC[FAMILY_SUMMABLE_DELETE; FAMILY_SUM_DELETE] THEN
  REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC);;

let ADELE_HAAR_INTEGRAL_TRANSLATE = prove
 (`!(k:A ring) m y
    (h:adele->real^N).
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     y IN ring_carrier(adele_ring k)
     ==> (measure_integrable m (\v. h(ring_add (adele_ring k) y v)) <=>
          measure_integrable m h) /\
         measure_integral m (\v. h(ring_add (adele_ring k) y v)) =
         measure_integral m h`,
  ASM_SMT_TAC[haar_measure; left_invariant_measure; RING_ADDITIVE_GROUP;
    MEASURE_INTEGRAL_PUSHFORWARD; RING_ADD; o_DEF]);;

let ADELIC_FOURIER_INTEGRAL_TRANSLATE_AFIT_ALG = prove
 (`!(r:B ring) x v w.
     x IN ring_carrier r /\ v IN ring_carrier r /\ w IN ring_carrier r
     ==> ring_add r (ring_mul r x w)
           (ring_neg r (ring_mul r (ring_add r x v) w)) =
         ring_neg r (ring_mul r v w)`,
  RING_TAC);;

let ADELIC_FOURIER_INTEGRAL_TRANSLATE =
  prove
   (`!(k:A ring) m
      (psi:adele->complex)
      (f:adele->complex) x w.
       number_field k /\
       haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
       adelic_additive_character k psi /\ f IN adelic_schwartz_bruhat k /\
       x IN ring_carrier(adele_ring k) /\ w IN ring_carrier(adele_ring k)
       ==> measure_integral m
             (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                  f(ring_add (adele_ring k) v x)) =
           psi(ring_mul (adele_ring k) x w) *
           measure_integral m
             (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                  f v)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `m:adele measure_space`; `x:adele`;
      `\u. psi(ring_add (adele_ring k) (ring_mul (adele_ring k) x w)
                 (ring_neg (adele_ring k) (ring_mul (adele_ring k) u w))) *
           (f:adele->complex) u`] ADELE_HAAR_INTEGRAL_TRANSLATE) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[]
     `a = a' /\ b' = c ==> a' = b' ==> a = (c:complex)`) THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[APSB_INTEQ; ADELIC_FOURIER_INTEGRAL_TRANSLATE_AFIT_ALG;
       RING_ADD_SYM; haar_measure; radon_measure; TOPSPACE_ADELE_TOPOLOGY];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `measure_integral m (\u. psi(ring_mul (adele_ring k) x w)
      * (psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) u w)) *
      (f:adele->complex) u))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[APSB_INTEQ; COMPLEX_MUL_ASSOC; adelic_additive_character;
       RING_MUL; RING_NEG; haar_measure; radon_measure;
         TOPSPACE_ADELE_TOPOLOGY];
      ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL;
                   ADELIC_SCHWARTZ_BRUHAT_CHAR_INTEGRABLE]]);;

let ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION_TRANSLATE = prove
 (`!(k:A ring) (w:num->A) m
    (psi:adele->complex)
    (f:adele->complex) x.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
       (extension_degree (subfield_generated k {},k) I) w /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     adelic_additive_character k psi /\
     ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)) /\
     f IN adelic_schwartz_bruhat k /\ x IN ring_carrier(adele_ring k)
     ==> family_summable (ring_carrier k)
           (\a. f(ring_add (adele_ring k) x (adele_map k a))) /\
         family_summable (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v) *
                psi(ring_mul (adele_ring k) (adele_map k a) x)) /\
         family_sum (ring_carrier k)
           (\a. f(ring_add (adele_ring k) x (adele_map k a))) =
         inv(Cx(measure_value m (adelic_box k w))) *
         family_sum (ring_carrier k)
           (\a. measure_integral m
                  (\v. psi(ring_neg (adele_ring k)
                             (ring_mul (adele_ring k) v (adele_map k a))) *
                       f v) *
                psi(ring_mul (adele_ring k) (adele_map k a) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `w:num->A`; `m:adele measure_space`;
    `psi:adele->complex`;
    `\v. (f:adele->complex) (ring_add (adele_ring k) v x)`]
    ADELIC_SCHWARTZ_BRUHAT_POISSON_SUMMATION) THEN
  ASM_SIMP_TAC[ADELIC_SCHWARTZ_BRUHAT_TRANSLATE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k ==> (f:adele->complex) (ring_add
     (adele_ring k) x (adele_map k a)) = f(ring_add (adele_ring k) (adele_map k
     a) x)`
   (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUM_EQ th;
                          MATCH_MP FAMILY_SUMMABLE_IFF th]) THENL
   [ASM_SMT_TAC[RING_ADD_SYM; APSB_ADELE_MAP_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ring_carrier k
        ==> measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map k a))) *
                   f v) *
            psi(ring_mul (adele_ring k) (adele_map k a) x) =
            measure_integral m
              (\v. psi(ring_neg (adele_ring k)
                         (ring_mul (adele_ring k) v (adele_map (k:A ring) a))) *
                   f(ring_add (adele_ring k) v x))`
   (fun th -> REWRITE_TAC[MATCH_MP FAMILY_SUM_EQ th;
                          MATCH_MP FAMILY_SUMMABLE_IFF th]) THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ADELIC_FOURIER_INTEGRAL_TRANSLATE;
      APSB_ADELE_MAP_CARRIER] THEN
    ASM_SMT_TAC[COMPLEX_MUL_SYM; RING_MUL_SYM; APSB_ADELE_MAP_CARRIER];
    ASM_SIMP_TAC[]]);;

the_interface := adelicpoissonsb_saved_interface;;
