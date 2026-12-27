(* ========================================================================= *)
(* Lemmas for adelic Fourier inversion, first step (adelic Fourier           *)
(* analysis).                                                                *)
(* ADELIC_FOURIER_PURE_TENSOR: for Haar measures m, mi, nu on the adeles,    *)
(* the infinite adeles and the finite adeles of a number field there is c >  *)
(* 0 such that the adelic Fourier transform of a pure tensor g(FST x) *      *)
(* h(SND x) is Cx c times the product of the transforms of g and h (g        *)
(* continuous and integrable on the infinite adeles, h Schwartz-Bruhat on    *)
(* the finite adeles). Its helpers are the lemmas with its name as prefix    *)
(* that stand before it; so for the other theorems.                          *)
(* MIXED_SPACE_FOURIER_SCHWARTZ: the Fourier transform (trace pairing        *)
(* written out) of a Schwartz function on the mixed space of a number field  *)
(* is again Schwartz (an instance of MIXED_SHAPE_FOURIER_SCHWARTZ).          *)
(* ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD: the shape of a nontrivial    *)
(* additive character on the infinite adeles.                                *)
(* MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE: for a number field k, a Haar   *)
(* measure mu on the mixed space, a Schwartz function g on it, a fractional  *)
(* ideal J and an injective enumeration E of the trace dual of J, the norms  *)
(* of the Fourier transform of g at the points E n times a character are     *)
(* summable (a common denominator d of the trace dual reduces the sum to one *)
(* over the integers of k, which MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE   *)
(* bounds).                                                                  *)
(* General lemmas on measures and on mixed shapes that several of these      *)
(* proofs use stand before their first use under names without prefix. The   *)
(* helpers _ADH_L198_* and _AP_* of MIXED_SHAPE_FOURIER_SCHWARTZ stand in    *)
(* FLT/adelichaar.ml and FLT/adelicpoisson.ml, before the number field       *)
(* forms that are their instances.                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 79 of the 98 theorems of this file are kept.  *)

needs "FLT/adelicpoisson.ml";;
needs "FLT/measureconv.ml";;

(* The two components of an adele.                                           *)
let ADELE_RING_CARRIER_COMPONENTS = prove
 (`!(k:A ring) x.
     x IN ring_carrier(adele_ring k)
     ==> FST x IN ring_carrier(infinite_adele_ring k) /\
         SND x IN ring_carrier(finite_adele_ring(ring_of_integers k))`,
  REWRITE_TAC[adele_ring; PROD_RING; FORALL_PAIR_THM; IN_CROSS]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_HAAR = prove
 (`!(k:A ring) m mi nu.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu
     ==> ?a. &0 < a /\
             measure_carrier m = measure_carrier (prod_measure mi nu) /\
             !s. s IN measure_sets (prod_measure mi nu) /\ s IN measure_sets m
                 ==> (s IN measure_finite m <=>
                      s IN measure_finite (prod_measure mi nu)) /\
                     measure_value m s =
                     a * measure_value (prod_measure mi nu) s`,
  ASM_SMT_TAC[HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE;
    SECOND_COUNTABLE_ADELE_TOPOLOGY; adele_ring; adele_topology;
    RING_ADDITIVE_GROUP_PROD_RING; HAAR_MEASURE_PROD_GROUP;
    SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
    SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
    COUNTABLE_RING_OF_INTEGERS]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_VSCALE = prove
 (`!(m:B measure_space) m' a (f:B->real^N).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m f /\ measure_measurable m' f
     ==> (measure_integrable m' f <=> measure_integrable m f) /\
         measure_integral m' f = a % measure_integral m f`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRAL_SCALE);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_PMEAS = prove
 (`!(top1:A topology) (top2:B topology) m1 m2 (q:A#B->real^N).
     second_countable top1 /\ second_countable top2 /\
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_carrier m1 = topspace top1 /\
     measure_carrier m2 = topspace top2 /\
     (!u. open_in top1 u ==> u IN measure_sets m1) /\
     (!v. open_in top2 v ==> v IN measure_sets m2) /\
     continuous_map (prod_topology top1 top2,euclidean) q
     ==> measure_measurable (prod_measure m1 m2) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[measure_measurable] THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC BOREL_IN_PROD_MEASURE_SETS THEN
  MAP_EVERY EXISTS_TAC [`top1:A topology`; `top2:B topology`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC OPEN_IMP_BOREL_IN THEN
  ASM_REWRITE_TAC[PROD_MEASURE_CARRIER; GSYM TOPSPACE_PROD_TOPOLOGY] THEN
  ASM_SMT_TAC[OPEN_IN_CONTINUOUS_MAP_PREIMAGE; OPEN_IN]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_BDD = prove
 (`!m (q:A->real^N) k B.
     measure_measurable m q /\ k IN measure_finite m /\
     (!x. x IN measure_carrier m ==> norm(q x) <= B) /\
     (!x. x IN measure_carrier m /\ ~(x IN k) ==> q x = vec 0)
     ==> measure_integrable m q`,
  ASM_SMT_TAC[MEASURE_INTEGRABLE_REAL_DOMINATED;
    MEASURE_REAL_INTEGRAL_POS_STEP; MEASURE_REAL_INTEGRAL_ZERO; NORM_0]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_SBINT = prove
 (`!(top:A topology) m (q:A->complex) h.
     radon_measure top m /\ schwartz_bruhat top h /\
     measure_measurable m q /\
     (!x. x IN topspace top ==> norm(q x) <= norm(h x))
     ==> measure_integrable m q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[schwartz_bruhat; radon_measure] THEN
  ABBREV_TAC
   `K = top closure_of {x | x IN topspace top /\ ~((h:A->complex) x = Cx(&0))}`
  THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?B. !x. x IN topspace top ==> norm((h:A->complex) x) <= B`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `bounded(IMAGE (h:A->complex) K)` MP_TAC THENL
     [ASM_SMT_TAC[COMPACT_IMP_BOUNDED; COMPACT_IN_EUCLIDEAN; IMAGE_COMPACT_IN;
        CONTINUOUS_MAP; TOPSPACE_EUCLIDEAN; SUBSET_UNIV];
      ALL_TAC] THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[CLOSURE_OF_SUBSET];
    ALL_TAC] THEN
  ASM_SMT_TAC[ADELIC_FOURIER_PURE_TENSOR_AFP_BDD; NORM_LE_0; COMPLEX_NORM_CX;
    CLOSURE_OF_SUBSET]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_CCOMP = prove
 (`!(top:A topology) (top':B topology) (f:A->B) (p:B->complex).
     continuous_map (top,top') f /\ continuous_map (top',euclidean) p
     ==> continuous_map (top,euclidean) (\x. p(f x))`,
  ASM_SMT_TAC[o_DEF; CONTINUOUS_MAP_COMPOSE]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_GCONT = prove
 (`!(k:A ring) psi g w.
     number_field k /\ adelic_additive_character k psi /\
     continuous_map (infinite_adele_topology k,euclidean) g /\
     w IN ring_carrier(adele_ring k)
     ==> continuous_map (infinite_adele_topology k,euclidean)
          (\u. psi(ring_neg (infinite_adele_ring k)
                     (ring_mul (infinite_adele_ring k) u (FST w)),
                   ring_0 (finite_adele_ring(ring_of_integers k))) * g u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ADELE_RING_CARRIER_COMPONENTS) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ADELIC_FOURIER_PURE_TENSOR_AFP_CCOMP THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[adelic_additive_character]] THEN
  MP_TAC(SPEC_ALL TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
  MP_TAC(ISPEC `ring_of_integers(k:A ring)`
    TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; adele_topology;
    CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_RING_NEG;
    CONTINUOUS_MAP_RING_MUL; CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
    topological_ring; RING_0]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_HCONT = prove
 (`!(k:A ring) psi h w.
     number_field k /\ adelic_additive_character k psi /\
     schwartz_bruhat (finite_adele_topology(ring_of_integers k)) h /\
     w IN ring_carrier(adele_ring k)
     ==> continuous_map (finite_adele_topology(ring_of_integers k),euclidean)
          (\v. psi(ring_0 (infinite_adele_ring k),
                   ring_neg (finite_adele_ring(ring_of_integers k))
                     (ring_mul (finite_adele_ring(ring_of_integers k))
                        v (SND w))) * h v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ADELE_RING_CARRIER_COMPONENTS) THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[schwartz_bruhat; CONTINUOUS_MAP; TOPSPACE_EUCLIDEAN]] THEN
  MATCH_MP_TAC ADELIC_FOURIER_PURE_TENSOR_AFP_CCOMP THEN
  EXISTS_TAC `adele_topology (k:A ring)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SMT_TAC[adelic_additive_character]] THEN
  MP_TAC(SPEC_ALL TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
  MP_TAC(ISPEC `ring_of_integers(k:A ring)`
    TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; adele_topology;
    CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_CONST; topological_ring;
    RING_0; CONTINUOUS_MAP_RING_NEG; CONTINUOUS_MAP_RING_MUL;
    CONTINUOUS_MAP_ID]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_COMB = prove
 (`!(m:(A#B) measure_space) (m1:A measure_space) (m2:B measure_space) a
    (f:A#B->complex) (G:A->complex) (H:B->complex) top1 top2.
     &0 < a /\
     measure_carrier m = measure_carrier (prod_measure m1 m2) /\
     (!s. s IN measure_sets (prod_measure m1 m2) /\ s IN measure_sets m
          ==> (s IN measure_finite m <=>
               s IN measure_finite (prod_measure m1 m2)) /\
              measure_value m s = a * measure_value (prod_measure m1 m2) s) /\
     radon_measure (prod_topology top1 top2) m /\
     radon_measure top1 m1 /\ radon_measure top2 m2 /\
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     second_countable top1 /\ second_countable top2 /\
     continuous_map (top1,euclidean) G /\ continuous_map (top2,euclidean) H /\
     measure_integrable m1 G /\ measure_integrable m2 H /\
     (!x. x IN topspace(prod_topology top1 top2)
          ==> f x = G(FST x) * H(SND x))
     ==> measure_integral m f =
         Cx a * measure_integral m1 G * measure_integral m2 H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `continuous_map (prod_topology top1 top2,euclidean)
      (\z. (G:A->complex)(FST z) * (H:B->complex)(SND z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    ASM_SMT_TAC[ADELIC_FOURIER_PURE_TENSOR_AFP_CCOMP; CONTINUOUS_MAP_FST;
      CONTINUOUS_MAP_SND];
    ALL_TAC] THEN
  ASM_SMT_TAC[RADON_MEASURE_CONTINUOUS_IMP_MEASURABLE;
    ADELIC_FOURIER_PURE_TENSOR_AFP_TENSOR; ADELIC_FOURIER_PURE_TENSOR_AFP_VSCALE;
    MEASURE_INTEGRAL_EQ_ON; radon_measure; COMPLEX_CMUL;
      ADELIC_FOURIER_PURE_TENSOR_AFP_PMEAS; OPEN_IMP_BOREL_IN]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_DOM = prove
 (`!(top:A topology) m (p:A->complex) g.
     radon_measure top m /\ continuous_map (top,euclidean) (\x. p x * g x) /\
     (measure_integrable m g \/ schwartz_bruhat top g) /\
     (!x. x IN topspace top ==> norm(p x) = &1)
     ==> measure_integrable m (\x. p x * g x)`,
  ASM_SMT_TAC[RADON_MEASURE_CONTINUOUS_IMP_MEASURABLE;
    MEASURE_INTEGRABLE_REAL_DOMINATED; MEASURE_INTEGRABLE_IMP_NORM_REAL_INTEGRABLE;
    radon_measure; COMPLEX_NORM_MUL; ADELIC_FOURIER_PURE_TENSOR_AFP_SBINT]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_SPLIT = prove
 (`!(r1:A ring) (r2:B ring) (psi:A#B->complex) (g:A->complex) (h:B->complex)
    x1 x2 w1 w2.
     (!x y. x IN ring_carrier(prod_ring r1 r2) /\
            y IN ring_carrier(prod_ring r1 r2)
            ==> psi(ring_add (prod_ring r1 r2) x y) = psi x * psi y) /\
     x1 IN ring_carrier r1 /\ x2 IN ring_carrier r2 /\
     w1 IN ring_carrier r1 /\ w2 IN ring_carrier r2
     ==> psi(ring_neg (prod_ring r1 r2)
               (ring_mul (prod_ring r1 r2) (x1,x2) (w1,w2))) * g x1 * h x2 =
         (psi(ring_neg r1 (ring_mul r1 x1 w1),ring_0 r2) * g x1) *
         (psi(ring_0 r1,ring_neg r2 (ring_mul r2 x2 w2)) * h x2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`(ring_neg (r1:A ring) (ring_mul r1 x1 w1),ring_0 (r2:B ring))`;
    `(ring_0 (r1:A ring),ring_neg (r2:B ring) (ring_mul r2 x2 w2))`]) THEN
  ASM_SIMP_TAC[PROD_RING; IN_CROSS; RING_0; RING_NEG; RING_MUL;
               RING_ADD_RZERO; RING_ADD_LZERO] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_SPLIT2 = prove
 (`!(r1:A ring) (r2:B ring) (psi:A#B->complex) (g:A->complex) (h:B->complex)
    x w.
     (!x y. x IN ring_carrier(prod_ring r1 r2) /\
            y IN ring_carrier(prod_ring r1 r2)
            ==> psi(ring_add (prod_ring r1 r2) x y) = psi x * psi y) /\
     x IN ring_carrier(prod_ring r1 r2) /\ w IN ring_carrier(prod_ring r1 r2)
     ==> psi(ring_neg (prod_ring r1 r2) (ring_mul (prod_ring r1 r2) x w)) *
         g(FST x) * h(SND x) =
         (psi(ring_neg r1 (ring_mul r1 (FST x) (FST w)),ring_0 r2) * g(FST
           x)) *
         (psi(ring_0 r1,ring_neg r2 (ring_mul r2 (SND x) (SND w))) * h(SND
           x))`,
  ASM_SMT_TAC[ADELIC_FOURIER_PURE_TENSOR_AFP_SPLIT; PROD_RING; IN_CROSS]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of a pure tensor.                                   *)
(* ------------------------------------------------------------------------- *)

(* Is the head constant of the conclusion of th the constant named s?         *)
let ADELIC_PURE_TENSOR_POISSON_SUMMATION_ISC s th = try
  fst(dest_const(fst(strip_comb(concl th)))) = s
               with Failure _ -> false;;

(* The Fourier transform of a pure tensor, with the factor of the measures  *)
(* stated: m is c times the product measure of mi and nu on the sets that   *)
(* both measure. ADELIC_FOURIER_PURE_TENSOR is this without that conjunct.  *)
let ADELIC_FOURIER_PURE_TENSOR_SCALED =
  prove
 (`!(k:A ring) m mi nu.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu
     ==> ?c. &0 < c /\
             (!s. s IN measure_sets (prod_measure mi nu) /\
                  s IN measure_sets m
                  ==> measure_value m s =
                      c * measure_value (prod_measure mi nu) s) /\
             !psi g h w.
               adelic_additive_character k psi /\
               continuous_map (infinite_adele_topology k,euclidean) g /\
               measure_integrable mi g /\
               schwartz_bruhat (finite_adele_topology(ring_of_integers k)) h
                   /\
               w IN ring_carrier(adele_ring k)
               ==> measure_integral m
                    (\x. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) x w)) *
                         g(FST x) * h(SND x)) =
                   Cx c *
                   measure_integral mi
                    (\u. psi(ring_neg (infinite_adele_ring k)
                               (ring_mul (infinite_adele_ring k) u (FST w)),
                             ring_0 (finite_adele_ring(ring_of_integers k))) *
                         g u) *
                   measure_integral nu
                    (\v. psi(ring_0 (infinite_adele_ring k),
                             ring_neg (finite_adele_ring(ring_of_integers k))
                               (ring_mul (finite_adele_ring(ring_of_integers
                                   k))
                                  v (SND w))) *
                         h v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ADELIC_FOURIER_PURE_TENSOR_AFP_HAAR) THEN
    ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:real` THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `second_countable (infinite_adele_topology (k:A ring)) /\
    second_countable (finite_adele_topology (ring_of_integers k)) /\
    topspace(infinite_adele_topology k) = ring_carrier(infinite_adele_ring k)
        /\
    topspace(finite_adele_topology(ring_of_integers k)) =
    ring_carrier(finite_adele_ring(ring_of_integers k))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
     SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
     COUNTABLE_RING_OF_INTEGERS; topological_ring;
     TOPOLOGICAL_RING_INFINITE_ADELE_RING; TOPOLOGICAL_RING_FINITE_ADELE_RING];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[adelic_additive_character; adele_ring] o
    check (ADELIC_PURE_TENSOR_POISSON_SUMMATION_ISC
           "adelic_additive_character")) THEN
  MATCH_MP_TAC ADELIC_FOURIER_PURE_TENSOR_AFP_COMB THEN
  MAP_EVERY EXISTS_TAC [`infinite_adele_topology (k:A ring)`;
                        `finite_adele_topology(ring_of_integers(k:A
                          ring))`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[adele_topology; haar_measure];
    ASM_SMT_TAC[haar_measure];
    ASM_SMT_TAC[haar_measure];
    ASM_SMT_TAC[HAAR_MEASURE_SIGMA_FINITE];
    ASM_SMT_TAC[HAAR_MEASURE_SIGMA_FINITE];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ADELIC_FOURIER_PURE_TENSOR_AFP_GCONT];
    ASM_SIMP_TAC[ADELIC_FOURIER_PURE_TENSOR_AFP_HCONT];
    MATCH_MP_TAC ADELIC_FOURIER_PURE_TENSOR_AFP_DOM THEN
    EXISTS_TAC `infinite_adele_topology (k:A ring)` THEN
    MP_TAC(SPEC_ALL ADELIC_FOURIER_PURE_TENSOR_AFP_GCONT) THEN
      ASM_SMT_TAC[haar_measure; ADELIC_ADDITIVE_CHARACTER_NORM; adele_ring;
        PROD_RING; IN_CROSS; RING_NEG; RING_MUL; RING_0];
    MATCH_MP_TAC ADELIC_FOURIER_PURE_TENSOR_AFP_DOM THEN
    EXISTS_TAC `finite_adele_topology(ring_of_integers(k:A ring))` THEN
    MP_TAC(SPEC_ALL ADELIC_FOURIER_PURE_TENSOR_AFP_HCONT) THEN
      ASM_SMT_TAC[haar_measure; ADELIC_ADDITIVE_CHARACTER_NORM; adele_ring;
        PROD_RING; IN_CROSS; RING_NEG; RING_MUL; RING_0];
    ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[adele_ring] THEN
    MATCH_MP_TAC ADELIC_FOURIER_PURE_TENSOR_AFP_SPLIT2 THEN
    ASM_SMT_TAC[adele_ring; PROD_RING]]);;

let ADELIC_FOURIER_PURE_TENSOR = prove
 (`!(k:A ring) m mi nu.
     number_field k /\
     haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
                  (infinite_adele_topology k) mi /\
     haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                  (finite_adele_topology(ring_of_integers k)) nu
     ==> ?c. &0 < c /\
             !psi g h w.
               adelic_additive_character k psi /\
               continuous_map (infinite_adele_topology k,euclidean) g /\
               measure_integrable mi g /\
               schwartz_bruhat (finite_adele_topology(ring_of_integers k)) h /\
               w IN ring_carrier(adele_ring k)
               ==> measure_integral m
                    (\x. psi(ring_neg (adele_ring k)
                               (ring_mul (adele_ring k) x w)) *
                         g(FST x) * h(SND x)) =
                   Cx c *
                   measure_integral mi
                    (\u. psi(ring_neg (infinite_adele_ring k)
                               (ring_mul (infinite_adele_ring k) u (FST w)),
                             ring_0 (finite_adele_ring(ring_of_integers k))) *
                         g u) *
                   measure_integral nu
                    (\v. psi(ring_0 (infinite_adele_ring k),
                             ring_neg (finite_adele_ring(ring_of_integers k))
                               (ring_mul (finite_adele_ring(ring_of_integers k))
                                  v (SND w))) *
                         h v)`,
  ASM_SMT_TAC[ADELIC_FOURIER_PURE_TENSOR_SCALED]);;

(* The helpers of the theorem.                                             *)
let MIXED_SHAPE_FOURIER_SCHWARTZ_REAL_POW_MUL_LE_POW_ADD = prove
 (`!a:real b n. &0 <= a /\ &0 <= b
           ==> a pow n * b <= a pow (n + 1) + b pow (n + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ADD1; real_pow] THEN
  MP_TAC(SPECL [`a:real`; `(a:real) pow n`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`b:real`; `(b:real) pow n`] REAL_LE_MUL) THEN
  ASM_SIMP_TAC[REAL_POW_LE] THEN
  DISJ_CASES_TAC(REAL_ARITH `a:real <= b \/ b <= a`) THENL
   [MP_TAC(SPECL [`(a:real) pow n`; `(b:real) pow n`; `b:real`]
     REAL_LE_RMUL) THEN
    ASM_SIMP_TAC[REAL_POW_LE2];
    MP_TAC(SPECL [`(a:real) pow n`; `b:real`; `a:real`] REAL_LE_LMUL) THEN
    ASM_SIMP_TAC[REAL_POW_LE]] THEN
  REAL_ARITH_TAC);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ITLIST_CMUL_HAS_VECTOR_DERIVATIVE = prove
 (`!(d:(B)list->C->complex) (p:real^1->C) a x.
     (!l. ((\t. d l (p t)) has_vector_derivative d (CONS a l) x) (at (vec 0)))
     ==> !L. ((\t. ITLIST (\q s. Cx(FST q) * d (SND q) (p t) + s) L (Cx(&0)))
          has_vector_derivative
          ITLIST (\q s. Cx(FST q) * d (SND q) x + s)
                 (MAP (\q. FST q,CONS a (SND q)) L) (Cx(&0))) (at (vec 0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; MAP; GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST; MAP] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CMUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ITLIST_CMUL_NORM_BOUND = prove
 (`!(d:(B)list->C->complex) (s:real) (x:C) (B:(B)list->real).
     &0 <= s /\ (!l. s * norm(d l x) <= B l)
     ==> !L. s * norm(ITLIST (\q r. Cx(FST q) * d (SND q) x + r) L (Cx(&0)))
             <= ITLIST (\q r. abs(FST q) * B (SND q) + r) L (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ITLIST; COMPLEX_NORM_0; REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[ITLIST] THEN
  TRANS_TAC REAL_LE_TRANS
   `s * (abs(FST(h:real#(B)list)) * norm((d:(B)list->C->complex) (SND h) x) +
         norm(ITLIST (\q r. Cx(FST q) * d (SND q) x + r)
                     (t:(real#(B)list)list) (Cx(&0))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) = b ==> norm(a + y) <= b + norm y`) THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX];
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_ABS_POS]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_CX_AFFINE_HAS_VECTOR_DERIVATIVE = prove
 (`!c r. ((\t. Cx(c + drop t * r)) has_vector_derivative Cx r) (at (vec 0))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\x:real^1 y:complex. drop x % y`; `\t:real^1. t`;
                 `\t:real^1. Cx r`; `vec 1:real^1`; `vec 0:complex`;
                 `vec 0:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  BETA_TAC THEN
  REWRITE_TAC[BILINEAR_DROP_MUL; HAS_VECTOR_DERIVATIVE_ID;
              HAS_VECTOR_DERIVATIVE_CONST] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_ADD o
    CONJ (ISPECL [`Cx c`; `at(vec 0:real^1)`]
      HAS_VECTOR_DERIVATIVE_CONST)) THEN
  REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_MUL_LID; VECTOR_ADD_LID] THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_ADD; CX_MUL]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_PATH = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:mixed_point) a e t.
   mixed_shape_admissible rpl cpl
   ==> sum rpl (\v. FST (RESTRICTION rpl (\v. FST x v + drop t * FST a v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND a v)) v * FST e v) +
       sum cpl (\v. &2 * Re(SND (RESTRICTION rpl (\v. FST x v + drop t * FST a
         v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND a v)) v * SND e v)) =
       (sum rpl (\v. FST x v * FST e v) + sum cpl (\v. &2 * Re(SND x v * SND e
       v))) + drop t * (sum rpl (\v. FST a v * FST e v) + sum cpl (\v. &2 *
       Re(SND a v * SND e v)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MIXED_SHAPE_ADMISSIBLE_FINITE) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a:real = a1 + t * a2 /\ b = b1 + t * b2
                           ==> a + b = (a1 + b1) + t * (a2 + b2)`) THEN
  ASM_SMT_TAC[SUM_LMUL; SUM_ADD; SUM_EQ; RESTRICTION; COMPLEX_ADD_RDISTRIB;
    RE_ADD; COMPLEX_MUL_ASSOC; RE_MUL_CX]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_MUL_HAS_VECTOR_DERIVATIVE = prove
 (`!(rpl:I->bool) (cpl:I->bool)
   (d:mixed_point list->mixed_point->complex) e l a x.
   mixed_shape_admissible rpl cpl /\
   a IN ring_carrier(mixed_shape_ring rpl cpl) /\
   x IN ring_carrier(mixed_shape_ring rpl cpl) /\
   (!l. ((\t. d l (RESTRICTION rpl (\v. FST x v + drop t * FST a v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND a v)))
          has_vector_derivative d (CONS a l) x) (at (vec 0)))
   ==> ((\t. Cx(sum rpl (\v. FST (RESTRICTION rpl (\v. FST x v + drop t * FST a
     v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND a v)) v * FST e v) +
       sum cpl (\v. &2 * Re(SND (RESTRICTION rpl (\v. FST x v + drop t * FST a
         v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND a v)) v * SND e v))) *
          d l (RESTRICTION rpl (\v.
              FST x v + drop t * FST a v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND a v)))
        has_vector_derivative Cx(sum rpl (\v. FST x v * FST e v) + sum cpl (\v.
       &2 * Re(SND x v * SND e v))) * d (CONS a l) x + Cx(sum rpl (\v. FST a v
         * FST e v) + sum cpl (\v. &2 * Re(SND a v * SND e v))) * d l x) (at
         (vec 0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`( * ):complex->complex->complex`;
     `\t. Cx(sum ((rpl:I->bool)) (\v. FST (RESTRICTION rpl (\v. FST
         (x:mixed_point) v + drop t * FST (a:mixed_point)
           v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND a v)) v *
          FST (e:mixed_point) v) + sum cpl (\v. &2 * Re(SND
       (RESTRICTION rpl (\v. FST x v + drop t * FST a v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND a v)) v * SND e v)))`;
     `\t.
       (d:mixed_point list->mixed_point->complex) l
           (RESTRICTION ((rpl:I->bool)) (\v. FST x v + drop t * FST a v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND a v))`;
     `Cx(sum ((rpl:I->bool)) (\v. FST (a:mixed_point) v * FST
         (e:mixed_point) v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND a
       v * SND e v)))`;
     `(d:mixed_point list->mixed_point->complex) (CONS a l) x`; `vec 0:real^1`]
    HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL;
    MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_AT_0;
               MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_PATH;
               MIXED_SHAPE_FOURIER_SCHWARTZ_CX_AFFINE_HAS_VECTOR_DERIVATIVE;
                 DROP_VEC; REAL_MUL_LZERO;
               REAL_ADD_RID]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_REAL_POW_MUL_DECAY_STEP = prove
 (`!S:real A N b0 b1 n.
     &0 <= S /\ &0 <= A /\ &0 <= N /\
     S pow (n + 1) * N <= b0 /\ A pow (n + 1) * N <= b1
     ==> S pow n * A * N <= b0 + b1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`S:real`; `A:real`; `n:num`]
         MIXED_SHAPE_FOURIER_SCHWARTZ_REAL_POW_MUL_LE_POW_ADD) THEN
  ASM_SMT_TAC[REAL_LE_RMUL]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_MUL_DECAY = prove
 (`!(rpl:I->bool) (cpl:I->bool)
   (d:mixed_point list->mixed_point->complex) e
       (s:mixed_point->real) l n.
   mixed_shape_admissible rpl cpl /\
   (!x. &0 <= s x) /\
   (!m. ?b. !x. x IN ring_carrier(mixed_shape_ring rpl cpl) ==> s x pow m *
       norm(d l x) <= b) /\
   (!m w. ?b. !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
              ==> (w IN rpl
                   ==> abs(FST x w) pow m * norm(d l x) <= b) /\
                  (w IN cpl
                   ==> norm(SND x w) pow m * norm(d l x) <= b))
   ==> ?b. !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
               ==> s x pow n * norm(Cx(sum rpl (\v. FST x v * FST e v) + sum
       cpl (\v. &2 * Re(SND x v * SND e v))) * d l x) <= b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (MP_TAC o SPEC `n + 1`) (MP_TAC o SPEC `n + 1`)))) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:I->real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MIXED_SHAPE_ADMISSIBLE_FINITE) THEN
  EXISTS_TAC `sum ((rpl:I->bool)) (\w. abs(FST (e:mixed_point) w) *
                  (b0 + B w)) + sum ((cpl:I->bool)) (\w. &2 * norm(SND e w) *
                (b0 + B w))` THEN
  X_GEN_TAC `x:mixed_point` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ABBREV_TAC `N = norm((d:mixed_point list->mixed_point->complex) l x)` THEN
  SUBGOAL_THEN `&0 <= N:real` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `s (x:mixed_point) pow n * (sum ((rpl:I->bool)) (\w. abs(FST
       (e:mixed_point) w) * abs(FST x w)) + sum ((cpl:I->bool)) (\w.
      &2 * norm(SND e w) * norm(SND x w))) * N` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `abs (a:real) <= c /\ abs b <= d ==> abs(a + b)
      <= c + d`) THEN
    ASM_SMT_TAC[SUM_ABS_LE; REAL_ABS_MUL; COMPLEX_NORM_GE_RE_IM;
      COMPLEX_NORM_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_ADD_RDISTRIB] THEN
  ASM_SIMP_TAC[GSYM SUM_RMUL; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:I` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:mixed_point`) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:I`; `x:mixed_point`]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THENL
   [MP_TAC(SPECL [`s (x:mixed_point):real`;
     `abs(FST (x:mixed_point) w)`; `N:real`;
                  `b0:real`; `(B:I->real) w`; `n:num`]
                 MIXED_SHAPE_FOURIER_SCHWARTZ_REAL_POW_MUL_DECAY_STEP);
    MP_TAC(SPECL [`s (x:mixed_point):real`;
      `norm(SND (x:mixed_point) w)`; `N:real`;
                  `b0:real`; `(B:I->real) w`; `n:num`]
                 MIXED_SHAPE_FOURIER_SCHWARTZ_REAL_POW_MUL_DECAY_STEP)] THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`abs(FST (e:mixed_point) w)`;
                  `s (x:mixed_point) pow n * abs(FST x w) * N`;
                  `b0 + (B:I->real) w`] REAL_LE_LMUL);
    MP_TAC(SPECL [`&2 * norm(SND (e:mixed_point) w)`;
                  `s (x:mixed_point) pow n * norm(SND x w) * N`;
                  `b0 + (B:I->real) w`] REAL_LE_LMUL)] THEN
  ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; REAL_LE_MUL; REAL_POS] THEN
  REAL_ARITH_TAC);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_LINEAR_MUL = prove
 (`!(rpl:I->bool) (cpl:I->bool) g e.
   mixed_shape_admissible rpl cpl /\ mixed_shape_schwartz rpl cpl g /\
   e IN ring_carrier(mixed_shape_ring rpl cpl)
   ==> mixed_shape_schwartz rpl cpl (\x. Cx(sum rpl (\v. FST x v * FST e v) +
                sum cpl (\v. &2 * Re(SND x v * SND e v))) * g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `d:mixed_point list->mixed_point->complex`
          STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MP_TAC(prove_recursive_functions_exist list_RECURSION
   `(tw:mixed_point list->(real#mixed_point list)list)
       [] = [] /\
    (!a l. tw (CONS a l) = CONS (sum ((rpl:I->bool)) (\v. FST
             (a:mixed_point) v * FST (e:mixed_point) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND a v * SND e v)),l) (MAP (\q. FST
                q,CONS a (SND q)) (tw l)))`) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `tw:mixed_point list->(real#mixed_point list)list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!s:mixed_point->real.
      (!x. &0 <= s x) ==>
      (!l m. ?b. !x. x IN ring_carrier(mixed_shape_ring (rpl:I->bool)
          (cpl:I->bool)) ==> s x pow m *
        norm((d:mixed_point list->mixed_point-> complex)
            l x) <= b)
      ==> !l n. ?b. !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
                        ==> s x pow n * norm(Cx(sum rpl (\v. FST x v * FST e v)
                          + sum cpl (\v. &2 * Re(SND x v * SND e v))) * d l x +
         ITLIST (\q r. Cx(FST q) * d (SND q) x + r) (tw l) (Cx(&0))) <= b`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN DISCH_THEN(LABEL_TAC "sdec") THEN
    REPEAT GEN_TAC THEN
    MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_MUL_DECAY) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(X_CHOOSE_TAC `b1:real`)] THEN
    USE_THEN "sdec" (MP_TAC o GEN `l:mixed_point list` o SPECL
        [`l:mixed_point list`; `n:num`]) THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `B:mixed_point list->real`) THEN
    EXISTS_TAC `b1 + ITLIST (\q r. abs(FST q) *
      (B:mixed_point list->real) (SND q) + r)
                       ((tw:mixed_point list->
                         (real#mixed_point list)list) l) (&0)`
                             THEN
    X_GEN_TAC `x:mixed_point` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`d:mixed_point list->mixed_point->complex`;
          `(s:mixed_point->real) x pow n`; `x:mixed_point`;
                   `B:mixed_point list->real`]
                     MIXED_SHAPE_FOURIER_SCHWARTZ_ITLIST_CMUL_NORM_BOUND) THEN
    ASM_SIMP_TAC[REAL_POW_LE] THEN
    DISCH_THEN(MP_TAC o SPEC
      `(tw:mixed_point list->(real#mixed_point list)list) l`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:mixed_point`)
      THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH
     `(&0:real) <= c /\ c * norm(a + z:complex) <= c * norm a + c * norm z
      ==> c * norm a <= b1 ==> c * norm z <= b2 ==> c * norm(a + z) <= b1 +
        b2`) THEN
    ASM_SIMP_TAC[REAL_POW_LE; GSYM REAL_ADD_LDISTRIB; REAL_LE_LMUL;
      NORM_TRIANGLE];
    ALL_TAC] THEN
  EXISTS_TAC `\l x. Cx(sum ((rpl:I->bool)) (\v. FST x v * FST e v) + sum
       ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND e v))) *
         (d:mixed_point list->mixed_point->complex) l x
             + ITLIST (\q r. Cx(FST q) * d (SND q) x + r)
               ((tw:mixed_point list->(real#
                 mixed_point list)list) l) (Cx(&0))` THEN
  BETA_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[ITLIST; COMPLEX_ADD_RID];
    MAP_EVERY X_GEN_TAC [`l:mixed_point list`; `a:mixed_point`;
        `x:mixed_point`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ITLIST; COMPLEX_ADD_ASSOC] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[FST; SND]
        MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_MUL_HAS_VECTOR_DERIVATIVE) THEN
          ASM_SIMP_TAC[];
      MP_TAC(BETA_RULE(ISPECL [`d:mixed_point list->mixed_point->complex`;
            `\t:real^1. (RESTRICTION ((rpl:I->bool)) (\v. FST
              (x:mixed_point) v + drop t * FST
                (a:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND a v))`;
                               `a:mixed_point`; `x:mixed_point`]
               MIXED_SHAPE_FOURIER_SCHWARTZ_ITLIST_CMUL_HAS_VECTOR_DERIVATIVE))
                                THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    REPEAT GEN_TAC THEN
    (let getb1 =
       FIRST_ASSUM(MP_TAC o
          REWRITE_RULE[REAL_ABS_POS] o BETA_RULE o
          SPEC `\x:mixed_point. abs(FST x v)`) THEN
       ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_TAC `b1:real` o
                                        SPECL [`l:mixed_point list`; `n:num`])]
     and getb2 =
       FIRST_ASSUM(MP_TAC o
          REWRITE_RULE[NORM_POS_LE] o BETA_RULE o
          SPEC `\x:mixed_point. norm(SND x v)`) THEN
       ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN(X_CHOOSE_TAC `b2:real` o
                                        SPECL [`l:mixed_point list`;
                                              `n:num`])] in
     (ASM_CASES_TAC `(v:I) IN (rpl:I->bool)` THEN
      ASM_CASES_TAC `(v:I) IN (cpl:I->bool)`) THENL
      [ASM_REWRITE_TAC[] THEN getb1 THEN getb2 THEN
       EXISTS_TAC `max (b1:real) b2` THEN ASM_SIMP_TAC[REAL_LE_MAX];
       ASM_REWRITE_TAC[] THEN getb1 THEN EXISTS_TAC `b1:real` THEN
       ASM_SIMP_TAC[];
       ASM_REWRITE_TAC[] THEN getb2 THEN EXISTS_TAC `b2:real` THEN
       ASM_SIMP_TAC[];
       ASM_REWRITE_TAC[] THEN MESON_TAC[]])]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE = prove
 (`!(rpl:I->bool) (cpl:I->bool) mu g.
   mixed_shape_admissible rpl cpl /\
   haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                (mixed_shape_topology rpl cpl) mu /\
   mixed_shape_schwartz rpl cpl g
   ==> continuous_map (mixed_shape_topology rpl cpl,euclidean) g /\
       measure_integrable mu g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_CONTINUOUS]; ALL_TAC]
     THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `g:mixed_point->complex`;
                 `CARD((rpl:I->bool)) + 2 * CARD((cpl:I->bool)) + 1`]
                     MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_SUP_DECAY) THEN
  ASM_SMT_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_MIXINT;
    MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_CONTINUOUS]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_RING_ADD = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:mixed_point) e t.
     x IN ring_carrier(mixed_shape_ring rpl cpl) /\
     e IN ring_carrier(mixed_shape_ring rpl cpl)
     ==> (RESTRICTION rpl (\v. drop t * FST e v),
          RESTRICTION cpl (\v. Cx(drop t) * SND e v)) IN
            ring_carrier(mixed_shape_ring rpl cpl) /\
         (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
          RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)) = ring_add
         (mixed_shape_ring rpl cpl) (RESTRICTION rpl (\v. drop t * FST e v),
           RESTRICTION cpl (\v. Cx(drop t) * SND e v)) x`,
  REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
              IN_CROSS; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; PAIR_EQ;
              cartesian_product; IN_ELIM_THM; IN_UNIV] THEN
  ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION; IN; RESTRICTION_IN_EXTENSIONAL;
    COMPLEX_ADD_SYM]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_VECTOR_DERIVATIVE_CONVEX_BOUND = prove
 (`!(f:real^1->real^2) f' s b.
     convex s /\
     (!t. t IN s ==> (f has_vector_derivative f' t) (at t)) /\
     (!t. t IN s ==> norm(f' t) <= b)
     ==> !u t. u IN s /\ t IN s ==> norm(f t - f u) <= b * norm(t - u)`,
  ASM_SMT_TAC[VECTOR_DIFFERENTIABLE_BOUND; HAS_VECTOR_DERIVATIVE_AT_WITHIN]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SUP_SET_IMAGE = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     DISJOINT rpl cpl ==>
     !(y:mixed_point).
      {abs(FST y v) | v IN rpl} UNION {norm(SND y w) | w IN cpl} = IMAGE (\i.
      if i IN rpl then abs(FST y i) else norm(SND y i)) (rpl UNION cpl)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER;
      NOT_IN_EMPTY] THEN
  DISCH_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_IMAGE] THEN
  ASM_SMT_TAC[]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SUP_CONTINUOUS = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     mixed_shape_admissible rpl cpl
     ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
          (\y:mixed_point.
             sup({abs(FST y v) | v IN rpl} UNION
                 {norm(SND y w) | w IN cpl}))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MIXED_SHAPE_ADMISSIBLE_FINITE) THEN
  SUBGOAL_THEN `DISJOINT (rpl:I->bool) (cpl:I->bool)`
    (fun th -> REWRITE_TAC[MATCH_MP
      MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SUP_SET_IMAGE th]) THENL
  [ASM_MESON_TAC[mixed_shape_admissible]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mixed_shape_topology (rpl:I->bool) (cpl:I->bool)`;
    `\(y:mixed_point) (i:I).
       if i IN (rpl:I->bool) then abs(FST y i)
       else norm(SND y i)`;
    `(rpl:I->bool) UNION (cpl:I->bool)`]
   CONTINUOUS_MAP_SUP) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[SIMPLE_IMAGE] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[FINITE_UNION] THEN
  X_GEN_TAC `i:I` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(i:I) IN (rpl:I->bool)` THEN
  ASM_REWRITE_TAC[mixed_shape_topology] THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_REAL_ABS; CONTINUOUS_MAP_OF_FST;
      CONTINUOUS_MAP_PRODUCT_PROJECTION];
    MATCH_MP_TAC CONTINUOUS_MAP_NORM THEN
    REWRITE_TAC[CONTINUOUS_MAP_OF_SND] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SUP_POW_INV_INTEGRABLE = prove
 (`!(rpl:I->bool) (cpl:I->bool) mu n K.
     mixed_shape_admissible rpl cpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                  (mixed_shape_topology rpl cpl) mu /\
     CARD rpl + 2 * CARD cpl < n
     ==> measure_real_integrable mu
          (\y:mixed_point.
             K * inv((&1 + sup({abs(FST y v) | v IN rpl}
                               UNION
                               {norm(SND y w) | w IN cpl}))
                     pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `mu:mixed_point measure_space`;
    `\y:mixed_point.
       Cx((K:real) *
          inv((&1 + sup({abs(FST y v) | v IN (rpl:I->bool)}
                        UNION
                        {norm(SND y w) | w IN (cpl:I->bool)}))
              pow (n:num)))`;
    `n:num`; `abs(K:real)`] MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_MIXINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_CX THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
      MATCH_MP_TAC CONTINUOUS_MAP_REAL_INV THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_MAP_REAL_POW THEN
        ASM_SMT_TAC[CONTINUOUS_MAP_REAL_ADD; CONTINUOUS_MAP_REAL_CONST;
          MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SUP_CONTINUOUS];
        ASM_SMT_TAC[REAL_POW_NZ; MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_SUPF]];
      X_GEN_TAC `y:mixed_point` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_SUPF) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      ABBREV_TAC
       `s = sup({abs(FST (y:mixed_point) v) |
                 v IN (rpl:I->bool)} UNION
                {norm(SND y w) | w IN (cpl:I->bool)})` THEN
      ASM_SIMP_TAC[COMPLEX_NORM_CX; REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_POW;
        REAL_ARITH `(&0:real) <= s ==> abs(&1 + s) = &1 + s`] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `a * (b * c) = b * (a * c):real`] THEN
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_POW_NZ; REAL_MUL_RID; REAL_LE_REFL;
                   REAL_ARITH `(&0:real) <= s ==> ~(&1 + s = &0)`]];
    SIMP_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF; RE_CX]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_SUP_LE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:mixed_point) y e s.
     mixed_shape_admissible rpl cpl /\ abs s <= &1 /\
     (!v. v IN rpl ==> FST y v = FST x v + s * FST e v) /\
     (!w. w IN cpl
          ==> SND y w = SND x w + Cx s * SND e w)
     ==> &1 + sup({abs(FST x v) | v IN rpl} UNION {norm(SND x w) | w IN cpl})
                  <= (&1 + sup({abs(FST y v) | v IN rpl} UNION {norm(SND y w) |
                   w IN cpl})) * (&1 + sup({abs(FST e v) | v IN rpl} UNION
                   {norm(SND e w) | w IN cpl}))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_SUPF) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `e:mixed_point`]
         MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_SUPF) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `Sy = sup({abs(FST (y:mixed_point) v) |
              v IN (rpl:I->bool)} UNION
             {norm(SND y w) | w IN (cpl:I->bool)})` THEN
  ABBREV_TAC
   `Se = sup({abs(FST (e:mixed_point) v) |
              v IN (rpl:I->bool)} UNION
             {norm(SND e w) | w IN (cpl:I->bool)})` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `sx <= sy + se /\ (&0:real) <= sy * se ==> &1 + sx <= (&1 + sy) * (&1 +
     se)`) THEN
  ASM_SIMP_TAC[REAL_LE_MUL] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MIXED_SHAPE_ADMISSIBLE_FINITE) THEN
  SUBGOAL_THEN
   `FINITE({abs(FST (x:mixed_point) v) | v IN (rpl:I->bool)} UNION
             {norm(SND x w) | w IN (cpl:I->bool)}) /\
    ~({abs(FST x v) | v IN rpl} UNION {norm(SND x w) | w IN cpl} = {})`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE];
      MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_PLACES) THEN
          ASM_REWRITE_TAC[] THEN
      SET_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_SUP_LE_FINITE] THEN
  SUBGOAL_THEN `(!a b. abs a <= b ==> abs(s * a) <= b) /\
                (!z b. norm z <= b ==> norm(Cx s * z) <= b)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `&1 * b:real` THEN
    ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[IN_UNION; IN_ELIM_THM] THEN X_GEN_TAC `z:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `abs(FST (y:mixed_point) v) <= Sy /\
      abs(s * FST (e:mixed_point) v) <= Se /\
      FST y v = FST (x:mixed_point) v +
                s * FST e v`
    MP_TAC THENL [ASM_SMT_TAC[]; REAL_ARITH_TAC];
    SUBGOAL_THEN
     `norm(SND (y:mixed_point) w) <= Sy /\
      norm(Cx s * SND (e:mixed_point) w) <= Se /\
      SND y w = SND (x:mixed_point) w +
                Cx s * SND e w`
    MP_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `SND (x:mixed_point) w =
      SND (y:mixed_point) w +
      --(Cx s * SND (e:mixed_point) w)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SMT_TAC[NORM_TRIANGLE_LE; NORM_NEG]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_REAL_POW_DECAY_TRANSFER = prove
 (`!a:real y e N C n.
     &1 <= a /\ &0 <= y /\ &0 <= e /\ &0 <= N /\ a <= y * e /\
     y pow n * N <= C
     ==> N <= (C * e pow n) * inv(a pow n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (a:real) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `N * (y * e:real) pow n` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2];
    REWRITE_TAC[REAL_POW_MUL] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `N * (y * e) = (y * N) * e:real`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_LIPSCHITZ = prove
 (`!(rpl:I->bool) (cpl:I->bool) (d:mixed_point list->
                  mixed_point->complex) e x n C t.
     mixed_shape_admissible rpl cpl /\
     (!l e x. e IN ring_carrier(mixed_shape_ring rpl cpl) /\
              x IN ring_carrier(mixed_shape_ring rpl cpl)
              ==> ((\t. d l (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
                             RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e
                               v))) has_vector_derivative d (CONS e l) x) (at
                   (vec 0))) /\
     e IN ring_carrier(mixed_shape_ring rpl cpl) /\
     x IN ring_carrier(mixed_shape_ring rpl cpl) /\
     (!y. y IN ring_carrier(mixed_shape_ring rpl cpl)
          ==> (&1 + sup({abs(FST y v) | v IN rpl} UNION {norm(SND y w) | w IN
                        cpl})) pow n * norm(d [e] y) <= C) /\
     dist(t,vec 0) < &1
     ==> norm(d [] (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
                    RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)) - d
              [] (RESTRICTION rpl (\v. FST x v + drop(vec 0) * FST e v),
                    RESTRICTION cpl (\v. SND x v + Cx(drop(vec 0)) * SND e v)))
                      <= ((C * (&1 + sup({abs(FST e v) | v IN rpl} UNION
                          {norm(SND e w) | w IN cpl})) pow n) * inv((&1 +
          sup({abs(FST x v) | v IN rpl} UNION {norm(SND x w) | w IN cpl})) pow
              n)) * norm(t - vec 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?p. !t:real^1.
          (RESTRICTION rpl
            (\v. FST (x:mixed_point) v +
                 drop t * FST (e:mixed_point) v),
           RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)) =
          (p t:mixed_point)`
  (X_CHOOSE_THEN `p:real^1->mixed_point` (LABEL_TAC "p")) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!t:real^1. (p t:mixed_point) IN ring_carrier(mixed_shape_ring rpl cpl)`
  ASSUME_TAC THENL
   [USE_THEN "p" (fun th ->
      REWRITE_TAC[GSYM th; MIXED_SHAPE_RESTRICTION_IN_CARRIER]);
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t:real^1. (d:mixed_point list-> mixed_point->complex) [] (p t)`;
    `\t:real^1. (d:mixed_point list-> mixed_point->complex) [e] (p t)`;
    `ball(vec 0:real^1,&1)`;
    `(C * (&1 + sup({abs(FST (e:mixed_point) v) | v IN rpl} UNION
                    {norm(SND e w) | w IN cpl})) pow n) *
     inv((&1 + sup({abs(FST (x:mixed_point) v) | v IN rpl} UNION
                   {norm(SND x w) | w IN cpl})) pow n)`]
   MIXED_SHAPE_FOURIER_SCHWARTZ_VECTOR_DERIVATIVE_CONVEX_BOUND) THEN
  REWRITE_TAC[CONVEX_BALL] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `u:real^1` THEN
    REWRITE_TAC[IN_BALL_0; NORM_1] THEN DISCH_TAC THENL
     [USE_THEN "p" (fun th -> REWRITE_TAC[GSYM th]) THEN
      ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_HAS_VECTOR_DERIVATIVE];
      MATCH_MP_TAC MIXED_SHAPE_FOURIER_SCHWARTZ_REAL_POW_DECAY_TRANSFER THEN
      EXISTS_TAC
       `&1 + sup({abs(FST (p(u:real^1):mixed_point) v) |
                  v IN rpl} UNION {norm(SND (p u) w) | w IN cpl})` THEN
      ASM_SIMP_TAC[NORM_POS_LE; MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_SUPF;
        REAL_ARITH `&0 <= s ==> &1 <= &1 + s /\ &0 <= &1 + s`] THEN
      MATCH_MP_TAC MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_SUP_LE THEN
      EXISTS_TAC `drop u` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      USE_THEN "p" (fun th -> REWRITE_TAC[GSYM th]) THEN
      SIMP_TAC[RESTRICTION]];
    ASM_SMT_TAC[IN_BALL; DIST_REFL; DIST_SYM]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_LEFT_INVARIANT_MEASURE_INTEGRAL = prove
 (`!G (m:A measure_space) a (h:A->real^N).
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
             measure_integrable m h) /\
            measure_integral m (\x. h(group_mul G a x)) =
            measure_integral m h`,
  MATCH_ACCEPT_TAC LEFT_INVARIANT_MEASURE_INTEGRAL_LEFT_TRANSLATE);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TOWER_INTEGRAL_DERIVATIVE_ZERO = prove
 (`!(rpl:I->bool) (cpl:I->bool) mu g d e.
   mixed_shape_admissible rpl cpl /\
   haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                (mixed_shape_topology rpl cpl) mu /\
   d [] = g /\
   (!l e x.
      e IN ring_carrier(mixed_shape_ring rpl cpl) /\
      x IN ring_carrier(mixed_shape_ring rpl cpl)
      ==> ((\t. d l (RESTRICTION rpl
                       (\v. FST x v + drop t * FST e v),
                     RESTRICTION cpl
                       (\v. SND x v + Cx(drop t) * SND e v)))
           has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
   (!l. mixed_shape_schwartz rpl cpl (d l)) /\
   e IN ring_carrier(mixed_shape_ring rpl cpl)
   ==> measure_integral mu (d [e]) = Cx(&0)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ABBREV_TAC `n0 = CARD(rpl:I->bool) + 2 * CARD(cpl:I->bool) + 1` THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `(d:mixed_point list->mixed_point->complex) [e]`;
    `n0:num`] MIXED_SHAPE_FOURIER_SCHWARTZ_AP_MIXED_SUP_DECAY) THEN
  ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[TOPSPACE_MIXED_SHAPE] o CONJUNCT1 o
    GEN_REWRITE_RULE I [radon_measure]) THEN
  MAP_EVERY (fun l -> MP_TAC(ISPECL
   [`rpl:I->bool`; `cpl:I->bool`; `mu:mixed_point measure_space`;
    mk_comb(`d:mixed_point list->mixed_point->complex`,
            l)]
   MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE))
   [`[]:mixed_point list`; `[e:mixed_point]`] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t:real^1.
      measure_integrable (mu:mixed_point measure_space)
       (\x. (d:mixed_point list->mixed_point->complex)
            [] (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
                RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v))) /\
      measure_integral mu
       (\x. d [] (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
                  RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v))) =
      measure_integral mu (d [])`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real^1` THEN MP_TAC(ISPECL
     [`ring_additive_group(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`;
      `mu:mixed_point measure_space`;
      `(RESTRICTION (rpl:I->bool)
          (\v. drop (t:real^1) * FST (e:mixed_point) v),
        RESTRICTION (cpl:I->bool) (\v. Cx(drop t) * SND e v))`;
      `(d:mixed_point list->mixed_point->complex) []`]
     MIXED_SHAPE_FOURIER_SCHWARTZ_LEFT_INVARIANT_MEASURE_INTEGRAL) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP;
                    MIXED_SHAPE_RESTRICTION_IN_CARRIER] THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (SUBST1_TAC o SYM)) THEN
    W(MP_TAC o PART_MATCH (rand o rand) MEASURE_INTEGRAL_EQ_ON o
      rand o rand o snd) THEN
    ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_RING_ADD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(mu:mixed_point measure_space)`;
     `\(t:real^1) (x:mixed_point).
       (d:mixed_point list->mixed_point->complex) []
           (RESTRICTION ((rpl:I->bool)) (\v. FST x v + drop t * FST
            (e:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND e v))`;
            `(d:mixed_point list->mixed_point-> complex) [e]`;
    `\x:mixed_point. ((C:real) * (&1 + sup({abs(FST
      (e:mixed_point) v) | v IN (rpl:I->bool)} UNION {norm(SND e w)
            | w IN (cpl:I->bool)})) pow n0) * inv((&1 + sup({abs(FST
                   (x:mixed_point) v) | v IN rpl} UNION {norm(SND x
            w) | w IN cpl})) pow n0)`;
    `vec 0:real^1`; `&1:real`] HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SUP_POW_INV_INTEGRABLE
        THEN ASM_SMT_TAC[];
      ASM_SIMP_TAC[MEASURE_AE_TRIVIAL;
        MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_LIPSCHITZ];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[COMPLEX_VEC_0; VECTOR_DERIVATIVE_UNIQUE_AT;
    HAS_VECTOR_DERIVATIVE_CONST]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_ACHAIN_HAS_VECTOR_DERIVATIVE = prove
 (`!(A:(B)list->((B)list->C->complex)->C->complex) (c:B->complex)
   (p:real^1->C) x.
     (!d. A [] d = d []) /\
     (!e l d. A (CONS e l) d = \z. c e * A l d z + A l (\m. d (CONS e m)) z)
     ==> !l d d'. (!m. ((\t. d m (p t)) has_vector_derivative d' m x) (at
       (vec 0)))
                  ==> ((\t. A l d (p t)) has_vector_derivative A l d' x) (at
                    (vec 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HAS_VECTOR_DERIVATIVE_ADD; HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_ACHAIN_DECAY = prove
 (`!(A:(B)list->((B)list->C->complex)->C->complex) (c:B->complex) (s:C->bool)
   (q:C->real).
     (!d. A [] d = d []) /\
     (!e l d. A (CONS e l) d = \z. c e * A l d z + A l (\m. d (CONS e m)) z)
       /\
     (!x. x IN s ==> &0 <= q x)
     ==> !l d. (!m. ?b. !x. x IN s ==> q x * norm(d m x) <= b)
               ==> ?b. !x. x IN s ==> q x * norm(A l d x) <= b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC list_INDUCT THEN
    CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `e:B` THEN X_GEN_TAC `l:(B)list` THEN DISCH_TAC THEN
  X_GEN_TAC `d:(B)list->C->complex` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun ih ->
    MP_TAC(SPEC `d:(B)list->C->complex` ih) THEN
    MP_TAC(SPEC `\m. (d:(B)list->C->complex) (CONS e m)` ih)) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b2:real`) THEN DISCH_THEN(X_CHOOSE_TAC
    `b1:real`) THEN
  EXISTS_TAC `norm((c:B->complex) e) * b1 + b2` THEN
  X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (q:C->real) x` ASSUME_TAC THENL [ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `norm((c:B->complex) e) * ((q:C->real) x *
    norm((A:(B)list->((B)list->C->complex)->C->complex) l d x)) + q x * norm(A l
    (\m. (d:(B)list->C->complex) (CONS e m)) x)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_RING `n * (q * a) + q * b = q * (n * a + b:real)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_NORM_MUL; NORM_TRIANGLE];
    ASM_SIMP_TAC[REAL_LE_ADD2; REAL_LE_LMUL; NORM_POS_LE]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_CEXP_AFFINE_HAS_VECTOR_DERIVATIVE = prove
 (`!a r. ((\t. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r))))
   has_vector_derivative
          cexp(--(Cx(&2 * pi) * ii * Cx a)) * --(Cx(&2 * pi) * ii * Cx r))
            (at (vec 0))`,
  REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[CX_ADD; CX_MUL] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
  COMPLEX_DIFF_TAC THEN
  REWRITE_TAC[DROP_VEC; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  CONV_TAC COMPLEX_RING);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_ACHAIN_SCHWARTZ_DECAY = prove
 (`!(ch:mixed_point list->
       (mixed_point list->
        mixed_point->complex)->
       mixed_point->complex) c (rpl:I->bool) (cpl:I->bool).
     (!d. ch [] d = d []) /\
     (!e l d. ch (CONS e l) d = \z. c e * ch l d z + ch l (\m. d (CONS e m))
       z)
     ==> !d. (!l n v. ?b. !x.
               x IN ring_carrier(mixed_shape_ring rpl cpl) ==> (v IN rpl
                    ==> abs(FST x v) pow n * norm(d l x) <= b) /\
                   (v IN cpl
                    ==> norm(SND x v) pow n * norm(d l x) <= b))
             ==> (!l n v. ?b. !x.
               x IN ring_carrier(mixed_shape_ring rpl cpl) ==> (v IN rpl
                    ==> abs(FST x v) pow n * norm(ch l d x) <= b) /\
                   (v IN cpl
                    ==> norm(SND x v) pow n * norm(ch l d x) <= b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun (st,b,lab,cs,w) ->
    SUBGOAL_THEN st (X_CHOOSE_THEN b (LABEL_TAC lab)) THENL
     [ASM_CASES_TAC cs THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(BETA_RULE(ISPECL
       [`ch:mixed_point list->
            (mixed_point list->mixed_point->complex)->
            mixed_point->complex`; `c:mixed_point->complex`;
        `ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))`; w]
       MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_ACHAIN_DECAY)) THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_ABS_POS; NORM_POS_LE] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      ASM_SMT_TAC[];
      ALL_TAC])
   [`?b1. !x:mixed_point.
          x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
          ==> ((v:I) IN rpl
               ==> abs(FST x v) pow n *
                   norm((ch:mixed_point list->
                            (mixed_point list->
                             mixed_point->complex)->
                            mixed_point->complex)
                        (l:mixed_point list) d x) <= b1)`,
    `b1:real`,"b1",`(v:I) IN (rpl:I->bool)`,
    `\x:mixed_point. abs(FST x v) pow n`;
    `?b2. !x:mixed_point.
          x IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
          ==> ((v:I) IN cpl
               ==> norm(SND x v) pow n *
                   norm((ch:mixed_point list->
                            (mixed_point list->
                             mixed_point->complex)->
                            mixed_point->complex)
                        (l:mixed_point list) d x) <= b2)`,
    `b2:real`,"b2",`(v:I) IN (cpl:I->bool)`,
    `\x:mixed_point. norm(SND x v) pow n`] THEN
  EXISTS_TAC `max (b1:real) b2` THEN ASM_SMT_TAC[]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_NORM_CEXP_TRACE_CHAR = prove
 (`!r. norm(cexp(--(Cx(&2 * pi) * ii * Cx r))) = &1`,
  REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
              REAL_MUL_RZERO; REAL_EXP_0]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_WEIGHT_TOWER = prove
 (`!(rpl:I->bool) (cpl:I->bool) (w:mixed_point->complex)
   (c:mixed_point->complex) (g:mixed_point->complex)
       (d:mixed_point list->mixed_point->complex).
   (!x e. e IN ring_carrier(mixed_shape_ring rpl cpl) /\
       x IN ring_carrier(mixed_shape_ring rpl cpl)
      ==> ((\t. w (RESTRICTION rpl (\v. FST (x:mixed_point) v + drop
        t * FST (e:mixed_point) v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)))
          has_vector_derivative w x * c e) (at (vec 0))) /\
   (!x. norm(w x) = &1) /\ d [] = g /\
   (!l e x. e IN ring_carrier(mixed_shape_ring rpl cpl)
       /\ x IN ring_carrier(mixed_shape_ring rpl cpl)
      ==> ((\t. d l (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)))
           has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
   (!l n v. ?b. !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
      ==> (v IN rpl ==> abs(FST x v) pow n * norm(d l x) <= b) /\
          (v IN cpl ==> norm(SND x v) pow n * norm(d l x) <= b))
   ==> ?dh. dh [] = (\x. w x * g x) /\
        (!e. dh [e] = (\x. w x * (c e * g x + d [e] x))) /\
        (!l e x. e IN ring_carrier(mixed_shape_ring rpl cpl) /\ x IN
          ring_carrier(mixed_shape_ring rpl cpl)
      ==> ((\t. dh l (RESTRICTION rpl (\v. FST x v + drop t * FST e v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)))
           has_vector_derivative dh (CONS e l) x) (at (vec 0))) /\
        (!l. mixed_shape_schwartz rpl cpl (dh l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(prove_recursive_functions_exist list_RECURSION
   `(!d.
     (ch:mixed_point list->(mixed_point list->mixed_point->
         complex)->mixed_point->complex) [] d = d
           []) /\
    (!e l d. ch (CONS e l) d = \z.
      (c:mixed_point->complex) e * ch l d z + ch l
        (\m. d (CONS e m)) z)`) THEN
  DISCH_THEN(X_CHOOSE_THEN
    `ch:mixed_point list->(mixed_point list->mixed_point->
        complex)->mixed_point->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!l e x. e IN ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool))
       /\ x IN ring_carrier(mixed_shape_ring rpl cpl)
      ==> ((\t. (w:mixed_point->complex) (RESTRICTION rpl (\v. FST
          (x:mixed_point) v + drop t * FST
            (e:mixed_point) v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)) *
            (ch:mixed_point list->(mixed_point list->
                mixed_point->complex)->mixed_point->
                  complex) l
                    (d:mixed_point list->mixed_point->
                        complex) (RESTRICTION rpl (\v.
                          FST x v + drop t * FST e v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)))
          has_vector_derivative w x * ch (CONS e l) d x) (at (vec 0))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`; `\t:real^1.
      (w:mixed_point->complex) (RESTRICTION ((rpl:I->bool)) (\v. FST
          (x:mixed_point) v + drop t * FST
            (e:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND e v))`;
      `\t:real^1.
        (ch:mixed_point list->(mixed_point
            list->mixed_point->complex)->mixed_point-> complex) l
                (d:mixed_point list->mixed_point->
                    complex) (RESTRICTION ((rpl:I->bool)) (\v. FST
                      (x:mixed_point) v + drop t * FST
                        (e:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND e v))`;
          `(w:mixed_point->complex) x * (c:mixed_point->complex) e`;
      `(ch:mixed_point list->(mixed_point list->mixed_point->
          complex)->mixed_point->complex) l (\m.
            (d:mixed_point list->mixed_point->complex)
                (CONS e m)) x`; `vec
                0:real^1`]
      HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MP_TAC(BETA_RULE(ISPECL
          [`ch:mixed_point list->(mixed_point list->
              mixed_point->complex)->mixed_point->
                complex`; `\e:mixed_point. (c:mixed_point->complex) e`;
                    `\t:real^1. (RESTRICTION ((rpl:I->bool)) (\v. FST
                        (x:mixed_point) v + drop t * FST
                          (e:mixed_point) v),
        RESTRICTION ((cpl:I->bool)) (\v. SND x v + Cx(drop t) * SND e v))`;
          `x:mixed_point`]
          MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_ACHAIN_HAS_VECTOR_DERIVATIVE)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_PATH_AT_0] THEN MATCH_MP_TAC
      EQ_IMP THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL
    [`ch:mixed_point list->(mixed_point list->mixed_point->
        complex)->mixed_point->complex`;
          `\e:mixed_point. (c:mixed_point->complex) e`; `rpl:I->bool`;
                `cpl:I->bool`]
                  MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_ACHAIN_SCHWARTZ_DECAY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC
    `d:mixed_point list->mixed_point->complex`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "dec") THEN
  EXISTS_TAC `\l x:mixed_point.
    (w:mixed_point->complex) x *
      (ch:mixed_point list->(mixed_point list->mixed_point->
          complex)->mixed_point->complex) l
            (d:mixed_point list->mixed_point->complex)
                x` THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l0:mixed_point list` THEN
    REWRITE_TAC[mixed_shape_schwartz] THEN
  EXISTS_TAC `\l x:mixed_point.
    (w:mixed_point->complex) x *
      (ch:mixed_point list->(mixed_point list->mixed_point->
          complex)->mixed_point->complex) (APPEND
            l l0)
              (d:mixed_point list->mixed_point->
                  complex) x` THEN
  REWRITE_TAC[APPEND] THEN ASM_SIMP_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_TOWER_DUAL = prove
 (`!(rpl:I->bool) (cpl:I->bool) mu (g:mixed_point->complex)
   (d:mixed_point list->mixed_point->complex)
       (e:mixed_point) (y:mixed_point).
   mixed_shape_admissible rpl cpl /\ haar_measure
       (ring_additive_group(mixed_shape_ring rpl cpl)) (mixed_shape_topology
     rpl cpl) mu /\
   d [] = g /\
   (!l e x. e IN ring_carrier(mixed_shape_ring rpl cpl)
       /\ x IN ring_carrier(mixed_shape_ring rpl cpl)
      ==> ((\t. d l (RESTRICTION rpl (\v. FST (x:mixed_point) v +
        drop t * FST e v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)))
           has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
   (!l n v. ?b. !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
      ==> (v IN rpl ==> abs(FST x v) pow n * norm(d l x) <= b) /\
          (v IN cpl ==> norm(SND x v) pow n * norm(d l x) <= b)) /\
   e IN ring_carrier(mixed_shape_ring rpl cpl)
   ==> measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST
     x v * FST y v) + sum cpl (\v. &2 * Re(SND x v * SND y v))))) * d [e] x) =
       Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST e v * FST y v) + sum cpl (\v. &2
       * Re(SND e v * SND y v))) * measure_integral mu (\x. cexp(--(Cx(&2 * pi)
           * ii * Cx(sum rpl (\v. FST x v * FST y v) + sum cpl (\v. &2 * Re(SND
       x v * SND y v))))) * g x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `\x:mixed_point. cexp(--(Cx(&2 * pi) * ii * Cx(sum
      ((rpl:I->bool)) (\v. FST x v * FST (y:mixed_point) v) + sum
       ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND y v)))))`;
           `\e:mixed_point. --(Cx(&2 * pi) * ii * Cx(sum
             ((rpl:I->bool)) (\v. FST e v * FST (y:mixed_point) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND y v))))`;
    `g:mixed_point->complex`; `d:mixed_point list->mixed_point->complex`]
          MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_WEIGHT_TOWER)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_NORM_CEXP_TRACE_CHAR;
      MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_PATH;
      MIXED_SHAPE_FOURIER_SCHWARTZ_CEXP_AFFINE_HAS_VECTOR_DERIVATIVE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `dh:mixed_point list->mixed_point->complex` (fun
        th ->
    MP_TAC(CONJUNCT1 th) THEN MP_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    STRIP_ASSUME_TAC(CONJUNCT2(CONJUNCT2 th)))) THEN
  SUBGOAL_THEN `!l. measure_integrable mu
    ((dh:mixed_point list->mixed_point->complex) l)` ASSUME_TAC THENL
   [GEN_TAC THEN
   ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `mu:mixed_point measure_space`;
      `(dh:mixed_point list->mixed_point->complex) []`;
          `dh:mixed_point list->mixed_point->complex`; `e:mixed_point`]
    MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TOWER_INTEGRAL_DERIVATIVE_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(fun h1 -> DISCH_THEN(fun h0 ->
    SUBGOAL_THEN `(\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v.
      FST x v * FST (y:mixed_point) v) + sum ((cpl:I->bool)) (\v. &2
       * Re(SND x v * SND y v))))) *
           (d:mixed_point list->mixed_point->complex)
               [e] x) = (\x.
                    (dh:mixed_point list->mixed_point->complex) [e] x -
                        --(Cx(&2 * pi) * ii * Cx(sum
                        rpl (\v. FST e v * FST y v) + sum cpl (\v. &2 * Re(SND
       e v * SND y v)))) * dh [] x) /\
                  (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST x v * FST
                      y v) + sum cpl (\v. &2 * Re(SND x v * SND y v))))) *
           (g:mixed_point->complex) x) = dh []`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[h0; SPEC `e:mixed_point` h1;
       FUN_EQ_THM] THEN GEN_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC])) THEN
  MP_TAC(BETA_RULE(ISPECL [`mu:mixed_point measure_space`;
      `(dh:mixed_point list->mixed_point->complex) [e]`;
    `\x:mixed_point. --(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool))
      (\v. FST e v * FST (y:mixed_point) v) + sum ((cpl:I->bool))
       (\v. &2 * Re(SND e v * SND y v)))) *
           (dh:mixed_point list->mixed_point->complex)
               [] x`]
               MEASURE_INTEGRAL_SUB)) THEN
  MP_TAC(ISPECL [`mu:mixed_point measure_space`;
    `(dh:mixed_point list->mixed_point->complex) []`;
        `--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v. FST e v * FST
          (y:mixed_point) v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND
       e v * SND y v))))`]
    MEASURE_INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_TOWER_DUAL_POW = prove
 (`!(rpl:I->bool) (cpl:I->bool) mu (g:mixed_point->complex)
   (d:mixed_point list->mixed_point->complex)
       (e:mixed_point) (y:mixed_point).
   mixed_shape_admissible rpl cpl /\ haar_measure
       (ring_additive_group(mixed_shape_ring rpl cpl)) (mixed_shape_topology
     rpl cpl) mu /\
   d [] = g /\
   (!l e x. e IN ring_carrier(mixed_shape_ring rpl cpl)
       /\ x IN ring_carrier(mixed_shape_ring rpl cpl)
      ==> ((\t. d l (RESTRICTION rpl (\v. FST (x:mixed_point) v +
        drop t * FST e v),
        RESTRICTION cpl (\v. SND x v + Cx(drop t) * SND e v)))
           has_vector_derivative d (CONS e l) x) (at (vec 0))) /\
   (!l n v. ?b. !x. x IN ring_carrier(mixed_shape_ring rpl cpl)
      ==> (v IN rpl ==> abs(FST x v) pow n * norm(d l x) <= b) /\
          (v IN cpl ==> norm(SND x v) pow n * norm(d l x) <= b)) /\
   e IN ring_carrier(mixed_shape_ring rpl cpl)
   ==> !m. measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl (\v.
     FST x v * FST y v) + sum cpl (\v. &2 * Re(SND x v * SND y v))))) * d
         (REPLICATE m e) x) = (Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST e v * FST
         y v) + sum cpl (\v. &2 * Re(SND e v * SND y v)))) pow m *
           measure_integral mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl (\v.
             FST x v * FST y v) + sum cpl (\v. &2 * Re(SND x v * SND y v))))) *
         g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[REPLICATE; complex_pow; COMPLEX_MUL_LID] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `mu:mixed_point measure_space`;
    `(d:mixed_point list->mixed_point->complex) (REPLICATE m e)`; `\l.
        (d:mixed_point list->mixed_point->complex)
            (APPEND l (REPLICATE m e))`; `e:mixed_point`; `y:mixed_point`]
        MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_TOWER_DUAL) THEN
  REWRITE_TAC[APPEND] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* The norm of an integral is at most the integral of the norm.              *)
let MIXED_SHAPE_FOURIER_SCHWARTZ_AU3_INTEGRAL_NORM_LE = prove
   (`!m (f:A->real^N).
          measure_integrable m f
          ==> norm(measure_integral m f) <=
              measure_real_integral m (\x. norm(f x))`,
    MATCH_ACCEPT_TAC MEASURE_INTEGRAL_NORM_LE_INTEGRAL_NORM);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CHAR_MUL = prove
 (`!(rpl:I->bool) (cpl:I->bool) (g:mixed_point->complex)
   (y:mixed_point).
   mixed_shape_admissible rpl cpl /\ mixed_shape_schwartz rpl cpl g
   ==> mixed_shape_schwartz rpl cpl (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl
     (\v. FST x v * FST y v) + sum cpl (\v. &2 * Re(SND x v * SND y v))))) * g
         x)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:mixed_point list->mixed_point->complex`
        STRIP_ASSUME_TAC o
        REWRITE_RULE[mixed_shape_schwartz]) THEN
  MP_TAC(BETA_RULE(ISPECL [`rpl:I->bool`; `cpl:I->bool`;
    `\x:mixed_point. cexp(--(Cx(&2 * pi) * ii * Cx(sum
      ((rpl:I->bool)) (\v. FST x v * FST (y:mixed_point) v) + sum
       ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND y v)))))`;
           `\e:mixed_point. --(Cx(&2 * pi) * ii * Cx(sum
             ((rpl:I->bool)) (\v. FST e v * FST (y:mixed_point) v) +
       sum ((cpl:I->bool)) (\v. &2 * Re(SND e v * SND y v))))`;
    `g:mixed_point->complex`; `d:mixed_point list->mixed_point->complex`]
          MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_WEIGHT_TOWER)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_NORM_CEXP_TRACE_CHAR;
      MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_PATH;
      MIXED_SHAPE_FOURIER_SCHWARTZ_CEXP_AFFINE_HAS_VECTOR_DERIVATIVE];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_CEXP_AFFINE_LIPSCHITZ = prove
 (`!a r (t:real^1).
     norm(cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r))) -
          cexp(--(Cx(&2 * pi) * ii * Cx a))) <= &2 * pi * abs r * norm t`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r)))`;
    `\t:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(a + drop t * r))) *
                --(Cx(&2 * pi) * ii * Cx r)`;
    `(:real^1)`; `&2 * pi * abs r`] VECTOR_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_UNIV; IN_UNIV; WITHIN_UNIV] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `s:real^1` THEN
      ASM_SIMP_TAC[CX_ADD; CX_MUL] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
      COMPLEX_DIFF_TAC THEN
      CONV_TAC COMPLEX_RING;
      GEN_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL;
                  MIXED_SHAPE_FOURIER_SCHWARTZ_NORM_CEXP_TRACE_CHAR; NORM_NEG;
                  COMPLEX_NORM_CX; COMPLEX_NORM_II] THEN
      MP_TAC PI_POS THEN SIMP_TAC[REAL_ABS_MUL; REAL_ABS_NUM;
        REAL_ARITH `(&0:real) < x ==> abs x = x`] THEN DISCH_TAC THEN
      REWRITE_TAC[REAL_MUL_LID; REAL_MUL_RID; REAL_MUL_ASSOC; REAL_LE_REFL]];
    DISCH_THEN(MP_TAC o SPECL [`t:real^1`; `vec 0:real^1`]) THEN
    REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO; REAL_ADD_RID; VECTOR_SUB_RZERO;
                GSYM REAL_MUL_ASSOC]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CMUL = prove
 (`!(rpl:I->bool) (cpl:I->bool) (c:complex)
   (g:mixed_point->complex).
   mixed_shape_schwartz rpl cpl g ==>
       mixed_shape_schwartz rpl cpl (\x. c * g x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:mixed_point list->mixed_point->complex`
        STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\(l:mixed_point list)
    (x:mixed_point). c *
      (d:mixed_point list->mixed_point->complex) l x`
          THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL];
    REPEAT GEN_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `b:real` o SPECL [`l:mixed_point list`; `n:num`;
        `v:I`]) THEN
    EXISTS_TAC `norm(c:complex) * b` THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_ARITH `(a:real) * c * d = c *
      a * d`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_TRACE_CMUL = prove
 (`!(rpl:I->bool) (cpl:I->bool) (g:mixed_point->complex)
   (e:mixed_point).
   mixed_shape_admissible rpl cpl /\ mixed_shape_schwartz rpl cpl g /\ e IN
       ring_carrier(mixed_shape_ring rpl cpl)
   ==> mixed_shape_schwartz rpl cpl (\x. --(Cx(&2 * pi) * ii * Cx(sum rpl (\v.
     FST x v * FST e v) + sum cpl (\v. &2 * Re(SND x v * SND e v)))) * g x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_LINEAR_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (ISPECL [`rpl:I->bool`; `cpl:I->bool`;
      `--(Cx(&2 * pi) * ii)`]
    MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CMUL)) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_PATH_SYM = prove
 (`!(rpl:I->bool) (cpl:I->bool) (x:mixed_point) a e t.
     mixed_shape_admissible rpl cpl
     ==> sum rpl (\v. FST e v *
                      FST (RESTRICTION rpl (\v. FST x v + drop t * FST a v),
                           RESTRICTION cpl
                             (\v. SND x v + Cx(drop t) * SND a v)) v) +
         sum cpl (\v. &2 * Re(SND e v *
                      SND (RESTRICTION rpl (\v. FST x v + drop t * FST a v),
                           RESTRICTION cpl
                             (\v. SND x v + Cx(drop t) * SND a v)) v)) =
         (sum rpl (\v. FST e v * FST x v) +
          sum cpl (\v. &2 * Re(SND e v * SND x v))) +
         drop t * (sum rpl (\v. FST e v * FST a v) +
                   sum cpl (\v. &2 * Re(SND e v * SND a v)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_PATH) THEN
  ASM_SIMP_TAC[REAL_MUL_SYM; COMPLEX_MUL_SYM]);;

(* Differentiation under the integral sign for the kernel                    *)
(* cexp(-2 pi i (a x + t * b x)), at t = 0.                                  *)
let MEASURE_INTEGRAL_CEXP_AFFINE_HAS_VECTOR_DERIVATIVE = prove
 (`!m (g:A->complex) (a:A->real) (b:A->real).
     (!t. measure_integrable m
           (\x. cexp(--(Cx(&2 * pi) * ii * Cx(a x + drop t * b x))) * g x)) /\
     measure_integrable m
      (\x. cexp(--(Cx(&2 * pi) * ii * Cx(a x))) *
           --(Cx(&2 * pi) * ii * Cx(b x)) * g x) /\
     measure_integrable m (\x. Cx(b x) * g x)
     ==> ((\t. measure_integral m
                (\x. cexp(--(Cx(&2 * pi) * ii * Cx(a x + drop t * b x))) *
                     g x))
          has_vector_derivative
          measure_integral m
           (\x. cexp(--(Cx(&2 * pi) * ii * Cx(a x))) *
                --(Cx(&2 * pi) * ii * Cx(b x)) * g x)) (at (vec 0))`,
  REPEAT STRIP_TAC THEN MP_TAC(BETA_RULE(ISPECL
   [`m:A measure_space`;
    `\(t:real^1) (x:A).
        cexp(--(Cx(&2 * pi) * ii * Cx(a x + drop t * b x))) *
        (g:A->complex) x`;
    `\x:A. cexp(--(Cx(&2 * pi) * ii * Cx(a x))) *
           --(Cx(&2 * pi) * ii * Cx(b x)) * (g:A->complex) x`;
    `\x:A. (&2 * pi) * norm(Cx(b x) * (g:A->complex) x)`;
    `vec 0:real^1`; `&1:real`] HAS_VECTOR_DERIVATIVE_MEASURE_INTEGRAL)) THEN
  ASM_REWRITE_TAC[DROP_VEC; REAL_MUL_LZERO; REAL_ADD_RID; REAL_LT_01;
                  VECTOR_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL;
               MEASURE_INTEGRABLE_IMP_NORM_REAL_INTEGRABLE] THEN
  CONJ_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN REWRITE_TAC[] THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL;
                COMPLEX_NORM_CX] THEN
    ONCE_REWRITE_TAC[REAL_ARITH
     `(((a:real) * b) * (c * d)) * e = (a * b * c
      * e) * d`] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; NORM_POS_LE;
      MIXED_SHAPE_FOURIER_SCHWARTZ_CEXP_AFFINE_LIPSCHITZ];
    MP_TAC(ISPECL [`(a:A->real) x`; `(b:A->real) x`]
      MIXED_SHAPE_FOURIER_SCHWARTZ_CEXP_AFFINE_HAS_VECTOR_DERIVATIVE) THEN
    DISCH_THEN(MP_TAC o BETA_RULE o SPEC `(g:A->complex) x` o
      MATCH_MP HAS_VECTOR_DERIVATIVE_COMPLEX_RMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_INTEGRABLE = prove
 (`!(rpl:I->bool) (cpl:I->bool) mu (g:mixed_point->complex) y.
     mixed_shape_admissible rpl cpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                  (mixed_shape_topology rpl cpl) mu /\
     mixed_shape_schwartz rpl cpl g
     ==> measure_integrable mu
          (\x. cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * FST y v) +
                          sum cpl (\v. &2 * Re(SND x v * SND y v))))) *
               g x)`,
  ASM_SMT_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE;
    MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CHAR_MUL]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_HAS_VECTOR_DERIVATIVE = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mu:mixed_point measure_space)
    (g:mixed_point->complex) (y:mixed_point)
    (e:mixed_point).
     mixed_shape_admissible rpl cpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                  (mixed_shape_topology rpl cpl) mu /\
     mixed_shape_schwartz rpl cpl g /\
     e IN ring_carrier(mixed_shape_ring rpl cpl)
     ==> ((\t. measure_integral mu
            (\x. cexp(--(Cx(&2 * pi) * ii *
               Cx(sum rpl (\v. FST x v *
                    FST (RESTRICTION rpl (\v. FST y v + drop t * FST e v),
                         RESTRICTION cpl
                           (\v. SND y v + Cx(drop t) * SND e v)) v) +
                  sum cpl (\v. &2 * Re(SND x v *
                    SND (RESTRICTION rpl (\v. FST y v + drop t * FST e v),
                         RESTRICTION cpl
                           (\v. SND y v + Cx(drop t) * SND e v)) v))))) *
                 g x))
          has_vector_derivative
          measure_integral mu
           (\x. cexp(--(Cx(&2 * pi) * ii *
                  Cx(sum rpl (\v. FST x v * FST y v) +
                     sum cpl (\v. &2 * Re(SND x v * SND y v))))) *
                (--(Cx(&2 * pi) * ii *
                    Cx(sum rpl (\v. FST x v * FST e v) +
                       sum cpl (\v. &2 * Re(SND x v * SND e v)))) * g x)))
         (at (vec 0))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_PATH_SYM] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_CEXP_AFFINE_HAS_VECTOR_DERIVATIVE THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN FIRST_ASSUM(fun th -> PURE_REWRITE_TAC[GSYM(MATCH_MP
      MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_TRACE_PATH_SYM th)]) THEN
    ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_INTEGRABLE];
    MATCH_MP_TAC MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_INTEGRABLE THEN
    ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_TRACE_CMUL];
    ASM_SMT_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_CONTINUOUS_INTEGRABLE;
      MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_LINEAR_MUL]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_NORM_BOUND = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mu:mixed_point measure_space)
    (g:mixed_point->complex) (y:mixed_point).
     mixed_shape_admissible rpl cpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                  (mixed_shape_topology rpl cpl) mu /\
     mixed_shape_schwartz rpl cpl g
     ==> norm(measure_integral mu
               (\x. cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum rpl (\v. FST x v * FST y v) +
                         sum cpl (\v. &2 * Re(SND x v * SND y v))))) *
                    g x)) <=
         measure_real_integral mu (\x. norm(g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP
    MIXED_SHAPE_FOURIER_SCHWARTZ_AU3_INTEGRAL_NORM_LE) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_MUL_LID;
              MIXED_SHAPE_FOURIER_SCHWARTZ_NORM_CEXP_TRACE_CHAR]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_TRACE_POW_DECAY = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mu:mixed_point measure_space)
   (h:mixed_point->complex) (e:mixed_point) n.
   mixed_shape_admissible rpl cpl /\ haar_measure
       (ring_additive_group(mixed_shape_ring rpl cpl)) (mixed_shape_topology
     rpl cpl) mu /\ mixed_shape_schwartz rpl cpl h /\ e IN
       ring_carrier(mixed_shape_ring rpl cpl)
   ==> ?b. !y. abs(sum rpl (\v. FST e v * FST (y:mixed_point) v) +
       sum cpl (\v. &2 * Re(SND e v * SND y v))) pow n * norm(measure_integral
           mu (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST x v * FST y
               v) + sum cpl (\v. &2 * Re(SND x v * SND y v))))) * h x)) <= b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
    (h:mixed_point->complex)`) THEN
      REWRITE_TAC[mixed_shape_schwartz] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:mixed_point list->mixed_point->complex`
        STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
    ((d:mixed_point list->mixed_point->complex)
        (REPLICATE n
        (e:mixed_point)))` ASSUME_TAC THENL
   [REWRITE_TAC[mixed_shape_schwartz] THEN EXISTS_TAC
     `\m:mixed_point list.
       (d:mixed_point list->mixed_point->complex)
           (APPEND m (REPLICATE n
           (e:mixed_point)))` THEN
    ASM_SIMP_TAC[APPEND];
    ALL_TAC] THEN
  EXISTS_TAC `measure_real_integral mu (\x.
    norm((d:mixed_point list->mixed_point->complex)
        (REPLICATE n
        (e:mixed_point)) x)) / (&2 * pi) pow
          n` THEN
  X_GEN_TAC `y:mixed_point` THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `mu:mixed_point measure_space`;
      `h:mixed_point->complex`; `d:mixed_point list->mixed_point->complex`;
            `e:mixed_point`; `y:mixed_point`]
    MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_TOWER_DUAL_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `mu:mixed_point measure_space`;
      `(d:mixed_point list->mixed_point->complex)
          (REPLICATE n
          (e:mixed_point))`; `y:mixed_point`]
    MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_NORM_BOUND) THEN
  ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX;
    COMPLEX_NORM_II; REAL_ABS_MUL; REAL_ABS_NUM; REAL_MUL_LID] THEN
  MP_TAC PI_POS THEN
  SIMP_TAC[REAL_ARITH `(&0:real) < x ==> abs x = x`; REAL_LE_RDIV_EQ;
    REAL_POW_LT; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH; REAL_POW_MUL] THEN
  REAL_ARITH_TAC);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_SCHWARTZ_DECAY = prove
 (`!(rpl:I->bool) (cpl:I->bool) (mu:mixed_point measure_space)
   (h:mixed_point->complex) n (v:I).
   mixed_shape_admissible rpl cpl /\ haar_measure
       (ring_additive_group(mixed_shape_ring rpl cpl)) (mixed_shape_topology
     rpl cpl) mu /\ mixed_shape_schwartz rpl cpl h
   ==> ?b. !y. y IN ring_carrier(mixed_shape_ring rpl cpl)
      ==> (v IN rpl ==> abs(FST y v) pow n * norm(measure_integral mu (\x.
        cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST x v * FST
            (y:mixed_point) v) + sum cpl (\v. &2 * Re(SND x v * SND
         y v))))) * h x)) <= b) /\
          (v IN cpl ==> norm(SND y v) pow n * norm(measure_integral mu (\x.
            cexp(--(Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST x v * FST y v) + sum
       cpl (\v. &2 * Re(SND x v * SND y v))))) * h x)) <= b)`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`]
             MIXED_SHAPE_RESTRICTION_IN_CARRIER)
      THEN
  SUBGOAL_THEN `!(f1:I->real) (f2:I->complex) (y:mixed_point).
      sum ((rpl:I->bool)) (\w. RESTRICTION rpl f1 w * FST y w) + sum
      ((cpl:I->bool)) (\w. &2 * Re(RESTRICTION cpl f2 w * SND y w)) = sum rpl
      (\w. f1 w * FST y w) + sum cpl (\w. &2 * Re(f2 w * SND y w))`
          ASSUME_TAC THENL
   [ASM_SIMP_TAC[RESTRICTION]; ALL_TAC] THEN
  SUBGOAL_THEN `!(s:I->bool) (a:I) (f:I->real).
      sum s (\w. if w = a then f w else &0) = if a IN s then f a else &0`
        ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUM_DELTA]; ALL_TAC] THEN
  SUBGOAL_THEN `!(z:complex) (c:real). &0 <= c
      ==> norm z pow n * c <= abs(&2 * Re z) pow n * c + abs(&2 * Im z) pow n
        * c` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(abs(Re z) + abs(Im z)) pow n` THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE;
      COMPLEX_NORM_LE_RE_IM]; ALL_TAC] THEN
    DISJ_CASES_TAC(REAL_ARITH `abs(Re z) <= abs(Im z) \/ abs(Im z) <= abs(Re
      z)`) THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= b /\ (&0:real) <= a ==> x <= a + b`);
      MATCH_MP_TAC(REAL_ARITH `x <= a /\ (&0:real) <= b ==> x <= a + b`)] THEN
    ASM_SMT_TAC[REAL_POW_LE; REAL_POW_LE2];
    ALL_TAC] THEN
  MAP_EVERY (fun e -> MP_TAC(ISPECL
   [`rpl:I->bool`; `cpl:I->bool`; `mu:mixed_point measure_space`;
    `h:mixed_point->complex`; e; `n:num`]
   MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_TRACE_POW_DECAY))
   [`(RESTRICTION (rpl:I->bool) (\w:I. if w = v then &1 else &0),
      RESTRICTION (cpl:I->bool) (\w:I. Cx(&0)))`;
    `(RESTRICTION (rpl:I->bool) (\w:I. &0),
      RESTRICTION (cpl:I->bool) (\w:I. if w = v then Cx(&1) else Cx(&0)))`;
    `(RESTRICTION (rpl:I->bool) (\w:I. &0),
      RESTRICTION (cpl:I->bool) (\w:I. if w = v then ii else Cx(&0)))`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; REAL_MUL_LID; REAL_MUL_LZERO;
    COMPLEX_MUL_LID; COMPLEX_MUL_LZERO;
              RE_CX; RE_MUL_II; REAL_MUL_RZERO; SUM_0; REAL_ADD_LID;
                REAL_ADD_RID] THEN
  ASM_REWRITE_TAC[REAL_MUL_RNEG] THEN
  DISCH_THEN(X_CHOOSE_TAC `b3:real`) THEN DISCH_THEN(X_CHOOSE_TAC
    `b2:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `b1:real`) THEN
  EXISTS_TAC `abs(b1:real) + abs b2 + abs b3` THEN ASM_SMT_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier transform of a Schwartz function on the mixed space.          *)
(* ------------------------------------------------------------------------- *)

let MIXED_SHAPE_FOURIER_SCHWARTZ =
  prove
   (`!(rpl:I->bool) (cpl:I->bool) mu.
   mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\
   haar_measure (ring_additive_group(mixed_shape_ring (rpl:I->bool)
       (cpl:I->bool)))
               (mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) mu
   ==> !g. mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) g
           ==> mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool) (\y.
               measure_integral mu
   (\x. cexp(--(Cx(&2 * pi) * ii *
     Cx(sum ((rpl:I->bool))
          (\v. FST x v * FST y v) +
      sum ((cpl:I->bool))
          (\v. &2 * Re(SND x v * SND y v))))) *
    g x))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`g:mixed_point->complex`;
      `\(e:mixed_point) (l:mixed_point list)
          (r:mixed_point->complex). if e IN
            ring_carrier(mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) then
              (\x:mixed_point. --(Cx(&2 * pi) * ii * Cx(sum rpl (\v.
                FST x v * FST e v) + sum cpl (\v. &2 * Re(SND x v * SND e v))))
         * r x) else r`]
      list_RECURSION)) THEN
    DISCH_THEN(X_CHOOSE_THEN `q:mixed_point list->mixed_point->complex`
          STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `!l:mixed_point list.
      mixed_shape_schwartz (rpl:I->bool) (cpl:I->bool)
        ((q:mixed_point list->mixed_point->complex) l)` ASSUME_TAC THENL
     [LIST_INDUCT_TAC THEN
     ASM_SMT_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_SCHWARTZ_TRACE_CMUL];
      ALL_TAC] THEN
    REWRITE_TAC[mixed_shape_schwartz] THEN
    EXISTS_TAC `\(l:mixed_point list) (y:mixed_point).
      measure_integral (mu:mixed_point measure_space) (\x.
          cexp(--(Cx(&2 * pi) * ii * Cx(sum ((rpl:I->bool)) (\v. FST x v * FST
            y v) + sum ((cpl:I->bool)) (\v. &2 * Re(SND x v * SND y v))))) *
           (q:mixed_point list->mixed_point->complex) l
               x)` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REWRITE_RULE[]
        MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_HAS_VECTOR_DERIVATIVE) THEN
        ASM_REWRITE_TAC[ETA_AX];
      ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_MIXED_FOURIER_SCHWARTZ_DECAY;
        ETA_AX]]);;

(* The number-field case, as an instance of the shape theorem.               *)
let MIXED_SPACE_FOURIER_SCHWARTZ = prove
 (`!(k:A ring) mu.
   number_field k /\
   haar_measure (ring_additive_group(mixed_space_ring k))
               (mixed_space_topology k) mu
   ==> !g. mixed_schwartz k g
           ==> mixed_schwartz k (\y. measure_integral mu
   (\x. cexp(--(Cx(&2 * pi) * ii *
     Cx(sum (real_infinite_places k)
          (\v. FST x v * FST y v) +
      sum (complex_infinite_places k)
          (\v. &2 * Re(SND x v * SND y v))))) *
    g x))`,
  ASM_SMT_TAC[MIXED_SPACE_RING_SHAPE; MIXED_SPACE_TOPOLOGY_SHAPE;
    MIXED_SCHWARTZ_SHAPE; MIXED_SHAPE_FOURIER_SCHWARTZ;
    NUMBER_FIELD_MIXED_SHAPE]);;

let MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE_APT_MIXED_SCHWARTZ_SCALE = prove
 (`!(k:A ring) g m.
     mixed_schwartz k g /\ m IN ring_carrier(mixed_space_ring k) /\
     (!v. v IN real_infinite_places k ==> ~(FST m v = &0)) /\
     (!v. v IN complex_infinite_places k ==> ~(SND m v = Cx(&0)))
     ==> mixed_schwartz k (\x. g(ring_mul (mixed_space_ring k) m x))`,
  MATCH_ACCEPT_TAC ADELIC_PURE_TENSOR_MUL_UNIT_APT_MIXED_SCHWARTZ_SCALE);;

let MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE_APT_MIXED_SPACE_UNIT = prove
 (`!(k:A ring) m.
     ring_unit (mixed_space_ring k) m
     ==> (!v. v IN real_infinite_places k ==> ~(FST m v = &0)) /\
         (!v. v IN complex_infinite_places k ==> ~(SND m v = Cx(&0)))`,
  MATCH_ACCEPT_TAC ADELIC_PURE_TENSOR_MUL_UNIT_APT_MIXED_SPACE_UNIT);;

(* The trace dual of a fractional ideal has a common denominator.            *)
let TRACE_DUAL_COMMON_DENOMINATOR = prove
 (`!(k:A ring) (J:A->bool).
     number_field k /\ fractional_ideal (ring_of_integers k,k) I J
     ==> ?d. d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
             !x. x IN ring_carrier k /\
                 (!y. y IN J
                      ==> ?n. algebra_trace (subfield_generated k {},k) I
                                (ring_mul k x y) = ring_of_int k n)
                 ==> ring_mul k d x IN ring_carrier(ring_of_integers k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fractional_ideal; I_THM; IMAGE_I;
    RING_OF_INTEGERS] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `?x0:A. x0 IN J /\ ~(x0 = ring_0 k)` STRIP_ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
      `I:A->A`] NUMBER_FIELD_CODIFFERENT_FRACTIONAL) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_HOMOMORPHISM_SUBFIELD_INCLUSION;
    CONJUNCT1(CONJUNCT2 SUBFIELD_GENERATED); I_THM; SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(e:A) IN ring_carrier(ring_of_integers k)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
       `I:A->A`] RING_HOMOMORPHISM_RING_OF_INTEGERS) THEN
    ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; ring_homomorphism;
      SUBSET; FORALL_IN_IMAGE; I_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`subfield_generated (k:A ring) {}`; `k:A ring`;
      `I:A->A`] RING_OF_INTEGERS_SUBSET_CODIFFERENT) THEN
  ASM_SIMP_TAC[FIELD_SUBFIELD_GENERATED; RING_HOMOMORPHISM_SUBFIELD_INCLUSION]
    THEN
  REWRITE_TAC[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; SUBSET; IN_ELIM_THM]
    THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NUMBER_FIELD_CODIFFERENT_PRIME_SUBFIELD; SUBSET;
    FORALL_IN_IMAGE; IN_ELIM_THM]) THEN
  EXISTS_TAC `ring_mul k (e:A) (ring_mul k d x0)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    ASM_SIMP_TAC[FIELD_MUL_EQ_0] THEN ASM_MESON_TAC[];
    X_GEN_TAC `x:A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul k (ring_mul k (e:A) (ring_mul k d x0)) x =
                  ring_mul k e (ring_mul k (ring_mul k d x0) x)` SUBST1_TAC
                    THENL
     [ASM_SMT_TAC[RING_MUL_ASSOC]; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_mul k (ring_mul k (ring_mul k d x0) x) (y:A) =
                  ring_mul k x (ring_mul k y (ring_mul k d x0))` SUBST1_TAC
                    THENL
     [ASM_SMT_TAC[RING_MUL_ASSOC; RING_MUL_SYM]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_OF_INT_IN_RING_OF_INTEGERS]]);;

let MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE_FDL_INTEGER_SUM_BOUND = prove
 (`!(k:A ring) (g:mixed_space_point->complex).
     number_field k /\ mixed_schwartz k g
     ==> ?B. !t. FINITE t /\ t SUBSET ring_carrier(ring_of_integers k)
                 ==> sum t (\a. norm(g(mixed_space_map k
                                        (infinite_adele_map k a)))) <= B`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `w = \a:A.
    norm((g:mixed_space_point->complex)
                   (mixed_space_map k (infinite_adele_map k a)))` THEN
  SUBGOAL_THEN `!a:A. &0 <= (w:A->real) a` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  ASM_CASES_TAC `FINITE(ring_carrier(ring_of_integers(k:A ring)))` THENL
   [EXISTS_TAC `sum (ring_carrier(ring_of_integers(k:A ring))) w` THEN
    ASM_SMT_TAC[SUM_SUBSET_SIMPLE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `ring_carrier(ring_of_integers(k:A ring))`
    COUNTABLE_AS_INJECTIVE_IMAGE) THEN
  ASM_SIMP_TAC[COUNTABLE_RING_OF_INTEGERS; INFINITE] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. (q:num->A) n IN ring_carrier(ring_of_integers k) /\
                    q n IN ring_carrier k` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RING_OF_INTEGERS_SUBSET) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `g:mixed_space_point->complex`;
    `ring_0(mixed_space_ring(k:A ring))`; `q:num->A`]
    MIXED_SCHWARTZ_INTEGER_TRANSLATE_SUMMABLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[RING_0] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ring_add (mixed_space_ring k) (ring_0(mixed_space_ring k))
          (mixed_space_map k (infinite_adele_map k ((q:num->A) n))) =
        mixed_space_map k (infinite_adele_map k (q n))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_ADD_LZERO THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `real_summable (from 0) (\n. (w:A->real) ((q:num->A) n))`
  ASSUME_TAC THENL [EXPAND_TAC "w" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `real_infsum (from 0) (\n. (w:A->real) ((q:num->A) n))` THEN
  X_GEN_TAC `t:A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `t = IMAGE (q:num->A) {n | q n IN t}` SUBST1_TAC THENL
   [MATCH_MP_TAC(SET_RULE
     `(t:A->bool) SUBSET IMAGE (f:num->A) (:num)
      ==> t = IMAGE f {n | f n IN t}`) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {n | (q:num->A) n IN t}` ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE_INJ]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_FINITE]) THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num` o REWRITE_RULE[IN_ELIM_THM]) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum (from 0 INTER (0..M)) (\n. (w:A->real) ((q:num->A) n))` THEN
  ASM_SIMP_TAC[o_DEF; SUM_SUBSET_SIMPLE; FINITE_INTER; FINITE_NUMSEG; SUBSET;
    IN_INTER; IN_FROM; IN_NUMSEG; LE_0; IN_ELIM_THM;
    REAL_PARTIAL_SUMS_LE_INFSUM]);;

let MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE_FDL_DUAL_SUM = prove
 (`!(k:A ring) (h:mixed_space_point->complex)
    (J:A->bool) (E:num->A).
     number_field k /\ mixed_schwartz k h /\
     fractional_ideal (ring_of_integers k,k) I J /\
     IMAGE E (:num) =
     {x | x IN ring_carrier k /\
          !y. y IN J
              ==> ?n. algebra_trace (subfield_generated k {},k) I
                        (ring_mul k x y) = ring_of_int k n} /\
     (!i j. E i = E j ==> i = j)
     ==> real_summable (from 0)
          (\n. norm(h(mixed_space_map k (infinite_adele_map k (E n)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TRACE_DUAL_COMMON_DENOMINATOR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_OF_INTEGERS_SUBSET; SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_unit k (d:A)` ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (E:num->A) n IN ring_carrier k /\
        (!y. y IN J
             ==> ?m. algebra_trace (subfield_generated k {},k) I
                       (ring_mul k (E n) y) = ring_of_int k m)`
  ASSUME_TAC THENL
   [GEN_TAC THEN SUBGOAL_THEN `(E:num->A) n IN IMAGE E (:num)` MP_TAC THENL
     [REWRITE_TAC[IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      ASM_REWRITE_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. x IN ring_carrier k
          ==> ring_mul k (ring_inv k d) (ring_mul k d x) = x`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_INV; RING_MUL_LINV; RING_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a b:A. a IN ring_carrier k /\ b IN ring_carrier k
            ==> ring_mul (mixed_space_ring k)
                  (mixed_space_map k (infinite_adele_map k a))
                  (mixed_space_map k (infinite_adele_map k b)) =
                mixed_space_map k (infinite_adele_map k (ring_mul k a b))`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
    MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
    ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  ABBREV_TAC
   `m = mixed_space_map k (infinite_adele_map k (ring_inv k (d:A)))` THEN
  SUBGOAL_THEN
   `mixed_schwartz k (\z. (h:mixed_space_point->complex)
                            (ring_mul (mixed_space_ring k) m z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC
    MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE_APT_MIXED_SCHWARTZ_SCALE THEN
    ASM_SMT_TAC[ring_unit;
                MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE_APT_MIXED_SPACE_UNIT;
                  RING_UNIT_HOMOMORPHIC_IMAGE;
                  RING_HOMOMORPHISM_MIXED_SPACE_MAP;
                  RING_HOMOMORPHISM_INFINITE_ADELE_MAP; RING_UNIT_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `\z. (h:mixed_space_point->complex) (ring_mul (mixed_space_ring k) m z)`]
             MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE_FDL_INTEGER_SUM_BOUND)
             THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  MP_TAC(ISPECL
   [`\n. norm((h:mixed_space_point->complex)
               (mixed_space_map k (infinite_adele_map k ((E:num->A) n))))`;
    `0`; `B:real`] REAL_SUMMABLE_POS_PARTIAL_BOUND) THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  X_GEN_TAC `M:num` THEN
  TRANS_TAC REAL_LE_TRANS `sum (IMAGE (\n. ring_mul k d ((E:num->A) n)) (0..M))
    (\a. norm((h:mixed_space_point->complex) (ring_mul
    (mixed_space_ring k) m (mixed_space_map k (infinite_adele_map k a)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_IMAGE; o_DEF; SUM_EQ_NUMSEG; RING_INV; RING_MUL];
    ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; SUBSET; FORALL_IN_IMAGE]]);;

(* For a number field k, a Schwartz function g on the mixed space, a         *)
(* fractional ideal J and an injective enumeration E of the trace dual of    *)
(* J, the norms of the Fourier transform of g times a character at the       *)
(* points E n are summable.                                                  *)
let MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE =
  prove
   (`!(k:A ring) mu (g:mixed_space_point->complex)
      (J:A->bool) (E:num->A) (t:mixed_space_point).
       number_field k /\
       haar_measure (ring_additive_group(mixed_space_ring k))
                    (mixed_space_topology k) mu /\
       mixed_schwartz k g /\
       fractional_ideal (ring_of_integers k,k) I J /\
       IMAGE E (:num) =
       {x | x IN ring_carrier k /\
            !y. y IN J
                ==> ?n. algebra_trace (subfield_generated k {},k) I
                          (ring_mul k x y) = ring_of_int k n} /\
       (!i j. E i = E j ==> i = j)
       ==> real_summable (from 0)
            (\n. norm
              (measure_integral mu
                (\x. cexp(--(Cx(&2 * pi) * ii *
                            Cx(sum (real_infinite_places k)
                                 (\v. FST x v *
                                      FST (mixed_space_map k
                                            (infinite_adele_map k (E n))) v) +
                               sum (complex_infinite_places k)
                                 (\v. &2 * Re(SND x v *
                                      SND (mixed_space_map k
                                            (infinite_adele_map k (E n)))
                                          v))))) * g x) *
               cexp(Cx(&2 * pi) * ii *
                    Cx(sum (real_infinite_places k)
                         (\v. FST t v *
                              FST (mixed_space_map k
                                    (infinite_adele_map k (E n))) v) +
                       sum (complex_infinite_places k)
                         (\v. &2 * Re(SND t v *
                                      SND (mixed_space_map k
                                            (infinite_adele_map k (E n)))
                                          v))))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:A ring`;
      `\y:mixed_space_point.
         measure_integral mu
          (\x. cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum (real_infinite_places k)
                           (\v. FST x v * FST y v) +
                         sum (complex_infinite_places k)
                           (\v. &2 * Re(SND x v * SND y v))))) *
               (g:mixed_space_point->complex) x)`; `J:A->bool`; `E:num->A`]
        MIXED_SPACE_FOURIER_DUAL_LATTICE_SUMMABLE_FDL_DUAL_SUM) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[MIXED_SPACE_FOURIER_SCHWARTZ]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP; RE_MUL_CX; RE_MUL_II; IM_CX;
                REAL_NEG_0; REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID]);;

(* The real and the complex infinite places are finite sets.                 *)
let NUMBER_FIELD_FINITE_REAL_COMPLEX_PLACES = prove
 (`!k:A ring. number_field k
              ==> FINITE(real_infinite_places k) /\
                  FINITE(complex_infinite_places k)`,
  MATCH_ACCEPT_TAC FINITE_INFINITE_PLACES_REAL_COMPLEX);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_TR_SUM = prove
 (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> sum (complex_embeddings k) (\g. Re(z g)) =
         sum (real_infinite_places k) (\v. FST(mixed_space_map k z) v) +
         sum (complex_infinite_places k)
             (\v. &2 * Re(SND(mixed_space_map k z) v))`,
  ASM_SMT_TAC[MIXED_SPACE_MAP_ALGEBRA_TRACE; RING_HOMOMORPHISM_MIXED_SPACE_MAP;
    RING_HOMOMORPHISM_IN_CARRIER; MIXED_SPACE_ALGEBRA_TRACE; RE_CX; RE_VSUM;
    FINITE_COMPLEX_EMBEDDINGS]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_AC_SPLIT = prove
 (`!(k:A ring) psi x.
     adelic_additive_character k psi /\ x IN ring_carrier(adele_ring k)
     ==> psi x =
         psi(FST x,ring_0 (finite_adele_ring (ring_of_integers k))) *
         psi(ring_0 (infinite_adele_ring k),SND x)`,
  REWRITE_TAC[adelic_additive_character] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ADELE_RING_CARRIER_COMPONENTS) THEN
  SUBGOAL_THEN
   `x = ring_add (adele_ring k)
          (FST x,ring_0 (finite_adele_ring (ring_of_integers (k:A ring))))
          (ring_0 (infinite_adele_ring k),SND x)`
  (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [ASM_SIMP_TAC[adele_ring; PROD_RING; RING_ADD_LZERO; RING_ADD_RZERO];
    ASM_SMT_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0]]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_R = prove
 (`!chi:real->complex.
     continuous_map (euclideanreal,euclidean) chi /\
     (!x. norm(chi x) = &1) /\
     (!x y. chi(x + y) = chi x * chi y)
     ==> ?c. !x:real. chi x = cexp(Cx(&2 * pi * c * x) * ii)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `(chi:real->complex) o drop`
    CONTINUOUS_ADDITIVE_CHARACTER_EQ_CEXP_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[o_THM; DROP_ADD; GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN;
                    GSYM CONTINUOUS_MAP_DROP_EQ];
    DISCH_THEN(X_CHOOSE_THEN `l:real^1->real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `(l:real^1->real)(lift(&1))` THEN X_GEN_TAC `x:real` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lift x`) THEN REWRITE_TAC[o_THM;
    LIFT_DROP] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(l:real^1->real)(lift x) = x * l(lift(&1))` SUBST1_TAC THENL
   [ASM_SMT_TAC[LINEAR_CMUL; o_THM; LIFT_CMUL; LIFT_EQ];
    REWRITE_TAC[REAL_MUL_AC]]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_C = prove
 (`!chi:complex->complex.
     continuous_map (euclidean,euclidean) chi /\
     (!z. norm(chi z) = &1) /\
     (!z w. chi(z + w) = chi z * chi w)
     ==> ?a b. !z. chi z = cexp(Cx(&2 * pi * (a * Re z + b * Im z)) * ii)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `chi:complex->complex`
    CONTINUOUS_ADDITIVE_CHARACTER_EQ_CEXP_LINEAR) THEN
  ASM_REWRITE_TAC[GSYM CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:complex->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!x y. (l:complex->real)(x + y) = l x + l y) /\
    (!c x. l(c % x) = c * l x)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [linear]) THEN
    REWRITE_TAC[o_THM; GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(l:complex->real)(Cx(&1))`; `(l:complex->real)
    ii`] THEN
  X_GEN_TAC `z:complex` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(l:complex->real) z = l(Cx(&1)) * Re z + l ii * Im z`
  SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  SUBGOAL_THEN `z = Re z % Cx(&1) + Im z % ii`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CMUL; IM_CMUL; RE_CX; IM_CX;
                RE_II; IM_II] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_PROD = prove
 (`!(R:B ring) (S:K->bool) (h:(K->B)->complex).
     FINITE S /\
     (!x y. x IN ring_carrier(product_ring S (\v. R)) /\
            y IN ring_carrier(product_ring S (\v. R))
            ==> h(ring_add (product_ring S (\v. R)) x y) = h x * h y) /\
     h(ring_0(product_ring S (\v. R))) = Cx(&1)
     ==> !x. x IN ring_carrier(product_ring S (\v. R))
             ==> h x = cproduct S (\v. h(RESTRICTION S
                         (\u. if u = v then x v else ring_0 R)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:K->B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `EXTENSIONAL S (x:K->B) /\ !u. u IN S ==> x u IN ring_carrier
    R`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `x IN ring_carrier(product_ring S (\v:K. R:B ring))` THEN
    REWRITE_TAC[PRODUCT_RING; IN_CARTESIAN_PRODUCT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!tt. FINITE tt ==> tt SUBSET S ==>
        (h:(K->B)->complex)
          (RESTRICTION S (\u. if u IN tt then x u else ring_0 R)) =
        cproduct tt (\v. h(RESTRICTION S (\u. if u = v then x v else ring_0
          R)))`
  (MP_TAC o SPEC `S:K->bool`) THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[NOT_IN_EMPTY; CPRODUCT_CLAUSES] THEN
      ASM_SMT_TAC[PRODUCT_RING];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `tt:K->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES] THEN
    SUBGOAL_THEN
     `RESTRICTION S (\u. if u = a then x a else ring_0 R) IN
      ring_carrier(product_ring S (\v:K. R:B ring)) /\
      RESTRICTION S (\u. if u IN tt then x u else ring_0 R) IN
      ring_carrier(product_ring S (\v:K. R:B ring))`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[PRODUCT_RING; RESTRICTION_IN_CARTESIAN_PRODUCT; RING_0];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `RESTRICTION S (\u. if u IN a INSERT tt then x u else ring_0 R) =
      ring_add (product_ring S (\v:K. R:B ring))
       (RESTRICTION S (\u. if u = a then x a else ring_0 R))
       (RESTRICTION S (\u. if u IN tt then x u else ring_0 R))`
    SUBST1_TAC THENL
     [REWRITE_TAC[PRODUCT_RING; RESTRICTION_EXTENSION] THEN
      ASM_SMT_TAC[RESTRICTION; RING_ADD_RZERO; RING_0;
        RING_ADD_LZERO];
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THEN
    EXISTS_TAC `S:K->bool` THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; IN; RESTRICTION]]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_ADD = prove
 (`!(k:A ring) (chi:mixed_space_point->complex).
     (!p q. p IN ring_carrier(mixed_space_ring k) /\
            q IN ring_carrier(mixed_space_ring k)
            ==> chi(ring_add (mixed_space_ring k) p q) = chi p * chi q)
     ==> !f1 g1 f2 g2.
           chi(RESTRICTION (real_infinite_places k)
                 (\u. (f1:(A->real)->real) u + f2 u),
               RESTRICTION (complex_infinite_places k)
                 (\u. (g1:(A->real)->complex) u + g2 u)) =
           chi(RESTRICTION (real_infinite_places k) f1,
               RESTRICTION (complex_infinite_places k) g1) *
           chi(RESTRICTION (real_infinite_places k) f2,
               RESTRICTION (complex_infinite_places k) g2)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL
   [`(RESTRICTION (real_infinite_places (k:A ring)) (f1:(A->real)->real),
      RESTRICTION (complex_infinite_places k) (g1:(A->real)->complex))`;
    `(RESTRICTION (real_infinite_places (k:A ring)) (f2:(A->real)->real),
      RESTRICTION (complex_infinite_places k) (g2:(A->real)->complex))`]) THEN
  REWRITE_TAC[MIXED_SPACE_RING_SHAPE; MIXED_SHAPE_RESTRICTION_IN_CARRIER] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
    COMPLEX_RING_CLAUSES; PAIR_EQ; RESTRICTION_EXTENSION; RESTRICTION]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_COORDS = prove
 (`!(k:A ring) chi.
     continuous_map (mixed_space_topology k,euclidean) chi /\
     (!p. p IN ring_carrier(mixed_space_ring k) ==> norm(chi p) = &1) /\
     (!p q. p IN ring_carrier(mixed_space_ring k) /\
            q IN ring_carrier(mixed_space_ring k)
            ==> chi(ring_add (mixed_space_ring k) p q) = chi p * chi q)
     ==> (?c. !v. v IN real_infinite_places k
                  ==> !r. chi(RESTRICTION (real_infinite_places k)
                                (\u. if u = v then r else &0),
                              RESTRICTION (complex_infinite_places k)
                                (\u. Cx(&0))) =
                          cexp(Cx(&2 * pi * c v * r) * ii)) /\
         (?a b. !w. w IN complex_infinite_places k
                    ==> !z. chi(RESTRICTION (real_infinite_places k) (\u. &0),
                                RESTRICTION (complex_infinite_places k)
                                  (\u. if u = w then z else Cx(&0))) =
                            cexp(Cx(&2 * pi * (a w * Re z + b w * Im z)) *
                            ii))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(REWRITE_RULE[GSYM MIXED_SPACE_RING_SHAPE]
   (ISPECL [`real_infinite_places (k:A ring)`;
            `complex_infinite_places (k:A ring)`]
     MIXED_SHAPE_RESTRICTION_IN_CARRIER)) THEN
  FIRST_ASSUM(LABEL_TAC "add2" o MATCH_MP
    ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_ADD) THEN
  REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN CONJ_TAC THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THENL
   [MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_R;
    MATCH_MP_TAC ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_C] THEN
  ASM_SIMP_TAC[] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
     EXISTS_TAC `mixed_space_topology (k:A ring)` THEN
     ASM_REWRITE_TAC[mixed_space_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF;
       CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
       RESTRICTION_IN_EXTENSIONAL] THEN
     CONJ_TAC THEN X_GEN_TAC `u:A->real` THEN DISCH_TAC THEN
     ASM_REWRITE_TAC[RESTRICTION] THEN
     ASM_SMT_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST;
       TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN];
     REPEAT GEN_TAC THEN
     USE_THEN "add2" (fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
     AP_TERM_TAC THEN ASM_SMT_TAC[PAIR_EQ; RESTRICTION_EXTENSION;
       COMPLEX_ADD_RID]]));;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_MIXED = prove
 (`!(k:A ring) chi.
     number_field k /\
     continuous_map (mixed_space_topology k,euclidean) chi /\
     (!p. p IN ring_carrier(mixed_space_ring k) ==> norm(chi p) = &1) /\
     (!p q. p IN ring_carrier(mixed_space_ring k) /\
            q IN ring_carrier(mixed_space_ring k)
            ==> chi(ring_add (mixed_space_ring k) p q) = chi p * chi q)
     ==> ?t. t IN ring_carrier(mixed_space_ring k) /\
             !p. p IN ring_carrier(mixed_space_ring k)
                 ==> chi p =
                     cexp(Cx(&2 * pi *
                        (sum (real_infinite_places k) (\v. FST t v * FST p v)
                          +
                         sum (complex_infinite_places k)
                             (\v. &2 * Re(SND t v * SND p v)))) * ii)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "norm") (LABEL_TAC "add")))) THEN
  MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_COORDS)
    THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:(A->real)->real`)
    (X_CHOOSE_THEN `a:(A->real)->real` (X_CHOOSE_TAC
      `b:(A->real)->real`))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    NUMBER_FIELD_FINITE_REAL_COMPLEX_PLACES) THEN
  ASSUME_TAC(REWRITE_RULE[GSYM MIXED_SPACE_RING_SHAPE]
   (ISPECL [`real_infinite_places (k:A ring)`;
            `complex_infinite_places (k:A ring)`]
     MIXED_SHAPE_RESTRICTION_IN_CARRIER)) THEN
  USE_THEN "add" (LABEL_TAC "add2" o MATCH_MP
    ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_ADD) THEN
  SUBGOAL_THEN
   `(chi:mixed_space_point->complex)
      (RESTRICTION (real_infinite_places k) (\u. &0),
       RESTRICTION (complex_infinite_places (k:A ring)) (\u. Cx(&0))) =
    Cx(&1)` (LABEL_TAC "one") THENL
   [USE_THEN "add2" (MP_TAC o SPECL
     [`\u:A->real. (&0:real)`; `\u:A->real. Cx(&0)`; `\u:A->real. (&0:real)`;
      `\u:A->real. Cx(&0)`]) THEN
    BETA_TAC THEN REWRITE_TAC[REAL_ADD_RID; COMPLEX_ADD_RID] THEN
    USE_THEN "norm" (MP_TAC o SPEC
     `(RESTRICTION (real_infinite_places k) (\u:A->real. (&0:real)),
       RESTRICTION (complex_infinite_places (k:A ring))
          (\u:A->real. Cx(&0)))`) THEN
    MP_TAC(ISPEC `mixed_space_ring (k:A ring)` RING_0) THEN
    REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING;
                REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `!z. norm z = &1 ==> z = z * z ==> z = Cx(&1)`
     (fun th -> MATCH_ACCEPT_TAC th) THEN
    GEN_TAC THEN ASM_CASES_TAC `z = Cx(&0)` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_OF_NUM_EQ;
                    ARITH_EQ] THEN
    DISCH_TAC THEN POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  EXISTS_TAC `(RESTRICTION (real_infinite_places k) (c:(A->real)->real),
               RESTRICTION (complex_infinite_places (k:A ring))
                 (\w. Cx(a w / &2) - ii * Cx(b w / &2)))` THEN
  ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:(A->real)->real`; `y:(A->real)->complex`] THEN
  REWRITE_TAC[mixed_space_ring; PROD_RING; IN_CROSS; PRODUCT_RING;
              IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:(A->real)->real,y:(A->real)->complex) =
                (RESTRICTION (real_infinite_places (k:A ring)) x,
                         RESTRICTION (complex_infinite_places k) y)`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THEN MATCH_MP_TAC EXTENSIONAL_EQ THENL
     [EXISTS_TAC `real_infinite_places (k:A ring)`;
      EXISTS_TAC `complex_infinite_places (k:A ring)`] THEN
    ASM_SIMP_TAC[RESTRICTION_IN_EXTENSIONAL; IN; RESTRICTION];
    ALL_TAC] THEN
  USE_THEN "add2" (MP_TAC o SPECL
   [`x:(A->real)->real`; `\u:A->real. Cx(&0)`; `\u:A->real. (&0:real)`;
    `y:(A->real)->complex`]) THEN
  BETA_TAC THEN REWRITE_TAC[REAL_ADD_RID; COMPLEX_ADD_LID; ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `cproduct (real_infinite_places k) (\v. cexp(Cx(&2 * pi * c
    v * x v) * ii)) * cproduct (complex_infinite_places (k:A ring)) (\w.
    cexp(Cx(&2 * pi * (a w * Re(y w) + b w * Im(y w))) * ii))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[GSYM CEXP_VSUM; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; VSUM_CX; GSYM COMPLEX_ADD_RDISTRIB;
      GSYM CX_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB; GSYM SUM_LMUL] THEN
    BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[RESTRICTION] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[complex_mul; RE; IM; RE_SUB; IM_SUB; RE_CX; IM_CX;
                RE_II; IM_II] THEN
    REAL_ARITH_TAC] THEN
  BINOP_TAC THENL
   [MP_TAC(ISPECL [`real_ring`; `real_infinite_places (k:A ring)`;
      `\f. (chi:mixed_space_point->complex)
             (RESTRICTION (real_infinite_places k) f,
              RESTRICTION (complex_infinite_places k) (\u:A->real. Cx(&0)))`]
      ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_PROD) THEN
    ASM_REWRITE_TAC[PRODUCT_RING; REAL_RING_CLAUSES; RESTRICTION_IDEMP] THEN
    ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [`x1:(A->real)->real`; `x2:(A->real)->real`] THEN
      DISCH_THEN(K ALL_TAC) THEN
      USE_THEN "add2" (fun th -> REWRITE_TAC[REWRITE_RULE[COMPLEX_ADD_RID]
       (BETA_RULE(SPECL [`x1:(A->real)->real`; `\u:A->real. Cx(&0)`;
                         `x2:(A->real)->real`; `\u:A->real. Cx(&0)`] th))]);
      ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; CPRODUCT_EQ]];
    MP_TAC(ISPECL [`complex_ring`; `complex_infinite_places (k:A ring)`;
      `\g. (chi:mixed_space_point->complex)
             (RESTRICTION (real_infinite_places k) (\u:A->real. &0),
              RESTRICTION (complex_infinite_places k) g)`]
      ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_PROD) THEN
    REWRITE_TAC[PRODUCT_RING; COMPLEX_RING_CLAUSES;
                RESTRICTION_IDEMP] THEN
    ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; CPRODUCT_EQ]]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_INF_CHAR = prove
 (`!(k:A ring) psi.
     number_field k /\ adelic_additive_character k psi
     ==> ?t. t IN ring_carrier(mixed_space_ring k) /\
             !z. z IN ring_carrier(infinite_adele_ring k)
                 ==> psi(z,ring_0(finite_adele_ring(ring_of_integers k))) =
                     cexp(Cx(&2 * pi *
                        (sum (real_infinite_places k)
                             (\v. FST t v * FST(mixed_space_map k z) v) +
                         sum (complex_infinite_places k)
                             (\v. &2 * Re(SND t v *
                                          SND(mixed_space_map k z) v)))) *
                          ii)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[adelic_additive_character]
      (CONJUNCT2 th))) THEN
  X_CHOOSE_THEN `G:mixed_space_point->(A->complex)->complex`
   STRIP_ASSUME_TAC (SPEC_ALL MIXED_SPACE_MAP_INVERSE) THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `\p. (psi(
        (G:mixed_space_point->(A->complex)->complex) p,
              ring_0(finite_adele_ring(ring_of_integers(k:A ring))))
          :complex)`]
            ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_CHAR_MIXED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\p. (psi(
        (G:mixed_space_point->(A->complex)->complex) p,
                   ring_0(finite_adele_ring(ring_of_integers(k:A ring))))
              :complex)) =
        psi o (\p. G p,ring_0(finite_adele_ring(ring_of_integers k)))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `adele_topology(k:A ring)` THEN ASM_SIMP_TAC[adele_topology;
        CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_CONST;
        TOPSPACE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS; RING_0];
      ASM_SMT_TAC[ADELIC_ADDITIVE_CHARACTER_NORM; adele_ring; PROD_RING;
        IN_CROSS; RING_0];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `ring_add (mixed_space_ring k) p q =
        mixed_space_map (k:A ring)
         (ring_add (infinite_adele_ring k) (G p) (G q))`
      SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RING_ADD] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
       [`(G:mixed_space_point->(A->complex)->complex) p,
         ring_0(finite_adele_ring(ring_of_integers(k:A ring)))`;
        `(G:mixed_space_point->(A->complex)->complex) q,
         ring_0(finite_adele_ring(ring_of_integers(k:A ring)))`]) THEN
      ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_ADD_LZERO]];
    ASM_SMT_TAC[]]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_RE_POW2 = prove
 (`!w. norm w = &1 /\ (!n. &1 / &2 < Re(w pow (2 EXP n))) ==> w = Cx(&1)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. norm(w pow (2 EXP n)) = &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_NORM_POW; REAL_POW_ONE]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. &3 pow n * (&1 - Re w) <= &1 - Re(w pow (2 EXP n))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[EXP; real_pow; COMPLEX_POW_1] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN
    MP_TAC(SPEC `n:num` (ASSUME `!n. &1 / &2 < Re(w pow (2 EXP n))`)) THEN
    MP_TAC(SPEC `n:num` (ASSUME `!n. norm(w pow (2 EXP n)) = &1`)) THEN
    REWRITE_TAC[EXP; real_pow] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[GSYM COMPLEX_POW_POW] THEN
    SPEC_TAC(`(w:complex) pow (2 EXP n)`,`u:complex`) THEN GEN_TAC THEN
    MP_TAC(SPEC `u:complex` (GEN_ALL COMPLEX_SQNORM)) THEN
    MP_TAC(SPEC `u:complex` COMPLEX_NORM_GE_RE_IM) THEN
    REWRITE_TAC[COMPLEX_POW_2; complex_mul; RE] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (&1 - Re u) * (&2 * Re u - &1)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `&1 - Re w <= &0` THENL
   [MP_TAC(SPEC `w:complex` (GEN_ALL COMPLEX_SQNORM)) THEN
    MP_TAC(SPEC `w:complex` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN STRIP_TAC THEN
    SUBGOAL_THEN `Re w = &1` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    CONV_TAC REAL_RING;
    MP_TAC(ISPECL [`(&3:real)`; `(&1 / &2) / (&1 - Re w)`] REAL_ARCH_POW) THEN
    ASM_SMT_TAC[REAL_LT_LDIV_EQ]]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_FIN_CONT = prove
 (`!(k:A ring) psi.
     number_field k /\ adelic_additive_character k psi
     ==> continuous_map (finite_adele_topology(ring_of_integers k),euclidean)
          (\y. psi(ring_0(infinite_adele_ring k),y))`,
  REWRITE_TAC[adelic_additive_character] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ADELIC_FOURIER_PURE_TENSOR_AFP_CCOMP THEN
  EXISTS_TAC `adele_topology(k:A ring)` THEN ASM_REWRITE_TAC[adele_topology;
    CONTINUOUS_MAP_PAIRED; CONTINUOUS_MAP_ID] THEN
  MP_TAC(SPEC_ALL TOPOLOGICAL_RING_INFINITE_ADELE_RING) THEN
  SIMP_TAC[topological_ring; CONTINUOUS_MAP_CONST; RING_0]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_FIN_TRIV = prove
 (`!(k:A ring) psi.
     number_field k /\ adelic_additive_character k psi
     ==> ?d. d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
             !a. a IN ideal_generated (ring_of_integers k) {d}
                 ==> psi(ring_0(infinite_adele_ring k),
                         finite_adele_map (ring_of_integers k,k) I a) =
                     Cx(&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[adelic_additive_character]
      (CONJUNCT2 th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    (CONJUNCT2(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
  MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_FIN_CONT)
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
    `{y | y IN topspace(finite_adele_topology(ring_of_integers(k:A ring))) /\
          (\y:finite_adele.
             (psi(ring_0(infinite_adele_ring k),y):complex)) y IN
          {z | &1 / &2 < Re z}}`]
            ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_OPEN_MULT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC OPEN_IN_CONTINUOUS_MAP_PREIMAGE THEN
      EXISTS_TAC `euclidean:complex topology` THEN
      ASM_REWRITE_TAC[GSYM OPEN_IN; REWRITE_RULE[real_gt]
        OPEN_HALFSPACE_RE_GT];
      ASM_SMT_TAC[TOPSPACE_FINITE_ADELE_TOPOLOGY; RING_0;
        adele_ring; PROD_RING; RE_CX]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:A` THEN
  RULE_ASSUM_TAC(BETA_RULE o REWRITE_RULE[RING_OF_INTEGERS; I_THM;
                                          IN_ELIM_THM]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!a:A. a IN ideal_generated (ring_of_integers k) {d}
          ==> a IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_IDEAL_IMP_SUBSET;
      RING_IDEAL_IDEAL_GENERATED; ring_of_integers;
      RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
    RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
  ASM_REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!n a:A. a IN ideal_generated (ring_of_integers k) {d}
            ==> &1 / &2 <
                Re((psi(ring_0(infinite_adele_ring k),
                        finite_adele_map (ring_of_integers k,k) I a):complex)
                   pow (2 EXP n))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL [ASM_SIMP_TAC[EXP; COMPLEX_POW_1]; ALL_TAC] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    REWRITE_TAC[EXP; GSYM COMPLEX_POW_POW] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ring_add k a (a:A)`) THEN ANTS_TAC THENL
     [ASM_SMT_TAC[IN_RING_IDEAL_ADD; RING_IDEAL_IDEAL_GENERATED;
       RING_OF_INTEGERS];
      ALL_TAC] THEN
    MATCH_MP_TAC(MESON[]
     `x = y ==> &1 / &2 < Re(x pow m) ==> &1 / &2 < Re(y pow m)`) THEN
    ASM_SIMP_TAC[COMPLEX_POW_2] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`ring_0(infinite_adele_ring k),
       finite_adele_map (ring_of_integers k,k) I (a:A)`;
      `ring_0(infinite_adele_ring k),
       finite_adele_map (ring_of_integers k,k) I (a:A)`]) THEN
    ASM_SIMP_TAC[adele_ring; PROD_RING; IN_CROSS; RING_0; RING_ADD_LZERO];
    ALL_TAC] THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN MATCH_MP_TAC
    ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_RE_POW2 THEN
  ASM_SMT_TAC[ADELIC_ADDITIVE_CHARACTER_NORM; adele_ring; PROD_RING; IN_CROSS;
    RING_0]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_T_IN_K = prove
 (`!(k:A ring) psi t d.
     number_field k /\ adelic_additive_character k psi /\
     t IN ring_carrier(mixed_space_ring k) /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0(finite_adele_ring(ring_of_integers k))) =
              cexp(Cx(&2 * pi *
                 (sum (real_infinite_places k)
                      (\v. FST t v * FST(mixed_space_map k z) v) +
                  sum (complex_infinite_places k)
                      (\v. &2 * Re(SND t v *
                                   SND(mixed_space_map k z) v)))) *
                   ii)) /\
     d IN ring_carrier(ring_of_integers k) /\ ~(d = ring_0 k) /\
     (!a. a IN ideal_generated (ring_of_integers k) {d}
          ==> psi(ring_0(infinite_adele_ring k),
                  finite_adele_map (ring_of_integers k,k) I a) = Cx(&1))
     ==> ?a1. a1 IN ring_carrier k /\
              t = mixed_space_map k (infinite_adele_map k a1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[adelic_additive_character]
      (CONJUNCT1(CONJUNCT2 th)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    (CONJUNCT2(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
  SUBGOAL_THEN `!s. cexp(Cx(&2 * pi * s) * ii) = Cx(&1) ==> integer s`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[CEXP_EQ_1; IM_MUL_II; RE_CX] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `s:real = n` (fun th -> ASM_REWRITE_TAC[th]) THEN
    MP_TAC PI_POS THEN UNDISCH_TAC `&2 * pi * s = &2 * n * pi` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!p q v. v IN real_infinite_places k
             ==> FST(ring_mul (mixed_space_ring (k:A ring)) p q) v =
                 FST p v * FST q v) /\
    (!p q v. v IN complex_infinite_places k
             ==> SND(ring_mul (mixed_space_ring (k:A ring)) p q) v =
                 SND p v * SND q v)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
      REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_carrier(ring_of_integers k) SUBSET ring_carrier(k:A ring)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ring_of_integers; RING_CARRIER_SUBRING_GENERATED_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ideal_generated (ring_of_integers k) {d:A} SUBSET
    ring_carrier(ring_of_integers k)`
  ASSUME_TAC THENL
   [MESON_TAC[RING_IDEAL_IDEAL_GENERATED; ring_ideal]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `ideal_generated (ring_of_integers k) {d:A}`]
    MIXED_SPACE_TRACE_DUAL_IDEAL_LATTICE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`;
                   `ideal_generated (ring_of_integers k) {d:A}`]
      RING_IDEAL_IMP_FRACTIONAL_IDEAL) THEN
    ASM_SMT_TAC[IMAGE_I; RING_IDEAL_IDEAL_GENERATED; EXTENSION;
      IDEAL_GENERATED_INC; SING_SUBSET; IN_SING; RING_OF_INTEGERS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `t:mixed_space_point` o
             REWRITE_RULE[EXTENSION]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(y:A) IN ring_carrier k /\ y IN ring_carrier(ring_of_integers k)`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `infinite_adele_map k (y:A) IN ring_carrier(infinite_adele_ring k) /\
    mixed_space_map k (infinite_adele_map k y) IN
    ring_carrier(mixed_space_ring k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC(map (REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE])
     [RING_HOMOMORPHISM_INFINITE_ADELE_MAP; RING_HOMOMORPHISM_MIXED_SPACE_MAP]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `psi(infinite_adele_map k (y:A),
        ring_0(finite_adele_ring(ring_of_integers k))) = Cx(&1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`k:A ring`; `psi:adele->complex`; `adele_map k (y:A)`]
        ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_AC_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[adele_map; adele_ring; PROD_RING; IN_CROSS] THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    ASM_SMT_TAC[adele_map; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:A ring`;
    `ring_mul (mixed_space_ring k) t
       (mixed_space_map k (infinite_adele_map k (y:A)))`]
    MIXED_SPACE_ALGEBRA_TRACE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_MUL]; DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[SUM_EQ]);;

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_INF_TRIV = prove
 (`!(k:A ring) psi.
     number_field k /\ adelic_additive_character k psi /\
     (!z. z IN ring_carrier(infinite_adele_ring k)
          ==> psi(z,ring_0(finite_adele_ring(ring_of_integers k))) = Cx(&1))
     ==> !x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(REWRITE_RULE[adelic_additive_character]
      (CONJUNCT1(CONJUNCT2 th)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    (CONJUNCT2(SPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD))) THEN
  MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_FIN_CONT)
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ring_carrier(finite_adele_ring(ring_of_integers k))
        ==> psi(ring_0(infinite_adele_ring(k:A ring)),y) = Cx(&1)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`euclidean:complex topology`;
      `\y:finite_adele.
         (psi(ring_0(infinite_adele_ring(k:A ring)),y):complex)`;
      `\y:finite_adele. Cx(&1)`] (CONJUNCT2(MATCH_MP
       (ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
         FINITE_ADELE_MAP_DENSE_CONTINUOUS_EQ)
       (CONJ (ASSUME `dedekind_domain(ring_of_integers(k:A ring))`)
             (ASSUME `field_of_fractions (ring_of_integers k,k)
                        (I:A->A)`))))) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[HAUSDORFF_SPACE_EUCLIDEAN; CONTINUOUS_MAP_CONST;
                    TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
    X_GEN_TAC `a:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `infinite_adele_map k (a:A) IN ring_carrier(infinite_adele_ring k) /\
      finite_adele_map (ring_of_integers k,k) I a IN
      ring_carrier(finite_adele_ring(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `k:A ring`; `I:A->A`]
        RING_HOMOMORPHISM_FINITE_ADELE_MAP) THEN
      ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `psi:adele->complex`; `adele_map k (a:A)`]
        ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_AC_SPLIT) THEN
    ASM_SMT_TAC[adele_map; adele_ring; PROD_RING; IN_CROSS; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  X_GEN_TAC `x:adele` THEN
  DISCH_TAC THEN
  MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_AC_SPLIT) THEN
  ASM_SMT_TAC[adele_ring; PROD_RING; IN_CROSS; COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* A nontrivial adelic additive character of a number field is, on the       *)
(* infinite adeles, the standard character twisted by a nonzero element of   *)
(* the field.                                                                *)
(* ------------------------------------------------------------------------- *)

let ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD =
  prove
   (`!(k:A ring) psi.
        number_field k /\
        adelic_additive_character k psi /\
        ~(!x. x IN ring_carrier(adele_ring k) ==> psi x = Cx(&1))
        ==> ?a. a IN ring_carrier k /\ ~(a = ring_0 k) /\
                !x. x IN ring_carrier(infinite_adele_ring k)
                    ==> psi(ring_mul (infinite_adele_ring k)
                              (FST(adele_map k a)) x,
                            ring_0 (finite_adele_ring (ring_of_integers k))) =
                        cexp(Cx(&2 * pi) * ii *
                             Cx(sum (complex_embeddings k) (\g. Re(x g))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    SUBGOAL_THEN
     `(!p q v. v IN real_infinite_places k
               ==> FST(ring_mul (mixed_space_ring (k:A ring)) p q) v =
                   FST p v * FST q v) /\
      (!p q v. v IN complex_infinite_places k
               ==> SND(ring_mul (mixed_space_ring (k:A ring)) p q) v =
                   SND p v * SND q v) /\
      (!v. v IN real_infinite_places k
           ==> FST(ring_0 (mixed_space_ring (k:A ring))) v = &0) /\
      (!v. v IN complex_infinite_places k
           ==> SND(ring_0 (mixed_space_ring (k:A ring))) v = Cx(&0))`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; PRODUCT_RING;
        REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; RESTRICTION];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(!a. a IN ring_carrier k
           ==> infinite_adele_map k (a:A) IN
               ring_carrier(infinite_adele_ring k)) /\
      (!z. z IN ring_carrier(infinite_adele_ring k)
           ==> mixed_space_map k z IN ring_carrier(mixed_space_ring(k:A ring)))`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC_ALL RING_HOMOMORPHISM_INFINITE_ADELE_MAP) THEN
      MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP) THEN
      ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_INF_CHAR)
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:mixed_space_point` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(t = ring_0(mixed_space_ring(k:A ring)))` ASSUME_TAC THENL
     [ASM_SMT_TAC[ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_INF_TRIV;
       SUM_EQ_0; COMPLEX_MUL_LZERO; RE_CX; CEXP_0];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_FIN_TRIV)
      THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:A` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_T_IN_K) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(a1:A = ring_0 k)` ASSUME_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
       RING_HOMOMORPHISM_MIXED_SPACE_MAP];
      ALL_TAC] THEN
    EXISTS_TAC `ring_inv k (a1:A)` THEN
    SUBGOAL_THEN `ring_inv k (a1:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_SIMP_TAC[FIELD_INV_EQ_0]; ALL_TAC] THEN
    X_GEN_TAC `x:(A->complex)->complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[adele_map; RING_MUL] THEN
    SUBGOAL_THEN
     `!s1 s2. s1 = s2
              ==> cexp(Cx(&2 * pi * s1) * ii) = cexp(Cx(&2 * pi) * ii * Cx s2)`
    MATCH_MP_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CX_MUL] THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SIMP_TAC[ADELIC_ADDITIVE_CHARACTER_INFINITE_STANDARD_MSI_TR_SUM] THEN
    SUBGOAL_THEN
     `mixed_space_map k (x:(A->complex)->complex) =
      ring_mul (mixed_space_ring k)
        (mixed_space_map k (infinite_adele_map k (a1:A)))
        (mixed_space_map k
          (ring_mul (infinite_adele_ring k)
             (infinite_adele_map k (ring_inv k a1)) x))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_MIXED_SPACE_MAP;
       RING_MUL_ASSOC; RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
       FIELD_MUL_RINV; RING_MUL_LID; RING_HOMOMORPHISM_1];
      ALL_TAC] THEN
    BINOP_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]);;
