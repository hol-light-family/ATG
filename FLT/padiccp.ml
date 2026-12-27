(* ========================================================================= *)
(* The completion of an algebraically closed nonarchimedean field: for an    *)
(* algebraically closed field l with a nonarchimedean absolute value g       *)
(* (an algebraic closure of Q_p, with completion C_p), the completion        *)
(* abv_completion(l,g) is algebraically closed.                              *)
(*                                                                           *)
(* Proof: monic polynomials over the completion lift to Cauchy families of   *)
(* monic polynomials over l; successive nearest roots form a Cauchy          *)
(* sequence of roots (ABV_CAUCHY_MONIC_ROOTS), whose class is a root         *)
(* (ABV_COMPLETION_ALGEBRAICALLY_CLOSED).                                    *)
(*                                                                           *)
(* No new definitions, overloads or infix. Numeral priority: num, pinned     *)
(* after the needs; real at the end; the interface is restored at the end.   *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 12 theorems of this file are kept.   *)

let padiccp_saved_interface = !the_interface;;

needs "Library/products.ml";;
needs "Library/wo.ml";;
needs "Library/card.ml";;
needs "Library/floor.ml";;
needs "Multivariate/misc.ml";;
needs "Library/iter.ml";;
needs "Multivariate/metric.ml";;
needs "Library/binomial.ml";;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/algmisc.ml";;
needs "Library/matroids.ml";;
needs "Library/permutations.ml";;
needs "Library/ring_det.ml";;
needs "Library/fieldtheory.ml";;
needs "ANT/integral.ml";;
needs "ANT/ideal_arith.ml";;
needs "ANT/dedekind.ml";;
needs "ANT/dedekind_struct.ml";;
needs "ANT/dedekind_local.ml";;
needs "ANT/dedekind_valuation.ml";;
needs "ANT/ideal_norm.ml";;
needs "ANT/valuation_ring.ml";;
needs "ANT/dedekind_absolute.ml";;
needs "Library/frag.ml";;
needs "Library/grouptheory.ml";;
needs "Library/ring_groups.ml";;
needs "Library/symmetric_group.ml";;
needs "Library/isum.ml";;
needs "ANT/zlattice.ml";;
needs "ANT/numfield.ml";;
needs "ANT/ring_of_integers.ml";;
needs "ANT/norm_index.ml";;
needs "ANT/discriminant.ml";;
needs "ANT/trace_form.ml";;
needs "ANT/prime_split.ml";;
needs "ANT/classgroup.ml";;
needs "ANT/relative_split.ml";;
needs "ANT/relative_degree.ml";;
needs "ANT/nf_valuation.ml";;
needs "ANT/integrality.ml";;
needs "ANT/dedekind_kummer.ml";;
needs "Multivariate/homology.ml";;
needs "Multivariate/vectors.ml";;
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
needs "Library/galois.ml";;
needs "Library/finite_fields.ml";;
needs "Library/integer.ml";;
needs "Library/multiplicative.ml";;
needs "Library/primitive.ml";;
needs "ANT/cyclotomic_poly.ml";;
needs "ANT/power_basis.ml";;
needs "ANT/cyclotomic_field.ml";;
needs "ANT/decomposition.ml";;
needs "ANT/finite_field_trace.ml";;
needs "ANT/ramification.ml";;
needs "ANT/splitting_types.ml";;
needs "ANT/nf_decomposition.ml";;
needs "ANT/valuation_residue.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "Multivariate/infinite_galois.ml";;
needs "Library/modmul_group.ml";;
needs "Library/cyclotomic.ml";;
needs "ANT/cyclotomic_galois.ml";;
needs "ANT/cyclotomic_frobenius.ml";;
needs "ANT/cyclotomic_character.ml";;
needs "ANT/cyclotomic_integers.ml";;
needs "FLT/abvcompletioncomplete.ml";;
needs "FLT/localfield_absval.ml";;
needs "FLT/localfield_l2g.ml";;

prioritize_num();;

let ABV_CAUCHY_MONIC_ROOTS_MONIC_SPLITS_EVAL = prove
 (`!(k:A ring) p.
        algebraically_closed_field k /\
        p IN ring_carrier(poly_ring k (:1)) /\ monic k p
        ==> ?a. (!i. 1 <= i /\ i <= poly_deg k p ==> a i IN ring_carrier k) /\
                !y. y IN ring_carrier k
                    ==> poly_eval k p y =
                        ring_product k (1..poly_deg k p)
                          (\i. ring_sub k y (a i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_MONIC_SPLITS) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
  ASM_SIMP_TAC[POLY_EVAL_RING_PRODUCT; FINITE_NUMSEG; IN_NUMSEG;
               POLY_X_MINUS_A_IN_CARRIER] THEN
  MATCH_MP_TAC RING_PRODUCT_EQ THEN
  ASM_SIMP_TAC[IN_NUMSEG; POLY_EVAL_SUB; RING_POLYNOMIAL_VAR;
               RING_POLYNOMIAL_CONST; POLY_EVAL_VAR; POLY_EVAL_CONST]);;

let ABV_CAUCHY_MONIC_ROOTS_MONIC_EVAL_SPLIT = prove
 (`!(k:A ring) p y.
        p IN ring_carrier(poly_ring k (:1)) /\ monic k p /\
        ~(poly_deg k p = 0) /\ y IN ring_carrier k
        ==> poly_eval k p y =
            ring_add k (ring_pow k y (poly_deg k p))
              (ring_sum k (0..poly_deg k p - 1)
                 (\d. ring_mul k (coeff d p) (ring_pow k y d)))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `n = poly_deg k (p:(1->num)->A)` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`; `y:A`; `n:num`]
    POLY_EVAL_COEFF) THEN
  ASM_REWRITE_TAC[RING_POLYNOMIAL; LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `coeff n (p:(1->num)->A) = ring_1 k` ASSUME_TAC THENL
   [ASM_MESON_TAC[monic]; ALL_TAC] THEN
  SUBGOAL_THEN `?m. n = SUC m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `n - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[SUC_SUB1; RING_SUM_CLAUSES_NUMSEG; LE_0] THEN
  ASM_SIMP_TAC[RING_MUL; RING_POW; RING_1; RING_MUL_LID] THEN
  MATCH_MP_TAC RING_ADD_SYM THEN ASM_SIMP_TAC[RING_SUM; RING_POW]);;

let ABV_CAUCHY_MONIC_ROOTS_NEAREST_FACTOR = prove
 (`!n (d:num->real).
        ~(n = 0) /\ (!i. 1 <= i /\ i <= n ==> &0 <= d i)
        ==> ?j. 1 <= j /\ j <= n /\ d j pow n <= product (1..n) d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (d:num->real) (1..n)` INF_FINITE) THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; IMAGE_EQ_EMPTY; NUMSEG_EMPTY;
           FORALL_IN_IMAGE; IN_NUMSEG] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_NUMSEG] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM PRODUCT_CONST_NUMSEG_1] THEN
  MATCH_MP_TAC PRODUCT_LE_NUMSEG THEN ASM_MESON_TAC[]);;

let ABV_CAUCHY_MONIC_ROOTS_ABV_NEAREST_ROOT = prove
 (`!(k:A ring) f p y.
        algebraically_closed_field k /\ absolute_value k f /\
        p IN ring_carrier(poly_ring k (:1)) /\ monic k p /\
        ~(poly_deg k p = 0) /\ y IN ring_carrier k
        ==> ?z. z IN ring_carrier k /\ poly_eval k p z = ring_0 k /\
                f(ring_sub k y z) pow (poly_deg k p) <= f(poly_eval k p y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`]
         ABV_CAUCHY_MONIC_ROOTS_MONIC_SPLITS_EVAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`poly_deg k (p:(1->num)->A)`;
                 `\i. (f:A->real)(ring_sub k y ((a:num->A) i))`]
    ABV_CAUCHY_MONIC_ROOTS_NEAREST_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SMT_TAC[absolute_value; RING_SUB];
    REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(a:num->A) j` THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_PRODUCT_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
                 FINITE_NUMSEG; IN_NUMSEG] THEN
    EXISTS_TAC `j:num` THEN ASM_SIMP_TAC[RING_SUB_REFL];
    ASM_SIMP_TAC[ABSOLUTE_VALUE_RING_PRODUCT; FIELD_NONTRIVIAL;
                 FINITE_NUMSEG; IN_NUMSEG; RING_SUB]]);;

let ABV_CAUCHY_MONIC_ROOTS_ABV_MONIC_ROOT_BOUND = prove
 (`!(k:A ring) f p (B:real) y.
        field k /\ nonarchimedean_absolute_value k f /\
        p IN ring_carrier(poly_ring k (:1)) /\ monic k p /\
        ~(poly_deg k p = 0) /\ &1 <= B /\
        (!d. d < poly_deg k p ==> f(coeff d p) <= B) /\
        y IN ring_carrier k /\ poly_eval k p y = ring_0 k
        ==> f y <= B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  SUBGOAL_THEN `!d. coeff d (p:(1->num)->A) IN ring_carrier k` ASSUME_TAC
  THENL [ASM_MESON_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 < (f:A->real) y /\ &0 < f y` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `p:(1->num)->A`; `y:A`]
         ABV_CAUCHY_MONIC_ROOTS_MONIC_EVAL_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `n = poly_deg k (p:(1->num)->A)` THEN
  DISCH_THEN(MP_TAC o AP_TERM `f:A->real`) THEN
  W(MP_TAC o PART_MATCH (lhand o rand)
    NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_STRICT o rand o lhand o snd) THEN
  ASM_SIMP_TAC[RING_POW; RING_SUM; ABSOLUTE_VALUE_POW; ABSOLUTE_VALUE_0;
               FIELD_NONTRIVIAL] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LT THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; RING_MUL; RING_POW; REAL_POW_LT;
                 ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_POW; FIELD_NONTRIVIAL] THEN
    X_GEN_TAC `d:num` THEN STRIP_TAC THEN
    TRANS_TAC REAL_LTE_TRANS `(f:A->real) y pow (SUC d)` THEN CONJ_TAC THENL
     [REWRITE_TAC[real_pow] THEN MATCH_MP_TAC REAL_LT_RMUL THEN
      ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_MONO THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]];
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_IMP_NE]]);;

let ABV_CAUCHY_MONIC_ROOTS_ABV_MONIC_EVAL_DIFF = prove
 (`!(k:A ring) f p p' (n:num) (B:real) (e:real) y.
        nonarchimedean_absolute_value k f /\
        p IN ring_carrier(poly_ring k (:1)) /\ monic k p /\
        p' IN ring_carrier(poly_ring k (:1)) /\ monic k p' /\
        poly_deg k p = n /\ poly_deg k p' = n /\
        &1 <= B /\ &0 <= e /\ y IN ring_carrier k /\ f y <= B /\
        (!d. d < n ==> f(ring_sub k (coeff d p) (coeff d p')) <= e)
        ==> f(ring_sub k (poly_eval k p y) (poly_eval k p' y)) <=
            e * B pow n`,
  REWRITE_TAC[GSYM RING_POLYNOMIAL] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  SUBGOAL_THEN `&0 <= B /\ &0 <= e * B pow n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_ARITH `&1 <= B ==> &0 <= B`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM POLY_EVAL_SUB] THEN
  MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_POLY_EVAL_LE_GAUSS THEN
  EXISTS_TAC `B:real` THEN
  ASM_SIMP_TAC[GSYM RING_POLYNOMIAL; RING_POLYNOMIAL_SUB; COEFF_POLY_SUB] THEN
  X_GEN_TAC `d:num` THEN ASM_CASES_TAC `d:num < n` THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_MONO; LT_IMP_LE] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_POS; RING_SUB; COEFF_IN_CARRIER_ALT];
    SUBGOAL_THEN `coeff d (p:(1->num)->A) = coeff d (p':(1->num)->A)`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[monic; COEFF_ABOVE_DEG];
      ASM_SIMP_TAC[RING_SUB_REFL; COEFF_IN_CARRIER_ALT; ABSOLUTE_VALUE_0;
                   REAL_MUL_LZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* For a nonarchimedean absolute value a sequence is Cauchy as soon as the   *)
(* differences of consecutive members tend to zero.                          *)
(* ------------------------------------------------------------------------- *)

let ABV_CAUCHY_NONARCHIMEDEAN_SUC = prove
 (`!(k:A ring) f b.
        nonarchimedean_absolute_value k f /\ (!m. b m IN ring_carrier k) /\
        (!e. &0 < e
             ==> ?N. !m. N <= m ==> f(ring_sub k (b m) (b(SUC m))) < e)
        ==> b IN abv_cauchy k f`,
  REWRITE_TAC[abv_cauchy; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!d m. N <= m ==> (f:A->real)(ring_sub k (b m) (b(m + SUC d))) < e`
  (LABEL_TAC "chain") THENL
   [INDUCT_TAC THEN X_GEN_TAC `m:num` THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `ring_sub k ((b:num->A) m) (b(m + SUC(SUC d))) =
      ring_add k (ring_sub k (b m) (b(m + SUC d)))
                 (ring_sub k (b(m + SUC d)) (b(SUC(m + SUC d))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES] THEN
      W(fun (_,w) -> MATCH_MP_TAC(RING_RULE w)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      NONARCHIMEDEAN_ABSOLUTE_VALUE_ADD_LE o lhand o snd) THEN
    ASM_SIMP_TAC[RING_SUB] THEN MATCH_MP_TAC(REAL_ARITH
     `a < e /\ c < e ==> x <= max a c ==> x < e`) THEN
    ASM_SIMP_TAC[ARITH_RULE `N <= m ==> N <= m + SUC d`];
    ALL_TAC] THEN
  MATCH_MP_TAC WLOG_LT THEN
  ASM_SIMP_TAC[RING_SUB_REFL; ABSOLUTE_VALUE_0] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ABSOLUTE_VALUE_SUB]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  REMOVE_THEN "chain" (MP_TAC o SPECL [`n - m - 1`; `m:num`]) THEN
  ASM_SIMP_TAC[ARITH_RULE `m < n ==> m + SUC(n - m - 1) = n`]);;

(* ------------------------------------------------------------------------- *)
(* Monic polynomials of fixed degree with Cauchy coefficients over an        *)
(* algebraically closed nonarchimedean field have a Cauchy root sequence.    *)
(* The lemmas above: the splitting of a monic polynomial                     *)
(* (ALGEBRAICALLY_CLOSED_FIELD_MONIC_SPLITS of Library/fieldtheory.ml) in    *)
(* terms of values, the nearest root, the bound for the roots and for the    *)
(* difference of the values of two monic polynomials.                        *)
(* ------------------------------------------------------------------------- *)

let ABV_CAUCHY_MONIC_ROOTS =
  prove
 (`!(k:A ring) f n (q:num->(1->num)->A).
        algebraically_closed_field k /\ nonarchimedean_absolute_value k f /\
        ~(n = 0) /\
        (!m. q m IN ring_carrier(poly_ring k (:1)) /\ monic k (q m) /\
             poly_deg k (q m) = n) /\
        (!d. (\m. coeff d (q m)) IN abv_cauchy k f)
        ==> ?b. b IN abv_cauchy k f /\
                !m. poly_eval k (q m) (b m) = ring_0 k`,
  (REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "cau") THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  SUBGOAL_THEN `!m d. coeff d ((q:num->(1->num)->A) m) IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?B. &1 <= B /\
        !m (d:num). d <= n ==> (f:A->real)(coeff d ((q:num->(1->num)->A) m))
               <= B`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!d. ?C. &0 < C /\
              !m. (f:A->real)(coeff d ((q:num->(1->num)->A) m)) <= C`
    MP_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`k:A ring`; `f:A->real`;
                     `\m. coeff d ((q:num->(1->num)->A) m)`]
        ABV_CAUCHY_BOUNDED) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:num->real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `&1 + sum(0..n) C` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_LE_ADDR] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
      ASM_MESON_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(C:num->real) d` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `(x:real) <= s ==> x <= &1 + s`) THEN
    MP_TAC(ISPECL [`C:num->real`; `sum(0..n) C`; `0..n`] SUM_POS_BOUND) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; REAL_LE_REFL;
                 REAL_LT_IMP_LE];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!m y. y IN ring_carrier k /\
          poly_eval k ((q:num->(1->num)->A) m) y = ring_0 k
          ==> (f:A->real) y <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC
    ABV_CAUCHY_MONIC_ROOTS_ABV_MONIC_ROOT_BOUND THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `(q:num->(1->num)->A) m`] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m y. y IN ring_carrier k
          ==> ?z. z IN ring_carrier k /\
                  poly_eval k ((q:num->(1->num)->A) m) z = ring_0 k /\
                  (f:A->real)(ring_sub k y z) pow n <=
                  f(poly_eval k (q m) y)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `(q:num->(1->num)->A) m`;
                   `y:A`] ABV_CAUCHY_MONIC_ROOTS_ABV_NEAREST_ROOT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(prove_recursive_functions_exist num_RECURSION
   `(b:num->A) 0 =
      (@z. z IN ring_carrier k /\
           poly_eval k ((q:num->(1->num)->A) 0) z = ring_0 k) /\
    (!m. b(SUC m) =
      (@z. z IN ring_carrier k /\
           poly_eval k ((q:num->(1->num)->A) (SUC m)) z = ring_0 k /\
           (f:A->real)(ring_sub k (b m) z) pow n <=
           f(poly_eval k (q(SUC m)) (b m))))`) THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!m. (b:num->A) m IN ring_carrier k
        ==> b(SUC m) IN ring_carrier k /\
            poly_eval k ((q:num->(1->num)->A) (SUC m)) (b(SUC m)) =
            ring_0 k /\
            (f:A->real)(ring_sub k (b m) (b(SUC m))) pow n <=
            f(poly_eval k (q(SUC m)) (b m))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC SELECT_CONV THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. (b:num->A) m IN ring_carrier k /\
        poly_eval k ((q:num->(1->num)->A) m) (b m) = ring_0 k`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
      ASM_MESON_TAC[RING_0];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `b:num->A` THEN ASM_REWRITE_TAC[]) THEN
  (MATCH_MP_TAC ABV_CAUCHY_NONARCHIMEDEAN_SUC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (B:real) pow n /\ &0 < (e:real) pow n` STRIP_ASSUME_TAC
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `eps = e pow n / (&2 * (B:real) pow n)` THEN
  SUBGOAL_THEN `&0 < eps /\ eps * (B:real) pow n < e pow n`
  (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eb")) THENL
   [EXPAND_TAC "eps" THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_ARITH `&0 < &2`;
      REAL_FIELD `&0 < (b:real) ==> x / (&2 * b) * b = x / &2`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?N. !d m m'. N d <= m /\ N d <= m'
                 ==> (f:A->real)(ring_sub k (coeff d ((q:num->(1->num)->A) m))
                                           (coeff d (q m'))) < eps`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM] THEN X_GEN_TAC `d:num` THEN
    USE_THEN "cau" (MP_TAC o SPEC `d:num`) THEN
    REWRITE_TAC[abv_cauchy; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `eps:real` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (N:num->num) (0..n)` num_FINITE) THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE; IN_NUMSEG; LE_0] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN EXISTS_TAC `M:num`) THEN
  (X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC REAL_POW_LT2_REV THEN EXISTS_TAC `n:num` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC
   `(f:A->real)(poly_eval k ((q:num->(1->num)->A) (SUC m)) (b m))` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_eval k ((q:num->(1->num)->A) (SUC m)) ((b:num->A) m) =
    ring_sub k (poly_eval k (q(SUC m)) (b m)) (poly_eval k (q m) (b m))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RING_SUB_RZERO; POLY_EVAL]; ALL_TAC] THEN
  USE_THEN "eb" (MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `y < z ==> x <= y ==> x:real < z`)) THEN
  MATCH_MP_TAC ABV_CAUCHY_MONIC_ROOTS_ABV_MONIC_EVAL_DIFF THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  TRY(CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `(N:num->num) i <= M` MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_ARITH_TAC]));;

(* ------------------------------------------------------------------------- *)
(* The completion of an algebraically closed nonarchimedean field is         *)
(* algebraically closed.                                                     *)
(* ------------------------------------------------------------------------- *)

let ABV_COMPLETION_ALGEBRAICALLY_CLOSED = prove
 (`!(k:A ring) f.
        algebraically_closed_field k /\ nonarchimedean_absolute_value k f
        ==> algebraically_closed_field (abv_completion(k,f))`,
  (REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  MP_TAC(SPEC_ALL ABV_COMPLETION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[algebraically_closed_field] THEN
  X_GEN_TAC `p:(1->num)->(num->A)->bool` THEN STRIP_TAC THEN
  ABBREV_TAC `K = abv_completion(k:A ring,f)` THEN
  ABBREV_TAC `c = coeff (poly_deg K p) (p:(1->num)->(num->A)->bool)` THEN
  SUBGOAL_THEN `(c:(num->A)->bool) IN ring_carrier (K:((num->A)->bool)ring) /\
                ~(c = ring_0 K)` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[COEFF_IN_CARRIER_ALT; RING_POLYNOMIAL; POLY_TOP_EQ_0;
     POLY_DEG_0];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `q0 = poly_mul K (poly_const K (ring_inv K c))
                    (p:(1->num)->(num->A)->bool)` THEN
  SUBGOAL_THEN
   `q0 IN ring_carrier(poly_ring K (:1)) /\ monic K q0 /\
    poly_deg K q0 = poly_deg K (p:(1->num)->(num->A)->bool) /\
    !x. x IN ring_carrier K /\ poly_eval K q0 x = ring_0 K
        ==> poly_eval K p x = ring_0 K`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FIELD_UNIT; RING_UNIT_INV; RING_POLYNOMIAL; RING_POLYNOMIAL_MUL;
     RING_POLYNOMIAL_CONST; MONIC_CMUL; FIELD_IMP_INTEGRAL_DOMAIN;
     POLY_DEG_CMUL; POLY_EVAL_MUL; POLY_EVAL_CONST; INTEGRAL_DOMAIN_MUL_EQ_0;
     POLY_EVAL];
    ALL_TAC]) THEN
  (ABBREV_TAC
   `R = subring_generated (product_ring (:num) (\i. k))
                          (abv_cauchy (k:A ring) f)` THEN
  ABBREV_TAC `J = abv_null (k:A ring) f` THEN
  SUBGOAL_THEN `ring_ideal R (J:(num->A)->bool)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["R"; "J"] THEN ASM_SIMP_TAC[ABV_NULL_IDEAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `quotient_ring R (J:(num->A)->bool) = K` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["K"; "R"; "J"] THEN REWRITE_TAC[abv_completion];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_carrier R = abv_cauchy (k:A ring) f` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING;
                                     ABV_CAUCHY_SUBRING];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_EPIMORPHISM_RING_COSET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~trivial_ring (K:((num->A)->bool)ring) /\
                ~trivial_ring (k:A ring)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TRIVIAL_RING_10; FIELD_NONTRIVIAL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:(num->A) ring`; `K:((num->A)->bool)ring`;
                 `ring_coset R (J:(num->A)->bool)`;
                 `q0:(1->num)->(num->A)->bool`] MONIC_EPIMORPHIC_PREIMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:(1->num)->num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!m. ring_homomorphism(R,k) (\x:num->A. x m)` ASSUME_TAC
  THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_FROM_SUBRING_GENERATED;
     RING_HOMOMORPHISM_PRODUCT_PROJECTION];
    ALL_TAC] THEN
  SUBGOAL_THEN `!mon. (Q:(1->num)->num->A) mon IN abv_cauchy k f`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(Q:(1->num)->num->A) IN ring_carrier(poly_ring R (:1))` THEN
    ASM_REWRITE_TAC[POLY_RING; ring_polynomial; ring_powerseries;
                    IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC]) THEN
  (MP_TAC(ISPECL [`k:A ring`; `f:A->real`;
    `poly_deg K (p:(1->num)->(num->A)->bool)`;
    `\m. (\x:num->A. x m) o (Q:(1->num)->num->A)`] ABV_CAUCHY_MONIC_ROOTS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[MONIC_HOMOMORPHIC_IMAGE; RING_POLYNOMIAL;
       RING_POLYNOMIAL_COMPOSE];
      X_GEN_TAC `d:num` THEN REWRITE_TAC[coeff; o_THM; ETA_AX] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `bs:num->A` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `ring_coset R (J:(num->A)->bool) bs` THEN
  SUBGOAL_THEN `(bs:num->A) IN ring_carrier R` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism(R,K) (ring_coset R (J:(num->A)->bool))`
  ASSUME_TAC THENL [ASM_SMT_TAC[ring_epimorphism]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  UNDISCH_TAC
   `ring_coset R (J:(num->A)->bool) o (Q:(1->num)->num->A) = q0` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM POLY_EVAL_HOMOMORPHIC_IMAGE] THEN
  SUBGOAL_THEN `poly_eval R (Q:(1->num)->num->A) bs = ring_0 R`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
    MP_TAC(ISPECL [`R:(num->A) ring`; `k:A ring`; `bs:num->A`;
                   `\x:num->A. x m`; `Q:(1->num)->num->A`]
      POLY_EVAL_HOMOMORPHIC_IMAGE) THEN
    ASM_SMT_TAC[SUBRING_GENERATED; PRODUCT_RING; RESTRICTION_UNIV];
    ASM_SMT_TAC[RING_HOMOMORPHISM_0]]));;

prioritize_real();;

the_interface := padiccp_saved_interface;;
