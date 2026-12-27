(* ========================================================================= *)
(* abvcompletion.ml: the completion of a field k with respect to an          *)
(* absolute value f: Cauchy sequences modulo null sequences, as the quotient *)
(* of the subring of Cauchy sequences of the product ring (:num) -> k by the *)
(* maximal ideal of null sequences. It is a field with the absolute value    *)
(* lim f(x n), the constant sequences embed k isometrically, and it is       *)
(* nonarchimedean when f is.                                                 *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)
type_invention_error := false;;
needs "Multivariate/metric.ml";;
needs "Library/ringtheory.ml";;
needs "ANT/dedekind_absolute.ml";;
type_invention_error := true;;

let abvcompletion_saved_interface = !the_interface;;

prioritize_real();;

(* Definitions.                                                              *)

let abv_cauchy = new_definition
 `abv_cauchy (k:A ring) (f:A->real) =
        {x:num->A | (!n. x n IN ring_carrier k) /\
                    !e. &0 < e
                        ==> ?N. !m n. N <= m /\ N <= n
                                      ==> f(ring_sub k (x m) (x n)) < e}`;;

let abv_null = new_definition
 `abv_null (k:A ring) (f:A->real) =
        {x:num->A | (!n. x n IN ring_carrier k) /\
                    !e. &0 < e ==> ?N. !n. N <= n ==> f(x n) < e}`;;

let abv_completion = new_definition
 `abv_completion (k:A ring,f:A->real) =
        quotient_ring
         (subring_generated (product_ring (:num) (\i. k)) (abv_cauchy k f))
         (abv_null k f)`;;

let abv_completion_coe = new_definition
 `abv_completion_coe (k:A ring,f:A->real) (a:A) =
        ring_coset
         (subring_generated (product_ring (:num) (\i. k)) (abv_cauchy k f))
         (abv_null k f) (\n:num. a)`;;

let abv_completion_norm = new_definition
 `abv_completion_norm (k:A ring,f:A->real) (s:(num->A)->bool) =
        reallim sequentially (\n. f((@x. x IN s) n))`;;

(* A Cauchy sequence is bounded.                                             *)
let ABV_CAUCHY_BOUNDED = prove
 (`!(k:A ring) (f:A->real) x.
        absolute_value k f /\ x IN abv_cauchy k f
        ==> ?B. &0 < B /\ !n. f(x n) <= B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abv_cauchy; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o SPEC `&1:real`))) THEN
  REWRITE_TAC[REAL_LT_01; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\i:num. (f:A->real)(x i)`; `0..N`]
    UPPER_BOUND_FINITE_SET_REAL) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `a:real` THEN DISCH_TAC THEN
  EXISTS_TAC `abs a + &1 + (f:A->real)(x(N:num))` THEN
  ASM_SMT_TAC[absolute_value; ABSOLUTE_VALUE_ABS_SUB_LE]);;

(* Cauchy sequences are closed under termwise products.                      *)
let ABV_CAUCHY_MUL = prove
 (`!(k:A ring) (f:A->real) x y.
        absolute_value k f /\ x IN abv_cauchy k f /\ y IN abv_cauchy k f
        ==> (\n. ring_mul k (x n) (y n)) IN abv_cauchy k f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `y:num->A`] ABV_CAUCHY_BOUNDED) THEN
  MP_TAC(SPEC_ALL ABV_CAUCHY_BOUNDED) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `Bx:real` THEN STRIP_TAC THEN
  X_GEN_TAC `By:real` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[abv_cauchy; IN_ELIM_THM]) THEN
  ASM_SIMP_TAC[abv_cauchy; IN_ELIM_THM; RING_MUL] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (e:real) / (Bx + By)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `e / (Bx + By)`)) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `e / (Bx + By)`)) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `N1:num` THEN DISCH_TAC THEN X_GEN_TAC `N2:num` THEN DISCH_TAC THEN
  EXISTS_TAC `MAX (N1:num) N2` THEN REWRITE_TAC[ARITH_RULE
   `MAX a b <= m <=> a <= m /\ b <= m`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `n:num`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `n:num`]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[RING_RULE
   `ring_sub k (ring_mul k a b) (ring_mul k c d):A =
    ring_add k (ring_mul k a (ring_sub k b d))
               (ring_mul k (ring_sub k a c) d)`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  TRANS_TAC REAL_LET_TRANS `(f:A->real)(x(m:num)) * f(ring_sub k (y m)
    (y(n:num))) + f(ring_sub k (x m) (x n)) * f(y n)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; RING_SUB];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(f:A->real)(x(m:num)) * f(ring_sub k (y m) (y(n:num))) <=
    Bx * (e / (Bx + By)) /\
    f(ring_sub k (x m) (x n)) * f(y n) < (e / (Bx + By)) * By`
  MP_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_MUL2; RING_SUB; REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `(f:A->real)(ring_sub k (x(m:num)) (x(n:num))) * By` THEN
      ASM_SMT_TAC[REAL_LE_LMUL; RING_SUB; REAL_LT_RMUL]];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_DIV_RMUL]);;

(* The Cauchy sequences form a subring of the product ring.                  *)
let ABV_CAUCHY_SUBRING = prove
 (`!(k:A ring) (f:A->real).
        absolute_value k f
        ==> abv_cauchy k f subring_of product_ring (:num) (\i. k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  REWRITE_TAC[subring_of; PRODUCT_RING; RESTRICTION_UNIV; SUBSET;
              IN_CARTESIAN_PRODUCT; IN_UNIV; EXTENSIONAL_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[abv_cauchy; IN_ELIM_THM];
    ASM_SIMP_TAC[abv_cauchy; IN_ELIM_THM; RING_0; RING_SUB_REFL;
      ABSOLUTE_VALUE_0] THEN MESON_TAC[];
    ASM_SIMP_TAC[abv_cauchy; IN_ELIM_THM; RING_1; RING_SUB_REFL;
      ABSOLUTE_VALUE_0] THEN MESON_TAC[];
    X_GEN_TAC `x:num->A` THEN REWRITE_TAC[abv_cauchy; IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG; ABSOLUTE_VALUE_NEG; RING_SUB;
      RING_RULE `ring_sub k (ring_neg k a) (ring_neg k b):A =
                 ring_neg k (ring_sub k a b)`];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[abv_cauchy; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD; RING_RULE
     `ring_sub k (ring_add k a b) (ring_add k c d):A =
      ring_add k (ring_sub k a c) (ring_sub k b d)`] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
    ASM_SMT_TAC[RING_SUB];
    ASM_SMT_TAC[ABV_CAUCHY_MUL]]);;

(* The null sequences form an ideal of the Cauchy sequences.                 *)
let ABV_NULL_IDEAL = prove
 (`!(k:A ring) (f:A->real).
        absolute_value k f
        ==> ring_ideal
             (subring_generated (product_ring (:num) (\i. k)) (abv_cauchy k f))
             (abv_null k f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABV_CAUCHY_SUBRING) THEN
  ASM_SIMP_TAC([ring_ideal; CARRIER_SUBRING_GENERATED_SUBRING;
                PRODUCT_RING; RESTRICTION_UNIV] @
               tl(CONJUNCTS SUBRING_GENERATED)) THEN
  REWRITE_TAC[SUBSET; abv_null; abv_cauchy; IN_ELIM_THM] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN MATCH_MP_TAC MONO_EXISTS THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_SUB_LE];
    REWRITE_TAC[RING_0];
    ASM_SIMP_TAC[ABSOLUTE_VALUE_0] THEN MESON_TAC[];
    X_GEN_TAC `x:num->A` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_NEG; ABSOLUTE_VALUE_NEG];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_ADD] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
    ASM_SMT_TAC[];
    MAP_EVERY X_GEN_TAC [`c:num->A`; `x:num->A`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    MP_TAC(ISPECL [`k:A ring`; `f:A->real`; `c:num->A`]
      ABV_CAUCHY_BOUNDED) THEN
    ASM_REWRITE_TAC[abv_cauchy; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC `B:real` THEN STRIP_TAC THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(e:real) / B`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    TRANS_TAC REAL_LET_TRANS `B * (f:A->real)(x(n:num))` THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_DIV_LMUL; REAL_LT_LMUL]]);;

(* A Cauchy sequence that is not null is eventually bounded below.           *)
let ABV_CAUCHY_NOT_NULL_LOWER_BOUND = prove
 (`!(k:A ring) (f:A->real) x.
        absolute_value k f /\ x IN abv_cauchy k f /\ ~(x IN abv_null k f)
        ==> ?c (N:num). &0 < c /\ !n. N <= n ==> c <= f(x n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abv_cauchy; abv_null; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
  ASM_REWRITE_TAC[NOT_IMP; NOT_EXISTS_THM; NOT_FORALL_THM; REAL_NOT_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nn"))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MAP_EVERY EXISTS_TAC [`e / &2`; `N:num`] THEN
  REMOVE_THEN "nn" (MP_TAC o SPEC `N:num`) THEN
  ASM_SMT_TAC[ABSOLUTE_VALUE_ABS_SUB_LE]);;

(* Termwise inverse of a non-null Cauchy sequence.                           *)
let ABV_CAUCHY_INV = prove
 (`!(k:A ring) (f:A->real) x.
        field k /\ absolute_value k f /\
        x IN abv_cauchy k f /\ ~(x IN abv_null k f)
        ==> (\n. ring_inv k (x n)) IN abv_cauchy k f /\
            (\n. ring_sub k (ring_mul k (x n) (ring_inv k (x n))) (ring_1 k))
            IN abv_null k f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ABV_CAUCHY_NOT_NULL_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lb")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  UNDISCH_TAC `(x:num->A) IN abv_cauchy k f` THEN
  REWRITE_TAC[abv_cauchy; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cy")) THEN
  SUBGOAL_THEN `!n:num. N <= n ==> ~((x:num->A) n = ring_0 k)`
  (LABEL_TAC "nz") THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_INV] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    USE_THEN "cy" (MP_TAC o SPEC `e * c * c:real`) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_MUL]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN EXISTS_TAC `MAX (M:num) N` THEN
    REWRITE_TAC[ARITH_RULE `MAX a b <= m <=> a <= m /\ b <= m`] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `m:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(f:A->real)(ring_sub k (ring_inv k (x(m:num))) (ring_inv k (x(n:num)))) *
      (f(x m) * f(x n)) = f(ring_sub k (x n) (x m))`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ring_sub k ((x:num->A) n) (x(m:num)) =
        ring_mul k (ring_mul k (ring_sub k (ring_inv k (x m))
                                           (ring_inv k (x n))) (x m)) (x n)`
      SUBST1_TAC THENL
       [CONV_TAC SYM_CONV THEN MATCH_MP_TAC(RING_RULE
         `a IN ring_carrier k /\ b IN ring_carrier k /\
          ia IN ring_carrier k /\ ib IN ring_carrier k /\
          ring_mul k a ia = ring_1 k /\ ring_mul k b ib = ring_1 k
          ==> ring_mul k (ring_mul k (ring_sub k ia ib) a) b =
              ring_sub k b (a:A)`) THEN
        ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV];
        ASM_SMT_TAC[RING_SUB; RING_INV; RING_MUL]];
      ALL_TAC] THEN
    ASM_SMT_TAC[REAL_LE_MUL2; REAL_LTE_TRANS; REAL_LT_MUL];
    ASM_SIMP_TAC[abv_null; IN_ELIM_THM; RING_SUB; RING_MUL; RING_INV;
      RING_1] THEN
    ASM_SMT_TAC[FIELD_MUL_RINV; RING_SUB_REFL; RING_1; ABSOLUTE_VALUE_0]]);;

(* The ring of Cauchy sequences: its carrier, its ideal of null sequences    *)
(* and its operations, which are termwise.                                   *)
let ABV_CAUCHY_RING = prove
 (`!(k:A ring) (f:A->real).
        absolute_value k f
        ==> ring_carrier
             (subring_generated (product_ring (:num) (\i. k))
                                (abv_cauchy k f)) = abv_cauchy k f /\
            ring_ideal
             (subring_generated (product_ring (:num) (\i. k)) (abv_cauchy k f))
             (abv_null k f) /\
            ring_0 (subring_generated (product_ring (:num) (\i. k))
                                      (abv_cauchy k f)) = (\i. ring_0 k) /\
            ring_1 (subring_generated (product_ring (:num) (\i. k))
                                      (abv_cauchy k f)) = (\i. ring_1 k) /\
            (!x. ring_neg (subring_generated (product_ring (:num) (\i. k))
                                             (abv_cauchy k f)) x =
                 (\i. ring_neg k (x i))) /\
            (!x y. ring_add (subring_generated (product_ring (:num) (\i. k))
                                               (abv_cauchy k f)) x y =
                   (\i. ring_add k (x i) (y i))) /\
            (!x y. ring_mul (subring_generated (product_ring (:num) (\i. k))
                                               (abv_cauchy k f)) x y =
                   (\i. ring_mul k (x i) (y i))) /\
            (!x y. ring_sub (subring_generated (product_ring (:num) (\i. k))
                                               (abv_cauchy k f)) x y =
                   (\i. ring_sub k (x i) (y i)))`,
  SIMP_TAC[ABV_NULL_IDEAL; ABV_CAUCHY_SUBRING;
           CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC([ring_sub; PRODUCT_RING; RESTRICTION_UNIV] @
              tl(CONJUNCTS SUBRING_GENERATED)));;

(* The ring of Cauchy sequences is given the name R, with the facts of       *)
(* ABV_CAUCHY_RING about it as assumptions.                                  *)
let ABV_CAUCHY_RING_TAC =
  MP_TAC(SPEC_ALL ABV_CAUCHY_RING) THEN ASM_REWRITE_TAC[abv_completion] THEN
  ABBREV_TAC
   `R = subring_generated (product_ring (:num) (\i. k:A ring))
                          (abv_cauchy k (f:A->real))` THEN
  STRIP_TAC;;

(* The null sequences form a maximal ideal.                                  *)
let ABV_NULL_MAXIMAL = prove
 (`!(k:A ring) (f:A->real).
        field k /\ absolute_value k f
        ==> maximal_ideal
             (subring_generated (product_ring (:num) (\i. k)) (abv_cauchy k f))
             (abv_null k f)`,
  REPEAT STRIP_TAC THEN
  ABV_CAUCHY_RING_TAC THEN
  ASM_REWRITE_TAC[maximal_ideal; PROPER_IDEAL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[abv_null; IN_ELIM_THM] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_1; FIELD_NONTRIVIAL];
    ALL_TAC] THEN
  REWRITE_TAC[NOT_EXISTS_THM; PSUBSET_ALT] THEN
  X_GEN_TAC `J:(num->A)->bool` THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `x:num->A` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `(x:num->A) IN abv_cauchy k f` ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_ideal]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. (x:num->A) n IN ring_carrier k` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:num->A) IN abv_cauchy k f` THEN
    SIMP_TAC[abv_cauchy; IN_ELIM_THM];
    ALL_TAC] THEN
  UNDISCH_TAC `~((\i:num. ring_1 k:A) IN J)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\i:num. ring_1 k:A) =
    ring_sub R (ring_mul R (\n. ring_inv k (x n)) x)
               (\n. ring_sub k (ring_mul k (x n) (ring_inv k (x n)))
                               (ring_1 k))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_RULE
     `ring_sub k (ring_mul k b a) (ring_sub k (ring_mul k a b) (ring_1 k)) =
      ring_1 k:A`];
    ALL_TAC] THEN
  ASM_SMT_TAC[IN_RING_IDEAL_SUB; ring_ideal; ABV_CAUCHY_INV]);;

(* The completion is a field.                                                *)
let ABV_COMPLETION_FIELD = prove
 (`!(k:A ring) (f:A->real).
        field k /\ absolute_value k f ==> field(abv_completion(k,f))`,
  ASM_SMT_TAC[abv_completion; FIELD_QUOTIENT_RING; ABV_NULL_IDEAL;
    ABV_NULL_MAXIMAL]);;

(* The values of a Cauchy sequence converge.                                 *)
let ABV_CAUCHY_REAL_CONVERGENT = prove
 (`!(k:A ring) (f:A->real) x.
        absolute_value k f /\ x IN abv_cauchy k f
        ==> ?l. ((\n. f(x n)) ---> l) sequentially`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abv_cauchy; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[MCOMPLETE_ALT] MCOMPLETE_REAL_EUCLIDEAN_METRIC) THEN
  REWRITE_TAC[MTOPOLOGY_REAL_EUCLIDEAN_METRIC; tendsto_real_def;
              REAL_EUCLIDEAN_METRIC; IN_UNIV] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  REWRITE_TAC[cauchy_in; REAL_EUCLIDEAN_METRIC; IN_UNIV] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[ABSOLUTE_VALUE_ABS_SUB_LE]);;

(* The norm of a class is the limit of the values.                           *)
let ABV_COMPLETION_NORM_COSET = prove
 (`!(k:A ring) (f:A->real) x.
        absolute_value k f /\ x IN abv_cauchy k f
        ==> ((\n. f(x n)) --->
             abv_completion_norm (k,f)
              (ring_coset
                (subring_generated (product_ring (:num) (\i. k))
                                   (abv_cauchy k f))
                (abv_null k f) x)) sequentially`,
  REPEAT STRIP_TAC THEN ABV_CAUCHY_RING_TAC THEN
  SUBGOAL_THEN `!w:num->A. w IN abv_cauchy k f ==> !n. w n IN ring_carrier k`
  ASSUME_TAC THENL [SIMP_TAC[abv_cauchy; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[abv_completion_norm] THEN
  MP_TAC(ISPECL [`R:(num->A)ring`; `abv_null k (f:A->real)`; `x:num->A`]
    RING_COSET_CHOICE) THEN
  ABBREV_TAC `y = @y:num->A. y IN ring_coset R (abv_null k f) x` THEN
  ASM_REWRITE_TAC[abv_null; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\n. (f:A->real)(y n) - f(x n)) ---> &0) sequentially`
  MP_TAC THENL
   [REWRITE_TAC[tendsto_real_def] THEN
    MATCH_MP_TAC LIMIT_NULL_REAL_COMPARISON THEN
    EXISTS_TAC `\n:num. (f:A->real)(ring_sub k (y n) (x n))` THEN
    ASM_SIMP_TAC[LIMIT_NULL_REAL; EVENTUALLY_SEQUENTIALLY; ABSOLUTE_VALUE_POS;
      REAL_ARITH `&0 <= a ==> abs a = a`; ABSOLUTE_VALUE_ABS_SUB_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\n. (f:A->real)(y n)) ---> reallim sequentially (\n. f(y n)))
    sequentially`
  MP_TAC THENL
   [ASM_SMT_TAC[reallim; ABV_CAUCHY_REAL_CONVERGENT];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP REALLIM_SUB) THEN
  REWRITE_TAC[REAL_SUB_RZERO; REAL_ARITH `a - (a - b):real = b`]);;

(* Uniqueness form of the norm of a class.                                   *)
let ABV_COMPLETION_NORM_COSET_EQ = prove
 (`!(k:A ring) (f:A->real) x l.
        absolute_value k f /\ x IN abv_cauchy k f /\
        ((\n. f(x n)) ---> l) sequentially
        ==> abv_completion_norm (k,f)
              (ring_coset
                (subring_generated (product_ring (:num) (\i. k))
                                   (abv_cauchy k f))
                (abv_null k f) x) = l`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b /\ b <= a ==> a:real = b`) THEN
  CONJ_TAC THEN MATCH_MP_TAC(ISPECL
   [`sequentially:num net`; `\n:num. (f:A->real)((x:num->A) n)`;
    `\n:num. (f:A->real)((x:num->A) n)`] REALLIM_LE) THEN
  ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; REAL_LE_REFL; EVENTUALLY_TRUE;
    ABV_COMPLETION_NORM_COSET]);;

(* The embedding of k is isometric.                                          *)
let ABV_COMPLETION_NORM_COE = prove
 (`!(k:A ring) (f:A->real) a.
        absolute_value k f /\ a IN ring_carrier k
        ==> abv_completion_norm (k,f) (abv_completion_coe (k,f) a) = f a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abv_completion_coe] THEN
  MATCH_MP_TAC ABV_COMPLETION_NORM_COSET_EQ THEN
  ASM_SIMP_TAC[REALLIM_CONST; abv_cauchy; IN_ELIM_THM; RING_SUB_REFL;
    ABSOLUTE_VALUE_0] THEN MESON_TAC[]);;

(* The norm is an absolute value on the completion.                          *)
let ABV_COMPLETION_ABSOLUTE_VALUE = prove
 (`!(k:A ring) (f:A->real).
        field k /\ absolute_value k f
        ==> absolute_value (abv_completion(k,f)) (abv_completion_norm(k,f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [absolute_value]) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] ABV_COMPLETION_NORM_COSET) THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] ABV_COMPLETION_NORM_COSET_EQ) THEN
  ABV_CAUCHY_RING_TAC THEN
  DISCH_THEN(LABEL_TAC "NE") THEN DISCH_THEN(LABEL_TAC "NC") THEN
  SUBGOAL_THEN `!x:num->A. x IN abv_cauchy k f ==> !n. x n IN ring_carrier k`
  ASSUME_TAC THENL [SIMP_TAC[abv_cauchy; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[absolute_value; CONJUNCT1 QUOTIENT_RING; QUOTIENT_RING_0;
    IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_GSPEC; QUOTIENT_RING_MUL;
    QUOTIENT_RING_ADD] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    USE_THEN "NC" (MP_TAC o C MATCH_MP
      (ASSUME `(x:num->A) IN abv_cauchy k f`)) THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(ISPECL [`sequentially:num net`;
                           `\n:num. (f:A->real)((x:num->A) n)`]
                    REALLIM_LBOUND) THEN
      ASM_SIMP_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_TRUE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[RING_COSET_EQ_IDEAL] THEN
    SUBGOAL_THEN
     `(x:num->A) IN abv_null k f <=> ((\n. f(x n)) ---> &0) sequentially`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[REALLIM_SEQUENTIALLY; abv_null; IN_ELIM_THM;
                   REAL_SUB_RZERO; REAL_ARITH `&0 <= (a:real) ==> abs a = a`];
      ASM_MESON_TAC[]];
    X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
    USE_THEN "NE" MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_MUL]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN ASM_SMT_TAC[tendsto_real_def; LIMIT_REAL_MUL];
    X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
    X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [`sequentially:num net`;
       `\n:num. (f:A->real)(ring_add k ((x:num->A) n) (y n))`;
       `\n:num. (f:A->real)((x:num->A) n) + f(y n)`] REALLIM_LE) THEN
    ASM_SMT_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; RING_ADD; tendsto_real_def;
      LIMIT_REAL_ADD; ALWAYS_EVENTUALLY]]);;

(* The embedding of k is a ring homomorphism.                                *)
let ABV_COMPLETION_COE_HOMOMORPHISM = prove
 (`!(k:A ring) (f:A->real).
        field k /\ absolute_value k f
        ==> ring_homomorphism (k,abv_completion(k,f))
                              (abv_completion_coe(k,f))`,
  REPEAT STRIP_TAC THEN
  ABV_CAUCHY_RING_TAC THEN
  SUBGOAL_THEN `!a:A. a IN ring_carrier k ==> (\n:num. a) IN abv_cauchy k f`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[abv_cauchy; IN_ELIM_THM; RING_SUB_REFL; ABSOLUTE_VALUE_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; abv_completion_coe;
    CONJUNCT1 QUOTIENT_RING; CONJUNCT1(CONJUNCT2 QUOTIENT_RING);
    CONJUNCT1(CONJUNCT2(CONJUNCT2 QUOTIENT_RING))] THEN
  ASM_SMT_TAC[QUOTIENT_RING_NEG; QUOTIENT_RING_ADD; QUOTIENT_RING_MUL]);;

(* The norm of the completion of a field at a nonarchimedean absolute value  *)
(* f is nonarchimedean (it satisfies the ultrametric inequality).            *)
let ABV_COMPLETION_ISULTRAMETRICDIST_OF_ISNONARCHIMEDEAN = prove
 (`!(k:A ring) (f:A->real).
        field k /\ nonarchimedean_absolute_value k f
        ==> nonarchimedean_absolute_value (abv_completion(k,f))
                                          (abv_completion_norm(k,f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_SIMP_TAC[nonarchimedean_absolute_value;
               ABV_COMPLETION_ABSOLUTE_VALUE] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [nonarchimedean_absolute_value]) THEN
  DISCH_THEN(LABEL_TAC "UM") THEN
  MP_TAC(ISPECL [`k:A ring`; `f:A->real`] ABV_COMPLETION_NORM_COSET) THEN
  ABV_CAUCHY_RING_TAC THEN DISCH_THEN(LABEL_TAC "NC") THEN
  SUBGOAL_THEN `!x:num->A. x IN abv_cauchy k f ==> !n. x n IN ring_carrier k`
  ASSUME_TAC THENL [SIMP_TAC[abv_cauchy; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[CONJUNCT1 QUOTIENT_RING; IMP_CONJ; RIGHT_FORALL_IMP_THM;
    FORALL_IN_GSPEC; QUOTIENT_RING_ADD] THEN
  X_GEN_TAC `x:num->A` THEN DISCH_TAC THEN
  X_GEN_TAC `y:num->A` THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`sequentially:num net`;
     `\n:num. (f:A->real)(ring_add k ((x:num->A) n) (y n))`;
     `\n:num. max ((f:A->real)((x:num->A) n)) (f(y n))`] REALLIM_LE) THEN
  ASM_SMT_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; RING_ADD; tendsto_real_def;
    LIMIT_REAL_MAX; ALWAYS_EVENTUALLY]);;

the_interface := abvcompletion_saved_interface;;
