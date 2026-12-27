(* ========================================================================= *)
(* General lemmas on measure spaces and Haar measures: the integral of a     *)
(* pure tensor over a product of two sigma-finite measures, the              *)
(* proportionality of two Haar measures of a second countable group, and     *)
(* the integral of a product of functions of the coordinates for a Haar      *)
(* measure of a finite product of groups.                                    *)
(*                                                                           *)
(* The lemmas. Two Haar measures m, m' of a second countable group have the  *)
(* same measurable sets (a measurable set of a Radon measure is a Borel set  *)
(* up to a null set, a null set lies in a Borel null set by outer            *)
(* regularity, and measure spaces are complete), so m' = measure_scale a m   *)
(* (TWYL_HAAR_MEASURE_EQ_SCALE, from HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE   *)
(* of FLT/haarquotient.ml) and the integrals of EVERY function are           *)
(* proportional (TWYL_HAAR_INTEGRAL_MULTIPLE). The integral of a pure        *)
(* tensor g(FST z) * h(SND z) over a product of sigma-finite measures is     *)
(* the product of the integrals, for integrable g and h                      *)
(* (TWYL_PROD_INTEGRAL_TENSOR: the local lemma afp_tensor of                 *)
(* FLT/adelicinversion.ml, with the measurability on the product             *)
(* proved from that of the factors). A finite product of second countable    *)
(* groups with Haar measures has a Haar measure for which the integral of    *)
(* a product of integrable functions of the coordinates is the product of    *)
(* the integrals (TWYL_HAAR_PRODUCT_INTEGRAL: the induction of               *)
(* HAAR_MEASURE_PRODUCT_GROUP of FLT/haarconstruct.ml). Twice the Lebesgue   *)
(* measure is a Haar measure of the additive group of C                      *)
(* (TWYL_COMPLEX_HAAR).                                                      *)
(*                                                                           *)
(* The two sections are general lemmas: measures and integrals; Haar         *)
(* measures. Two come from local lemmas of FLT/adelicinversion.ml, which     *)
(* are not top-level theorems (the source is named at each).                 *)
(*                                                                           *)
(* Ingredients of the tree. Measures: FLT/measurespace.ml (the               *)
(* definitions, MEASURE_SPACE_EQ, MEASURE_SCALE_COMPONENTS,                  *)
(* MEASURE_NULL_COMPLETE, MEASURE_INTEGRAL_PUSHFORWARD), measureintegral.ml, *)
(* measureproduct.ml (PROD_RECTANGLE_SETS_SIGMA, PROD_TONELLI,               *)
(* PROD_FUBINI_VECTOR), haarmeasure.ml (MEASURE_INTEGRAL_EQ_ON,              *)
(* MEASURE_INTEGRAL_INDICATOR_CONST, RADON_MEASURE_NULL_BOREL_HULL),         *)
(* adelicpoisson.ml (HAAR_MEASURE_SCALE), adelicpoissonsb.ml                 *)
(* (APSB_INTEGRABLE_IMP_MEASURABLE, APSB_MEASURABLE_COMPLEX_MUL),            *)
(* haarquotient.ml (HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE,                   *)
(* HAAR_MEASURE_SIGMA_FINITE), haarconstruct.ml (LEBESGUE_MEASURE_HAAR,      *)
(* HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM, HAAR_MEASURE_PROD_GROUP,            *)
(* product_group_insert_lemma, HAAR_MEASURE_PRODUCT_GROUP).                  *)
(*                                                                           *)
(* Theorems of the other files that are used: of the general lemmas of       *)
(* FLT/weilarch.ml (scaled measures) WARC_MEASURE_INTEGRABLE_SCALE,          *)
(* WARC_MEASURE_INTEGRAL_SCALE.                                              *)
(*                                                                           *)
(* Loading: the nine needs lines below in this order (thetasum.ml, which     *)
(* thetaweylfinite.ml needs, comes first); the file sets its numeral         *)
(* priorities and restores the interface at its end.                         *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 25 theorems of this file are kept.   *)

(* ------------------------------------------------------------------------- *)
(* The needs lines run with type_invention_error off: many files switch it   *)
(* on for their own text and leave it on, and some library files below do    *)
(* not load with it. The value on entry is put back. thetasum.ml comes       *)
(* first (100/fourier.ml in its chain loads only early).                     *)
(* ------------------------------------------------------------------------- *)

let thetaweyl_saved_tie = !type_invention_error;;
type_invention_error := false;;
needs "FLT/thetasum.ml";;
type_invention_error := false;;
needs "FLT/thetakernel.ml";;
type_invention_error := false;;
needs "FLT/adelicschwartz.ml";;
type_invention_error := false;;
needs "FLT/haarconstruct.ml";;
type_invention_error := false;;
needs "FLT/archseedc1.ml";;
type_invention_error := false;;
needs "FLT/adelichaar.ml";;
type_invention_error := false;;
needs "FLT/weilarch.ml";;
type_invention_error := false;;
needs "FLT/thetainfinite.ml";;
type_invention_error := false;;
needs "FLT/thetaweylfinite.ml";;
type_invention_error := thetaweyl_saved_tie;;

let thetaweyl_saved_interface = !the_interface;;
prioritize_int();;
prioritize_complex();;
prioritize_num();;
prioritize_real();;

(* A function of one coordinate is measurable for the product of two         *)
(* sigma-finite measures if it is measurable for its factor (rectangles      *)
(* of measurable sets are measurable: PROD_RECTANGLE_SETS_SIGMA).            *)

let TWYL_PROD_MEASURABLE_FST = prove
 (`!(m1:A measure_space) (m2:B measure_space) (g:A->real^N).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_measurable m1 g
     ==> measure_measurable (prod_measure m1 m2) (\z. g(FST z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_measurable] THEN STRIP_TAC THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN measure_carrier
              (prod_measure (m1:A measure_space) (m2:B measure_space)) /\
         (g:A->real^N) (FST z) IN u} =
    {x | x IN measure_carrier m1 /\ g x IN u} CROSS measure_carrier m2`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[PROD_MEASURE_CARRIER; IN_CROSS];
    ASM_SIMP_TAC[PROD_RECTANGLE_SETS_SIGMA; MEASURE_SETS_CARRIER]]);;

let TWYL_PROD_MEASURABLE_SND = prove
 (`!(m1:A measure_space) (m2:B measure_space) (h:B->real^N).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_measurable m2 h
     ==> measure_measurable (prod_measure m1 m2) (\z. h(SND z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[measure_measurable] THEN STRIP_TAC THEN
  X_GEN_TAC `u:real^N->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{z | z IN measure_carrier
              (prod_measure (m1:A measure_space) (m2:B measure_space)) /\
         (h:B->real^N) (SND z) IN u} =
    measure_carrier m1 CROSS {y | y IN measure_carrier m2 /\ h y IN u}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[PROD_MEASURE_CARRIER; IN_CROSS];
    ASM_SIMP_TAC[PROD_RECTANGLE_SETS_SIGMA; MEASURE_SETS_CARRIER]]);;

(* The integral of a pure tensor g(FST z) * h(SND z) over the product of     *)
(* two sigma-finite measures, for integrable g and h, is the product of      *)
(* the integrals (the local lemma afp_tensor of                              *)
(* FLT/adelicinversion.ml, without its hypothesis of measurability           *)
(* on the product: Tonelli for the norm, then Fubini).                       *)

let TWYL_PROD_INTEGRAL_TENSOR = prove
 (`!(m1:A measure_space) (m2:B measure_space) (g:A->complex) (h:B->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_integrable m1 g /\ measure_integrable m2 h
     ==> measure_integrable (prod_measure m1 m2) (\z. g(FST z) * h(SND z)) /\
         measure_integral (prod_measure m1 m2) (\z. g(FST z) * h(SND z)) =
         measure_integral m1 g * measure_integral m2 h`,
  ASM_SMT_TAC[ADELIC_FOURIER_PURE_TENSOR_AFP_TENSOR;
    APSB_MEASURABLE_COMPLEX_MUL; TWYL_PROD_MEASURABLE_FST;
    TWYL_PROD_MEASURABLE_SND; APSB_INTEGRABLE_IMP_MEASURABLE]);;

(* ------------------------------------------------------------------------- *)
(* General lemmas 2: Haar measures: two Haar measures of a second countable  *)
(* group are proportional as measure spaces; the integral of a product       *)
(* function for a Haar measure of a finite product; the additive group of C. *)
(* ------------------------------------------------------------------------- *)

(* The carrier of a Haar measure is the group.                               *)

let TWYL_HAAR_MEASURE_CARRIER = prove
 (`!(G:A group) top m.
     haar_measure G top m ==> measure_carrier m = group_carrier G`,
  SIMP_TAC[haar_measure; left_invariant_measure]);;

(* Two Haar measures m, m' of a second countable group have the same         *)
(* measurable sets (a measurable set is a Borel set up to a null set, a      *)
(* null set of m lies in a Borel null set of m, which is null for m' by      *)
(* HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE, and measure spaces are             *)
(* complete); so m' = measure_scale a m for some a > 0, and the              *)
(* integrals of every function are proportional.                             *)

let TWYL_HAAR_MEASURE_SETS_SUBSET = prove
 (`!(G:A group) top m m' s.
     haar_measure G top m /\ haar_measure G top m' /\
     second_countable top /\ s IN measure_sets m
     ==> s IN measure_sets m'`,
  ASM_SMT_TAC[HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE; haar_measure;
    radon_measure; RADON_MEASURE_SETS_BOREL_HULL; measure_null;
    MEASURE_NULL_DIFF_EQ; MEASURE_SETS_SUBSET_CARRIER]);;

let TWYL_HAAR_MEASURE_EQ_SCALE = prove
 (`!(G:A group) top m m'.
     haar_measure G top m /\ haar_measure G top m' /\ second_countable top
     ==> ?a. &0 < a /\ m' = measure_scale a m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_SMT_TAC[TWYL_HAAR_MEASURE_SETS_SUBSET;
    MEASURE_FINITE_IMP_SETS; MEASURE_VALUE_NOT_FINITE; MEASURE_SPACE_EQ;
    MEASURE_SCALE_COMPONENTS; FUN_EQ_THM]);;

let TWYL_HAAR_INTEGRAL_MULTIPLE = prove
 (`!(G:A group) top m m'.
     haar_measure G top m /\ haar_measure G top m' /\ second_countable top
     ==> ?a. &0 < a /\
             !f:A->real^N.
                (measure_integrable m' f <=> measure_integrable m f) /\
                measure_integral m' f = a % measure_integral m f`,
  ASM_SMT_TAC[TWYL_HAAR_MEASURE_EQ_SCALE; WARC_MEASURE_INTEGRABLE_SCALE;
    WARC_MEASURE_INTEGRAL_SCALE]);;

(* A finite product of second countable groups with Haar measures m i        *)
(* has a Haar measure for which the integral of a product of integrable      *)
(* functions f i of the coordinates is the product of the integrals          *)
(* (induction on the index set as in HAAR_MEASURE_PRODUCT_GROUP, which       *)
(* gives the measure of the boxes only: the measure for c INSERT k is        *)
(* the image of prod_measure (m c) mm under product_group_insert_lemma;      *)
(* the empty product is a point of measure 1).                               *)

let TWYL_HAAR_PRODUCT_INTEGRAL = prove
 (`!(k:K->bool) (G:K->A group) (top:K->A topology) (m:K->A measure_space).
      FINITE k /\
      (!i. i IN k
           ==> haar_measure (G i) (top i) (m i) /\ second_countable (top i))
      ==> ?mm. haar_measure (product_group k G) (product_topology k top) mm /\
               !f:K->A->complex.
                  (!i. i IN k ==> measure_integrable (m i) (f i))
                  ==> measure_integrable mm
                        (\x. cproduct k (\i. f i (x i))) /\
                      measure_integral mm (\x. cproduct k (\i. f i (x i))) =
                      cproduct k (\i. measure_integral (m i) (f i))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL [`{}:K->bool`; `G:K->A group`; `top:K->A topology`;
                   `m:K->A measure_space`] HAAR_MEASURE_PRODUCT_GROUP) THEN
    REWRITE_TAC[FINITE_EMPTY; NOT_IN_EMPTY; PRODUCT_CLAUSES;
                CPRODUCT_CLAUSES] THEN
    ASM_SMT_TAC[haar_measure; radon_measure; TOPSPACE_PRODUCT_TOPOLOGY;
      MEASURE_INTEGRAL_EQ_ON; MEASURE_INTEGRAL_INDICATOR_CONST;
      VECTOR_MUL_LID];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:K`; `k:K->bool`] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`G:K->A group`; `top:K->A topology`; `m:K->A measure_space`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mk:(K->A)measure_space`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "I"))) THEN
  SUBGOAL_THEN `second_countable (product_topology k (top:K->A topology))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SECOND_COUNTABLE_PRODUCT_TOPOLOGY; FINITE_IMP_COUNTABLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(G:K->A group) c`; `product_group k (G:K->A group)`;
    `(top:K->A topology) c`; `product_topology k (top:K->A topology)`;
    `(m:K->A measure_space) c`; `mk:(K->A)measure_space`]
    HAAR_MEASURE_PROD_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:K->A group`; `top:K->A topology`; `c:K`; `k:K->bool`]
    product_group_insert_lemma) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. p IN group_carrier
              (prod_group ((G:K->A group) c) (product_group k G))
        ==> RESTRICTION (c INSERT k)
              (\i:K. if i = c then FST p else SND p i) IN
            group_carrier (product_group (c INSERT k) G)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I
     [group_isomorphisms]) THEN
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  EXISTS_TAC
   `pushforward_measure
     (\p:A#(K->A). RESTRICTION (c INSERT k)
        (\i:K. if i = c then FST p else SND p i))
     (group_carrier (product_group (c INSERT k) (G:K->A group)))
     (prod_measure ((m:K->A measure_space) c) (mk:(K->A)measure_space))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM;
      GROUP_ISOMORPHISMS_IMP_ISOMORPHISM; HOMEOMORPHIC_MAPS_IMP_MAP];
    ALL_TAC] THEN
  X_GEN_TAC `f:K->A->complex` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:K->A. cproduct (c INSERT k) (\i. (f:K->A->complex) i (x i))) o
    (\p:A#(K->A). RESTRICTION (c INSERT k)
        (\i:K. if i = c then FST p else SND p i)) =
    (\z. f c (FST z) * (\x:K->A. cproduct k (\i. f i (x i))) (SND z))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `p:A#(K->A)` THEN
    ASM_SIMP_TAC[CPRODUCT_CLAUSES; RESTRICTION; IN_INSERT] THEN
    ASM_SMT_TAC[CPRODUCT_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_INTEGRAL_PUSHFORWARD; TWYL_PROD_INTEGRAL_TENSOR;
    HAAR_MEASURE_SIGMA_FINITE; CPRODUCT_CLAUSES; TWYL_HAAR_MEASURE_CARRIER]);;

(* Twice the Lebesgue measure is a Haar measure of the additive group of     *)
(* C.                                                                        *)

let TWYL_COMPLEX_HAAR = prove
 (`haar_measure (ring_additive_group complex_ring)
                (euclidean:complex topology)
                (measure_scale (&2) (lebesgue_measure:complex measure_space))`,
  ASM_SMT_TAC[HAAR_MEASURE_SCALE; COMPLEX_RING_ADDITIVE_GROUP_EUCLIDEAN;
    LEBESGUE_MEASURE_HAAR]);;

the_interface := thetaweyl_saved_interface;;
