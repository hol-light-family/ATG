(* ========================================================================= *)
(* Fourier uniqueness on the shape rings mixed_shape_ring rpl cpl of         *)
(* FLT/infinite_adele_mixed.ml (stage (b) of the route to Poisson summation  *)
(* by periodization).                                                        *)
(* SHAPE_REAL_SPLIT_HAAR: for i0 IN rpl the split x -> (x i0, the other real *)
(* coordinates, the complex part) is a group isomorphism and a homeomorphism *)
(* onto R x (R^(rpl - {i0}) x C^cpl), and it carries a Haar measure of the   *)
(* shape ring to a Haar measure of the product.                              *)
(* SHAPE_REAL_SPLIT_INTEGRAL: for finite rpl and cpl and Haar measures m (on *)
(* the shape ring), m1 (on R) and m2 (on the shape ring of rpl - {i0}, cpl)  *)
(* there is c > 0 such that for every continuous integrable f almost every   *)
(* slice at the coordinate i0 is integrable and the integral of f is c times *)
(* the iterated integral (Fubini through the split).                         *)
(* SHAPE_PERIODIC_FOURIER_UNIQUE: for finite rpl, a Haar measure m on the    *)
(* shape ring of rpl and {}, and h continuous and 1-periodic in every real   *)
(* coordinate, if the Fourier coefficients of h at all integer points, taken *)
(* with the tent weight product(max 0 (1 - abs x_v)), vanish, then h(0) = 0  *)
(* (induction on rpl: the split at a new coordinate, Fejer means in one      *)
(* variable and the inductive hypothesis on the slices).                     *)
(* ========================================================================= *)

needs "Multivariate/gamma.ml";;
needs "Multivariate/lpspaces.ml";;
needs "FLT/linepoisson.ml";;
needs "FLT/measureconv.ml";;
needs "FLT/measureproduct.ml";;
needs "FLT/haarquotient.ml";;
needs "FLT/adelichaar.ml";;

(* ------------------------------------------------------------------------- *)
(* Slices and coordinate projections of continuous maps on products, and the *)
(* bijection that splits one real coordinate off a shape ring.               *)
(* ------------------------------------------------------------------------- *)

let CONTINUOUS_MAP_SLICES = prove
 (`!(top1:A topology) (top2:B topology) (top3:C topology) f.
     continuous_map (prod_topology top1 top2,top3) f
     ==> (!x. x IN topspace top1
              ==> continuous_map (top2,top3) (\y. f(x,y))) /\
         (!y. y IN topspace top2
              ==> continuous_map (top1,top3) (\x. f(x,y)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
  EXISTS_TAC `prod_topology (top1:A topology) (top2:B topology)` THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_PAIRWISE; o_DEF; CONTINUOUS_MAP_ID;
                  CONTINUOUS_MAP_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Splitting off one real coordinate of a shape ring.                        *)
(* ------------------------------------------------------------------------- *)

let SHAPE_REAL_SPLIT_HAAR =
  prove
   (`!(rpl:I->bool) (cpl:I->bool) (i0:I)
      (m:mixed_point measure_space).
         i0 IN rpl /\
         haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                      (mixed_shape_topology rpl cpl) m
         ==> group_isomorphism
              (ring_additive_group(mixed_shape_ring rpl cpl),
               prod_group (ring_additive_group real_ring)
                (prod_group
                  (product_group (rpl DELETE i0)
                                 (\v. ring_additive_group real_ring))
                  (product_group (cpl)
                                 (\v. ring_additive_group complex_ring))))
              (\x. FST x i0,
                   RESTRICTION (rpl DELETE i0) (FST x),
                   SND x) /\
             homeomorphic_map
              (mixed_shape_topology rpl cpl,
               prod_topology euclideanreal
                (prod_topology
                  (product_topology (rpl DELETE i0)
                                    (\v. euclideanreal))
                  (product_topology (cpl)
                                    (\v. (euclidean:complex topology)))))
              (\x. FST x i0,
                   RESTRICTION (rpl DELETE i0) (FST x),
                   SND x) /\
             haar_measure
              (prod_group (ring_additive_group real_ring)
                (prod_group
                  (product_group (rpl DELETE i0)
                                 (\v. ring_additive_group real_ring))
                  (product_group (cpl)
                                 (\v. ring_additive_group complex_ring))))
              (prod_topology euclideanreal
                (prod_topology
                  (product_topology (rpl DELETE i0)
                                    (\v. euclideanreal))
                  (product_topology (cpl)
                                    (\v. (euclidean:complex topology)))))
              (pushforward_measure
                (\x. FST x i0,
                     RESTRICTION (rpl DELETE i0) (FST x),
                     SND x)
                ((:real) CROSS
                 (cartesian_product (rpl DELETE i0)
                                    (\v. (:real)) CROSS
                  cartesian_product (cpl)
                                    (\v. (:complex))))
                m)`,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[mixed_shape_ring; mixed_shape_topology;
                RING_ADDITIVE_GROUP_PROD_RING;
                RING_ADDITIVE_GROUP_PRODUCT_RING] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `i0:I`]
                  SHAPE_REAL_SPLIT_HAAR_MRS_ISO) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `i0:I`]
                  SHAPE_REAL_SPLIT_HOMEOMORPHIC_MAPS) THEN
    ASM_REWRITE_TAC[HOMEOMORPHIC_MAPS_MAP] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP (MATCH_MP
     (REWRITE_RULE[IMP_CONJ] HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM) th))) THEN
    ASM_SIMP_TAC[PROD_GROUP; PRODUCT_GROUP; RING_ADDITIVE_GROUP;
      COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Two measures that differ by a positive factor have the same integrable    *)
(* functions, and their integrals differ by that factor; continuous maps are *)
(* measurable for a Radon measure.                                           *)
(* ------------------------------------------------------------------------- *)

let RADON_MEASURE_CONTINUOUS_MEASURABLE = prove
 (`!(top:A topology) m (q:A->real^N).
     radon_measure top m /\ continuous_map (top,euclidean) q
     ==> measure_measurable m q`,
  ASM_SIMP_TAC[radon_measure; measure_measurable; OPEN_IMP_BOREL_IN;
    OPEN_IN_CONTINUOUS_MAP_PREIMAGE; OPEN_IN]);;

let SHAPE_REAL_SPLIT_INTEGRAL =
  prove
   (`!(rpl:I->bool) (cpl:I->bool) (i0:I)
      (m:mixed_point measure_space) (m1:real measure_space)
      (m2:mixed_point measure_space).
        FINITE rpl /\ FINITE cpl /\ i0 IN rpl /\
        haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                     (mixed_shape_topology rpl cpl) m /\
        haar_measure (ring_additive_group real_ring) euclideanreal m1 /\
        haar_measure
         (ring_additive_group(mixed_shape_ring (rpl DELETE i0) cpl))
         (mixed_shape_topology (rpl DELETE i0) cpl) m2
        ==> ?c. &0 < c /\
                !f:mixed_point->complex.
                  continuous_map (mixed_shape_topology rpl cpl,
                                  (euclidean:complex topology)) f /\
                  measure_integrable m f
                  ==> measure_ae m1
                       (\t. measure_integrable m2
                             (\y. f(RESTRICTION rpl
                                     (\v. if v = i0 then t else FST y v),
                                    SND y))) /\
                      measure_integral m f =
                      Cx c * measure_integral m1
                       (\t. measure_integral m2
                             (\y. f(RESTRICTION rpl
                                     (\v. if v = i0 then t else FST y v),
                                    SND y)))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL SHAPE_REAL_SPLIT_HAAR) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pm"))) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `i0:I`]
           SHAPE_REAL_SPLIT_BIJECTION) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `i0:I`]
           SHAPE_REAL_SPLIT_HOMEOMORPHIC_MAPS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[mixed_shape_ring; mixed_shape_topology;
                RING_ADDITIVE_GROUP_PROD_RING;
                RING_ADDITIVE_GROUP_PRODUCT_RING]) THEN
    REWRITE_TAC[mixed_shape_topology] THEN
    SUBGOAL_THEN
     `!(s:I->bool) (t:I->bool).
        FINITE s /\ FINITE t
        ==> second_countable
             (prod_topology (product_topology s (\v. euclideanreal))
                (product_topology t (\v. (euclidean:complex topology))))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[SECOND_COUNTABLE_PROD_TOPOLOGY;
       SECOND_COUNTABLE_PRODUCT_TOPOLOGY; FINITE_IMP_COUNTABLE;
       SHAPE_SECOND_COUNTABLE_EUCLIDEANREAL; SECOND_COUNTABLE_EUCLIDEAN];
      ALL_TAC] THEN
    USE_THEN "pm" (MP_TAC o SPEC
      `prod_measure (m1:real measure_space) (m2:mixed_point measure_space)` o
     MATCH_MP (ONCE_REWRITE_RULE
      [TAUT `a /\ b /\ c ==> d <=> b ==> a /\ c ==> d`]
      HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE)) THEN
    MATCH_MP_TAC(TAUT
     `a /\ b /\ (a ==> c ==> d) ==> (a /\ b ==> c) ==> d`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN
      ASM_SIMP_TAC[SHAPE_SECOND_COUNTABLE_EUCLIDEANREAL; FINITE_DELETE];
      MATCH_MP_TAC SECOND_COUNTABLE_PROD_TOPOLOGY THEN
      ASM_SIMP_TAC[SHAPE_SECOND_COUNTABLE_EUCLIDEANREAL; FINITE_DELETE];
      DISCH_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `a:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `f:mixed_point->complex` THEN STRIP_TAC THEN
    ABBREV_TAC
     `g = \z:real#mixed_point.
            (f:mixed_point->complex)
             (RESTRICTION (rpl:I->bool)
               (\v. if v = (i0:I) then FST z else FST(SND z) v),
              SND(SND z))` THEN
    SUBGOAL_THEN
     `!(t:real) (y:mixed_point).
        (g:real#mixed_point->complex)(t,y) =
        (f:mixed_point->complex)
         (RESTRICTION (rpl:I->bool)
           (\v. if v = (i0:I) then t else FST y v),SND y)`
    ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map
       (prod_topology euclideanreal
         (prod_topology
           (product_topology ((rpl:I->bool) DELETE (i0:I))
                             (\v:I. euclideanreal))
           (product_topology (cpl:I->bool)
                             (\v:I. (euclidean:complex topology)))),
        (euclidean:complex topology))
       (g:real#mixed_point->complex)` ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
      ASM_SMT_TAC[homeomorphic_maps];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `measure_carrier (m:mixed_point measure_space) =
      cartesian_product (rpl:I->bool) (\v. (:real)) CROSS
      cartesian_product (cpl:I->bool) (\v. (:complex))`
    ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[haar_measure; radon_measure]) THEN
      ASM_REWRITE_TAC[TOPSPACE_PROD_TOPOLOGY; TOPSPACE_PRODUCT_TOPOLOGY;
                      o_DEF; TOPSPACE_EUCLIDEAN; TOPSPACE_EUCLIDEANREAL];
      ALL_TAC] THEN
    USE_THEN "pm" (fun th ->
      MP_TAC(ISPECL (snd(strip_comb(rand(concl th))) @
                     [`g:real#mixed_point->complex`])
             MEASURE_INTEGRAL_PUSHFORWARD)) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [`m:mixed_point measure_space`; `f:mixed_point->complex`;
      `(g:real#mixed_point->complex) o
       (\x:mixed_point.
         FST x i0,RESTRICTION ((rpl:I->bool) DELETE (i0:I)) (FST x),SND x)`]
     MEASURE_INTEGRAL_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[o_DEF];
      STRIP_TAC] THEN
    USE_THEN "pm" (fun th -> MP_TAC(ISPECL
     [`prod_measure (m1:real measure_space) (m2:mixed_point measure_space)`;
      rand(concl th); `a:real`; `g:real#mixed_point->complex`]
     MEASURE_INTEGRAL_SCALE)) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[haar_measure; RADON_MEASURE_CONTINUOUS_MEASURABLE];
      STRIP_TAC] THEN
    MP_TAC(ISPECL [`m1:real measure_space`; `m2:mixed_point measure_space`;
                   `g:real#mixed_point->complex`] PROD_FUBINI_VECTOR) THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ASM_REWRITE_TAC[]] THEN
    ASM_SMT_TAC[COMPLEX_CMUL]);;

(* ------------------------------------------------------------------------- *)
(* One real variable: the integral of a continuous 1-periodic function       *)
(* against the tent max 0 (1 - abs t) is its integral over a period; a Haar  *)
(* measure of R is a positive multiple of Lebesgue measure; the characters   *)
(* cexp(-2 pi i t r).                                                        *)
(* ------------------------------------------------------------------------- *)

let LIM_ATREAL_CONTINUOUS_ON_DROP = prove
 (`!q:real->complex s.
      (!x:real. (q --> q x) (atreal x))
      ==> (\x:real^1. q(drop x)) continuous_on s`,
  ASM_SMT_TAC[CONTINUOUS_AT_IMP_CONTINUOUS_ON; CONTINUOUS_AT; LIM_ATREAL_AT;
    LIFT_DROP; o_DEF]);;

let LIM_ATREAL_HAS_INTEGRAL_TRANSLATION = prove
 (`!q:real->complex a b c.
     (!x:real. (q --> q x) (atreal x))
     ==> ((\x:real^1. q(drop x + c)) has_integral
          integral (interval[lift(a + c),lift(b + c)])
            (\y:real^1. q(drop y)))
         (interval[lift a,lift b])`,
  MATCH_ACCEPT_TAC LINE_PERIODIZATION_FOURIER_COEFF_A2H_TRANS_HAS);;

let LIM_ATREAL_CX_AFFINE = prove
 (`!r s x:real. ((\t:real. Cx(r + s * t)) --> Cx(r + s * x)) (atreal x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CX_ADD; CX_MUL] THEN
  MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_SMT_TAC[LIM_CONST; REALLIM_ATREAL_ID;
    REALLIM_COMPLEX; o_DEF; ETA_AX]);;

let LIM_ATREAL_INTEGRABLE_ON_DROP = prove
 (`!q:real->complex a b.
      (!x:real. (q --> q x) (atreal x))
      ==> (\x:real^1. q(drop x)) integrable_on interval[lift a,lift b]`,
  ASM_SMT_TAC[INTEGRABLE_CONTINUOUS; LIM_ATREAL_CONTINUOUS_ON_DROP]);;

let LIM_ATREAL_INTEGRABLE_ON_DROP_AFFINE = prove
 (`!q:real->complex a b r s.
      (!x:real. (q --> q x) (atreal x))
      ==> (\x:real^1. q(drop x) * Cx(r + s * drop x)) integrable_on
          interval[lift a,lift b]`,
  ASM_SIMP_TAC[LIM_ATREAL_INTEGRABLE_ON_DROP; LIM_COMPLEX_MUL;
    LIM_ATREAL_CX_AFFINE]);;

let PERIODIC_TENT_INTEGRAL =
  prove
   (`!q:real->complex.
       (!x:real. (q --> q x) (atreal x)) /\ (!x:real. q(x + &1) = q x)
       ==> integral (interval[lift(--(&1)),lift(&1)])
             (\x:real^1. q(drop x) * Cx(max (&0) (&1 - abs(drop x)))) =
           integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
             (\x:real^1. q(drop x))`,
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `!x:real. (q:real->complex)(x + --(&1)) = q x` ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral (interval[lift(--(&1)),lift(&1)])
        (\x:real^1. q(drop x) * Cx(max (&0) (&1 - abs(drop x)))) =
      integral (interval[lift(--(&1)),lift(&0)])
        (\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop x)) +
      integral (interval[lift(&0),lift(&1)])
        (\x:real^1. q(drop x) * Cx(&1 + --(&1) * drop x))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INTEGRAL_UNIQUE THEN MATCH_MP_TAC HAS_INTEGRAL_COMBINE THEN
      EXISTS_TAC `lift(&0)` THEN REWRITE_TAC[LIFT_DROP] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_INTEGRAL_EQ THENL
       [EXISTS_TAC `\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop
         x)`;
        EXISTS_TAC
         `\x:real^1. (q:real->complex)(drop x) * Cx(&1 + --(&1) * drop x)`] THEN
      ASM_SIMP_TAC[GSYM HAS_INTEGRAL_INTEGRAL;
        LIM_ATREAL_INTEGRABLE_ON_DROP_AFFINE; IN_INTERVAL_1; LIFT_DROP] THEN
      ASM_SMT_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral (interval[lift(--(&1)),lift(&0)])
        (\x:real^1. (q:real->complex)(drop x) * Cx(&1 + &1 * drop x)) =
      integral (interval[lift(&0),lift(&1)])
        (\x:real^1. q(drop x) * Cx(&0 + &1 * drop x))`
    SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
      MP_TAC(ISPECL [`\t:real. (q:real->complex) t * Cx(&1 + &1 * t)`;
                     `&0:real`; `&1:real`; `--(&1):real`]
                       LIM_ATREAL_HAS_INTEGRAL_TRANSLATION) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[LIM_COMPLEX_MUL; LIM_ATREAL_CX_AFFINE];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_ARITH `&0 + --(&1) = --(&1):real /\ &1 + --(&1) =
        &0:real`; REAL_ARITH `&1 + &1 * (y + --(&1)) = &0 + &1 * (y:real)`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `integral (interval[lift(&0),lift(&1)])
        (\x:real^1. (q:real->complex)(drop x) * Cx(&0 + &1 * drop x)) +
      integral (interval[lift(&0),lift(&1)])
        (\x:real^1. q(drop x) * Cx(&1 + --(&1) * drop x)) =
      integral (interval[lift(&0),lift(&1)]) (\x:real^1. q(drop x))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM INTEGRAL_ADD; LIM_ATREAL_INTEGRABLE_ON_DROP_AFFINE] THEN
      ASM_SMT_TAC[INTEGRAL_EQ; COMPLEX_ADD_LDISTRIB; CX_ADD; COMPLEX_MUL_RID];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:real^1. (q:real->complex)(drop x)`;
                   `lift(&0)`; `lift(&1)`; `lift(&1 / &2)`] INTEGRAL_COMBINE)
                     THEN
    MP_TAC(ISPECL [`\x:real^1. (q:real->complex)(drop x)`;
                   `lift(--(&1 / &2))`; `lift(&1 / &2)`; `lift(&0)`]
                  INTEGRAL_COMBINE) THEN
    ASM_SIMP_TAC[LIM_ATREAL_INTEGRABLE_ON_DROP; LIFT_DROP] THEN CONV_TAC
      REAL_RAT_REDUCE_CONV THEN
    REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    MP_TAC(ISPECL [`q:real->complex`; `--(&1 / &2):real`; `&0:real`;
      `&1:real`] LIM_ATREAL_HAS_INTEGRAL_TRANSLATION) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[INTEGRAL_UNIQUE; COMPLEX_ADD_AC]);;

let HAAR_MEASURE_REAL_INTEGRAL_BRIDGE = prove
 (`!m1:real measure_space.
     haar_measure (ring_additive_group real_ring) euclideanreal m1
     ==> ?c. &0 < c /\
             !w:real->complex.
               (!x:real. (w --> w x) (atreal x)) /\
               (!x:real. &1 <= abs x ==> w x = Cx(&0))
               ==> measure_integrable m1 w /\
                   measure_integral m1 w =
                   Cx c * integral (interval[lift(--(&1)),lift(&1)])
                                   (\x:real^1. w(drop x))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`ring_additive_group real_ring`; `euclideanreal`;
    `pushforward_measure drop (group_carrier(ring_additive_group real_ring))
       (lebesgue_measure:(real^1)measure_space)`;
    `m1:real measure_space`] HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE) THEN
  ASM_SIMP_TAC[SHAPE_SECOND_COUNTABLE_EUCLIDEANREAL; RING_ADDITIVE_GROUP;
    REAL_RING_CLAUSES; HAAR_MEASURE_REAL_PUSHFORWARD_LEBESGUE] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:real` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `w:real->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `continuous_map (euclideanreal,euclidean) (w:real->complex)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(w:real->complex) = (\x:real^1. w(drop x)) o lift`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_DEF; LIFT_DROP]; ALL_TAC] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_LIFT;
      CONTINUOUS_MAP_EUCLIDEAN_EUCLIDEAN; LIM_ATREAL_CONTINUOUS_ON_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w:real->complex) o drop =
    (\x:real^1. if x IN interval[lift(--(&1)),lift(&1)] then w(drop x)
                else vec 0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[o_DEF; IN_INTERVAL_1; LIFT_DROP; COMPLEX_VEC_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`pushforward_measure drop (group_carrier(ring_additive_group real_ring))
       (lebesgue_measure:(real^1)measure_space)`;
    `m1:real measure_space`; `a:real`; `w:real->complex`]
      MEASURE_INTEGRAL_SCALE) THEN
  ASM_SMT_TAC[haar_measure; RADON_MEASURE_CONTINUOUS_MEASURABLE;
    RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; COMPLEX_CMUL;
    MEASURE_INTEGRAL_LEBESGUE; INTEGRAL_RESTRICT_UNIV;
    MEASURE_INTEGRABLE_LEBESGUE; ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV;
    ABSOLUTELY_INTEGRABLE_CONTINUOUS; HAAR_MEASURE_REAL_PUSHFORWARD_LEBESGUE;
      LIM_ATREAL_CONTINUOUS_ON_DROP;
        MEASURE_INTEGRAL_PUSHFORWARD]);;

let LIM_ATREAL_CEXP_CHARACTER = prove
 (`!r x. ((\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r)))) -->
          cexp(--(Cx(&2 * pi) * ii * Cx(x * r)))) (atreal x)`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC LIM_CONTINUOUS_FUNCTION THEN REWRITE_TAC[CONTINUOUS_AT_CEXP] THEN
  MATCH_MP_TAC LIM_NEG THEN MATCH_MP_TAC LIM_COMPLEX_MUL THEN
  REWRITE_TAC[LIM_CONST] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN REWRITE_TAC[LIM_CONST; CX_MUL] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN
  ASM_SMT_TAC[LIM_CONST; REALLIM_ATREAL_ID; REALLIM_COMPLEX; o_DEF; ETA_AX]);;

let LIM_ATREAL_TENT = prove
 (`!x. ((\t:real. Cx(max (&0) (&1 - abs t))) -->
        Cx(max (&0) (&1 - abs x))) (atreal x)`,
  GEN_TAC THEN REWRITE_TAC[REWRITE_RULE[o_DEF] (GSYM REALLIM_COMPLEX)] THEN
  MATCH_MP_TAC REALLIM_MAX THEN REWRITE_TAC[REALLIM_CONST] THEN
  MATCH_MP_TAC REALLIM_SUB THEN ASM_SMT_TAC[REALLIM_CONST; REALLIM_ABS;
    REALLIM_ATREAL_ID; ETA_AX]);;

let CEXP_CHARACTER_INTEGER = prove
 (`!s. integer s
       ==> cexp(Cx(&2 * pi) * ii * Cx s) = Cx(&1) /\
           cexp(--(Cx(&2 * pi) * ii * Cx s)) = Cx(&1)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(SPEC `s:real` CEXP_INTEGER_2PI);
    MP_TAC(SPEC `--s:real` CEXP_INTEGER_2PI)] THEN
  ASM_REWRITE_TAC[INTEGER_NEG] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let CEXP_CHARACTER_PERIODIC = prove
 (`!r x. integer r
         ==> cexp(--(Cx(&2 * pi) * ii * Cx((x + &1) * r))) =
             cexp(--(Cx(&2 * pi) * ii * Cx(x * r)))`,
  SIMP_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID; CX_ADD; COMPLEX_ADD_LDISTRIB;
           COMPLEX_NEG_ADD; CEXP_ADD; CEXP_CHARACTER_INTEGER;
           COMPLEX_MUL_RID]);;

let NORM_CEXP_CHARACTER = prove
 (`!s. norm(cexp(Cx(&2 * pi) * ii * Cx s)) = &1 /\
       norm(cexp(--(Cx(&2 * pi) * ii * Cx s))) = &1`,
  REWRITE_TAC[NORM_CEXP; RE_NEG; RE_MUL_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
    REAL_MUL_RZERO; REAL_EXP_0]);;

let HAAR_MEASURE_REAL_TENT_INTEGRAL = prove
 (`!m1:real measure_space.
     haar_measure (ring_additive_group real_ring) euclideanreal m1
     ==> ?c. &0 < c /\
             !q:real->complex.
               (!x:real. (q --> q x) (atreal x)) /\
               (!x:real. q(x + &1) = q x)
               ==> measure_integral m1
                     (\t. q t * Cx(max (&0) (&1 - abs t))) =
                   Cx c *
                   integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
                            (\x:real^1. q(drop x))`,
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC o
    MATCH_MP HAAR_MEASURE_REAL_INTEGRAL_BRIDGE) THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:real->complex` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\t:real. (q:real->complex) t * Cx(max (&0) (&1 - abs t))`) THEN
  ASM_SIMP_TAC[PERIODIC_TENT_INTEGRAL; LIM_COMPLEX_MUL; LIM_ATREAL_TENT;
    REAL_ARITH `&1 <= abs(x:real) ==> max (&0) (&1 - abs x) = &0`;
    COMPLEX_MUL_RZERO]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_HAAR_TENT_COEFF_ZERO = prove
 (`!m1 g:real->complex.
     haar_measure (ring_additive_group real_ring) euclideanreal m1 /\
     (!x:real. (g --> g x) (atreal x)) /\ (!x:real. g(x + &1) = g x) /\
     (!r:real. integer r
        ==> measure_integral m1
              (\t:real. g t * cexp(--(Cx(&2 * pi) * ii * Cx(t * r))) *
                        Cx(max (&0) (&1 - abs t))) = Cx(&0))
     ==> g(&0) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC o
    MATCH_MP HAAR_MEASURE_REAL_TENT_INTEGRAL) THEN
  SUBGOAL_THEN
   `!k:int. integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
              (\x:real^1. g(drop x) *
                 cexp(--(Cx(&2 * pi) * ii * Cx(drop x * real_of_int k)))) =
            Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC
     `\t:real. (g:real->complex) t *
               cexp(--(Cx(&2 * pi) * ii * Cx(t * real_of_int k)))`) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[LIM_COMPLEX_MUL; LIM_ATREAL_CEXP_CHARACTER;
                   CEXP_CHARACTER_PERIODIC; INTEGER_REAL_OF_INT];
      DISCH_THEN(MP_TAC o SYM)] THEN
    ASM_SIMP_TAC[GSYM COMPLEX_MUL_ASSOC; INTEGER_REAL_OF_INT;
                 COMPLEX_ENTIRE; CX_INJ; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL PERIODIC_FEJER_CESARO_ZERO) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `zfold (\k:int. Cx(&0)) = \n:num. vec 0` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; zfold; COMPLEX_VEC_0; COMPLEX_ADD_LID; COND_ID];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_0; VECTOR_MUL_RZERO; LIM_CONST_EQ;
    TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* Haar measures of shape rings; integrability of bounded measurable         *)
(* functions that vanish outside a set of finite measure; continuity and     *)
(* integrability of the character and of the tent of a real shape ring.      *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_MIXED_SHAPE_RADON = prove
 (`!(rpl:I->bool) (cpl:I->bool) m.
     haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                  (mixed_shape_topology rpl cpl) m
     ==> radon_measure (mixed_shape_topology rpl cpl) m /\
         measure_carrier m = ring_carrier(mixed_shape_ring rpl cpl)`,
  SIMP_TAC[haar_measure; radon_measure; TOPSPACE_MIXED_SHAPE]);;

let MEASURE_REAL_INTEGRABLE_OF_CX = prove
 (`!(m:A measure_space) (r:A->real).
     measure_integrable m (\x. Cx(r x)) ==> measure_real_integrable m r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. Cx((r:A->real) x)`; `1`]
    MEASURE_INTEGRAL_COMPONENT) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; ARITH; GSYM RE_DEF; RE_CX; ETA_AX] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let MEASURE_REAL_INTEGRAL_ABS_LE = prove
 (`!(m:A measure_space) f g.
     measure_real_integrable m f /\ measure_real_integrable m g /\
     (!x. x IN measure_carrier m ==> abs(f x) <= g x)
     ==> abs(measure_real_integral m f) <= measure_real_integral m g`,
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_NEG; MEASURE_REAL_INTEGRAL_LE_AE;
    MEASURE_AE_TRIVIAL]);;

let MEASURE_INTEGRABLE_COMPLEX_NORM_DOMINATED = prove
 (`!(m:A measure_space) (g:A->complex) (h:A->real).
     measure_measurable m g /\ measure_real_integrable m h /\
     (!x. x IN measure_carrier m ==> norm(g x) <= h x)
     ==> measure_integrable m g`,
  MESON_TAC[MEASURE_INTEGRABLE_REAL_DOMINATED]);;

let MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT =
  prove
   (`!(top:A topology) (m:A measure_space) (f:A->complex) k.
       radon_measure top m /\ continuous_map (top,euclidean) f /\
       compact_in top k /\
       (!x. x IN topspace top /\ ~(x IN k) ==> f x = Cx(&0))
       ==> measure_integrable m f`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?B. !x:A. x IN k ==> norm((f:A->complex) x) <= B`
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `compact(IMAGE (f:A->complex) k)` MP_TAC THENL
       [ASM_SIMP_TAC[GSYM COMPACT_IN_EUCLIDEAN; IMAGE_COMPACT_IN];
        DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
        REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]];
      ALL_TAC] THEN
    ASM_SMT_TAC[MEASURE_INTEGRABLE_COMPLEX_NORM_DOMINATED;
      RADON_MEASURE_CONTINUOUS_MEASURABLE;
      MEASURE_REAL_INTEGRAL_INDICATOR_CONST; radon_measure; COMPLEX_NORM_0]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_SPFU_BASE = prove
 (`!(m:mixed_point measure_space)
   (h:mixed_point->complex).
     haar_measure (ring_additive_group (mixed_shape_ring ({}:I->bool) {}))
                  (mixed_shape_topology ({}:I->bool) {}) m /\
     measure_integral m h = Cx(&0)
     ==> h(ring_0 (mixed_shape_ring ({}:I->bool) {})) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_carrier (mixed_shape_ring ({}:I->bool) {}) =
    {ring_0 (mixed_shape_ring ({}:I->bool) {})}`
  ASSUME_TAC THENL
   [REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
                CARTESIAN_PRODUCT_EMPTY; CROSS_SING] THEN
    ASM_SMT_TAC[PAIR_EQ; RESTRICTION];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [radon_measure]) THEN
  SUBGOAL_THEN
   `measure_carrier (m:mixed_point measure_space) =
    {ring_0 (mixed_shape_ring ({}:I->bool) {})}`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[TOPSPACE_MIXED_SHAPE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_carrier (m:mixed_point measure_space) IN measure_finite m`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_IMP_COMPACT_IN; FINITE_SING];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_INTEGRAL_EQ_ON; MEASURE_INTEGRAL_CONST; COMPLEX_VEC_0;
    VECTOR_MUL_EQ_0; measure_null; RING_ADDITIVE_GROUP]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_PARAM_INTEGRAL_CONT = prove
 (`!(top:B topology) (m:B measure_space) (G:real->B->complex) (w:B->real)
    (k:B->bool).
     radon_measure top m /\
     continuous_map (prod_topology euclideanreal top,
                     (euclidean:complex topology))
                    (\z. G (FST z) (SND z)) /\
     continuous_map (top,euclideanreal) w /\ compact_in top k /\
     (!y. y IN topspace top /\ ~(y IN k) ==> w y = &0)
     ==> !t0. ((\t. measure_integral m (\y. G t y * Cx(w y))) -->
               measure_integral m (\y. G t0 y * Cx(w y))) (atreal t0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_carrier m = topspace(top:B topology)` ASSUME_TAC THENL
   [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[TOPSPACE_EUCLIDEANREAL; IN_UNIV] o
    MATCH_MP CONTINUOUS_MAP_SLICES) THEN
  SUBGOAL_THEN `!t. measure_integrable m
                  (\y:B. (G:real->B->complex) t y * Cx((w:B->real) y))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT;
     COMPLEX_MUL_RZERO; CONTINUOUS_MAP_COMPLEX_MUL; CONTINUOUS_MAP_CX];
    ALL_TAC] THEN
  X_GEN_TAC `t0:real` THEN
  REWRITE_TAC[LIM_ATREAL_AT] THEN ONCE_REWRITE_TAC[GSYM WITHIN_UNIV] THEN
  REWRITE_TAC[LIM_WITHIN_SEQUENTIALLY; o_DEF] THEN
  X_GEN_TAC `x:num->real^1` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `limit euclideanreal (\n. drop((x:num->real^1) n)) t0 sequentially`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_MAP_LIMIT; CONTINUOUS_MAP_DROP; LIMIT_EUCLIDEAN;
     o_DEF; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?B. &0 < B /\
        !t y. t IN t0 INSERT IMAGE (\n. drop((x:num->real^1) n)) (:num) /\
              y IN k ==> norm((G:real->B->complex) t y) <= B`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `compact(IMAGE (\z. (G:real->B->complex) (FST z) (SND z))
                    ((t0 INSERT IMAGE (\n. drop((x:num->real^1) n)) (:num))
                     CROSS k))`
    MP_TAC THENL
     [ASM_SMT_TAC[COMPACT_IN_EUCLIDEAN; IMAGE_COMPACT_IN; COMPACT_IN_CROSS;
        COMPACT_IN_SEQUENCE_WITH_LIMIT; TOPSPACE_EUCLIDEANREAL];
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      ASM_SIMP_TAC[BOUNDED_POS; FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS]];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_DOMINATED_CONVERGENCE THEN
  EXISTS_TAC `\y:B. B * abs((w:B->real) y)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`top:B topology`; `m:B measure_space`;
                   `\y:B. Cx(B * abs((w:B->real) y))`; `k:B->bool`]
                  MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT) THEN
    ASM_SIMP_TAC[REAL_ABS_0; REAL_MUL_RZERO] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[CONTINUOUS_MAP_CX; CONTINUOUS_MAP_REAL_LMUL;
       CONTINUOUS_MAP_REAL_ABS];
      SIMP_TAC[measure_integrable; DIMINDEX_2; FORALL_2; GSYM RE_DEF; RE_CX]];
    GEN_TAC THEN MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN BETA_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_CASES_TAC `(y:B) IN k` THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
      SUBGOAL_THEN `(w:B->real) y = &0` SUBST1_TAC THENL
       [ASM_SMT_TAC[]; REAL_ARITH_TAC]];
    MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_SMT_TAC[LIM_CONST;
      CONTINUOUS_MAP_LIMIT; o_DEF; LIMIT_EUCLIDEAN]]);;

let CONTINUOUS_MAP_CEXP_CHARACTER = prove
 (`!top (r:A->real).
     continuous_map (top,euclideanreal) r
     ==> continuous_map (top,(euclidean:complex topology))
          (\x. cexp(--(Cx(&2 * pi) * ii * Cx(r x))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CEXP THEN
  ASM_SIMP_TAC[COMPLEX_RING `--((a:complex) * b * c) = (--a * b) * c`;
    CONTINUOUS_MAP_COMPLEX_LMUL; CONTINUOUS_MAP_CX]);;

let CONTINUOUS_MAP_MIXED_SHAPE_COORDINATE = prove
 (`!(rpl:I->bool) (cpl:I->bool) v.
     v IN rpl
     ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
                        (\x. FST x v)`,
  SIMP_TAC[mixed_shape_topology; CONTINUOUS_MAP_FST_REAL_PRODUCT_PROJECTION]);;

let CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER = prove
 (`!(rpl:I->bool) (cpl:I->bool) (kk:I->real).
     FINITE rpl
     ==> continuous_map (mixed_shape_topology rpl cpl,
                         (euclidean:complex topology))
          (\x. cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * kk v)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_CEXP_CHARACTER THEN
  MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_SMT_TAC[CONTINUOUS_MAP_REAL_RMUL;
    CONTINUOUS_MAP_MIXED_SHAPE_COORDINATE]);;

let CONTINUOUS_MAP_MIXED_SHAPE_TENT = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     FINITE rpl
     ==> continuous_map (mixed_shape_topology rpl cpl,euclideanreal)
          (\x. product rpl (\v. max (&0) (&1 - abs(FST x v))))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_PRODUCT THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV;
    CONTINUOUS_MAP_REAL_SUB; CONTINUOUS_MAP_REAL_ABS;
    CONTINUOUS_MAP_MIXED_SHAPE_COORDINATE]);;

let COMPACT_IN_MIXED_SHAPE_BOX = prove
 (`!(rpl:I->bool).
     compact_in (mixed_shape_topology rpl {})
      (cartesian_product rpl (\v. real_interval[--(&1),&1]) CROSS
       cartesian_product {} (\v:I. (:complex)))`,
  ASM_SMT_TAC[mixed_shape_topology; COMPACT_IN_CROSS;
    COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL]);;

let SHAPE_TENT_ZERO_OUTSIDE_BOX = prove
 (`!(rpl:I->bool) x.
     FINITE rpl /\ x IN topspace(mixed_shape_topology rpl {}) /\
     ~(x IN cartesian_product rpl (\v. real_interval[--(&1),&1]) CROSS
            cartesian_product {} (\v:I. (:complex)))
     ==> product rpl (\v. max (&0) (&1 - abs(FST x v))) = &0`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY;
    TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
              o_DEF; TOPSPACE_EUCLIDEANREAL; IN_UNIV;
              IN_REAL_INTERVAL; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[PRODUCT_EQ_0]);;

let SHAPE_TENT_POS_LE = prove
 (`!(rpl:I->bool) (y:I->real).
     FINITE rpl ==> &0 <= product rpl (\v. max (&0) (&1 - abs(y v)))`,
  SIMP_TAC[PRODUCT_POS_LE; REAL_LE_MAX; REAL_LE_REFL]);;

let CONTINUOUS_MAP_MIXED_SHAPE_CX_TENT = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     FINITE rpl
     ==> continuous_map (mixed_shape_topology rpl cpl,euclidean)
          (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`,
  SIMP_TAC[CONTINUOUS_MAP_CX; CONTINUOUS_MAP_MIXED_SHAPE_TENT]);;

let SHAPE_TENT_SUPPORT_INTEGRABLE = prove
 (`!(rpl:I->bool) m (g:mixed_point->complex).
     FINITE rpl /\ radon_measure (mixed_shape_topology rpl {}) m /\
     continuous_map (mixed_shape_topology rpl {},euclidean) g /\
     (!x. x IN ring_carrier(mixed_shape_ring rpl {}) /\
          product rpl (\v. max (&0) (&1 - abs(FST x v))) = &0
          ==> g x = Cx(&0))
     ==> measure_integrable m g`,
  ASM_SMT_TAC[MEASURE_INTEGRABLE_CONTINUOUS_COMPACT_SUPPORT;
    COMPACT_IN_MIXED_SHAPE_BOX; SHAPE_TENT_ZERO_OUTSIDE_BOX;
    TOPSPACE_MIXED_SHAPE]);;

let SHAPE_TENT_REAL_INTEGRABLE = prove
 (`!(rpl:I->bool) m.
     FINITE rpl /\ radon_measure (mixed_shape_topology rpl {}) m
     ==> measure_real_integrable m
          (\x. product rpl (\v. max (&0) (&1 - abs(FST x v))))`,
  ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_OF_CX; SHAPE_TENT_SUPPORT_INTEGRABLE;
    CONTINUOUS_MAP_MIXED_SHAPE_CX_TENT]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_QCARR = prove
 (`!(s:I->bool) (cpl:I->bool) (a:I) (t:real) (y:mixed_point).
     y IN ring_carrier(mixed_shape_ring s cpl)
     ==> (RESTRICTION (a INSERT s) (\v. if v = a then t else FST y v),SND y)
         IN ring_carrier(mixed_shape_ring (a INSERT s) cpl)`,
  SIMP_TAC[FORALL_PAIR_THM; mixed_shape_ring; PROD_RING; PRODUCT_RING;
    REAL_RING_CLAUSES; IN_CROSS; IN_CARTESIAN_PRODUCT;
    IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_QPER = prove
 (`!(s:I->bool) (a:I) (t:real) (y:mixed_point).
     (RESTRICTION (a INSERT s)
       (\v. if v = a then t + &1 else FST y v),SND y) =
     (RESTRICTION (a INSERT s)
       (\w. if w = a
            then FST (RESTRICTION (a INSERT s)
                       (\v. if v = a then t else FST y v),SND y) w + &1
            else FST (RESTRICTION (a INSERT s)
                       (\v. if v = a then t else FST y v),SND y) w),
      SND (RESTRICTION (a INSERT s) (\v. if v = a then t else FST y v),
           SND y)) /\
     (!v. v IN s /\ ~(a IN s)
          ==> (RESTRICTION (a INSERT s)
                (\u. if u = a then t
                     else FST (RESTRICTION s (\w. if w = v then FST y w + &1
                                                  else FST y w),SND y) u),
               SND (RESTRICTION s (\w. if w = v then FST y w + &1
                                       else FST y w),SND y)) =
              (RESTRICTION (a INSERT s)
                (\w. if w = v
                     then FST (RESTRICTION (a INSERT s)
                                (\u. if u = a then t else FST y u),SND y) w +
                          &1
                     else FST (RESTRICTION (a INSERT s)
                                (\u. if u = a then t else FST y u),SND y) w),
               SND (RESTRICTION (a INSERT s)
                     (\u. if u = a then t else FST y u),SND y)))`,
  ASM_SMT_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_Q0 = prove
 (`!(s:I->bool) (cpl:I->bool) (a:I).
     (RESTRICTION (a INSERT s)
       (\v. if v = a then &0 else FST(ring_0(mixed_shape_ring s cpl)) v),
      SND(ring_0(mixed_shape_ring s cpl))) =
     ring_0(mixed_shape_ring (a INSERT s) cpl)`,
  REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
              PAIR_EQ; FUN_EQ_THM; RESTRICTION; IN_INSERT] THEN
  ASM_SMT_TAC[]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_QSUM = prove
 (`!(s:I->bool) (a:I) (t:real) (r:real) (y:mixed_point)
    (kk:mixed_point).
     FINITE s /\ ~(a IN s)
     ==> sum (a INSERT s)
          (\v. FST (RESTRICTION (a INSERT s)
                     (\v. if v = a then t else FST y v),SND y) v *
               FST (RESTRICTION (a INSERT s)
                     (\v. if v = a then r else FST kk v),SND kk) v) =
         t * r + sum s (\v. FST y v * FST kk v) /\
         product (a INSERT s)
          (\v. max (&0) (&1 - abs(FST (RESTRICTION (a INSERT s)
                     (\v. if v = a then t else FST y v),SND y) v))) =
         max (&0) (&1 - abs t) *
         product s (\v. max (&0) (&1 - abs(FST y v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SUM_CLAUSES; PRODUCT_CLAUSES; RESTRICTION; IN_INSERT] THEN
  ASM_SMT_TAC[SUM_EQ; PRODUCT_EQ]);;

let SHAPE_TENT_COEFF_INTEGRABLE = prove
 (`!(r:I->bool) (m:mixed_point measure_space)
    (h:mixed_point->complex) (kk:I->real).
     FINITE r /\ radon_measure (mixed_shape_topology r {}) m /\
     continuous_map (mixed_shape_topology r {},(euclidean:complex topology)) h
     ==> continuous_map (mixed_shape_topology r {},(euclidean:complex
       topology))
          (\x. h x * cexp(--(Cx(&2 * pi) * ii *
                             Cx(sum r (\v. FST x v * kk v)))) *
               Cx(product r (\v. max (&0) (&1 - abs(FST x v))))) /\
         measure_integrable m
          (\x. h x * cexp(--(Cx(&2 * pi) * ii *
                             Cx(sum r (\v. FST x v * kk v)))) *
               Cx(product r (\v. max (&0) (&1 - abs(FST x v)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_MUL;
                 CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER;
                 CONTINUOUS_MAP_MIXED_SHAPE_CX_TENT];
    ASM_SMT_TAC[SHAPE_TENT_SUPPORT_INTEGRABLE; COMPLEX_MUL_RZERO]]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_GCONT = prove
 (`!(s:I->bool) (a:I) (h:mixed_point->complex) (kk:I->real).
     FINITE s /\
     continuous_map (mixed_shape_topology (a INSERT s) {},
                     (euclidean:complex topology)) h
     ==> continuous_map (prod_topology euclideanreal
       (mixed_shape_topology s {}),
                         (euclidean:complex topology))
          (\z. h(RESTRICTION (a INSERT s)
                  (\v. if v = a then FST z else FST(SND z) v),SND(SND z)) *
               cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum s (\v. FST(SND z) v * kk v)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
    CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\z:real#mixed_point.
         (h:mixed_point->complex)
          (RESTRICTION (a INSERT s)
            (\v. if v = a then FST z else FST(SND z) v),SND(SND z))) =
      h o (\z. RESTRICTION (a INSERT s)
                 (\v. if v = a then FST z else FST(SND z) v),SND(SND z))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; SHAPE_REAL_INSERT_CONTINUOUS_MAP];
    SUBGOAL_THEN
     `(\z:real#mixed_point.
         cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum s (\v. FST(SND z) v * (kk:I->real) v))))) =
      (\x. cexp(--(Cx(&2 * pi) * ii * Cx(sum s (\v. FST x v * kk v))))) o
      SND`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER;
      CONTINUOUS_MAP_SND]]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_PHICONT = prove
 (`!(s:I->bool) (a:I) (h:mixed_point->complex) (kk:I->real)
    (m2:mixed_point measure_space).
     FINITE s /\ radon_measure (mixed_shape_topology s {}) m2 /\
     continuous_map (mixed_shape_topology (a INSERT s) {},
                     (euclidean:complex topology)) h
     ==> !t0. ((\t. measure_integral m2
                 (\y. (h(RESTRICTION (a INSERT s)
                          (\v. if v = a then t else FST y v),SND y) *
                       cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum s (\v. FST y v * kk v))))) *
                      Cx(product s (\v. max (&0) (&1 - abs(FST y v)))))) -->
               measure_integral m2
                 (\y. (h(RESTRICTION (a INSERT s)
                          (\v. if v = a then t0 else FST y v),SND y) *
                       cexp(--(Cx(&2 * pi) * ii *
                               Cx(sum s (\v. FST y v * kk v))))) *
                      Cx(product s (\v. max (&0) (&1 - abs(FST y v))))))
              (atreal t0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_PARAM_INTEGRAL_CONT THEN
  ASM_SMT_TAC[SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_GCONT;
    CONTINUOUS_MAP_MIXED_SHAPE_TENT; COMPACT_IN_MIXED_SHAPE_BOX;
    SHAPE_TENT_ZERO_OUTSIDE_BOX]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_CXCANCEL = prove
 (`!c (x:complex) y. &0 < c /\ x = y ==> Cx c * x = Cx(&0) ==> y = Cx(&0)`,
  ASM_SMT_TAC[COMPLEX_ENTIRE; CX_INJ]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_IEQ = prove
 (`!m (f:A->complex) g.
     (!x. x IN measure_carrier m ==> f x = g x)
     ==> measure_integral m f = measure_integral m g`,
  MESON_TAC[MEASURE_INTEGRAL_EQ_ON]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_SLINT = prove
 (`!(s:I->bool) (a:I) (h:mixed_point->complex) (kk:I->real)
    (m2:mixed_point measure_space) t.
     FINITE s /\ radon_measure (mixed_shape_topology s {}) m2 /\
     continuous_map (mixed_shape_topology (a INSERT s) {},
                     (euclidean:complex topology)) h
     ==> measure_integrable m2
          (\y. (h(RESTRICTION (a INSERT s)
                   (\v. if v = a then t else FST y v),SND y) *
                cexp(--(Cx(&2 * pi) * ii *
                        Cx(sum s (\v. FST y v * kk v))))) *
               Cx(product s (\v. max (&0) (&1 - abs(FST y v)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SHAPE_TENT_SUPPORT_INTEGRABLE THEN EXISTS_TAC `s:I->bool` THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_MIXED_SHAPE_CX_TENT] THEN
  MP_TAC(SPEC_ALL SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_GCONT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:real` o CONJUNCT1 o
    MATCH_MP CONTINUOUS_MAP_SLICES) THEN
  REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_FQ = prove
 (`!(s:I->bool) (a:I) (h:mixed_point->complex) t r
    (y:mixed_point) (k:mixed_point).
     FINITE s /\ ~(a IN s)
     ==> h(RESTRICTION (a INSERT s)
       (\v. if v = a then t else FST y v),SND y) *
         cexp(--(Cx(&2 * pi) * ii *
            Cx(sum (a INSERT s)
                (\v. FST (RESTRICTION (a INSERT s)
                           (\v. if v = a then t else FST y v),SND y) v *
                     FST (RESTRICTION (a INSERT s)
                           (\v. if v = a then r else FST k v),SND k) v)))) *
         Cx(product (a INSERT s)
             (\v. max (&0) (&1 - abs(FST (RESTRICTION (a INSERT s)
                      (\v. if v = a then t else FST y v),SND y) v)))) =
         (cexp(--(Cx(&2 * pi) * ii * Cx(t * r))) *
          Cx(max (&0) (&1 - abs t))) *
         ((h(RESTRICTION (a INSERT s) (\v. if v = a then t else FST y v),
             SND y) *
           cexp(--(Cx(&2 * pi) * ii * Cx(sum s (\v. FST y v * FST k v))))) *
          Cx(product s (\v. max (&0) (&1 - abs(FST y v)))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP
    SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_QSUM th]) THEN
  REWRITE_TAC[CX_ADD; COMPLEX_RING `--(c * ii * (x + y)) = --(c * ii * x) + --(c
    * ii * y)`; CEXP_ADD; CX_MUL] THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

let SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_PHICOEF = prove
 (`!(s:I->bool) (a:I) (m:mixed_point measure_space)
    (m1:real measure_space) (m2:mixed_point measure_space)
    (h:mixed_point->complex) (k:mixed_point) c.
     FINITE s /\ ~(a IN s) /\ &0 < c /\
     haar_measure (ring_additive_group real_ring) euclideanreal m1 /\
     radon_measure (mixed_shape_topology s {}) m2 /\
     radon_measure (mixed_shape_topology (a INSERT s) {}) m /\
     continuous_map (mixed_shape_topology (a INSERT s) {},
                     (euclidean:complex topology)) h /\
     (!p1 p2. (p1,p2) IN ring_carrier(mixed_shape_ring (a INSERT s) {})
              ==> h(RESTRICTION (a INSERT s)
                     (\w. if w = a then p1 w + &1 else p1 w),p2) = h(p1,p2))
                       /\
     (!f. continuous_map (mixed_shape_topology (a INSERT s) {},
                          (euclidean:complex topology)) f /\
          measure_integrable m f
          ==> measure_integral m f =
              Cx c * measure_integral m1
               (\t. measure_integral m2
                     (\y. f(RESTRICTION (a INSERT s)
                             (\v. if v = a then t else FST y v),SND y)))) /\
     (!kk. kk IN ring_carrier(mixed_shape_ring (a INSERT s) {}) /\
           (!v. v IN a INSERT s ==> integer(FST kk v))
           ==> measure_integral m
                (\x. h x *
                     cexp(--(Cx(&2 * pi) * ii *
                             Cx(sum (a INSERT s) (\v. FST x v * FST kk v)))) *
                     Cx(product (a INSERT s)
                         (\v. max (&0) (&1 - abs(FST x v))))) = Cx(&0)) /\
     k IN ring_carrier(mixed_shape_ring s {}) /\
     (!v. v IN s ==> integer(FST k v))
     ==> measure_integral m2
          (\y. (h(RESTRICTION (a INSERT s)
                   (\v. if v = a then &0 else FST y v),SND y) *
                cexp(--(Cx(&2 * pi) * ii *
                        Cx(sum s (\v. FST y v * FST k v))))) *
               Cx(product s (\v. max (&0) (&1 - abs(FST y v))))) = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_carrier m2 = ring_carrier(mixed_shape_ring (s:I->bool) {})`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[radon_measure; TOPSPACE_MIXED_SHAPE]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`m1:real measure_space`;
    `\t. measure_integral (m2:mixed_point measure_space)
          (\y. ((h:mixed_point->complex)
                 (RESTRICTION (a INSERT s)
                   (\v. if v = a then t else FST y v),SND y) *
                cexp(--(Cx(&2 * pi) * ii *
                        Cx(sum (s:I->bool)
                             (\v. FST y v *
                                  FST (k:mixed_point) v))))) *
               Cx(product s (\v. max (&0) (&1 - abs(FST y v)))))`]
   SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_HAAR_TENT_COEFF_ZERO) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_PHICONT];
    X_GEN_TAC `t:real` THEN MATCH_MP_TAC SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_IEQ
      THEN
    X_GEN_TAC `y:mixed_point` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_QPER)] THEN
    ASM_SMT_TAC[SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_QCARR];
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
     `(RESTRICTION (a INSERT s)
        (\v. if v = a then r else FST (k:mixed_point) v),SND k)`)
           THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_QCARR] THEN
      ASM_SMT_TAC[RESTRICTION];
      ALL_TAC] THEN
    DISCH_THEN(fun th ->
      let f = rand(lhs(concl th)) in
      MP_TAC th THEN
      FIRST_X_ASSUM(MP_TAC o SPEC f)) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SHAPE_TENT_COEFF_INTEGRABLE; FINITE_INSERT];
       ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_CXCANCEL THEN
      ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_IEQ THEN X_GEN_TAC `t:real`
      THEN DISCH_TAC THEN
    BETA_TAC THEN
    SUBGOAL_THEN `FINITE (s:I->bool) /\ ~((a:I) IN s)`
     (fun th -> REWRITE_TAC[REWRITE_RULE[] (MATCH_MP
       SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_FQ th)]) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL;
      SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_SLINT; COMPLEX_MUL_AC]]);;

(* ------------------------------------------------------------------------- *)
(* Fourier uniqueness for periodic functions on a real shape ring.           *)
(* ------------------------------------------------------------------------- *)

let SHAPE_PERIODIC_FOURIER_UNIQUE =
  prove
   (`!(rpl:I->bool) (m:mixed_point measure_space)
     (h:mixed_point->complex).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) h /\
       (!x v. x IN ring_carrier(mixed_shape_ring rpl {}) /\ v IN rpl
              ==> h(RESTRICTION rpl
                     (\w. if w = v then FST x w + &1 else FST x w),
                    SND x) = h x) /\
       (!k. k IN ring_carrier(mixed_shape_ring rpl {}) /\
            (!v. v IN rpl ==> integer(FST k v))
            ==> measure_integral m
                 (\x. h x *
                      cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum rpl (\v. FST x v * FST k v)))) *
                      Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
                Cx(&0))
       ==> h(ring_0(mixed_shape_ring rpl {})) = Cx(&0)`,
    ONCE_REWRITE_TAC[IMP_CONJ] THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [ASM_SMT_TAC[SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_SPFU_BASE; RING_0;
        SUM_CLAUSES; PRODUCT_CLAUSES; COMPLEX_MUL_RZERO;
        COMPLEX_NEG_0; CEXP_0; COMPLEX_MUL_RID];
      MAP_EVERY X_GEN_TAC [`a:I`; `s:I->bool`] THEN STRIP_TAC THEN
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      X_CHOOSE_TAC `m1:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
      MP_TAC(ISPECL [`s:I->bool`; `{}:I->bool`]
             HAAR_MEASURE_MIXED_SHAPE_EXISTS) THEN
      ASM_REWRITE_TAC[FINITE_EMPTY] THEN
      DISCH_THEN(X_CHOOSE_TAC `m2:mixed_point measure_space`) THEN
      SUBGOAL_THEN
       `radon_measure (mixed_shape_topology (s:I->bool) {}) m2 /\
        radon_measure (mixed_shape_topology ((a:I) INSERT s) {}) m`
      STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[haar_measure]; ALL_TAC] THEN
      MP_TAC(ISPECL [`(a:I) INSERT s`; `{}:I->bool`; `a:I`;
                     `m:mixed_point measure_space`; `m1:real measure_space`;
                     `m2:mixed_point measure_space`]
                    SHAPE_REAL_SPLIT_INTEGRAL) THEN
      SUBGOAL_THEN `((a:I) INSERT s) DELETE a = s`
        (fun th -> REWRITE_TAC[th]) THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT] THEN
      DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`m2:mixed_point measure_space`;
        `\y:mixed_point.
           (h:mixed_point->complex)
            (RESTRICTION ((a:I) INSERT s) (\v. if v = a then &0 else FST y v),
             SND y)`]) THEN
      REWRITE_TAC[SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_Q0] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
        EXISTS_TAC `mixed_shape_topology ((a:I) INSERT s) {}` THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `&0` (CONJUNCT1(MATCH_MP CONTINUOUS_MAP_SLICES
         (ISPECL [`s:I->bool`; `{}:I->bool`; `a:I`]
           SHAPE_REAL_INSERT_CONTINUOUS_MAP)))) THEN
        REWRITE_TAC[TOPSPACE_EUCLIDEANREAL; IN_UNIV];
        MAP_EVERY X_GEN_TAC [`y:mixed_point`; `v:I`] THEN
        STRIP_TAC THEN
        MP_TAC(REWRITE_RULE[] (SPECL [`s:I->bool`; `a:I`; `&0:real`;
                                      `y:mixed_point`]
                                        SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_QPER))
                                        THEN
        DISCH_THEN(MP_TAC o SPEC `v:I` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN SUBST1_TAC THEN
        FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[FORALL_PAIR_THM]) THEN
        ASM_SIMP_TAC[SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_QCARR; IN_INSERT];
        X_GEN_TAC `k:mixed_point` THEN STRIP_TAC THEN
        MP_TAC(SPEC_ALL SHAPE_PERIODIC_FOURIER_UNIQUE_AU3_PHICOEF) THEN
        ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
         [CONJ_TAC THENL
           [REPEAT STRIP_TAC THEN
            FIRST_X_ASSUM(MP_TAC o SPECL [`(p1:I->real,p2:I->complex)`;
              `a:I`]) THEN
            ASM_REWRITE_TAC[IN_INSERT];
            ASM_SIMP_TAC[]];
          SIMP_TAC[COMPLEX_MUL_ASSOC]]]]);;

let PRODUCT_SUM_CARTESIAN_PRODUCT_AU3_CART_INSERT_IMAGE = prove
 (`!a k (s:K->A->bool).
        ~(a IN k)
        ==> cartesian_product (a INSERT k) s =
            IMAGE (\(u,x). \i. if i = a then u else x i)
                  {u,x | u IN s a /\ x IN cartesian_product k s}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; EXISTS_PAIR_THM;
    IN_ELIM_PAIR_THM; cartesian_product; IN_ELIM_THM; EXTENSIONAL;
    IN_INSERT] THEN
  X_GEN_TAC `y:K->A` THEN EQ_TAC THENL
   [STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(y:K->A) a`;
     `\i. if i = a then ARB else (y:K->A) i`]
    THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Periodization of a decaying function on the real shape ring.              *)
(* For finite rpl, f continuous on the shape ring of rpl and {} with         *)
(* norm(f x) <= C * product(1 / (1 + abs x_v)^2), the periodization          *)
(* F x = family_sum over the integer points n of f(x + n) is defined         *)
(* everywhere (SHAPE_PERIODIZATION_USUMMABLE), 1-periodic in every real      *)
(* coordinate (SHAPE_PERIODIZATION_PERIODIC) and continuous                  *)
(* (SHAPE_PERIODIZATION_CONTINUOUS); for a Haar measure m and an integer     *)
(* point k its Fourier coefficient with the tent weight is the Fourier       *)
(* transform of f at k (SHAPE_PERIODIZATION_FOURIER_COEFF: the tent sums     *)
(* over the integer translates form a partition of unity).                   *)
(* ------------------------------------------------------------------------- *)

let PRODUCT_SUM_CARTESIAN_PRODUCT =
  prove
   (`!k (s:K->A->bool) (f:K->A->real).
          FINITE k /\ (!i. i IN k ==> FINITE(s i))
          ==> product k (\i. sum (s i) (f i)) =
              sum (cartesian_product k s) (\x. product k (\i. f i (x i)))`,
    GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
    REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`k:K->bool`,`k:K->bool`) THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC[PRODUCT_CLAUSES; CARTESIAN_PRODUCT_EMPTY; SUM_SING];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:K`; `k:K->bool`] THEN STRIP_TAC THEN
    REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[PRODUCT_CLAUSES;
                 PRODUCT_SUM_CARTESIAN_PRODUCT_AU3_CART_INSERT_IMAGE] THEN
    SUBGOAL_THEN `FINITE(cartesian_product k (s:K->A->bool))` ASSUME_TAC THENL
     [REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN ASM_SMT_TAC[FINITE_SUBSET];
      ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; FUN_EQ_THM] THEN
      ASM_SMT_TAC[CARTESIAN_PRODUCT_EQ_MEMBERS];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[o_DEF; GSYM SUM_RMUL; GSYM SUM_LMUL] THEN
    MP_TAC(ISPECL
     [`(s:K->A->bool) a`; `\u:A. cartesian_product k (s:K->A->bool)`;
      `\u:A x:K->A. (f:K->A->real) a u * product k (\i. f i (x i))`]
     SUM_SUM_PRODUCT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    ASM_SMT_TAC[PRODUCT_EQ]);;

let SHAPE_RING_REPLACE_REAL_IN = prove
 (`!(rpl:I->bool) (x:mixed_point) (g:I->real).
     x IN ring_carrier(mixed_shape_ring rpl {})
     ==> (RESTRICTION rpl g, SND x) IN ring_carrier(mixed_shape_ring rpl {})`,
  ASM_SMT_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING;
    IN_CROSS; REAL_RING_CLAUSES; IN_CARTESIAN_PRODUCT;
    IN; RESTRICTION_IN_EXTENSIONAL]);;

let SHAPE_DECAY_PRODUCT_RESTRICTION = prove
 (`!(s:I->bool) (g:I->real).
     product s (\v. inv((&1 + abs(RESTRICTION s g v)) pow 2)) =
     product s (\v. inv((&1 + abs(g v)) pow 2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC[RESTRICTION]);;

let SUM_CARTESIAN_PRODUCT_PRODUCT_LE = prove
 (`!(k:I->bool) (w:I->int->real) (B:I->real) (tt:(I->int)->bool).
     FINITE k /\
     (!v i. v IN k ==> &0 <= w v i) /\
     (!v u. v IN k /\ FINITE u ==> sum u (w v) <= B v) /\
     FINITE tt /\ tt SUBSET cartesian_product k (\v. (:int))
     ==> sum tt (\n. product k (\v. w v (n v))) <= product k B`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (cartesian_product k (\v. IMAGE (\n:I->int. n v) tt))
        (\n. product k (\v. (w:I->int->real) v (n v)))` THEN
  CONJ_TAC THENL
  [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN ASM_SMT_TAC[FINITE_IMAGE;
      FINITE_SUBSET];
    ASM_SMT_TAC[IN_CARTESIAN_PRODUCT; IN_IMAGE];
    ASM_SMT_TAC[PRODUCT_POS_LE]];
   ASM_SMT_TAC[PRODUCT_SUM_CARTESIAN_PRODUCT; FINITE_IMAGE; PRODUCT_LE;
     SUM_POS_LE]]);;

let SHAPE_TRANSLATION_CONTINUOUS_MAP = prove
 (`!(rpl:I->bool) (c:I->real).
     continuous_map (mixed_shape_topology rpl {},mixed_shape_topology rpl {})
       (\x:mixed_point. (RESTRICTION rpl (\v. FST x v + c v),
                                    SND x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mixed_shape_topology; CONTINUOUS_MAP_PAIRWISE; o_DEF; ETA_AX;
    CONTINUOUS_MAP_SND] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `v:I` THEN DISCH_TAC THEN ASM_SIMP_TAC[RESTRICTION] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_ADD THEN
  REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
  SUBGOAL_THEN `(\x:mixed_point. FST x v) = (\y:I->real. y v) o FST`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_FST;
    CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

let CONTINUOUS_MAP_SHAPE_TRANSLATE = prove
 (`!(rpl:I->bool) (top:A topology) f (c:I->real).
     continuous_map (mixed_shape_topology rpl {},top) f
     ==> continuous_map (mixed_shape_topology rpl {},top)
          (\x. f(RESTRICTION rpl (\v. FST x v + c v), SND x))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
  EXISTS_TAC `mixed_shape_topology (rpl:I->bool) {}` THEN
  ASM_REWRITE_TAC[SHAPE_TRANSLATION_CONTINUOUS_MAP]);;

let REAL_DECAY_SHIFT_LE = prove
 (`!t i N:real.
     abs t <= N
     ==> inv((&1 + abs(t + i)) pow 2) <=
         (&1 + N) pow 2 * inv((&1 + abs i) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 + abs i <= (&1 + (N:real)) * (&1 + abs(t + i))` ASSUME_TAC
      THENL
  [SUBGOAL_THEN `&0 <= (N:real) * abs(t + i)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
   ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + N) pow 2 * inv((&1 + abs i) pow 2) =
                inv(((&1 + abs i) / (&1 + N)) pow 2)` SUBST1_TAC THENL
  [MATCH_MP_TAC(REAL_FIELD `~((a:real) = &0) /\ ~((b:real) = &0)
                 ==> b pow 2 * inv(a pow 2) = inv((a / b) pow 2)`) THEN
   ASM_REAL_ARITH_TAC;
   ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_INV2; REAL_POW_LT; REAL_LT_DIV; REAL_POW_LE2;
    REAL_LE_LDIV_EQ]);;

let SHAPE_DECAY_TRANSLATE_BOUND = prove
 (`!(rpl:I->bool) (f:mixed_point->complex) (C:real) (N:real)
    (n:I->int) (x:mixed_point).
     FINITE rpl /\
     (!x. x IN ring_carrier(mixed_shape_ring rpl {})
          ==> norm(f x) <=
              C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))) /\
     x IN ring_carrier(mixed_shape_ring rpl {}) /\
     (!v. v IN rpl ==> abs(FST x v) <= N)
     ==> norm(f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) <=
         abs C * product rpl (\v. (&1 + N) pow 2 *
                                  inv((&1 + abs(real_of_int(n v))) pow 2))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `(RESTRICTION rpl (\v. FST (x:mixed_point) v +
                          real_of_int((n:I->int) v)), SND x)`) THEN
  ASM_SIMP_TAC[SHAPE_RING_REPLACE_REAL_IN;
               SHAPE_DECAY_PRODUCT_RESTRICTION] THEN
  MATCH_MP_TAC(REAL_ARITH `(y:real) <= z ==> n <= y ==> n <= z`) THEN
  TRANS_TAC REAL_LE_TRANS
   `abs C *
    product rpl (\v. inv((&1 + abs(FST (x:mixed_point) v +
                                   real_of_int((n:I->int) v))) pow 2))` THEN
  ASM_SMT_TAC[PRODUCT_POS_LE; REAL_LE_INV; REAL_POW_LE;
    REAL_LE_LMUL; PRODUCT_LE; REAL_DECAY_SHIFT_LE]);;

let SHAPE_DECAY_PRODUCT_USUMMABLE =
  let AU3_ABS_ONE_ABS = REAL_ARITH `!z:real. abs(&1 + abs z) = &1 + abs z` in
  prove
   (`!(rpl:I->bool) (A:real) (kk:real).
       FINITE rpl /\ &0 <= A /\ &0 <= kk
       ==> family_summable (cartesian_product rpl (\v:I. (:int)))
             (\n. Cx(A * product rpl
                           (\v. kk * inv((&1 + abs(real_of_int(n v))) pow
                               2))))`,
    REPEAT STRIP_TAC THEN
    MP_TAC USUMMABLE_INT_DECAY2 THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; SUBSET_UNIV; COMPLEX_NORM_CX;
                REAL_ABS_INV;
                REAL_ABS_POW; AU3_ABS_ONE_ABS] THEN
    DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
    EXISTS_TAC `A * product rpl (\v:I. kk * b)` THEN
    X_GEN_TAC `tt:(I->int)->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!n:I->int. &0 <= product rpl
                  (\v. kk * inv((&1 + abs(real_of_int(n v))) pow 2))`
    ASSUME_TAC THENL
    [GEN_TAC THEN MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
     REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
     ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ARITH `&0 <= (x:real) ==> abs x = x`] THEN
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`rpl:I->bool`;
      `\v:I (i:int). kk * inv((&1 + abs(real_of_int i)) pow 2)`;
      `\v:I. (kk:real) * (b:real)`; `tt:(I->int)->bool`]
          SUM_CARTESIAN_PRODUCT_PRODUCT_LE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
    [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
     REPEAT STRIP_TAC THEN REWRITE_TAC[SUM_LMUL] THEN
     MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]]);;

let SHAPE_PERIODIZATION_PERIODIC = prove
 (`!(rpl:I->bool) (f:mixed_point->complex)
   (x:mixed_point) (w:I).
     w IN rpl
     ==> family_sum (cartesian_product rpl (\v:I. (:int)))
           (\n. f(RESTRICTION rpl
                   (\v. (if v = w then FST x v + &1 else FST x v) +
                        real_of_int(n v)),
                  SND x)) =
         family_sum (cartesian_product rpl (\v:I. (:int)))
           (\n. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)),
                  SND x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `IMAGE (\n:I->int. RESTRICTION rpl (\v. if v = w then n v + &1 else n v))
          (cartesian_product rpl (\v:I. (:int))) =
    cartesian_product rpl (\v:I. (:int))`
  ASSUME_TAC THENL
  [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_CARTESIAN_PRODUCT; EXTENSIONAL;
               IN_ELIM_THM; IN_UNIV] THEN
   X_GEN_TAC `b:I->int` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `a:I->int` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[RESTRICTION];
    DISCH_TAC THEN
    EXISTS_TAC `RESTRICTION rpl (\v. if v = w then (b:I->int) v - &1
                                     else b v)` THEN
    ASM_SMT_TAC[RESTRICTION; FUN_EQ_THM]];
   ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n:I->int. RESTRICTION rpl (\v. if v = w then n v + &1 else n v)`;
    `cartesian_product rpl (\v:I. (:int))`;
    `\n:I->int. (f:mixed_point->complex)
        (RESTRICTION rpl (\v. FST (x:mixed_point) v +
                              real_of_int(n v)), SND x)`]
   FAMILY_SUM_REINDEX) THEN
  ANTS_TAC THENL
  [MAP_EVERY X_GEN_TAC [`a:I->int`; `b:I->int`] THEN
   REWRITE_TAC[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM; IN_UNIV] THEN
   ASM_SMT_TAC[FUN_EQ_THM; RESTRICTION];
   ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
  X_GEN_TAC `n:I->int` THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[PAIR_EQ; FUN_EQ_THM; RESTRICTION]);;

let SHAPE_PERIODIZATION_USUMMABLE =
  let AU3_ABS_ONE_ABS = REAL_ARITH `!z:real. abs(&1 + abs z) = &1 + abs z` in
  prove
   (`!(rpl:I->bool) (f:mixed_point->complex) (C:real).
       FINITE rpl /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2)))
       ==> !x. x IN ring_carrier(mixed_shape_ring rpl {})
               ==> family_summable (cartesian_product rpl (\v:I. (:int)))
                     (\n. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)),
                            SND x))`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `!t:real. ?b. !u. FINITE u
                ==> sum u (\i:int. inv((&1 + abs(t + real_of_int i)) pow 2))
                    <= b`
    MP_TAC THENL
    [X_GEN_TAC `t:real` THEN
     MP_TAC(ISPECL [`\y:real. Cx(inv((&1 + abs y) pow 2))`; `&1:real`]
       LINE_PERIODIZATION_USUMMABLE) THEN
     REWRITE_TAC[COMPLEX_NORM_CX; REAL_MUL_LID; REAL_ABS_INV; REAL_ABS_POW;
                 AU3_ABS_ONE_ABS; REAL_LE_REFL] THEN
     DISCH_THEN(MP_TAC o SPEC `t:real`) THEN
     REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; SUBSET_UNIV; COMPLEX_NORM_CX;
                 REAL_ABS_INV;
                 REAL_ABS_POW; AU3_ABS_ONE_ABS];
     REWRITE_TAC[SKOLEM_THM] THEN
     DISCH_THEN(X_CHOOSE_TAC `bb:real->real`)] THEN
    REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED] THEN
    EXISTS_TAC `abs C * product rpl (\v. bb(FST (x:mixed_point) v))`
        THEN
    X_GEN_TAC `tt:(I->int)->bool` THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum tt (\n:I->int. abs C *
         product rpl (\v. inv((&1 + abs(FST (x:mixed_point) v +
                                        real_of_int(n v))) pow 2)))` THEN
    CONJ_TAC THENL
    [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
     X_GEN_TAC `n:I->int` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC
      `(RESTRICTION rpl (\v. FST (x:mixed_point) v +
                             real_of_int((n:I->int) v)), SND x)`) THEN
     ASM_SIMP_TAC[SHAPE_RING_REPLACE_REAL_IN; SHAPE_DECAY_PRODUCT_RESTRICTION]
         THEN
     MATCH_MP_TAC(REAL_ARITH `(x:real) <= y ==> (n:real) <= x ==> n <= y`) THEN
     MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN
      MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
     REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
     REWRITE_TAC[REAL_ABS_POS] THEN
     MP_TAC(ISPECL
      [`rpl:I->bool`;
       `\v (i:int). inv((&1 + abs(FST (x:mixed_point) v +
                                   real_of_int i)) pow 2)`;
       `\v. bb(FST (x:mixed_point) v):real`;
       `tt:(I->int)->bool`] SUM_CARTESIAN_PRODUCT_PRODUCT_LE) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
     ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN
     MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC]);;

let FAMILY_SUM_UNIFORM_MTEST_ALL = prove
 (`!(L:B->bool) (g:A->B->complex) (G:B->real) (S:A->bool).
     family_summable L (\n. Cx(G n)) /\
     (!x n. x IN S /\ n IN L ==> norm(g x n) <= G n)
     ==> !e. &0 < e
             ==> ?t. FINITE t /\ t SUBSET L /\
                     !w x. FINITE w /\ t SUBSET w /\ w SUBSET L /\ x IN S
                           ==> norm(vsum w (g x) - family_sum L (g x)) <= e`,
  ASM_SMT_TAC[FAMILY_SUMMABLE_CX; FAMILY_SUM_COMPARISON_UNIFORM; dist]);;

let FAMILY_SUM_CONTINUOUS_MAP_MTEST = prove
 (`!(top:A topology) (L:B->bool) (g:A->B->complex) (G:B->real).
     family_summable L (\n. Cx(G n)) /\
     (!n. n IN L ==> continuous_map (top,euclidean) (\x. g x n)) /\
     (!x n. x IN topspace top /\ n IN L ==> norm(g x n) <= G n)
     ==> continuous_map (top,euclidean) (\x. family_sum L (g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:B->bool`; `g:A->B->complex`; `G:B->real`;
                 `topspace top:A->bool`] FAMILY_SUM_UNIFORM_MTEST_ALL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o GEN `M:num` o SPEC `inv(&M + &1:real)`) THEN
  REWRITE_TAC[REAL_LT_INV_EQ; REAL_ARITH `&0 < &M + &1:real`; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `tt:num->B->bool`) THEN
  REWRITE_TAC[GSYM MTOPOLOGY_EUCLIDEAN_METRIC] THEN
  MATCH_MP_TAC(INST_TYPE [`:num`,`:K`] CONTINUOUS_MAP_UNIFORM_LIMIT) THEN
  EXISTS_TAC `sequentially` THEN
  EXISTS_TAC `\M:num x:A. vsum ((tt:num->B->bool) M) ((g:A->B->complex) x)`
  THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; MTOPOLOGY_EUCLIDEAN_METRIC;
              EUCLIDEAN_METRIC; IN_UNIV] THEN
  CONJ_TAC THENL
  [ASM_SMT_TAC[ALWAYS_EVENTUALLY; CONTINUOUS_MAP_VSUM];
   X_GEN_TAC `e:real` THEN DISCH_TAC THEN
   MP_TAC(SPEC `e:real` REAL_ARCH_INV) THEN ASM_REWRITE_TAC[] THEN
   DISCH_THEN(X_CHOOSE_THEN `M0:num` STRIP_ASSUME_TAC) THEN
   REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `M0:num` THEN
   X_GEN_TAC `M:num` THEN DISCH_TAC THEN
   X_GEN_TAC `x:A` THEN DISCH_TAC THEN
   FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `M:num`) THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`(tt:num->B->bool) M`; `x:A`]) THEN
   ASM_REWRITE_TAC[dist; SUBSET_REFL] THEN
   MATCH_MP_TAC(REAL_ARITH `(b:real) < e ==> a <= b ==> a < e`) THEN
   TRANS_TAC REAL_LET_TRANS `inv(&M0)` THEN ASM_SMT_TAC[REAL_LE_INV2]]);;

let SHAPE_PERIODIZATION_CONTINUOUS =
  prove
   (`!(rpl:I->bool) (f:mixed_point->complex) (C:real).
       FINITE rpl /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) f /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2)))
       ==> continuous_map (mixed_shape_topology rpl {},
                           (euclidean:complex topology))
            (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                   (\n. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)),
                          SND x)))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_LOCALLY THEN
    X_GEN_TAC `x0:mixed_point` THEN DISCH_TAC THEN
    ABBREV_TAC `N = sum rpl (\v. abs(FST (x0:mixed_point) v)) + &1` THEN
    ABBREV_TAC
     `U = {x | x IN topspace(mixed_shape_topology rpl {}) /\
               sum rpl (\v. abs(FST (x:mixed_point) v)) < N}` THEN
    EXISTS_TAC `U:mixed_point->bool` THEN
    SUBGOAL_THEN `!x:mixed_point v. x IN U /\ v IN rpl ==> abs(FST x v) <= N`
    ASSUME_TAC THENL
    [EXPAND_TAC "U" THEN ASM_SMT_TAC[SUM_POS_BOUND];
     ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (N:real)` ASSUME_TAC THENL
    [ASM_SMT_TAC[SUM_POS_LE];
     ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
    [SUBGOAL_THEN
      `continuous_map (mixed_shape_topology rpl {},euclideanreal)
         (\x:mixed_point. sum rpl (\v. abs(FST x v)))` MP_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_SMT_TAC[CONTINUOUS_MAP_REAL_ABS;
       CONTINUOUS_MAP_MIXED_SHAPE_COORDINATE];
      ASM_SMT_TAC[CONTINUOUS_MAP_UPPER_LOWER_SEMICONTINUOUS_LTE]];
     EXPAND_TAC "U" THEN ASM_SMT_TAC[];
     ALL_TAC] THEN
    MATCH_MP_TAC FAMILY_SUM_CONTINUOUS_MAP_MTEST THEN
    EXISTS_TAC
     `\n:I->int. abs C * product rpl
        (\v:I. (&1 + N) pow 2 * inv((&1 + abs(real_of_int(n v))) pow 2))` THEN
    REWRITE_TAC[TOPSPACE_SUBTOPOLOGY; IN_INTER; TOPSPACE_MIXED_SHAPE] THEN
    REPEAT CONJ_TAC THENL
    [MATCH_MP_TAC SHAPE_DECAY_PRODUCT_USUMMABLE THEN
     ASM_SIMP_TAC[REAL_ABS_POS; REAL_POW_LE;
                  REAL_ARITH `&0 <= (N:real) ==> &0 <= &1 + N`];
     X_GEN_TAC `n:I->int` THEN DISCH_TAC THEN
     MATCH_MP_TAC CONTINUOUS_MAP_FROM_SUBTOPOLOGY THEN
     ASM_SIMP_TAC[CONTINUOUS_MAP_SHAPE_TRANSLATE];
     REPEAT GEN_TAC THEN
     STRIP_TAC THEN MATCH_MP_TAC SHAPE_DECAY_TRANSLATE_BOUND THEN
     ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The tents of the integer translates form a partition of unity; integer    *)
(* translation leaves the Haar integral of a real shape ring unchanged;      *)
(* integral and family sum are exchanged under an integrable majorant of the *)
(* tails (MEASURE_INTEGRAL_FAMILY_SUMS).                                     *)
(* ------------------------------------------------------------------------- *)

let CEXP_CHARACTER_SUM_INT_SHIFT = prove
 (`!(rpl:I->bool) (a:I->real) (n:I->int) (k:I->int).
     FINITE rpl
     ==> cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. (a v + real_of_int(n v)) *
                                 real_of_int(k v))))) =
         cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. a v * real_of_int(k v)))))`,
  SIMP_TAC[REAL_ADD_RDISTRIB; SUM_ADD; CX_ADD; COMPLEX_ADD_LDISTRIB;
           COMPLEX_NEG_ADD; CEXP_ADD; CEXP_CHARACTER_INTEGER; INTEGER_SUM;
           INTEGER_MUL; INTEGER_REAL_OF_INT; COMPLEX_MUL_RID]);;

let TENT_PARTITION_REAL = prove
 (`!t:real. ?a:int.
     !u. FINITE u /\ a IN u /\ (a + &1) IN u
         ==> sum u (\i. max (&0) (&1 - abs(t - real_of_int i))) = &1`,
  GEN_TAC THEN EXISTS_TAC `int_of_real(floor t)` THEN
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = int_of_real(floor t)` THEN
  MP_TAC(SPEC `t:real` FLOOR) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\i:int. max (&0) (&1 - abs(t - real_of_int i))`;
                 `{a:int, a + &1}`; `u:int->bool`] SUM_SUPERSET) THEN
  ASM_SMT_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; REAL_OF_INT_OF_REAL]);;

let TENT_PARTITION_REAL_SUPPORT = prove
 (`!t:real. ?a:int.
     (!u. FINITE u /\ a IN u /\ (a + &1) IN u
          ==> sum u (\i. max (&0) (&1 - abs(t - real_of_int i))) = &1) /\
     (!i. ~(i = a) /\ ~(i = a + &1)
          ==> max (&0) (&1 - abs(t - real_of_int i)) = &0)`,
  GEN_TAC THEN MP_TAC(SPEC `t:real`
    TENT_PARTITION_REAL) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:int` THEN
  DISCH_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:int` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `{a:int, a + &1}`) THEN
  ASM_SMT_TAC[FINITE_INSERT; FINITE_EMPTY; SUM_CLAUSES]);;

let SHAPE_TENT_PARTITION = prove
 (`!(rpl:I->bool) (y:I->real).
     FINITE rpl
     ==> ?P. FINITE P /\ P SUBSET cartesian_product rpl (\v:I. (:int)) /\
             !u. FINITE u /\ P SUBSET u /\
                 u SUBSET cartesian_product rpl (\v:I. (:int))
                 ==> sum u (\n. product rpl
                          (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) =
                     &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(GEN `t:real` (SPEC `t:real`
    TENT_PARTITION_REAL_SUPPORT)) THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM; FORALL_AND_THM] THEN
  X_GEN_TAC `a:real->int` THEN STRIP_TAC THEN
  EXISTS_TAC `cartesian_product rpl
                (\v:I. {(a:real->int)((y:I->real) v), a(y v) + &1})` THEN
  SUBGOAL_THEN
   `FINITE(cartesian_product rpl (\v:I. {(a:real->int)((y:I->real) v), a(y v)
       + &1}))`
  ASSUME_TAC THENL
  [REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN ASM_SMT_TAC[FINITE_INSERT;
     FINITE_EMPTY; FINITE_SUBSET];
   ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
  [REWRITE_TAC[SUBSET; IN_CARTESIAN_PRODUCT; IN_UNIV] THEN MESON_TAC[];
   ALL_TAC] THEN
  X_GEN_TAC `u:(I->int)->bool` THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n:I->int. product rpl
       (\v. max (&0) (&1 - abs((y:I->real) v - real_of_int(n v))))`;
    `cartesian_product rpl (\v:I. {(a:real->int)((y:I->real) v), a(y v) +
        &1})`;
    `u:(I->int)->bool`] SUM_SUPERSET) THEN
  ANTS_TAC THENL
  [ASM_SMT_TAC[PRODUCT_EQ_0; IN_CARTESIAN_PRODUCT];
   DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`rpl:I->bool`;
                 `\v:I. {(a:real->int)((y:I->real) v), a(y v) + &1}`;
                 `\v:I i:int. max (&0) (&1 - abs((y:I->real) v - real_of_int
                     i))`]
    PRODUCT_SUM_CARTESIAN_PRODUCT) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[PRODUCT_EQ_1; FINITE_INSERT; FINITE_EMPTY; IN_INSERT]);;

let SHAPE_TRANSLATION_GROUP_MUL = prove
 (`!(rpl:I->bool) (x:mixed_point) (n:I->int).
     x IN ring_carrier(mixed_shape_ring rpl {})
     ==> (RESTRICTION rpl (\v. real_of_int(n v)),
          RESTRICTION {} (\v:I. Cx(&0)))
         IN group_carrier(ring_additive_group(mixed_shape_ring rpl {})) /\
         (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) =
         group_mul (ring_additive_group(mixed_shape_ring rpl {}))
          (RESTRICTION rpl (\v. real_of_int(n v)),
           RESTRICTION {} (\v:I. Cx(&0))) x`,
  SIMP_TAC[FORALL_PAIR_THM; RING_ADDITIVE_GROUP; mixed_shape_ring; PROD_RING;
    PRODUCT_RING; IN_CROSS; REAL_RING_CLAUSES; IN_CARTESIAN_PRODUCT; IN_UNIV;
      PAIR_EQ; FUN_EQ_THM; RESTRICTION; EXTENSIONAL; IN_ELIM_THM; NOT_IN_EMPTY;
    REAL_ADD_SYM]);;

let LEFT_INVARIANT_MEASURE_INTEGRAL_GROUP_MUL = prove
 (`!G (m:A measure_space) a (h:A->real^N).
        left_invariant_measure G m /\ a IN group_carrier G
        ==> (measure_integrable m (\x. h(group_mul G a x)) <=>
             measure_integrable m h) /\
            measure_integral m (\x. h(group_mul G a x)) =
            measure_integral m h`,
  MATCH_ACCEPT_TAC LEFT_INVARIANT_MEASURE_INTEGRAL_LEFT_TRANSLATE);;

let SHAPE_HAAR_INTEGRAL_INT_TRANSLATE = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (h:mixed_point->complex) (n:I->int).
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m
     ==> (measure_integrable m
           (\x. h(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x))
               <=>
          measure_integrable m h) /\
         measure_integral m
           (\x. h(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) =
         measure_integral m h`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HAAR_MEASURE_MIXED_SHAPE_RADON) THEN
  MP_TAC(ISPECL
   [`ring_additive_group(mixed_shape_ring (rpl:I->bool) {})`;
    `m:mixed_point measure_space`;
    `(RESTRICTION rpl (\v. real_of_int((n:I->int) v)),
      RESTRICTION {} (\v:I. Cx(&0)))`; `h:mixed_point->complex`]
      LEFT_INVARIANT_MEASURE_INTEGRAL_GROUP_MUL) THEN
  ASM_SMT_TAC[haar_measure; SHAPE_TRANSLATION_GROUP_MUL;
    MEASURE_INTEGRAL_EQ_ON]);;

let SHAPE_TENT_SUM_BOUNDS = prove
 (`!(rpl:I->bool) (y:I->real) (u:(I->int)->bool).
     FINITE rpl /\ FINITE u /\ u SUBSET cartesian_product rpl (\v:I. (:int))
     ==> &0 <= sum u (\n. product rpl
                    (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) /\
         sum u (\n. product rpl
                 (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[SHAPE_TENT_POS_LE]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL SHAPE_TENT_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(I->int)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(u:(I->int)->bool) UNION P`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
  ASM_SIMP_TAC[FINITE_UNION; SUBSET_UNION; SHAPE_TENT_POS_LE]);;

let SHAPE_TENT_SUM_BOX = prove
 (`!(rpl:I->bool) (y:I->real) (u:(I->int)->bool) (N:num).
     FINITE rpl /\ FINITE u /\ u SUBSET cartesian_product rpl (\v:I. (:int))
         /\
     cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N})
       SUBSET u /\
     (!v. v IN rpl ==> abs(y v) + &1 <= &N)
     ==> sum u (\n. product rpl
                 (\v. max (&0) (&1 - abs(y v - real_of_int(n v))))) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SHAPE_TENT_PARTITION) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `P:(I->int)->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(u:(I->int)->bool) UNION P`) THEN
  ASM_REWRITE_TAC[FINITE_UNION; UNION_SUBSET; SUBSET_UNION] THEN
  ASM_SMT_TAC[SUM_SUPERSET; IN_CARTESIAN_PRODUCT; PRODUCT_EQ_0]);;

let SHAPE_INT_BOX = prove
 (`!(rpl:I->bool) (M:num) (N:num).
     FINITE rpl
     ==> FINITE (cartesian_product rpl
                   (\v:I. {i:int | abs(real_of_int i) <= &N})) /\
         cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N})
           SUBSET cartesian_product rpl (\v:I. (:int)) /\
         (M <= N
          ==> cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &M})
              SUBSET
              cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <=
                  &N}))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[FINITE_CARTESIAN_PRODUCT] THEN DISJ2_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{i:int | --(&N) <= i /\ i <= &N}` THEN
    REWRITE_TAC[FINITE_INT_SEG; SUBSET; IN_ELIM_THM; int_le; int_neg_th;
      int_of_num_th] THEN REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET_CARTESIAN_PRODUCT; SUBSET_UNIV];
    ASM_SMT_TAC[SUBSET_CARTESIAN_PRODUCT]]);;

let SHAPE_TENT_TRANSLATE_INTEGRAL = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (g:mixed_point->complex) (n:I->int).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     continuous_map (mixed_shape_topology rpl {},
                     (euclidean:complex topology)) g
     ==> measure_integrable m
          (\x. g(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
               Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) /\
         measure_integrable m
          (\x. g x * Cx(product rpl
                 (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))) /\
         measure_integral m
          (\x. g x * Cx(product rpl
                 (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))) =
         measure_integral m
          (\x. g(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
               Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HAAR_MEASURE_MIXED_SHAPE_RADON) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
    `\y:mixed_point. (g:mixed_point->complex) y *
       Cx(product rpl (\v. max (&0) (&1 - abs(FST y v - real_of_int(n v)))))`;
    `n:I->int`] SHAPE_HAAR_INTEGRAL_INT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!x:mixed_point.
      product rpl (\v. max (&0) (&1 - abs(RESTRICTION rpl
          (\v. FST x v + real_of_int((n:I->int) v)) v -
          real_of_int(n v)))) =
      product rpl (\v. max (&0) (&1 - abs(FST x v)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_SMT_TAC[PRODUCT_EQ; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `measure_integrable m
     (\x:mixed_point.
        (g:mixed_point->complex)
          (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)), SND x) *
        Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SHAPE_TENT_SUPPORT_INTEGRABLE THEN
    EXISTS_TAC `rpl:I->bool` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; CONTINUOUS_MAP_COMPLEX_MUL;
                 CONTINUOUS_MAP_SHAPE_TRANSLATE;
                 CONTINUOUS_MAP_MIXED_SHAPE_CX_TENT];
    ASM_SIMP_TAC[]]);;

let SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_TRANSL_TENT_BOUND = prove
 (`!(rpl:I->bool) (f:mixed_point->complex) (C:real) (n:I->int)
    (x:mixed_point).
     FINITE rpl /\
     (!x. x IN ring_carrier(mixed_shape_ring rpl {})
          ==> norm(f x) <=
              C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))) /\
     x IN ring_carrier(mixed_shape_ring rpl {})
     ==> norm(f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) *
         product rpl (\v. max (&0) (&1 - abs(FST x v))) <=
         (abs C * product rpl (\v. (&1 + &1) pow 2 *
                                   inv((&1 + abs(real_of_int(n v))) pow 2))) *
         product rpl (\v. max (&0) (&1 - abs(FST x v)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `!v:I. v IN rpl ==> abs(FST (x:mixed_point) v) <= &1` THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[SHAPE_TENT_POS_LE] THEN
    MATCH_MP_TAC SHAPE_DECAY_TRANSLATE_BOUND THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[PRODUCT_EQ_0]]);;

let SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_NORM_TENT_TERM = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (f:mixed_point->complex) (C:real) (n:I->int).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     continuous_map (mixed_shape_topology rpl {},
                     (euclidean:complex topology)) f /\
     (!x. x IN ring_carrier(mixed_shape_ring rpl {})
          ==> norm(f x) <=
              C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2)))
     ==> measure_real_integrable m
          (\x. product rpl (\v. max (&0) (&1 - abs(FST x v)))) /\
         measure_real_integrable m
          (\x. norm(f x) * product rpl
                 (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))) /\
         measure_real_integral m
          (\x. norm(f x) * product rpl
                 (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))) <=
         (abs C * product rpl (\v. (&1 + &1) pow 2 *
                                   inv((&1 + abs(real_of_int(n v))) pow 2))) *
         measure_real_integral m
          (\x. product rpl (\v. max (&0) (&1 - abs(FST x v))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HAAR_MEASURE_MIXED_SHAPE_RADON) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
    `\x:mixed_point. Cx(norm((f:mixed_point->complex) x))`;
    `n:I->int`] SHAPE_TENT_TRANSLATE_INTEGRAL) THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_CX; CONTINUOUS_MAP_NORM] THEN
  REWRITE_TAC[GSYM CX_MUL; MEASURE_INTEGRAL_CX; CX_INJ] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRABLE_OF_CX; SHAPE_TENT_REAL_INTEGRABLE] THEN
  MP_TAC(ISPECL [`m:mixed_point measure_space`;
    `\x:mixed_point.
       norm((f:mixed_point->complex)
         (RESTRICTION rpl (\v. FST x v + real_of_int((n:I->int) v)), SND x)) *
       product rpl (\v. max (&0) (&1 - abs(FST x v)))`;
    `\x:mixed_point.
       (abs C * product rpl (\v. (&1 + &1) pow 2 *
                    inv((&1 + abs(real_of_int((n:I->int) v))) pow 2))) *
       product rpl (\v. max (&0) (&1 - abs(FST x v)))`]
    MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; MEASURE_REAL_INTEGRABLE_OF_CX;
               MEASURE_REAL_INTEGRABLE_IMP_MEASURABLE;
                 SHAPE_TENT_REAL_INTEGRABLE] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `x:mixed_point` THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; SHAPE_TENT_POS_LE];
    MATCH_MP_TAC SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_TRANSL_TENT_BOUND
      THEN ASM_SIMP_TAC[]]);;

let SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_NORM_TENT_LIMIT = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (f:mixed_point->complex) (C:real).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     continuous_map (mixed_shape_topology rpl {},
                     (euclidean:complex topology)) f /\
     (!x. x IN ring_carrier(mixed_shape_ring rpl {})
          ==> norm(f x) <=
              C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2)))
     ==> measure_real_integrable m (\x. norm(f x)) /\
         ((\N. measure_real_integral m
                (\x. norm(f x) *
                     sum (cartesian_product rpl
                           (\v:I. {i:int | abs(real_of_int i) <= &N}))
                         (\n. product rpl (\v. max (&0)
                                (&1 - abs(FST x v - real_of_int(n v)))))))
          ---> measure_real_integral m (\x. norm(f x))) sequentially`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HAAR_MEASURE_MIXED_SHAPE_RADON) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `abs(C:real)`; `((&1 + &1):real) pow 2`]
    SHAPE_DECAY_PRODUCT_USUMMABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ABS_POS] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_CX] THEN
  DISCH_THEN(X_CHOOSE_TAC `Bd:real`) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
    `f:mixed_point->complex`; `C:real`]
      SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_NORM_TENT_TERM) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRAL_POS_MONOTONE THEN
  EXISTS_TAC
   `measure_real_integral m (\x:mixed_point.
       product rpl (\v. max (&0) (&1 - abs(FST x v)))) * Bd` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `N:num` THEN
    ASM_SIMP_TAC[GSYM SUM_LMUL; MEASURE_REAL_INTEGRAL_SUM; SHAPE_INT_BOX];
    REPEAT GEN_TAC THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[NORM_POS_LE;
        SHAPE_TENT_SUM_BOUNDS; SHAPE_INT_BOX];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      ASM_SIMP_TAC[SHAPE_INT_BOX; ARITH_RULE `N <= SUC N`;
                   SHAPE_TENT_POS_LE]];
    X_GEN_TAC `x:mixed_point` THEN DISCH_TAC THEN
    MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY]
        THEN
    MP_TAC(ISPECL [`\v:I. abs(FST (x:mixed_point) v) + &1`;
                   `rpl:I->bool`] UPPER_BOUND_FINITE_SET_REAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
    MP_TAC(SPEC `a:real` REAL_ARCH_SIMPLE) THEN
    DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
    EXISTS_TAC `N0:num` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N}))
          (\n. product rpl (\v. max (&0) (&1 - abs(FST
              (x:mixed_point)
                v - real_of_int(n v))))) = &1`
    SUBST1_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_MUL_RID]] THEN
    MATCH_MP_TAC SHAPE_TENT_SUM_BOX THEN
      EXISTS_TAC `N:num` THEN
    ASM_SIMP_TAC[SHAPE_INT_BOX; SUBSET_REFL] THEN
    ASM_SMT_TAC[];
    X_GEN_TAC `N:num` THEN
    ASM_SIMP_TAC[GSYM SUM_LMUL; MEASURE_REAL_INTEGRAL_SUM; SHAPE_INT_BOX] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N}))
          (\n. (abs C * product rpl (\v. (&1 + &1) pow 2 *
                  inv((&1 + abs(real_of_int(n v))) pow 2))) *
               measure_real_integral m (\x:mixed_point.
                 product rpl (\v. max (&0) (&1 - abs(FST x v)))))` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SUM_LE; SHAPE_INT_BOX]; ALL_TAC] THEN
    REWRITE_TAC[SUM_RMUL] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS
       `sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N}))
            (\n. abs(abs C * product rpl (\v. (&1 + &1) pow 2 *
                    inv((&1 + abs(real_of_int(n v))) pow 2))))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SUM_LE THEN
        ASM_SIMP_TAC[SHAPE_INT_BOX] THEN
           REAL_ARITH_TAC;
        ASM_SIMP_TAC[SHAPE_INT_BOX]];
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_POS_LE; SHAPE_TENT_POS_LE]]]);;

let MEASURE_INTEGRAL_COMPLEX_NORM_LE2 = prove
 (`!(m:A measure_space) (g:A->complex) (h:A->real).
     measure_integrable m g /\ measure_real_integrable m h /\
     (!x. x IN measure_carrier m ==> norm(g x) <= h x)
     ==> norm(measure_integral m g) <= &2 * measure_real_integral m h`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `abs(Re(measure_integral m (g:A->complex))) +
    abs(Im(measure_integral m g))` THEN
  REWRITE_TAC[COMPLEX_NORM_LE_RE_IM; RE_DEF; IM_DEF] THEN
  MATCH_MP_TAC(REAL_ARITH `(a:real) <= h /\ b <= h ==> a + b <= &2 * h`) THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THEN MATCH_MP_TAC MEASURE_REAL_INTEGRAL_ABS_LE THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPONENT; DIMINDEX_2; ARITH] THEN
  ASM_MESON_TAC[COMPONENT_LE_NORM; REAL_LE_TRANS]);;

let MEASURE_INTEGRAL_FAMILY_SUMS = prove
 (`!(m:A measure_space) (h:B->A->complex) (H:A->complex) (L:B->bool).
     (!n. n IN L ==> measure_integrable m (h n)) /\
     measure_integrable m H /\
     (!e. &0 < e
          ==> ?t w. FINITE t /\ t SUBSET L /\
                    measure_real_integrable m w /\
                    &2 * measure_real_integral m w < e /\
                    !u x. FINITE u /\ t SUBSET u /\ u SUBSET L /\
                          x IN measure_carrier m
                          ==> norm(vsum u (\n. h n x) - H x) <= w x)
     ==> ((\n. measure_integral m (h n)) family_sums measure_integral m H) L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[family_sums] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[MEASURE_INTEGRAL_VSUM; dist;
    MEASURE_INTEGRAL_SUB; REAL_LET_TRANS; MEASURE_INTEGRAL_COMPLEX_NORM_LE2]);;

let SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_RHS_USUMS = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (f:mixed_point->complex) (C:real)
    (g:mixed_point->complex).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     continuous_map (mixed_shape_topology rpl {},
                     (euclidean:complex topology)) f /\
     (!x. x IN ring_carrier(mixed_shape_ring rpl {})
          ==> norm(f x) <=
              C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))) /\
     continuous_map (mixed_shape_topology rpl {},
                     (euclidean:complex topology)) g /\
     (!x. x IN ring_carrier(mixed_shape_ring rpl {}) ==> norm(g x) <= norm(f
         x))
     ==> measure_integrable m g /\
         ((\n. measure_integral m
                (\x. g x * Cx(product rpl
                       (\v. max (&0) (&1 - abs(FST x v - real_of_int(n
                           v))))))) family_sums (measure_integral m g))
          (cartesian_product rpl (\v:I. (:int)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HAAR_MEASURE_MIXED_SHAPE_RADON) THEN
  MP_TAC(SPEC_ALL SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_NORM_TENT_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
    `f:mixed_point->complex`; `C:real`]
      SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_NORM_TENT_TERM) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `measure_integrable m (g:mixed_point->complex)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURE_INTEGRABLE_COMPLEX_NORM_DOMINATED;
      RADON_MEASURE_CONTINUOUS_MEASURABLE];
    ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_FAMILY_SUMS THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SHAPE_TENT_TRANSLATE_INTEGRAL];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `sequentially:num net` o concl)) THEN
  REWRITE_TAC[REALLIM_SEQUENTIALLY] THEN DISCH_THEN(MP_TAC o SPEC `e / &4`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (MP_TAC o SPEC `N0:num`)) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
  EXISTS_TAC
   `cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N0})` THEN
  EXISTS_TAC
   `\x:mixed_point.
       norm((f:mixed_point->complex) x) -
       norm(f x) *
       sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N0}))
           (\n. product rpl
                  (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))` THEN
  ASM_SIMP_TAC[SHAPE_INT_BOX] THEN
  SUBGOAL_THEN
   `measure_real_integrable m (\x:mixed_point.
      norm((f:mixed_point->complex) x) *
      sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N0}))
          (\n. product rpl
                 (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v))))))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM SUM_LMUL; MEASURE_REAL_INTEGRAL_SUM; SHAPE_INT_BOX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SUB] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_SIMP_TAC[VSUM_COMPLEX_LMUL; VSUM_CX;
    COMPLEX_RING `a * Cx s - a = a * (Cx s - Cx(&1))`; GSYM CX_SUB;
    COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `FST(x:mixed_point)`;
    `u:(I->int)->bool`] SHAPE_TENT_SUM_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `sum (cartesian_product rpl (\v:I. {i:int | abs(real_of_int i) <= &N0}))
      (\n. product rpl (\v. max (&0) (&1 - abs(FST
          (x:mixed_point)
             v - real_of_int(n v))))) <=
    sum u (\n. product rpl (\v. max (&0) (&1 - abs(FST x v -
             real_of_int(n v)))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_SIMP_TAC[SHAPE_TENT_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `a - a * s:real = a * (&1 - s)`] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE]);;

let REAL_SMALL_MUL_EXISTS = prove
 (`!a e:real. &0 < e ==> ?d. &0 < d /\ &2 * d * a < e`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 < (a:real)` THENL
   [EXISTS_TAC `e / (&4 * a)` THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_ARITH `&0:real < &4`;
      REAL_FIELD `&0 < a:real ==> &2 * e / (&4 * a) * a = e / &2`]
        THEN
    ASM_REAL_ARITH_TAC;
    EXISTS_TAC `&1:real` THEN ASM_REAL_ARITH_TAC]);;

let SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_LHS_USUMS = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (f:mixed_point->complex) (C:real)
    (w:mixed_point->complex).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     continuous_map (mixed_shape_topology rpl {},
                     (euclidean:complex topology)) f /\
     (!x. x IN ring_carrier(mixed_shape_ring rpl {})
          ==> norm(f x) <=
              C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))) /\
     continuous_map (mixed_shape_topology rpl {},
                     (euclidean:complex topology)) w /\
     (!x. x IN ring_carrier(mixed_shape_ring rpl {})
          ==> norm(w x) <= product rpl (\v. max (&0) (&1 - abs(FST x v))))
     ==> ((\n. measure_integral m
                (\x. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)),
                       SND x) * w x)) family_sums (measure_integral m
              (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                     (\n. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)),
                            SND x)) * w x)))
          (cartesian_product rpl (\v:I. (:int)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HAAR_MEASURE_MIXED_SHAPE_RADON) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
    `f:mixed_point->complex`; `C:real`; `\v:I. &0:int`]
      SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_NORM_TENT_TERM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN
   `!x. x IN ring_carrier(mixed_shape_ring rpl {}) /\
        product rpl (\v. max (&0) (&1 - abs(FST x v))) = &0
        ==> (w:mixed_point->complex) x = Cx(&0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM NORM_LE_0] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_FAMILY_SUMS THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:I->int` THEN DISCH_TAC THEN
    MATCH_MP_TAC SHAPE_TENT_SUPPORT_INTEGRABLE THEN
    EXISTS_TAC `rpl:I->bool` THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_MUL; CONTINUOUS_MAP_SHAPE_TRANSLATE;
                 COMPLEX_MUL_RZERO];
    ASM_SMT_TAC[SHAPE_TENT_SUPPORT_INTEGRABLE; COMPLEX_MUL_RZERO;
      CONTINUOUS_MAP_COMPLEX_MUL; SHAPE_PERIODIZATION_CONTINUOUS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`cartesian_product rpl (\v:I. (:int))`;
    `\x:mixed_point. \n:I->int.
       (f:mixed_point->complex)
         (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)`;
    `\n:I->int. abs C * product rpl (\v:I. (&1 + &1) pow 2 *
                   inv((&1 + abs(real_of_int(n v))) pow 2))`;
    `{x:mixed_point |
        x IN ring_carrier(mixed_shape_ring rpl {}) /\
        &0 < product rpl (\v. max (&0) (&1 - abs(FST x v)))}`]
    FAMILY_SUM_UNIFORM_MTEST_ALL) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[SHAPE_DECAY_PRODUCT_USUMMABLE];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      MP_TAC(SPEC_ALL SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_TRANSL_TENT_BOUND)
        THEN
      ASM_SIMP_TAC[REAL_LE_RMUL_EQ]];
    DISCH_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`measure_real_integral m
      (\x:mixed_point.
         product rpl (\v. max (&0) (&1 - abs(FST x v))))`;
      `e:real`] REAL_SMALL_MUL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(I->int)->bool` THEN
  STRIP_TAC THEN
  EXISTS_TAC `\x:mixed_point.
     d * product rpl (\v. max (&0) (&1 - abs(FST x v)))` THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; GSYM COMPLEX_SUB_RDISTRIB;
               COMPLEX_NORM_MUL] THEN
  SUBGOAL_THEN `&0 <= product rpl
      (\v. max (&0) (&1 - abs(FST (x:mixed_point) v)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SHAPE_TENT_POS_LE]; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE; REAL_MUL_RZERO]);;

let SHAPE_CHARACTER_INT_TRANSLATE = prove
 (`!(rpl:I->bool) (x:mixed_point) (n:I->int) (k:I->int).
     FINITE rpl
     ==> cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. RESTRICTION rpl
                                  (\v. FST x v + real_of_int(n v)) v *
                                 real_of_int(k v))))) =
         cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. FST x v * real_of_int(k v)))))`,
  ASM_SIMP_TAC[RESTRICTION; CEXP_CHARACTER_SUM_INT_SHIFT]);;

let SHAPE_PERIODIZATION_FOURIER_COEFF =
  prove
   (`!(rpl:I->bool) (m:mixed_point measure_space)
     (f:mixed_point->complex) (C:real).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m /\
       continuous_map (mixed_shape_topology rpl {},
                       (euclidean:complex topology)) f /\
       (!x. x IN ring_carrier(mixed_shape_ring rpl {})
            ==> norm(f x) <=
                C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2)))
       ==> !k. k IN cartesian_product rpl (\v:I. (:int))
               ==> measure_integral m
                    (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                           (\n. f(RESTRICTION rpl
                                   (\v. FST x v + real_of_int(n v)),
                                  SND x)) *
                         cexp(--(Cx(&2 * pi) * ii *
                                 Cx(sum rpl (\v. FST x v * real_of_int(k v)))))
                                     *
                         Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
                   measure_integral m
                    (\x. f x *
                         cexp(--(Cx(&2 * pi) * ii *
                                 Cx(sum rpl (\v. FST x v * real_of_int(k
                                     v))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:I->int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
      `f:mixed_point->complex`; `C:real`;
      `\x:mixed_point.
         cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v))))) *
         Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))`]
      SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_LHS_USUMS) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
      `f:mixed_point->complex`; `C:real`;
      `\x:mixed_point.
         (f:mixed_point->complex) x *
         cexp(--(Cx(&2 * pi) * ii *
                 Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v)))))`]
      SHAPE_PERIODIZATION_FOURIER_COEFF_AU3_RHS_USUMS) THEN
    ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_MUL;
                 CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER;
                 CONTINUOUS_MAP_MIXED_SHAPE_CX_TENT; COMPLEX_NORM_MUL;
                 NORM_CEXP_CHARACTER; COMPLEX_NORM_CX; REAL_MUL_LID;
                 REAL_MUL_RID; REAL_LE_REFL; SHAPE_TENT_POS_LE;
                 REAL_ARITH `&0 <= (x:real) ==> abs x <= x`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN
     `!n:I->int.
        measure_integral m
         (\x:mixed_point.
            ((f:mixed_point->complex) x *
             cexp(--(Cx(&2 * pi) * ii *
                     Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v)))))) *
            Cx(product rpl
                (\v. max (&0) (&1 - abs(FST x v - real_of_int(n v)))))) =
        measure_integral m
         (\x. f(RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x) *
              cexp(--(Cx(&2 * pi) * ii *
                      Cx(sum rpl (\v. FST x v * real_of_int(k v))))) *
              Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`
    (fun th -> REWRITE_TAC[th]) THENL
     [X_GEN_TAC `n:I->int` THEN
      MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
        `\x:mixed_point.
           (f:mixed_point->complex) x *
           cexp(--(Cx(&2 * pi) * ii *
                   Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v)))))`;
        `n:I->int`] SHAPE_TENT_TRANSLATE_INTEGRAL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_MUL;
                     CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER];
        REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2 o CONJUNCT2)] THEN
      AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:mixed_point` THEN
      ASM_SIMP_TAC[SHAPE_CHARACTER_INT_TRANSLATE;
                   COMPLEX_MUL_ASSOC];
      MESON_TAC[FAMILY_SUMS_UNIQUE]]);;

(* ------------------------------------------------------------------------- *)
(* Orthogonality of the characters against the tent, and the Fourier series  *)
(* of a summable family of coefficients.                                     *)
(* ------------------------------------------------------------------------- *)

let SHAPE_RING_0_TRANSLATE = prove
 (`!(rpl:I->bool) (c:I->real).
     (RESTRICTION rpl (\v. FST(ring_0(mixed_shape_ring rpl {})) v + c v),
      SND(ring_0(mixed_shape_ring rpl {}))) =
     (RESTRICTION rpl c,RESTRICTION {} (\v:I. Cx(&0))) /\
     sum rpl (\v. FST(ring_0(mixed_shape_ring rpl {})) v * c v) = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[mixed_shape_ring; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
              COMPLEX_RING_CLAUSES; PAIR_EQ] THEN
  ASM_SMT_TAC[RESTRICTION_EXTENSION; RESTRICTION; SUM_EQ_0]);;

let INTEGRAL_CEXP_CHARACTER_PERIOD_ZERO = prove
 (`!r:real.
     integer r /\ ~(r = &0)
     ==> integral (interval[lift(--(&1 / &2)),lift(&1 / &2)])
           (\x:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(drop x * r)))) =
         Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  ABBREV_TAC `d = --(Cx(&2 * pi) * ii * Cx r)` THEN
  SUBGOAL_THEN `~(d = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_NEG_EQ_0; COMPLEX_ENTIRE; CX_INJ; II_NZ; PI_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(drop x * r)))) =
    (\x:real^1. cexp(d * Cx(drop x)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "d" THEN REWRITE_TAC[FUN_EQ_THM; CX_MUL] THEN
    GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `cexp d = Cx(&1)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_SIMP_TAC[CEXP_CHARACTER_INTEGER]; ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&0) = (\x:real^1. cexp(d * Cx(drop x)) / d) (lift(&1 / &2)) -
             (\x:real^1. cexp(d * Cx(drop x)) / d) (lift(--(&1 / &2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP] THEN
    SUBGOAL_THEN `d * Cx(&1 / &2) = d * Cx(--(&1 / &2)) + d` SUBST1_TAC THENL
     [REWRITE_TAC[CX_NEG; CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
      ASM_REWRITE_TAC[CEXP_ADD; COMPLEX_MUL_RID; COMPLEX_SUB_REFL]];
    ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
  REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  MP_TAC(INST [`\z. cexp(d * z) / d`,`f:complex->complex`;
               `cexp(d * Cx(drop x))`,`f':complex`; `x:real^1`,`a:real^1`]
         HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  COMPLEX_DIFF_TAC THEN UNDISCH_TAC `~(d = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let HAAR_MEASURE_REAL_TENT_CHARACTER_ZERO =
  prove
   (`!(m1:real measure_space) r.
       haar_measure (ring_additive_group real_ring) euclideanreal m1 /\
       integer r /\ ~(r = &0)
       ==> measure_integral m1
             (\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r))) *
                       Cx(max (&0) (&1 - abs t))) = Cx(&0)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_THEN `c:real` (MP_TAC o SPEC
      `\t:real. cexp(--(Cx(&2 * pi) * ii * Cx(t * r)))` o CONJUNCT2) o
     MATCH_MP HAAR_MEASURE_REAL_TENT_INTEGRAL) THEN
    ASM_SIMP_TAC[LIM_ATREAL_CEXP_CHARACTER; CEXP_CHARACTER_PERIODIC;
                 INTEGRAL_CEXP_CHARACTER_PERIOD_ZERO;
                 COMPLEX_MUL_RZERO]);;

let SHAPE_TENT_CHARACTER_INTEGRAL_ZERO = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space) (j:I->int)
    (i0:I).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     i0 IN rpl /\ ~(j i0 = &0)
     ==> measure_integral m
          (\x. cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * real_of_int(j v))))) *
               Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
         Cx(&0)`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_TAC `m1:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
  MP_TAC(ISPECL [`rpl DELETE (i0:I)`; `{}:I->bool`]
         HAAR_MEASURE_MIXED_SHAPE_EXISTS) THEN
  ASM_REWRITE_TAC[FINITE_DELETE; FINITE_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `m2:mixed_point measure_space`) THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
                 `\x:mixed_point. Cx(&1)`; `\v:I. real_of_int((j:I->int) v)`]
                   SHAPE_TENT_COEFF_INTEGRABLE) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                  COMPLEX_MUL_LID] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[haar_measure]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `{}:I->bool`; `i0:I`;
                 `m:mixed_point measure_space`; `m1:real measure_space`;
                 `m2:mixed_point measure_space`]
                SHAPE_REAL_SPLIT_INTEGRAL) THEN
  ASM_REWRITE_TAC[FINITE_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (MP_TAC o CONJUNCT2)) THEN
  DISCH_THEN(MP_TAC o SPEC
   `\x:mixed_point.
      cexp(--(Cx(&2 * pi) * ii *
              Cx(sum rpl (\v. FST x v * real_of_int((j:I->int) v))))) *
      Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!f:I->real. sum rpl f = f i0 + sum (rpl DELETE i0) f /\
                product rpl f = f i0 * product (rpl DELETE i0) f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_DELETE; PRODUCT_DELETE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t (y:mixed_point).
      cexp(--(Cx(&2 * pi) * ii *
              Cx(sum rpl (\v. RESTRICTION rpl
                               (\v. if v = i0 then t else FST y v) v *
                              real_of_int((j:I->int) v))))) *
      Cx(product rpl (\v. max (&0) (&1 - abs(RESTRICTION rpl
                               (\v. if v = i0 then t else FST y v) v)))) =
      (cexp(--(Cx(&2 * pi) * ii * Cx(t * real_of_int(j i0)))) *
       Cx(max (&0) (&1 - abs t))) *
      (cexp(--(Cx(&2 * pi) * ii *
               Cx(sum (rpl DELETE i0) (\v. FST y v * real_of_int(j v))))) *
       Cx(product (rpl DELETE i0) (\v. max (&0) (&1 - abs(FST y v)))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `sum (rpl DELETE i0) (\v. RESTRICTION rpl
              (\v. if v = i0 then t else FST (y:mixed_point) v) v *
             real_of_int((j:I->int) v)) =
      sum (rpl DELETE i0) (\v. FST y v * real_of_int(j v)) /\
      product (rpl DELETE i0) (\v. max (&0) (&1 - abs(RESTRICTION rpl
              (\v. if v = i0 then t else FST y v) v))) =
      product (rpl DELETE i0) (\v. max (&0) (&1 - abs(FST y v)))`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ; MATCH_MP_TAC PRODUCT_EQ] THEN
      SIMP_TAC[IN_DELETE; RESTRICTION];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RESTRICTION; CX_ADD; CX_MUL; COMPLEX_ADD_LDISTRIB;
      COMPLEX_NEG_ADD; CEXP_ADD] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_UNCONDITIONAL] THEN
  SUBGOAL_THEN
   `!(mm:real measure_space) (g:real->complex) a.
      measure_integral mm (\x. g x * a) = measure_integral mm g * a`
  (fun th -> REWRITE_TAC[th]) THENL
   [ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
    REWRITE_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL_UNCONDITIONAL];
    ALL_TAC] THEN
  ASM_SMT_TAC[HAAR_MEASURE_REAL_TENT_CHARACTER_ZERO; INTEGER_REAL_OF_INT;
    COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO]);;

let SHAPE_TENT_INTEGRAL_POS =
  prove
 (`!(rpl:I->bool) (m:mixed_point measure_space).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m
     ==> ?t. &0 < t /\
             measure_integral m
              (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
             Cx t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HAAR_MEASURE_MIXED_SHAPE_RADON) THEN
  EXISTS_TAC `measure_real_integral m
               (\x:mixed_point.
                  product rpl (\v. max (&0) (&1 - abs(FST x v))))` THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_CX; REAL_LT_LE; MEASURE_REAL_INTEGRAL_POS_LE;
    SHAPE_TENT_REAL_INTEGRABLE; SHAPE_TENT_POS_LE] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
                 `\x:mixed_point. Cx(&1)`] SHAPE_PERIODIC_FOURIER_UNIQUE) THEN
  ASM_REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEAN; IN_UNIV;
                  COMPLEX_MUL_LID; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  X_GEN_TAC `k:mixed_point` THEN STRIP_TAC THEN
  ASM_CASES_TAC `?i0:I. i0 IN rpl /\ ~(FST(k:mixed_point) i0 = &0)`
  THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `i0:I` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
                   `\v:I. int_of_real(FST(k:mixed_point) v)`;
                   `i0:I`] SHAPE_TENT_CHARACTER_INTEGRAL_ZERO) THEN
    ASM_SIMP_TAC[int_eq; int_of_num_th; REAL_OF_INT_OF_REAL];
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ ~q) <=> p ==> q`] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!x:mixed_point. sum rpl (\v. FST x v * FST(k:mixed_point) v) = &0`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN ASM_SIMP_TAC[REAL_MUL_RZERO];
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
                      COMPLEX_MUL_LID; MEASURE_INTEGRAL_CX] THEN
      AP_TERM_TAC THEN ASM_MESON_TAC[]]]);;

let SHAPE_TENT_CHARACTER_ORTHOGONAL = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space) (k:I->int)
    (l:I->int).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     k IN cartesian_product rpl (\v:I. (:int)) /\
     l IN cartesian_product rpl (\v:I. (:int))
     ==> measure_integral m
          (\x. cexp(Cx(&2 * pi) * ii *
                    Cx(sum rpl (\v. FST x v * real_of_int(k v)))) *
               cexp(--(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * real_of_int(l v))))) *
               Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
         if k = l
         then measure_integral m
               (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))
         else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:mixed_point.
      cexp(Cx(&2 * pi) * ii *
           Cx(sum rpl (\v. FST x v * real_of_int((k:I->int) v)))) *
      cexp(--(Cx(&2 * pi) * ii *
              Cx(sum rpl (\v. FST x v * real_of_int((l:I->int) v))))) *
      Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))) =
      cexp(--(Cx(&2 * pi) * ii *
              Cx(sum rpl (\v. FST x v * real_of_int(l v - k v))))) *
      Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CEXP_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[int_sub_th; REAL_SUB_LDISTRIB; SUM_SUB; CX_SUB;
      GSYM COMPLEX_MUL_ASSOC] THEN
        MATCH_ACCEPT_TAC(GEN_ALL(COMPLEX_RING
     `(a:complex) * ii * Cx b + --(a * ii * Cx c) =
      --(a * ii * (Cx c - Cx b))`));
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[INT_SUB_REFL; int_of_num_th; REAL_MUL_RZERO; SUM_0;
                    COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0;
                        COMPLEX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `?i0:I. i0 IN rpl /\ ~((l:I->int) i0 = k i0)` STRIP_ASSUME_TAC
  THENL
   [UNDISCH_TAC `~((k:I->int) = l)` THEN
    REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
    DISCH_THEN(X_CHOOSE_TAC `i:I`) THEN EXISTS_TAC `i:I` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[cartesian_product; EXTENSIONAL; IN_ELIM_THM])
        THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SHAPE_TENT_CHARACTER_INTEGRAL_ZERO; INT_SUB_0]);;

let CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER_POS = prove
 (`!(rpl:I->bool) (cpl:I->bool) (kk:I->real).
     FINITE rpl
     ==> continuous_map (mixed_shape_topology rpl cpl,
                         (euclidean:complex topology))
          (\x. cexp(Cx(&2 * pi) * ii *
                    Cx(sum rpl (\v. FST x v * kk v))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `\v:I. --((kk:I->real) v)`]
    CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_MUL_RNEG; SUM_NEG; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let SHAPE_FOURIER_SERIES_CONTINUOUS = prove
 (`!(rpl:I->bool) (a:(I->int)->complex).
     FINITE rpl /\ family_summable (cartesian_product rpl (\v:I. (:int))) a
     ==> continuous_map (mixed_shape_topology rpl {},
                         (euclidean:complex topology))
          (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                 (\k. a k * cexp(Cx(&2 * pi) * ii *
                                 Cx(sum rpl (\v. FST x v *
                                                 real_of_int(k v))))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_CONTINUOUS_MAP_MTEST THEN
  EXISTS_TAC `\k:I->int. norm((a:(I->int)->complex) k)` THEN
  ASM_SIMP_TAC[CONTINUOUS_MAP_COMPLEX_LMUL;
               CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER_POS; COMPLEX_NORM_MUL;
               NORM_CEXP_CHARACTER; REAL_MUL_RID; REAL_LE_REFL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FAMILY_SUMMABLE_BOUNDED]) THEN
  ASM_REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_CX; REAL_ABS_NORM]);;

let SHAPE_FOURIER_SERIES_PERIODIC = prove
 (`!(rpl:I->bool) (a:(I->int)->complex) (x:mixed_point) (w:I).
     FINITE rpl /\ w IN rpl
     ==> family_sum (cartesian_product rpl (\v:I. (:int)))
           (\k. a k * cexp(Cx(&2 * pi) * ii *
                  Cx(sum rpl (\v. FST (RESTRICTION rpl
                        (\v. if v = w then FST x v + &1 else FST x v),
                        SND x) v * real_of_int(k v))))) =
         family_sum (cartesian_product rpl (\v:I. (:int)))
           (\k. a k * cexp(Cx(&2 * pi) * ii *
                  Cx(sum rpl (\v. FST x v * real_of_int(k v)))))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `k:I->int` THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `sum rpl (\v. RESTRICTION rpl
                  (\v. if v = w then FST (x:mixed_point) v + &1
                       else FST x v) v * real_of_int((k:I->int) v)) =
    sum rpl (\v. FST x v * real_of_int(k v)) + real_of_int(k w)`
  SUBST1_TAC THENL
  [TRANS_TAC EQ_TRANS
    `sum rpl (\v. FST (x:mixed_point) v *
                  real_of_int((k:I->int) v) +
                  (if v = w then real_of_int(k w) else &0))` THEN
   CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; RESTRICTION];
    ASM_SIMP_TAC[SUM_ADD; SUM_DELTA]];
   ALL_TAC] THEN
  SIMP_TAC[CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD; CEXP_CHARACTER_INTEGER;
    INTEGER_REAL_OF_INT; COMPLEX_MUL_RID]);;

let SHAPE_FOURIER_SERIES_COEFF_SUMS = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (a:(I->int)->complex) (l:I->int).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     family_summable (cartesian_product rpl (\v:I. (:int))) a
     ==> ((\k. measure_integral m
                (\x. (a k * cexp(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * real_of_int(k v))))) *
                     cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * real_of_int(l v))))) *
                     Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))))
          family_sums (measure_integral m
                (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                       (\k. a k * cexp(Cx(&2 * pi) * ii *
                             Cx(sum rpl (\v. FST x v * real_of_int(k v))))) *
                     cexp(--(Cx(&2 * pi) * ii *
                         Cx(sum rpl (\v. FST x v * real_of_int(l v))))) *
                     Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))))
          (cartesian_product rpl (\v:I. (:int)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HAAR_MEASURE_MIXED_SHAPE_RADON) THEN
  MATCH_MP_TAC MEASURE_INTEGRAL_FAMILY_SUMS THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `k:I->int` THEN DISCH_TAC THEN
    MATCH_MP_TAC SHAPE_TENT_SUPPORT_INTEGRABLE THEN
    EXISTS_TAC `rpl:I->bool` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; CONTINUOUS_MAP_COMPLEX_MUL;
                 CONTINUOUS_MAP_COMPLEX_LMUL;
                 CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER_POS;
                 CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER;
                 CONTINUOUS_MAP_MIXED_SHAPE_CX_TENT];
    MATCH_MP_TAC SHAPE_TENT_SUPPORT_INTEGRABLE THEN
    EXISTS_TAC `rpl:I->bool` THEN
    ASM_SIMP_TAC[COMPLEX_MUL_RZERO; CONTINUOUS_MAP_COMPLEX_MUL;
                 SHAPE_FOURIER_SERIES_CONTINUOUS;
                 CONTINUOUS_MAP_MIXED_SHAPE_CHARACTER;
                 CONTINUOUS_MAP_MIXED_SHAPE_CX_TENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`cartesian_product (rpl:I->bool) (\v:I. (:int))`;
    `\(x:mixed_point) (k:I->int).
       (a:(I->int)->complex) k *
       cexp(Cx(&2 * pi) * ii * Cx(sum rpl (\v. FST x v * real_of_int(k v))))`;
    `\k:I->int. norm((a:(I->int)->complex) k)`;
    `(:mixed_point)`] FAMILY_SUM_UNIFORM_MTEST_ALL) THEN
  REWRITE_TAC[IN_UNIV; COMPLEX_NORM_MUL; NORM_CEXP_CHARACTER; REAL_MUL_RID;
              REAL_LE_REFL] THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FAMILY_SUMMABLE_BOUNDED]) THEN
    ASM_REWRITE_TAC[FAMILY_SUMMABLE_BOUNDED; COMPLEX_NORM_CX; REAL_ABS_NORM];
    DISCH_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`measure_real_integral m
        (\x:mixed_point.
           product rpl (\v. max (&0) (&1 - abs(FST x v))))`;
        `e:real`] REAL_SMALL_MUL_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:(I->int)->bool` THEN
  STRIP_TAC THEN
  EXISTS_TAC `\x:mixed_point.
     d * product rpl (\v. max (&0) (&1 - abs(FST x v)))` THEN
  ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL; SHAPE_TENT_REAL_INTEGRABLE] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[VSUM_COMPLEX_RMUL; GSYM COMPLEX_SUB_RDISTRIB; COMPLEX_NORM_MUL;
               NORM_CEXP_CHARACTER; REAL_MUL_LID; COMPLEX_NORM_CX;
               SHAPE_TENT_POS_LE; REAL_ARITH `&0 <= (x:real) ==> abs x = x`;
               REAL_LE_RMUL]);;

let SHAPE_FOURIER_SERIES_COEFF = prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (a:(I->int)->complex) (l:I->int).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     family_summable (cartesian_product rpl (\v:I. (:int))) a /\
     l IN cartesian_product rpl (\v:I. (:int))
     ==> measure_integral m
          (\x. family_sum (cartesian_product rpl (\v:I. (:int)))
                 (\k. a k * cexp(Cx(&2 * pi) * ii *
                       Cx(sum rpl (\v. FST x v * real_of_int(k v))))) *
               cexp(--(Cx(&2 * pi) * ii *
                   Cx(sum rpl (\v. FST x v * real_of_int(l v))))) *
               Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) =
         a l * measure_integral m
                (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL SHAPE_FOURIER_SERIES_COEFF_SUMS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(INST_TYPE [`:I->int`,`:A`] FAMILY_SUMS_UNIQUE) THEN
  EXISTS_TAC `cartesian_product (rpl:I->bool) (\v:I. (:int))` THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(rator(rator(concl th)))) THEN
                        REWRITE_TAC[th]) THEN
  MATCH_MP_TAC FAMILY_SUMS_EQ THEN
  EXISTS_TAC
   `\k:I->int. if k = l
               then (a:(I->int)->complex) l *
                    measure_integral m
                     (\x:mixed_point.
                        Cx(product rpl (\v. max (&0) (&1 - abs(FST x v)))))
               else Cx(&0)` THEN
  CONJ_TAC THENL
  [X_GEN_TAC `k:I->int` THEN DISCH_TAC THEN BETA_TAC THEN
   ASM_SIMP_TAC[GSYM COMPLEX_MUL_ASSOC;
     MEASURE_INTEGRAL_COMPLEX_LMUL_UNCONDITIONAL;
     SHAPE_TENT_CHARACTER_ORTHOGONAL] THEN COND_CASES_TAC THEN
   ASM_REWRITE_TAC[COMPLEX_MUL_RZERO];
   ALL_TAC] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL
     [`cartesian_product (rpl:I->bool) (\v:I. (:int))`; `{l:I->int}`;
      rand(rator(rator w)); rand(rator w)] FAMILY_SUMS_SUPERSET)) THEN
  ANTS_TAC THENL
  [ASM_SIMP_TAC[SING_SUBSET; IN_SING; COMPLEX_VEC_0];
   DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[FAMILY_SUMS_FINITE; FINITE_SING; VSUM_SING]);;

let MEASURE_INTEGRAL_COMPLEX_SUB_LMUL = prove
 (`!(m:A measure_space) (p:A->complex) (q:A->complex) (c:complex).
     measure_integrable m p /\ measure_integrable m q
     ==> measure_integral m (\x. p x - c * q x) =
         measure_integral m p - c * measure_integral m q`,
  ASM_SMT_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL; MEASURE_INTEGRAL_SUB]);;

let SHAPE_POISSON_SUMMATION_FLD = prove
 (`!(a:complex) (t:real).
     ~(t = &0) ==> a - Cx(inv t) * (a * Cx t) = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CX_INV] THEN
  SUBGOAL_THEN `~(Cx t = Cx(&0))` MP_TAC THENL
  [ASM_REWRITE_TAC[CX_INJ]; CONV_TAC COMPLEX_FIELD]);;

let SHAPE_POISSON_SUMMATION_AU3_POISSON_AT_ZERO =
  prove
 (`!(rpl:I->bool) (m:mixed_point measure_space)
    (f:mixed_point->complex) (C:real) (t:real).
     FINITE rpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                  (mixed_shape_topology rpl {}) m /\
     continuous_map (mixed_shape_topology rpl {},
                     (euclidean:complex topology)) f /\
     (!x. x IN ring_carrier(mixed_shape_ring rpl {})
          ==> norm(f x) <=
              C * product rpl (\v. inv((&1 + abs(FST x v)) pow 2))) /\
     family_summable (cartesian_product rpl (\v:I. (:int)))
       (\k. measure_integral m
             (\x. f x *
                  cexp(--(Cx(&2 * pi) * ii *
                          Cx(sum rpl (\v. FST x v * real_of_int(k v))))))) /\
     &0 < t /\
     measure_integral m
       (\x. Cx(product rpl (\v. max (&0) (&1 - abs(FST x v))))) = Cx t
     ==> family_sum (cartesian_product rpl (\v:I. (:int)))
           (\n. f(RESTRICTION rpl (\v. real_of_int(n v)),
                  RESTRICTION {} (\v:I. Cx(&0)))) =
         Cx(inv t) *
         family_sum (cartesian_product rpl (\v:I. (:int)))
           (\k. measure_integral m
                 (\x. f x *
                      cexp(--(Cx(&2 * pi) * ii *
                              Cx(sum rpl (\v. FST x v * real_of_int(k
                                  v)))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HAAR_MEASURE_MIXED_SHAPE_RADON) THEN
  SUBGOAL_THEN
   `continuous_map (mixed_shape_topology rpl {},euclidean)
     (\x:mixed_point.
        family_sum (cartesian_product rpl (\v:I. (:int)))
          (\n. (f:mixed_point->complex)
                 (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[SHAPE_PERIODIZATION_CONTINUOUS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `m:mixed_point measure_space`;
    `\x:mixed_point.
       family_sum (cartesian_product rpl (\v:I. (:int)))
         (\n. (f:mixed_point->complex)
                (RESTRICTION rpl (\v. FST x v + real_of_int(n v)), SND x)) -
       Cx(inv t) *
       family_sum (cartesian_product rpl (\v:I. (:int)))
         (\k. measure_integral m
               (\y. f y *
                    cexp(--(Cx(&2 * pi) * ii *
                            Cx(sum rpl (\v. FST y v * real_of_int(k v)))))) *
              cexp(Cx(&2 * pi) * ii *
                   Cx(sum rpl (\v. FST x v * real_of_int(k v)))))`]
    SHAPE_PERIODIC_FOURIER_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
  [REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUS_MAP_VECTOR_SUB; CONTINUOUS_MAP_COMPLEX_LMUL;
      SHAPE_FOURIER_SERIES_CONTINUOUS];
    MAP_EVERY X_GEN_TAC [`x:mixed_point`; `u:I`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `!n:I->int.
        RESTRICTION rpl
         (\v. RESTRICTION rpl
               (\v. if v = u then FST (x:mixed_point) v + &1
                    else FST x v) v + real_of_int(n v)) =
        RESTRICTION rpl
         (\v. (if v = u then FST x v + &1 else FST x v) + real_of_int(n v))`
     (fun th -> REWRITE_TAC[th]) THENL
    [ASM_SMT_TAC[RESTRICTION_EXTENSION; RESTRICTION];
     ALL_TAC] THEN
    ASM_SIMP_TAC[SHAPE_PERIODIZATION_PERIODIC;
                 REWRITE_RULE[] SHAPE_FOURIER_SERIES_PERIODIC];
    X_GEN_TAC `k:mixed_point` THEN STRIP_TAC THEN
    ABBREV_TAC `l = RESTRICTION rpl
      (\v. int_of_real(FST (k:mixed_point) v))` THEN
    SUBGOAL_THEN `(l:I->int) IN cartesian_product rpl (\v:I. (:int))`
    ASSUME_TAC THENL
    [EXPAND_TAC "l" THEN
     REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `!x:mixed_point.
        sum rpl (\v. FST x v * FST (k:mixed_point) v) =
        sum rpl (\v. FST x v * real_of_int((l:I->int) v))`
     (fun th -> REWRITE_TAC[th]) THENL
    [GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN ASM_SMT_TAC[RESTRICTION;
      REAL_OF_INT_OF_REAL];
     ALL_TAC] THEN
    ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; GSYM COMPLEX_MUL_ASSOC;
      MEASURE_INTEGRAL_COMPLEX_SUB_LMUL; SHAPE_TENT_COEFF_INTEGRABLE;
      SHAPE_FOURIER_SERIES_CONTINUOUS] THEN
    MP_TAC(SPEC_ALL SHAPE_PERIODIZATION_FOURIER_COEFF) THEN
    ASM_SMT_TAC[SHAPE_FOURIER_SERIES_COEFF; SHAPE_POISSON_SUMMATION_FLD]];
   ALL_TAC] THEN
  REWRITE_TAC[SHAPE_RING_0_TRANSLATE; COMPLEX_MUL_RZERO; CEXP_0;
              COMPLEX_MUL_RID; COMPLEX_SUB_0]);;

(* ------------------------------------------------------------------------- *)
(* Poisson summation on the real shape ring.                                 *)
(* For finite rpl and a Haar measure m on the shape ring of rpl and {},      *)
(* there is c > 0 such that for every continuous f with                      *)
(* norm(f x) <= C * product(1 / (1 + abs x_v)^2) whose Fourier transform     *)
(* FT(k) = integral of f x * cexp(-2 pi i sum_v x_v k_v) is summable over    *)
(* the integer points k, the values f(n) are summable and                    *)
(* sum_n f(n) = c * sum_k FT(k) (SHAPE_POISSON_SUMMATION). Proof: the        *)
(* periodization F of f and the Fourier series G of FT are continuous and    *)
(* 1-periodic, the tent-weighted Fourier coefficients of F - G / T vanish    *)
(* (T = integral of the tent), so it is 0 at ring_0 by the uniqueness        *)
(* theorem SHAPE_PERIODIC_FOURIER_UNIQUE; c = 1 / T.                         *)
(* ------------------------------------------------------------------------- *)

let SHAPE_POISSON_SUMMATION =
  prove
   (`!(rpl:I->bool) (m:mixed_point measure_space).
       FINITE rpl /\
       haar_measure (ring_additive_group(mixed_shape_ring rpl {}))
                    (mixed_shape_topology rpl {}) m
       ==> ?c. &0 < c /\
               !(f:mixed_point->complex) (C:real).
                 continuous_map (mixed_shape_topology rpl {},
                                 (euclidean:complex topology)) f /\
                 (!x. x IN ring_carrier(mixed_shape_ring rpl {})
                      ==> norm(f x) <=
                          C * product rpl
                                (\v. inv((&1 + abs(FST x v)) pow 2))) /\
                 family_summable (cartesian_product rpl (\v:I. (:int)))
                   (\k. measure_integral m
                         (\x. f x *
                              cexp(--(Cx(&2 * pi) * ii *
                                      Cx(sum rpl
                                         (\v. FST x v * real_of_int(k v)))))))
                 ==> family_summable (cartesian_product rpl (\v:I. (:int)))
                       (\n. f(RESTRICTION rpl (\v. real_of_int(n v)),
                              RESTRICTION {} (\v:I. Cx(&0)))) /\
                     family_sum (cartesian_product rpl (\v:I. (:int)))
                       (\n. f(RESTRICTION rpl (\v. real_of_int(n v)),
                              RESTRICTION {} (\v:I. Cx(&0)))) =
                     Cx c *
                     family_sum (cartesian_product rpl (\v:I. (:int)))
                       (\k. measure_integral m
                             (\x. f x *
                                  cexp(--(Cx(&2 * pi) * ii *
                                          Cx(sum rpl
                                           (\v. FST x v * real_of_int(k
                                               v)))))))`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL SHAPE_TENT_INTEGRAL_POS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `inv t:real` THEN ASM_SIMP_TAC[REAL_LT_INV] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN CONJ_TAC THENL
    [MP_TAC(SPEC_ALL SHAPE_PERIODIZATION_USUMMABLE) THEN
     ASM_REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPEC `ring_0(mixed_shape_ring (rpl:I->bool) {})`) THEN
     REWRITE_TAC[RING_0; SHAPE_RING_0_TRANSLATE];
     MATCH_MP_TAC SHAPE_POISSON_SUMMATION_AU3_POISSON_AT_ZERO THEN
     EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[]]);;
