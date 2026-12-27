(* ========================================================================= *)
(* Haar measures on the adele ring of a number field.                        *)
(* Additive group of a product ring; Haar measures on R, C, the mixed space, *)
(* the infinite adeles, the finite adeles (O-hat of measure 1), the adeles;  *)
(* the moduli of multiplication (|c|^2 on C, the place products on the mixed *)
(* space and the infinite adeles); the place-product form of the infinite    *)
(* idele norm.                                                               *)
(*                                                                           *)
(* The lemmas of a proof stand above its theorem.                            *)
(* ========================================================================= *)
(* Pruned for this repository: 115 of 164 theorems of this file are kept.    *)
needs "FLT/haarconstruct.ml";;
needs "FLT/infinite_adele_mixed.ml";;
needs "FLT/ideles.ml";;

(* ------------------------------------------------------------------------- *)
(* RING_ADDITIVE_GROUP_PROD_RING                                             *)
(* ------------------------------------------------------------------------- *)

let RING_ADDITIVE_GROUP_PROD_RING =
  prove(`!(r:A ring) (s:B ring).
          ring_additive_group(prod_ring r s) =
          prod_group (ring_additive_group r) (ring_additive_group s)`,
    REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; PROD_GROUP; PROD_RING]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MEASURE_REAL_EXISTS                                                  *)
(* ------------------------------------------------------------------------- *)

(* The image of Lebesgue measure on real^1 under drop is a Haar measure of   *)
(* the additive group of the reals.                                          *)
let HAAR_MEASURE_REAL_PUSHFORWARD_LEBESGUE = prove
 (`haar_measure (ring_additive_group real_ring) euclideanreal
    (pushforward_measure (drop:real^1->real) (:real)
      (lebesgue_measure:(real^1)measure_space))`,
  SUBGOAL_THEN `(:real) = group_carrier(ring_additive_group real_ring)`
  SUBST1_TAC THENL
   [REWRITE_TAC[RING_ADDITIVE_GROUP; REAL_RING_CLAUSES]; ALL_TAC] THEN
  MATCH_MP_TAC HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM THEN
  MAP_EVERY EXISTS_TAC
   [`group((:real^1),vec 0,(\x:real^1. --x),(\x y:real^1. x + y))`;
    `euclidean:(real^1)topology`] THEN
  REWRITE_TAC[LEBESGUE_MEASURE_HAAR] THEN CONJ_TAC THENL
   [REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `lift` THEN
    REWRITE_TAC[group_isomorphisms; group_homomorphism; GROUP_REAL_VECTOR_ADD;
                RING_ADDITIVE_GROUP; REAL_RING_CLAUSES; SUBSET_UNIV;
                LIFT_DROP; DROP_VEC; DROP_NEG; DROP_ADD;
                LIFT_NUM; LIFT_NEG; LIFT_ADD];
    SMT_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps; CONTINUOUS_MAP_LIFT;
      CONTINUOUS_MAP_DROP; LIFT_DROP]]);;

let HAAR_MEASURE_REAL_EXISTS =
  prove(`?m:real measure_space.
          haar_measure (ring_additive_group real_ring) euclideanreal m`,
    MESON_TAC[HAAR_MEASURE_REAL_PUSHFORWARD_LEBESGUE]);;

let COMPLEX_RING_ADDITIVE_GROUP_EUCLIDEAN = prove
 (`ring_additive_group complex_ring =
   group((:real^2),vec 0,(\x:real^2. --x),(\x y:real^2. x + y))`,
  MP_TAC(fst(EQ_IMP_RULE(ISPEC
     `((:real^2),(vec 0:real^2),(\x:real^2. --x),(\x y:real^2. x + y))`
     (CONJUNCT2 group_tybij)))) THEN
  REWRITE_TAC[IN_UNIV] THEN
  ANTS_TAC THENL [VECTOR_ARITH_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[GROUPS_EQ; RING_ADDITIVE_GROUP; COMPLEX_RING_CLAUSES;
                  group_carrier; group_id; group_inv; group_mul] THEN
  REWRITE_TAC[FUN_EQ_THM; COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MEASURE_COMPLEX_EXISTS                                               *)
(* ------------------------------------------------------------------------- *)

let HAAR_MEASURE_COMPLEX_EXISTS =
  prove(`?m:complex measure_space.
          haar_measure (ring_additive_group complex_ring)
                       (euclidean:complex topology) m`,
    ASM_SMT_TAC[COMPLEX_RING_ADDITIVE_GROUP_EUCLIDEAN; LEBESGUE_MEASURE_HAAR]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MODULUS_COMPLEX_RING_MUL                                             *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_COMPLEX_RING_MUL =
  prove(`!c:complex.
          ~(c = Cx(&0))
          ==> haar_modulus (ring_additive_group complex_ring)
                           (euclidean:complex topology) (\z. c * z) =
              norm c pow 2`,
    SIMP_TAC[COMPLEX_RING_ADDITIVE_GROUP_EUCLIDEAN;
             HAAR_MODULUS_COMPLEX_MUL]);;

(* ------------------------------------------------------------------------- *)
(* MIXED_SPACE_RING_HAAR                                                     *)
(* ------------------------------------------------------------------------- *)

let SHAPE_SECOND_COUNTABLE_EUCLIDEANREAL = prove
 (`second_countable euclideanreal`,
  MATCH_ACCEPT_TAC EUCLIDEANREAL_SECOND_COUNTABLE);;

let HAAR_MEASURE_MIXED_SHAPE_EXISTS = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     FINITE rpl /\ FINITE cpl
     ==> ?m. haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                          (mixed_shape_topology rpl cpl) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[mixed_shape_ring; mixed_shape_topology;
              RING_ADDITIVE_GROUP_PROD_RING; RING_ADDITIVE_GROUP_PRODUCT_RING]
  THEN
  X_CHOOSE_TAC `mr:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
  X_CHOOSE_TAC `mc:complex measure_space` HAAR_MEASURE_COMPLEX_EXISTS THEN
  MP_TAC(ISPECL [`rpl:I->bool`;
                 `\v:I. ring_additive_group real_ring`;
                 `\v:I. euclideanreal`; `\v:I. mr:real measure_space`]
                HAAR_MEASURE_PRODUCT_GROUP) THEN
  ASM_REWRITE_TAC[SHAPE_SECOND_COUNTABLE_EUCLIDEANREAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:(I->real)measure_space`
    (ASSUME_TAC o CONJUNCT1)) THEN
  MP_TAC(ISPECL [`cpl:I->bool`;
                 `\v:I. ring_additive_group complex_ring`;
                 `\v:I. (euclidean:complex topology)`;
                 `\v:I. mc:complex measure_space`]
                HAAR_MEASURE_PRODUCT_GROUP) THEN
  ASM_REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN] THEN
  DISCH_THEN(X_CHOOSE_THEN `m2:(I->complex)measure_space`
    (ASSUME_TAC o CONJUNCT1)) THEN
  EXISTS_TAC `prod_measure (m1:(I->real)measure_space)
                           (m2:(I->complex)measure_space)` THEN
  MATCH_MP_TAC HAAR_MEASURE_PROD_GROUP THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
  ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; SHAPE_SECOND_COUNTABLE_EUCLIDEANREAL;
               SECOND_COUNTABLE_EUCLIDEAN]);;

let MIXED_SPACE_RING_HAAR =
  prove(`!k:A ring.
          number_field k
          ==> ?m. haar_measure (ring_additive_group(mixed_space_ring k))
                               (mixed_space_topology k) m`,
  SIMP_TAC[MIXED_SPACE_RING_SHAPE; MIXED_SPACE_TOPOLOGY_SHAPE; HAAR_MEASURE_MIXED_SHAPE_EXISTS;
    FINITE_INFINITE_PLACES_REAL_COMPLEX]);;

let MIXED_SPACE_REAL_PLACE_SPLIT_HAAR_MRS_PROJF = prove
 (`!(top:B topology) (X:K->A topology) k i.
      i IN k
      ==> continuous_map (prod_topology (product_topology k X) top,X i)
                         (\x. FST x i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:(K->A)#B. FST x i) = (\y. y i) o FST` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_FST; CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

let SHAPE_REAL_SPLIT_BIJECTION = prove
 (`!(r:I->bool) (s:I->bool) (i0:I).
      i0 IN r
      ==> (!x. x IN cartesian_product r (\v. (:real)) CROSS
                    cartesian_product s (\v. (:complex))
               ==> (FST x i0,RESTRICTION (r DELETE i0) (FST x),SND x) IN
                   (:real) CROSS
                   (cartesian_product (r DELETE i0) (\v. (:real)) CROSS
                    cartesian_product s (\v. (:complex))) /\
                   (RESTRICTION r
                     (\v. if v = i0 then FST x i0
                          else RESTRICTION (r DELETE i0) (FST x) v),
                    SND x) = x) /\
          (!y. y IN (:real) CROSS
                    (cartesian_product (r DELETE i0) (\v. (:real)) CROSS
                     cartesian_product s (\v. (:complex)))
               ==> (RESTRICTION r
                     (\v. if v = i0 then FST y else FST(SND y) v),
                    SND(SND y)) IN
                   cartesian_product r (\v. (:real)) CROSS
                   cartesian_product s (\v. (:complex)) /\
                   (RESTRICTION r
                     (\v. if v = i0 then FST y else FST(SND y) v) i0,
                    RESTRICTION (r DELETE i0)
                     (RESTRICTION r
                       (\v. if v = i0 then FST y else FST(SND y) v)),
                    SND(SND y)) = y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_CARTESIAN_PRODUCT; IN_UNIV; PAIR_EQ;
    FUN_EQ_THM; RESTRICTION; IN_DELETE; EXTENSIONAL; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

let SHAPE_REAL_SPLIT_HAAR_MRS_ISO = prove
 (`!(r:I->bool) (s:I->bool) (i0:I).
      i0 IN r
      ==> group_isomorphism
           (prod_group (product_group r (\v. ring_additive_group real_ring))
                       (product_group s
                         (\v. ring_additive_group complex_ring)),
            prod_group (ring_additive_group real_ring)
             (prod_group
               (product_group (r DELETE i0)
                              (\v. ring_additive_group real_ring))
               (product_group s (\v. ring_additive_group complex_ring))))
           (\x. FST x i0,RESTRICTION (r DELETE i0) (FST x),SND x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL SHAPE_REAL_SPLIT_BIJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_ISOMORPHISM; GROUP_HOMOMORPHISM; PROD_GROUP;
              PRODUCT_GROUP; RING_ADDITIVE_GROUP; REAL_RING_CLAUSES;
              COMPLEX_RING_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    ASM_SMT_TAC[RESTRICTION; FUN_EQ_THM];
    ASM_SMT_TAC[IN_IMAGE];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[PAIR_EQ]) THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `x:mixed_point` th) THEN
      MP_TAC(SPEC `y:mixed_point` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let CONTINUOUS_MAP_FST_PRODUCT_PROJECTION = prove
 (`!(top:B topology) (X:K->A topology) k i.
      i IN k
      ==> continuous_map (prod_topology (product_topology k X) top,X i)
                         (\x. FST x i)`,
  MATCH_ACCEPT_TAC MIXED_SPACE_REAL_PLACE_SPLIT_HAAR_MRS_PROJF);;

let CONTINUOUS_MAP_FST_REAL_PRODUCT_PROJECTION = GEN_ALL(REWRITE_RULE[]
  (ISPECL [`top:B topology`; `\v:I. euclideanreal`]
   CONTINUOUS_MAP_FST_PRODUCT_PROJECTION));;

let SHAPE_REAL_INSERT_CONTINUOUS_MAP = prove
 (`!(s:I->bool) (cpl:I->bool) (a:I).
     continuous_map
      (prod_topology euclideanreal (mixed_shape_topology s cpl),
       mixed_shape_topology (a INSERT s) cpl)
      (\y:real#mixed_point.
          RESTRICTION (a INSERT s)
            (\v. if v = a then FST y else FST(SND y) v),
          SND(SND y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_shape_topology;
    CONTINUOUS_MAP_PAIRED] THEN CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                RESTRICTION_IN_EXTENSIONAL] THEN
    X_GEN_TAC `v:I` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RESTRICTION] THEN
    ASM_CASES_TAC `v:I = a` THEN
    ASM_REWRITE_TAC[ETA_AX; CONTINUOUS_MAP_FST] THEN
    SUBGOAL_THEN
     `(\y:real#mixed_point. FST(SND y) v) = (\x:I->real. x v) o FST o SND`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_SND; CONTINUOUS_MAP_FST;
      CONTINUOUS_MAP_PRODUCT_PROJECTION];
    ASM_SMT_TAC[o_DEF; CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_SND]]);;

let SHAPE_REAL_SPLIT_HOMEOMORPHIC_MAPS = prove
 (`!(r:I->bool) (s:I->bool) (i0:I).
      i0 IN r
      ==> homeomorphic_maps
           (prod_topology (product_topology r (\v. euclideanreal))
                     (product_topology s (\v. (euclidean:complex topology))),
            prod_topology euclideanreal
             (prod_topology
               (product_topology (r DELETE i0) (\v. euclideanreal))
               (product_topology s (\v. (euclidean:complex topology)))))
           ((\x. FST x i0,RESTRICTION (r DELETE i0) (FST x),SND x),
            (\y:real#mixed_point.
              RESTRICTION r (\v. if v = i0 then FST y else FST(SND y) v),
              SND(SND y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL SHAPE_REAL_SPLIT_BIJECTION) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[homeomorphic_maps; TOPSPACE_PROD_TOPOLOGY;
              TOPSPACE_PRODUCT_TOPOLOGY; o_DEF; TOPSPACE_EUCLIDEAN;
              TOPSPACE_EUCLIDEANREAL] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_MAP_PAIRED] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[CONTINUOUS_MAP_FST_REAL_PRODUCT_PROJECTION];
      REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                  RESTRICTION_IN_EXTENSIONAL] THEN
      X_GEN_TAC `v:I` THEN REWRITE_TAC[IN_DELETE] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[RESTRICTION; IN_DELETE;
        CONTINUOUS_MAP_FST_REAL_PRODUCT_PROJECTION];
      REWRITE_TAC[CONTINUOUS_MAP_SND]];
    MP_TAC(ISPECL [`r DELETE (i0:I)`; `s:I->bool`; `i0:I`]
           SHAPE_REAL_INSERT_CONTINUOUS_MAP) THEN
    ASM_SIMP_TAC[INSERT_DELETE; mixed_shape_topology];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP = prove
 (`!(r:A ring) top a.
        topological_ring r top /\ ring_unit r a
        ==> homeomorphic_map (top,top) (ring_mul r a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
  EXISTS_TAC `ring_mul r (ring_inv r a):A->A` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [topological_ring]) THEN
  SUBGOAL_THEN
   `!b:A. b IN ring_carrier r ==> continuous_map (top,top) (ring_mul r b)`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:A` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul r (b:A) = (\z. ring_mul r (FST z) (SND z)) o (\x. b,x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `prod_topology (top:A topology) top` THEN ASM_SIMP_TAC[CONTINUOUS_MAP_PAIRWISE;
      o_DEF; CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST];
    ALL_TAC] THEN
  ASM_SMT_TAC[homeomorphic_maps; RING_MUL_ASSOC; RING_INV; RING_MUL_LINV;
    RING_MUL_RINV; RING_MUL_LID; ring_unit]);;

let HAAR_MODULUS_PROD_EXISTS = prove
 (`!(G:A group) (H:B group) top top' f h.
     (?m. haar_measure G top m) /\ (?m. haar_measure H top' m) /\
     second_countable top /\ second_countable top' /\
     group_automorphism G f /\ homeomorphic_map (top,top) f /\
     group_automorphism H h /\ homeomorphic_map (top',top') h
     ==> haar_modulus (prod_group G H) (prod_topology top top')
                      (\z. f (FST z),h (SND z)) =
         haar_modulus G top f * haar_modulus H top' h`,
  ASM_SMT_TAC[HAAR_MODULUS_PROD]);;

let HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_PRODUCT_HOMEO = prove
 (`!k (tops:K->A topology) f g.
     (!i. i IN k ==> homeomorphic_maps (tops i,tops i) (f i,g i))
     ==> homeomorphic_maps (product_topology k tops,product_topology k tops)
          ((\x. RESTRICTION k (\i. f i (x i))),
           (\x. RESTRICTION k (\i. g i (x i))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[homeomorphic_maps] THEN DISCH_TAC THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; TOPSPACE_PRODUCT_TOPOLOGY;
              IN_CARTESIAN_PRODUCT; o_THM; SUBSET; FORALL_IN_IMAGE;
              IN_EXTENSIONAL; FUN_EQ_THM] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN REPEAT STRIP_TAC THEN
  TRY COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(MATCH_MP_TAC(REWRITE_RULE[o_DEF] CONTINUOUS_MAP_COMPOSE) THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]) THEN
  ASM_SMT_TAC[IN_EXTENSIONAL; IN]);;

let HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_REAL_MUL_FACTS = prove
 (`!c. ~(c = &0)
       ==> ring_unit real_ring c /\
           homeomorphic_map (euclideanreal,euclideanreal) (ring_mul real_ring
               c) /\
           haar_modulus (ring_additive_group real_ring) euclideanreal
                        (ring_mul real_ring c) = abs c`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_mul real_ring c = (\x. c * x)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_RING_CLAUSES; FUN_EQ_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[HAAR_MODULUS_REAL_MUL; FIELD_UNIT; FIELD_REAL_RING;
    REAL_RING_CLAUSES; IN_UNIV; HOMEOMORPHIC_MAP_MAPS] THEN
  EXISTS_TAC `\x:real. inv c * x` THEN
  ASM_SIMP_TAC[homeomorphic_maps; CONTINUOUS_MAP_REAL_LMUL; CONTINUOUS_MAP_ID;
               REAL_MUL_ASSOC;
               REAL_MUL_LINV; REAL_MUL_RINV; REAL_MUL_LID]);;

let HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_COMPLEX_MUL_FACTS = prove
 (`!c. ~(c = Cx(&0))
       ==> ring_unit complex_ring c /\
           homeomorphic_map (euclidean,euclidean) (ring_mul complex_ring c) /\
           haar_modulus (ring_additive_group complex_ring) euclidean
                        (ring_mul complex_ring c) = norm c pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ring_unit complex_ring c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIELD_UNIT; FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES;
                 IN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP;
               TOPOLOGICAL_RING_COMPLEX_RING] THEN
  SUBGOAL_THEN `ring_mul complex_ring c = (\z. c * z)` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_RING_CLAUSES; FUN_EQ_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[HAAR_MODULUS_COMPLEX_RING_MUL]);;

let RING_MUL_PROD_RING_PAIR = prove
 (`!r1 r2 (x:A) (y:B). ring_mul (prod_ring r1 r2) (x,y) =
     (\z. ring_mul r1 x (FST z), ring_mul r2 y (SND z))`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; PROD_RING]);;

let HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_PRODUCT_RMUL_HOMEO = prove
 (`!k (r:A ring) top (c:K->A).
     (!i. i IN k ==> homeomorphic_map (top,top) (ring_mul r (c i)))
     ==> homeomorphic_map (product_topology k (\i. top),
                           product_topology k (\i. top))
                          (ring_mul (product_ring k (\i. r)) c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; PRODUCT_RING] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `g:K->A->A` THEN DISCH_TAC THEN
  EXISTS_TAC `\x. RESTRICTION k (\i. (g:K->A->A) i (x i))` THEN
  MP_TAC(ISPECL [`k:K->bool`; `\i:K. top:A topology`;
                 `\i:K. ring_mul r ((c:K->A) i)`; `g:K->A->A`]
                HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_PRODUCT_HOMEO) THEN
  ASM_REWRITE_TAC[]);;

let HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_PRODUCT_RMUL_MODULUS = prove
 (`!k (r:A ring) top m (c:K->A).
     FINITE k /\ haar_measure (ring_additive_group r) top m /\
     second_countable top /\
     (!i. i IN k ==> ring_unit r (c i) /\
                     homeomorphic_map (top,top) (ring_mul r (c i)))
     ==> haar_modulus (ring_additive_group(product_ring k (\i. r)))
                      (product_topology k (\i. top))
                      (ring_mul (product_ring k (\i. r)) c) =
         product k (\i. haar_modulus (ring_additive_group r) top
                                     (ring_mul r (c i)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[RING_ADDITIVE_GROUP_PRODUCT_RING; PRODUCT_RING] THEN
  MP_TAC(ISPECL [`k:K->bool`; `\i:K. ring_additive_group(r:A ring)`;
                 `\i:K. top:A topology`; `\i:K. m:A measure_space`;
                 `\i:K. ring_mul r ((c:K->A) i)`] HAAR_MODULUS_PRODUCT) THEN
  ASM_SIMP_TAC[RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MODULUS_MIXED_SPACE_MUL                                              *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_MIXED_SHAPE_MUL =
  prove
   (`!(rpl:I->bool) (cpl:I->bool) (w:mixed_point).
          mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) /\ ring_unit
              (mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) w
          ==> haar_modulus (ring_additive_group(mixed_shape_ring (rpl:I->bool)
              (cpl:I->bool)))
                           (mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
                           (ring_mul (mixed_shape_ring (rpl:I->bool)
                               (cpl:I->bool)) w) =
              product ((rpl:I->bool)) (\v. abs(FST w v)) *
              product ((cpl:I->bool)) (\v. norm(SND w v) pow 2)`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_shape_ring; mixed_shape_topology;
                RING_UNIT_PROD_RING; RING_MUL_PROD_RING_PAIR;
                  RING_ADDITIVE_GROUP_PROD_RING] THEN
    MAP_EVERY X_GEN_TAC
     [`rpl:I->bool`; `cpl:I->bool`; `w1:I->real`; `w2:I->complex`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `FINITE((rpl:I->bool)) /\
                  FINITE((cpl:I->bool))` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET; mixed_shape_admissible;
                    REAL_COMPLEX_INFINITE_PLACES_SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(!v. v IN (rpl:I->bool) ==> ~(w1 v = (&0:real))) /\
      (!v. v IN (cpl:I->bool) ==> ~(w2 v = Cx(&0)))`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(SIMP_RULE[RING_UNIT_PRODUCT_RING; IN_CARTESIAN_PRODUCT;
        IN_ELIM_THM; FIELD_UNIT; FIELD_REAL_RING; FIELD_COMPLEX_RING;
        REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV]) THEN
      ASM_MESON_TAC[];
      ALL_TAC] THEN
    X_CHOOSE_TAC `mr:real measure_space` HAAR_MEASURE_REAL_EXISTS THEN
    X_CHOOSE_TAC `mc:complex measure_space` HAAR_MEASURE_COMPLEX_EXISTS THEN
    W(MP_TAC o PART_MATCH (lhand o rand) HAAR_MODULUS_PROD_EXISTS o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC[RING_ADDITIVE_GROUP_PRODUCT_RING] THEN MP_TAC(ISPECL
         [`rpl:I->bool`; `\v:I. ring_additive_group real_ring`;
          `\v:I. euclideanreal`; `\v:I. mr:real measure_space`]
         HAAR_MEASURE_PRODUCT_GROUP) THEN
        ASM_REWRITE_TAC[EUCLIDEANREAL_SECOND_COUNTABLE] THEN MESON_TAC[];
        REWRITE_TAC[RING_ADDITIVE_GROUP_PRODUCT_RING] THEN MP_TAC(ISPECL
         [`cpl:I->bool`; `\v:I. ring_additive_group complex_ring`;
          `\v:I. (euclidean:complex topology)`;
          `\v:I. mc:complex measure_space`]
         HAAR_MEASURE_PRODUCT_GROUP) THEN
        ASM_REWRITE_TAC[SECOND_COUNTABLE_EUCLIDEAN] THEN MESON_TAC[];
        ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
      ASM_SMT_TAC[ETA_AX; RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM; SECOND_COUNTABLE_PRODUCT_TOPOLOGY;
        FINITE_IMP_COUNTABLE; EUCLIDEANREAL_SECOND_COUNTABLE; SECOND_COUNTABLE_EUCLIDEAN;
        HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_PRODUCT_RMUL_HOMEO;
        HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_REAL_MUL_FACTS;
        HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_COMPLEX_MUL_FACTS];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ETA_AX]] THEN
    ASM_SIMP_TAC[HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_PRODUCT_RMUL_MODULUS;
      EUCLIDEANREAL_SECOND_COUNTABLE; SECOND_COUNTABLE_EUCLIDEAN;
      HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_REAL_MUL_FACTS;
      HAAR_MODULUS_MIXED_SHAPE_MUL_ADH_COMPLEX_MUL_FACTS]);;

(* The number-field case, as an instance of the shape theorem.               *)
let HAAR_MODULUS_MIXED_SPACE_MUL = prove
 (`!(k:A ring) (w:mixed_space_point).
          number_field k /\ ring_unit (mixed_space_ring k) w
          ==> haar_modulus (ring_additive_group(mixed_space_ring k))
                           (mixed_space_topology k)
                           (ring_mul (mixed_space_ring k) w) =
              product (real_infinite_places k) (\v. abs(FST w v)) *
              product (complex_infinite_places k) (\v. norm(SND w v) pow 2)`,
  ASM_SMT_TAC[MIXED_SPACE_RING_SHAPE; MIXED_SPACE_TOPOLOGY_SHAPE;
    HAAR_MODULUS_MIXED_SHAPE_MUL; NUMBER_FIELD_MIXED_SHAPE]);;

let INFINITE_ADELE_RING_HAAR_ADH_RING_HOMEO_INV = prove
 (`!r r' tr tr' (f:A->B) h.
     ring_isomorphism (r,r') f /\ homeomorphic_maps (tr,tr') (f,h) /\
     topspace tr = ring_carrier r /\ topspace tr' = ring_carrier r'
     ==> group_isomorphism (ring_additive_group r',ring_additive_group r) h /\
         homeomorphic_map (tr',tr) h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[RING_ISOMORPHISM; HOMEOMORPHIC_MAPS_MAP] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ring_homomorphism; SUBSET; FORALL_IN_IMAGE;
    ASSUME `topspace (tr:A topology) = ring_carrier r`;
    ASSUME `topspace (tr':B topology) = ring_carrier r'`]) THEN
  REWRITE_TAC[group_isomorphism] THEN EXISTS_TAC `f:A->B` THEN
  REWRITE_TAC[group_isomorphisms; group_homomorphism; RING_ADDITIVE_GROUP;
    SUBSET; FORALL_IN_IMAGE] THEN ASM_SMT_TAC[RING_ADD; RING_NEG;
    RING_0; IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* INFINITE_ADELE_RING_HAAR                                                  *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_RING_HAAR =
  prove
   (`!k:A ring.
          number_field k
          ==> ?m. haar_measure (ring_additive_group(infinite_adele_ring k))
                               (infinite_adele_topology k) m`,
    ASM_SMT_TAC[MIXED_SPACE_RING_HAAR; INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM;
      HOMEOMORPHIC_MAP_MAPS; INFINITE_ADELE_RING_HAAR_ADH_RING_HOMEO_INV;
      TOPSPACE_INFINITE_ADELE_MIXED_SPACE; HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* INFINITE_IDELE_NORM_PLACES                                                *)
(* ------------------------------------------------------------------------- *)

let INFINITE_IDELE_NORM_PLACES =
  prove
   (`!(k:A ring) (z:(A->complex)->complex).
          number_field k /\ z IN ring_carrier(infinite_adele_ring k)
          ==> infinite_idele_norm k z =
              product (infinite_places k)
               (\v. norm(z(infinite_place_embedding k v)) pow
                    (if v IN real_infinite_places k then 1 else 2))`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[infinite_idele_norm] THEN
    SUBGOAL_THEN `FINITE(complex_embeddings(k:A ring))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[FINITE_COMPLEX_EMBEDDINGS]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!h. h IN complex_embeddings k
          ==> norm((z:(A->complex)->complex)
                   (RESTRICTION (ring_carrier k) (cnj o h))) = norm(z h)`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring(k:A
           ring))` THEN
      ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; COMPLEX_NORM_CNJ];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\g:A->complex x:A. norm(g x)`;
                   `\g:A->complex. norm((z:(A->complex)->complex) g)`;
                   `complex_embeddings(k:A ring)`]
      (MATCH_MP ITERATE_IMAGE_GEN MONOIDAL_REAL_MUL)) THEN
    ASM_REWRITE_TAC[GSYM product] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[infinite_places] THEN MATCH_MP_TAC PRODUCT_EQ THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `g:A->complex` THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `!h. h IN complex_embeddings k /\
          (\x. norm(h x)) = (\x. norm((g:A->complex) x))
          ==> norm((z:(A->complex)->complex) h) = norm(z g)`
    ASSUME_TAC THENL
     [X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `h IN {g, RESTRICTION (ring_carrier k) (cnj o (g:A->complex))}`
      MP_TAC THENL
       [ASM_SIMP_TAC[GSYM INFINITE_PLACE_EMBEDDINGS; IN_ELIM_THM]; ALL_TAC] THEN
      REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[IN_REAL_INFINITE_PLACES_NORM;
             ASSUME `(g:A->complex) IN complex_embeddings k`] THEN
    SUBGOAL_THEN
     `norm((z:(A->complex)->complex)
           (infinite_place_embedding k (\x. norm((g:A->complex) x)))) =
      norm(z g)`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[infinite_place_embedding];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `product {h | h IN complex_embeddings k /\
                   (\x. norm(h x)) = (\x. norm((g:A->complex) x))}
              (\h. norm((z:(A->complex)->complex) g))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[PRODUCT_EQ];
      SIMP_TAC[PRODUCT_CONST; FINITE_RESTRICT;
               ASSUME `FINITE(complex_embeddings(k:A ring))`] THEN
      ASM_SMT_TAC[CARD_INFINITE_PLACE_EMBEDDINGS]]);;

let HAAR_MODULUS_INFINITE_ADELE_MUL_ADH_RING_HOMEO_ISOS = prove
 (`!(r:A ring) (r':B ring) tr tr' f g.
        ring_homomorphism (r,r') f /\ homeomorphic_maps (tr,tr') (f,g) /\
        topspace tr = ring_carrier r /\ topspace tr' = ring_carrier r'
        ==> group_isomorphisms (ring_additive_group r,ring_additive_group r')
                               (f,g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[homeomorphic_maps] THEN STRIP_TAC THEN
  REWRITE_TAC[GROUP_ISOMORPHISMS; RING_ADDITIVE_GROUP] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ring_homomorphism (r,r') (f:A->B)` THEN
    SIMP_TAC[ring_homomorphism; group_homomorphism; RING_ADDITIVE_GROUP];
    REPEAT(FIRST_X_ASSUM(MP_TAC o
      MATCH_MP CONTINUOUS_MAP_IMAGE_SUBSET_TOPSPACE)) THEN
    ASM SET_TAC[]]);;

let HAAR_MODULUS_EQ_ON_CARRIER = prove
 (`!(G:A group) (top:A topology) (f:A->A) g.
        (!x. x IN group_carrier G ==> f x = g x)
        ==> haar_modulus G top f = haar_modulus G top g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[haar_modulus] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
  REPEAT(AP_TERM_TAC THEN ABS_TAC) THEN
  MATCH_MP_TAC(TAUT `(p ==> (q <=> r)) ==> (p ==> q <=> p ==> r)`) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (f:A->A) s = IMAGE g s` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(SET_RULE
   `(!x:A. x IN s ==> (f:A->A) x = g x) ==> IMAGE f s = IMAGE g s`) THEN
  ASM_SMT_TAC[MEASURE_FINITE_SUBSET_CARRIER; haar_measure; radon_measure;
    topological_group]);;

let HAAR_MODULUS_INFINITE_ADELE_MUL_ADH_IDELE_NORM_MIXED = prove
 (`!(k:A ring) (z:(A->complex)->complex).
        number_field k /\ z IN ring_carrier(infinite_adele_ring k)
        ==> infinite_idele_norm k z =
            product (real_infinite_places k)
                    (\v. abs(FST(mixed_space_map k z) v)) *
            product (complex_infinite_places k)
                    (\v. norm(SND(mixed_space_map k z) v) pow 2)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INFINITE_IDELE_NORM_PLACES] THEN
  REWRITE_TAC[mixed_space_map; complex_infinite_places] THEN
  ASSUME_TAC(CONJUNCT1(SPEC_ALL REAL_COMPLEX_INFINITE_PLACES_SUBSET))
  THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
   [MATCH_MP (SET_RULE `(s:(A->real)->bool) SUBSET t ==> t = s UNION (t DIFF
       s)`) th]) THEN
  ASM_SIMP_TAC[PRODUCT_UNION; FINITE_DIFF; FINITE_INFINITE_PLACES;
               FINITE_INFINITE_PLACES_REAL_COMPLEX;
               SET_RULE `DISJOINT (s:(A->real)->bool) (t DIFF s)`] THEN
  BINOP_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN
  SIMP_TAC[RESTRICTION; IN_DIFF; REAL_POW_1] THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL INFINITE_PLACE_EMBEDDING) THEN
  ABBREV_TAC `e = infinite_place_embedding k (v:A->real)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->complex) IN real_embeddings k` MP_TAC THENL
   [ASM_SMT_TAC[IN_REAL_INFINITE_PLACES_NORM];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_NORM THEN REWRITE_TAC[REAL_CNJ] THEN
  UNDISCH_TAC
   `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring(k:A ring))`
       THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MODULUS_INFINITE_ADELE_MUL                                           *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_INFINITE_ADELE_MUL =
  prove
   (`!(k:A ring) (z:(A->complex)->complex).
          number_field k /\ ring_unit (infinite_adele_ring k) z
          ==> haar_modulus (ring_additive_group(infinite_adele_ring k))
                           (infinite_adele_topology k)
                           (ring_mul (infinite_adele_ring k) z) =
              infinite_idele_norm k z`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `k:A ring` INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM) THEN
    ASM_SIMP_TAC[HOMEOMORPHIC_MAP_MAPS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC
     `h:mixed_space_point->(A->complex)->complex`)) THEN
    MP_TAC(SPEC `k:A ring` INFINITE_ADELE_RING_HAAR) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `m:((A->complex)->complex) measure_space`) THEN
    MP_TAC(ISPECL
     [`ring_additive_group(infinite_adele_ring(k:A ring))`;
      `ring_additive_group(mixed_space_ring(k:A ring))`;
      `infinite_adele_topology(k:A ring)`; `mixed_space_topology(k:A ring)`;
      `mixed_space_map(k:A ring)`;
      `h:mixed_space_point->(A->complex)->complex`;
      `ring_mul (infinite_adele_ring k) (z:(A->complex)->complex)`;
      `m:((A->complex)->complex) measure_space`] HAAR_MODULUS_TRANSPORT) THEN
    ASM_SMT_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY; RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM;
      TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP; TOPOLOGICAL_RING_INFINITE_ADELE_RING;
      HAAR_MODULUS_EQ_ON_CARRIER; RING_ADDITIVE_GROUP; o_THM; GROUP_ISOMORPHISMS; ring_homomorphism;
      RING_ISOMORPHISM_IMP_HOMOMORPHISM; HAAR_MODULUS_MIXED_SPACE_MUL;
      HAAR_MODULUS_INFINITE_ADELE_MUL_ADH_IDELE_NORM_MIXED; RING_UNIT_HOMOMORPHIC_IMAGE;
        HAAR_MODULUS_INFINITE_ADELE_MUL_ADH_RING_HOMEO_ISOS; TOPSPACE_INFINITE_ADELE_MIXED_SPACE;
          ring_unit]);;

let IMAGE_RING_MUL_1 = prove
 (`!(r:A ring) s. s SUBSET ring_carrier r ==> IMAGE (ring_mul r (ring_1 r)) s
     = s`,
  REWRITE_TAC[SUBSET; EXTENSION; IN_IMAGE] THEN MESON_TAC[RING_MUL_LID]);;

let FINITE_ADELE_RING_HAAR_ADH_FACT_SUC_IMAGE = prove
 (`!(r:A ring) s n. s subring_of r
     ==> IMAGE (ring_mul r (ring_of_num r (FACT(SUC n)))) s SUBSET
         IMAGE (ring_mul r (ring_of_num r (FACT n))) s`,
  ASM_SMT_TAC[SUBSET; FORALL_IN_IMAGE; IN_IMAGE; subring_of; FACT;
    RING_OF_NUM_MUL; RING_MUL_ASSOC; IN_SUBRING_NUM]);;

let RING_UNIT_MUL_IMAGE_OPEN_COMPACT_SUBGROUP = prove
 (`!(r:A ring) top s c. topological_ring r top /\ ring_unit r c /\
     s subring_of r /\ open_in top s /\ compact_in top s
     ==> IMAGE (ring_mul r c) s subgroup_of ring_additive_group r /\
         open_in top (IMAGE (ring_mul r c) s) /\
         compact_in top (IMAGE (ring_mul r c) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HOMEOMORPHIC_MAP_OPENNESS; HOMEOMORPHIC_MAP_COMPACTNESS;
    OPEN_IN_SUBSET; TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP] THEN
  MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
  EXISTS_TAC `ring_additive_group (r:A ring)` THEN
  ASM_SIMP_TAC[SUBRING_IMP_SUBGROUP_ADDITIVE; RING_UNIT_IN_CARRIER;
    group_homomorphism; RING_ADDITIVE_GROUP; SUBSET; FORALL_IN_IMAGE; RING_MUL;
    RING_ADD_LDISTRIB; RING_MUL_RNEG; RING_MUL_RZERO]);;

let FINITE_ADELE_RING_HAAR_ADH_FA_NUM_UNIT = prove
 (`!(k:A ring) n. number_field k /\ ~(n = 0)
     ==> ring_unit (finite_adele_ring (ring_of_integers k))
                   (ring_of_num (finite_adele_ring (ring_of_integers k)) n)`,
  ASM_SMT_TAC[RING_OF_INTEGERS_FRACTION_FIELD;
    RING_HOMOMORPHISM_FINITE_ADELE_MAP; RING_HOMOMORPHISM_RING_OF_NUM;
    RING_UNIT_HOMOMORPHIC_IMAGE; FIELD_UNIT; NUMBER_FIELD_IMP_FIELD;
    RING_OF_NUM; RING_OF_NUM_EQ_0; number_field; DIVIDES_ZERO]);;

let FINITE_ADELE_RING_HAAR_ADH_H9_FROM_NBHD = prove
 (mk_imp(`!k:A ring. number_field k
   ==> !v. open_in (finite_adele_topology (ring_of_integers k)) v /\
           ring_0 (finite_adele_ring (ring_of_integers k)) IN v
           ==> ?n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                    (ring_of_num (finite_adele_ring (ring_of_integers k))
                                 (FACT n)))
                   (integral_finite_adeles (ring_of_integers k)) SUBSET v`,
                       `!k:A ring.
        number_field k
        ==> ?m. haar_measure
                 (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                 (finite_adele_topology(ring_of_integers k)) m /\
                measure_value m (integral_finite_adeles(ring_of_integers k)) =
                &1`),
  DISCH_TAC THEN X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:A ring`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC `k:A ring` RING_OF_INTEGERS_FRACTION_FIELD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `integral_finite_adeles (ring_of_integers (k:A ring)) SUBSET
                ring_carrier (finite_adele_ring (ring_of_integers k))`
  ASSUME_TAC THENL
   [SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`;
    `finite_adele_topology(ring_of_integers(k:A ring))`;
    `\n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers (k:A ring)))
           (ring_of_num (finite_adele_ring (ring_of_integers k)) (FACT n)))
          (integral_finite_adeles (ring_of_integers k))`]
    HAAR_MEASURE_INDEX_CONTENT) THEN
  BETA_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 FACT; RING_OF_NUM_1; RING_ADDITIVE_GROUP;
               IMAGE_RING_MUL_1] THEN
  ANTS_TAC THENL [ALL_TAC; MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `ring_of_integers (k:A ring)`
      TOPOLOGICAL_RING_FINITE_ADELE_RING) THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_ADDITIVE_GROUP];
    ASM_SIMP_TAC[HAUSDORFF_SPACE_FINITE_ADELE_TOPOLOGY];
    ASM_SIMP_TAC[SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                 COUNTABLE_RING_OF_INTEGERS];
    GEN_TAC THEN MATCH_MP_TAC RING_UNIT_MUL_IMAGE_OPEN_COMPACT_SUBGROUP THEN
    ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING;
                 FINITE_ADELE_RING_HAAR_ADH_FA_NUM_UNIT;
      FACT_NZ; INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
      COMPACT_IN_INTEGRAL_FINITE_ADELES;
          RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
    GEN_TAC THEN MATCH_MP_TAC FINITE_ADELE_RING_HAAR_ADH_FACT_SUC_IMAGE THEN
    REWRITE_TAC[INTEGRAL_FINITE_ADELES_SUBRING]]);;

let FINITE_ADELE_RING_HAAR_ADH_FA_RING_OF_NUM = prove
 (`!(r:A ring) m.
        ring_of_num (finite_adele_ring r) m =
        RESTRICTION {P | prime_ideal r P /\ ~(P = {ring_0 r})}
         (\P. ring_of_num (fraction_ring(adic_completion_ring r P)) m)`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ring_of_num; FINITE_ADELE_RING; FUN_EQ_THM; RESTRICTION]);;

let FINITE_ADELE_RING_HAAR_ADH_FACT_IN_IDEAL_POW = prove
 (`!(r:A ring) P N.
        ring_ideal r P /\ FINITE(ring_carrier(quotient_ring r P))
        ==> ?m. !n. m <= n ==> ring_of_num r (FACT n) IN ideal_pow r P N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `quotient_ring r (P:A->bool)` RING_CHAR_FINITE) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = ring_char(quotient_ring r (P:A->bool))` THEN DISCH_TAC THEN
  EXISTS_TAC `c EXP N` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `c EXP N`] DIVIDES_FACT) THEN
  ASM_SMT_TAC[EXP_EQ_0; divides; RING_OF_NUM_MUL; RING_OF_NUM_EXP;
    IN_RING_IDEAL_RMUL; RING_IDEAL_IDEAL_POW; RING_OF_NUM;
    RING_POW_IN_IDEAL_POW; RING_CHAR_QUOTIENT_RING_DIVIDES; DIVIDES_REFL]);;

let FINITE_ADELE_RING_HAAR_ADH_ADIC_COMPONENT = prove
 (`!(r:A ring) P N m b.
        ring_ideal r P /\ ring_of_num r m IN ideal_pow r P N /\
        b IN ring_carrier(adic_completion_ring r P)
        ==> ring_sub (fraction_ring(adic_completion_ring r P))
             (ring_0 (fraction_ring(adic_completion_ring r P)))
             (ring_mul (fraction_ring(adic_completion_ring r P))
               (ring_of_num (fraction_ring(adic_completion_ring r P)) m)
               (ring_fractionate (adic_completion_ring r P)
                  {a | ring_regular (adic_completion_ring r P) a} b))
            IN IMAGE (ring_fractionate (adic_completion_ring r P)
                        {a | ring_regular (adic_completion_ring r P) a})
                     (ideal_pow (adic_completion_ring r P)
                       (ideal_generated (adic_completion_ring r P)
                         (IMAGE (adic_completion_ring_map r P) P)) N)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = adic_completion_ring (r:A ring) P` THEN
  ABBREV_TAC `f = ring_fractionate (s:(num->A->bool) ring) {a | ring_regular s
      a}` THEN
  SUBGOAL_THEN `ring_homomorphism (s,fraction_ring s)
                  (f:(num->A->bool)->adic_number)`
   (fun th -> MAP_EVERY (ASSUME_TAC o C MATCH_MP th)
     [RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_RING_OF_NUM]) THENL
   [ASM_SMT_TAC[fraction_ring; RING_HOMOMORPHISM_FRACTIONATE;
     RING_MULTSYS_REGULAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_homomorphism (r,s) (adic_completion_ring_map r
      (P:A->bool))`
   (fun th -> ASSUME_TAC th THEN
              ASSUME_TAC(MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)) THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_ADIC_COMPLETION_RING_MAP];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (adic_completion_ring_map r P) (P:A->bool) SUBSET
      ring_carrier s`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
    MP_TAC(ISPECL [`r:A ring`; `P:A->bool`] RING_IDEAL_IMP_SUBSET) THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_of_num s m IN ideal_pow s (ideal_generated s
                  (IMAGE (adic_completion_ring_map r P) (P:A->bool))) N`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`r:A ring`; `s:(num->A->bool) ring`;
      `adic_completion_ring_map r (P:A->bool)`; `P:A->bool`;
      `ideal_generated s (IMAGE (adic_completion_ring_map r P) (P:A->bool))`;
      `N:num`] IDEAL_POW_HOMOMORPHIC_IMAGE_SUBSET) THEN
    ASM_REWRITE_TAC[RING_IDEAL_IDEAL_GENERATED] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[IDEAL_GENERATED_INC];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      DISCH_THEN(MP_TAC o SPEC `ring_of_num r m:A`) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_SMT_TAC[IN_IMAGE; RING_0; RING_MUL; RING_OF_NUM; IN_RING_IDEAL_SUB; RING_IDEAL_IDEAL_POW;
    IN_RING_IDEAL_0; IN_RING_IDEAL_RMUL]);;

let FINITE_ADELE_RING_HAAR_ADH_NBHD_COMPONENT = prove
 (`!(r:A ring) P w.
        dedekind_domain r /\ prime_ideal r P /\ ~(P = {ring_0 r}) /\
        FINITE(ring_carrier(quotient_ring r P)) /\
        open_in (adic_completion_field_topology r P) w /\
        ring_0 (fraction_ring (adic_completion_ring r P)) IN w
        ==> ?m. !n a. m <= n /\
                      a IN IMAGE (ring_fractionate (adic_completion_ring r P)
                                   {a | ring_regular (adic_completion_ring r
                                       P) a})
                                 (ring_carrier(adic_completion_ring r P))
                      ==> ring_mul (fraction_ring (adic_completion_ring r P))
                           (ring_of_num (fraction_ring (adic_completion_ring r
                               P))
                             (FACT n)) a IN w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `P:A->bool`; `w:adic_number->bool`;
    `ring_0 (fraction_ring (adic_completion_ring (r:A ring) P))`]
   ADIC_COMPLETION_FIELD_TOPOLOGY_NEIGHBOURHOOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(SPEC_ALL FINITE_ADELE_RING_HAAR_ADH_FACT_IN_IDEAL_POW) THEN
  ASM_SIMP_TAC[PRIME_IMP_RING_IDEAL] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  ASM_SMT_TAC[IN_IMAGE; LE_REFL; RING_MUL; RING_OF_NUM; fraction_ring; RING_FRACTIONATE_IN_CARRIER;
    RING_MULTSYS_REGULAR; FINITE_ADELE_RING_HAAR_ADH_ADIC_COMPONENT; PRIME_IMP_RING_IDEAL]);;

let FINITE_ADELE_RING_HAAR_ADH_NBHD = prove
 (`!k:A ring. number_field k
   ==> !v. open_in (finite_adele_topology (ring_of_integers k)) v /\
           ring_0 (finite_adele_ring (ring_of_integers k)) IN v
           ==> ?n. IMAGE (ring_mul (finite_adele_ring (ring_of_integers k))
                    (ring_of_num (finite_adele_ring (ring_of_integers k))
                                 (FACT n)))
                   (integral_finite_adeles (ring_of_integers k)) SUBSET v`,
  X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  X_GEN_TAC `v:finite_adele->bool` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `dedekind_domain (ring_of_integers (k:A ring))` ASSUME_TAC
      THENL
   [ASM_SIMP_TAC[RING_OF_INTEGERS_FRACTION_FIELD]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `ring_0 (finite_adele_ring (ring_of_integers (k:A ring)))` o
    GEN_REWRITE_RULE I [MATCH_MP OPEN_IN_FINITE_ADELE_TOPOLOGY
      (ASSUME `dedekind_domain (ring_of_integers (k:A ring))`)]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:(A->bool)->adic_number->bool`
   (CONJUNCTS_THEN2 (LABEL_TAC "open") (CONJUNCTS_THEN2 (LABEL_TAC "fin")
     (CONJUNCTS_THEN2 (LABEL_TAC "zero" o BETA_RULE o
        REWRITE_RULE[FINITE_ADELE_RING; RESTRICTION_IN_CARTESIAN_PRODUCT;
                     IN_ELIM_THM])
      (LABEL_TAC "sub"))))) THEN
  SUBGOAL_THEN
   `!P. ?m. prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 (ring_of_integers (k:A ring))})
            ==> !n a. m <= n /\
                  a IN IMAGE
                   (ring_fractionate (adic_completion_ring (ring_of_integers
                       k) P)
                    {a | ring_regular (adic_completion_ring (ring_of_integers
                        k) P) a})
                   (ring_carrier(adic_completion_ring (ring_of_integers k) P))
                  ==> ring_mul
                       (fraction_ring (adic_completion_ring (ring_of_integers
                           k) P))
                       (ring_of_num
                         (fraction_ring (adic_completion_ring
                             (ring_of_integers k) P))
                         (FACT n)) a IN w P`
  MP_TAC THENL
   [X_GEN_TAC `P:A->bool` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    ASM_SMT_TAC[FINITE_ADELE_RING_HAAR_ADH_NBHD_COMPONENT; RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS];
    REWRITE_TAC[SKOLEM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:(A->bool)->num` (LABEL_TAC "M"))] THEN
  SUBGOAL_THEN
   `?a. !P. prime_ideal (ring_of_integers k) P /\
            ~(P = {ring_0 (ring_of_integers (k:A ring))}) /\
            ~(w P = IMAGE
                     (ring_fractionate (adic_completion_ring (ring_of_integers
                         k) P)
                      {a | ring_regular (adic_completion_ring
                          (ring_of_integers k) P) a})
                     (ring_carrier (adic_completion_ring (ring_of_integers k)
                         P)))
            ==> (M:(A->bool)->num) P <= a`
  (X_CHOOSE_THEN `n:num` (LABEL_TAC "bd")) THENL
   [REMOVE_THEN "fin" (MP_TAC o MATCH_MP (ISPEC `M:(A->bool)->num`
       FINITE_IMAGE)) THEN
    REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `x:finite_adele` THEN
  REWRITE_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
  DISCH_THEN(LABEL_TAC "x" o CONJUNCT2) THEN
  REMOVE_THEN "sub" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  REWRITE_TAC[FINITE_ADELE_RING; FINITE_ADELE_RING_HAAR_ADH_FA_RING_OF_NUM] THEN
    ASM_SMT_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; RESTRICTION;
      IN_SUBRING_MUL; SUBRING_ADIC_COMPLETION_INTEGERS; IN_SUBRING_NUM]);;

(* ------------------------------------------------------------------------- *)
(* FINITE_ADELE_RING_HAAR                                                    *)
(* ------------------------------------------------------------------------- *)

let FINITE_ADELE_RING_HAAR =
  prove
   (`!k:A ring.
          number_field k
          ==> ?m. haar_measure
                   (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                   (finite_adele_topology(ring_of_integers k)) m /\
                  measure_value m (integral_finite_adeles(ring_of_integers k)) =
                  &1`,
    ACCEPT_TAC(MP FINITE_ADELE_RING_HAAR_ADH_H9_FROM_NBHD
               FINITE_ADELE_RING_HAAR_ADH_NBHD));;

let FINITE_ADELE_RING_HAAR_EXISTS = prove
 (`!k:A ring.
        number_field k
        ==> ?m. haar_measure
                 (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                 (finite_adele_topology(ring_of_integers k)) m`,
  MESON_TAC[FINITE_ADELE_RING_HAAR]);;

let HAAR_MODULUS_RING_MUL_MUL = prove
 (`!(r:A ring) top x y.
        topological_ring r top /\ second_countable top /\
        (?m. haar_measure (ring_additive_group r) top m) /\
        ring_unit r x /\ ring_unit r y
        ==> haar_modulus (ring_additive_group r) top
              (ring_mul r (ring_mul r x y)) =
            haar_modulus (ring_additive_group r) top (ring_mul r x) *
            haar_modulus (ring_additive_group r) top (ring_mul r y)`,
  ASM_SMT_TAC[HAAR_MODULUS_COMPOSE; RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM;
    TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP; HAAR_MODULUS_EQ_ON_CARRIER; RING_ADDITIVE_GROUP;
    o_THM; RING_MUL_ASSOC; RING_UNIT_IN_CARRIER]);;

let FINITE_IDELE_NORM_UNIQUE = prove
 (`!(r:A ring) f.
        dedekind_domain r /\
        (!P. prime_ideal r P /\ ~(P = {ring_0 r})
             ==> FINITE(ring_carrier(quotient_ring r P))) /\
        (!x y. ring_unit (finite_adele_ring r) x /\
               ring_unit (finite_adele_ring r) y
               ==> f(ring_mul (finite_adele_ring r) x y) = f x * f y) /\
        (!u. ring_unit (subring_generated (finite_adele_ring r)
                          (integral_finite_adeles r)) u
             ==> f u = &1) /\
        (!P e. prime_ideal r P /\ ~(P = {ring_0 r}) /\
               ring_unit (finite_adele_ring r) e /\
               finite_adele_valuation r P e = &1 /\
               (!Q. prime_ideal r Q /\ ~(Q = {ring_0 r}) /\ ~(Q = P)
                    ==> finite_adele_valuation r Q e = &0)
               ==> f e = inv(&(ideal_norm r P)))
        ==> !b. ring_unit (finite_adele_ring r) b
                ==> f b = finite_idele_norm r b`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (LABEL_TAC "unif"))))) THEN
  SUBGOAL_THEN
   `!y x. ring_unit (finite_adele_ring (r:A ring)) x /\
          ring_unit (finite_adele_ring r) y /\
          f y = finite_idele_norm r y /\
          f(ring_mul (finite_adele_ring r) x y) =
          finite_idele_norm r (ring_mul (finite_adele_ring r) x y)
          ==> f x = finite_idele_norm r x`
  (LABEL_TAC "cancel") THENL
   [REPEAT GEN_TAC THEN
    ASM_CASES_TAC `ring_unit (finite_adele_ring (r:A ring)) x` THEN
    ASM_CASES_TAC `ring_unit (finite_adele_ring (r:A ring)) y` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:A ring`; `y:finite_adele`] FINITE_IDELE_NORM_POS) THEN
    ASM_SIMP_TAC[FINITE_IDELE_NORM_MUL] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. ring_unit (finite_adele_ring (r:A ring)) c /\
        (!Q. prime_ideal r Q /\ ~(Q = {ring_0 r})
             ==> finite_adele_valuation r Q c = &0)
        ==> f c = finite_idele_norm r c`
  (LABEL_TAC "base") THENL
   [ASM_SMT_TAC[FINITE_ADELE_VALUATION_EQ_0; FINITE_IDELE_NORM_INTEGRAL_UNITS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q x y. prime_ideal (r:A ring) Q /\ ~(Q = {ring_0 r}) /\
            ring_unit (finite_adele_ring r) x /\
            ring_unit (finite_adele_ring r) y
            ==> finite_adele_valuation r Q
                  (ring_mul (finite_adele_ring r) x y) =
                finite_adele_valuation r Q x + finite_adele_valuation r Q y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_ADELE_VALUATION_MUL; RING_UNIT_IN_CARRIER;
                FINITE_IDELE_COMPONENT_NONZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Q x. prime_ideal (r:A ring) Q /\ ~(Q = {ring_0 r}) /\
          ring_unit (finite_adele_ring r) x
          ==> finite_adele_valuation r Q (ring_inv (finite_adele_ring r) x) =
              --(finite_adele_valuation r Q x)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_ADELE_VALUATION_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. FINITE s
        ==> s SUBSET {Q | prime_ideal (r:A ring) Q /\ ~(Q = {ring_0 r})}
            ==> !c. ring_unit (finite_adele_ring r) c /\
                    {Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\
                         ~(finite_adele_valuation r Q c = &0)} SUBSET s
                    ==> f c = finite_idele_norm r c`
  MP_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[FINITE_ADELE_VALUATION_FINITE]] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:A->bool`; `s:(A->bool)->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "outer0") STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[INSERT_SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN
  REMOVE_THEN "outer0" MP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "outer") THEN
  MP_TAC(SPEC_ALL FINITE_IDELE_UNIFORMIZER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:finite_adele` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `f e = finite_idele_norm (r:A ring) e /\
    f(ring_inv (finite_adele_ring r) e) =
    finite_idele_norm r (ring_inv (finite_adele_ring r) e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_MUL_LINV; RING_UNIT_1; RING_UNIT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c g. ring_unit (finite_adele_ring(r:A ring)) c /\
          ring_unit (finite_adele_ring r) g /\
          (!Q. prime_ideal r Q /\ ~(Q = {ring_0 r}) /\ ~(Q = P)
               ==> finite_adele_valuation r Q g = &0) /\
          {Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\
               ~(finite_adele_valuation r Q c = &0)} SUBSET P INSERT s
          ==> {Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\
                   ~(finite_adele_valuation r Q
                       (ring_mul (finite_adele_ring r) c g) = &0)} SUBSET
              P INSERT s`
  (LABEL_TAC "supp") THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n c. ring_unit (finite_adele_ring(r:A ring)) c /\
          {Q | prime_ideal r Q /\ ~(Q = {ring_0 r}) /\
               ~(finite_adele_valuation r Q c = &0)} SUBSET P INSERT s /\
          abs(finite_adele_valuation r P c) = &n
          ==> f c = finite_idele_norm r c`
  (fun th -> GEN_TAC THEN STRIP_TAC THEN MP_TAC(SPECL
    [`num_of_int(abs(finite_adele_valuation (r:A ring) P (c:finite_adele)))`;
     `c:finite_adele`] th) THEN
    ASM_SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]) THEN
  INDUCT_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INT_ABS_ZERO]) THEN
    DISCH_TAC THEN REMOVE_THEN "outer" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(SET_RULE
     `!(s:(A->bool)->bool) t (p:A->bool).
         s SUBSET p INSERT t /\ ~(p IN s) ==> s SUBSET t`) THEN
    EXISTS_TAC `P:A->bool` THEN ASM_REWRITE_TAC[IN_ELIM_THM];
    RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_SUC]) THEN
    USE_THEN "cancel" MATCH_MP_TAC THEN
    ASM_CASES_TAC `&0 < finite_adele_valuation (r:A ring) P (c:finite_adele)`
    THENL
     [ASM_SMT_TAC[RING_UNIT_INV; RING_UNIT_MUL];
      EXISTS_TAC `e:finite_adele` THEN
      ASM_SMT_TAC[RING_UNIT_MUL]]]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_HCF = prove
 (`!G (top:A topology) m. haar_measure G top m
     ==> !c. compact_in top c ==> c IN measure_finite m`,
  SIMP_TAC[haar_measure; radon_measure]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_SUBRING_UNIT_IMAGE = prove
 (`!(R:B ring) s u.
        s subring_of R /\ ring_unit (subring_generated R s) u
        ==> ring_unit R u /\ IMAGE (ring_mul R u) s = s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [subring_of]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_unit]) THEN
  ASM_SIMP_TAC[CARRIER_SUBRING_GENERATED_SUBRING] THEN
  REWRITE_TAC[SUBRING_GENERATED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `v:B` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(u:B) IN ring_carrier R /\ (v:B) IN ring_carrier R`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ring_unit] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE] THEN X_GEN_TAC `x:B` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[];
    DISCH_TAC THEN EXISTS_TAC `ring_mul R (v:B) x` THEN
    ASM_SMT_TAC[RING_MUL_ASSOC; RING_MUL_LID]]);;

let FINITE_ADELE_RING_HAAR_SETTING = prove
 (`!k:A ring.
        number_field k
        ==> ?m. topological_ring (finite_adele_ring(ring_of_integers k))
                  (finite_adele_topology(ring_of_integers k)) /\
                second_countable (finite_adele_topology(ring_of_integers k)) /\
                haar_measure
                 (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                 (finite_adele_topology(ring_of_integers k)) m /\
                integral_finite_adeles(ring_of_integers k) subring_of
                finite_adele_ring(ring_of_integers k) /\
                open_in (finite_adele_topology(ring_of_integers k))
                  (integral_finite_adeles(ring_of_integers k)) /\
                compact_in (finite_adele_topology(ring_of_integers k))
                  (integral_finite_adeles(ring_of_integers k)) /\
                ~(measure_value m (integral_finite_adeles(ring_of_integers k)) =
                  &0)`,
  ASM_SMT_TAC[FINITE_ADELE_RING_HAAR; TOPOLOGICAL_RING_FINITE_ADELE_RING;
    DEDEKIND_RING_OF_INTEGERS;
    SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY; COUNTABLE_RING_OF_INTEGERS;
    INTEGRAL_FINITE_ADELES_SUBRING; OPEN_IN_INTEGRAL_FINITE_ADELES;
    COMPACT_IN_INTEGRAL_FINITE_ADELES;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS]);;

let HAAR_MODULUS_RING_MUL_SUBRING_UNIT = prove
 (`!(r:A ring) top m s u.
        topological_ring r top /\ second_countable top /\
        haar_measure (ring_additive_group r) top m /\
        s subring_of r /\ compact_in top s /\ ~(measure_value m s = &0) /\
        ring_unit (subring_generated r s) u
        ==> haar_modulus (ring_additive_group r) top (ring_mul r u) = &1`,
  ASM_SMT_TAC[HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_SUBRING_UNIT_IMAGE; HAAR_MODULUS_UNIQUE;
    RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM; TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP;
    HAAR_MODULUS_FINITE_ADELE_MUL_HCF]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_MOD_INTEGRAL_UNIT = prove
 (`!(k:A ring) u.
     number_field k /\
     ring_unit (subring_generated (finite_adele_ring(ring_of_integers k))
                 (integral_finite_adeles(ring_of_integers k))) u
     ==> haar_modulus
          (ring_additive_group(finite_adele_ring(ring_of_integers k)))
          (finite_adele_topology(ring_of_integers k))
          (ring_mul (finite_adele_ring(ring_of_integers k)) u) = &1`,
  ASM_SMT_TAC[FINITE_ADELE_RING_HAAR_SETTING; HAAR_MODULUS_RING_MUL_SUBRING_UNIT]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_INTEGRAL_VAL = prove
 (`!(k:A ring) (a:finite_adele).
     number_field k /\
     a IN ring_carrier(finite_adele_ring(ring_of_integers k))
     ==> (a IN integral_finite_adeles(ring_of_integers k) <=>
          !Q. prime_ideal (ring_of_integers k) Q /\
              ~(Q = {ring_0(ring_of_integers k)})
              ==> a Q = ring_0(fraction_ring
                         (adic_completion_ring (ring_of_integers k) Q)) \/
                  &0 <= finite_adele_valuation (ring_of_integers k) Q a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT1 o
    REWRITE_RULE[CONJUNCT1 FINITE_ADELE_RING; IN_ELIM_THM;
                 IN_CARTESIAN_PRODUCT]) THEN
  ASM_SMT_TAC[integral_finite_adeles; IN_CARTESIAN_PRODUCT;
    FINITE_ADELE_VALUATION_INTEGRAL; DEDEKIND_RING_OF_INTEGERS]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_UNIT_COMP = prove
 (`!(k:A ring) Q (e:finite_adele).
     number_field k /\ prime_ideal (ring_of_integers k) Q /\
     ~(Q = {ring_0(ring_of_integers k)}) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e
     ==> field(fraction_ring(adic_completion_ring (ring_of_integers k) Q)) /\
         e Q IN ring_carrier(fraction_ring
                  (adic_completion_ring (ring_of_integers k) Q)) /\
         ~(e Q = ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) Q)))`,
  ASM_SMT_TAC[DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD;
    DEDEKIND_RING_OF_INTEGERS; field_of_fractions; FIELD_UNIT;
    RING_UNIT_FINITE_ADELE_RING; IN_CARTESIAN_PRODUCT]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_EP_KERNEL = prove
 (`!(k:A ring) P (e:finite_adele)
    (z:finite_adele).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0(ring_of_integers k)}) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     finite_adele_valuation (ring_of_integers k) P e = &1 /\
     (!Q. prime_ideal (ring_of_integers k) Q /\
          ~(Q = {ring_0(ring_of_integers k)}) /\ ~(Q = P)
          ==> finite_adele_valuation (ring_of_integers k) Q e = &0) /\
     z IN integral_finite_adeles(ring_of_integers k)
     ==> (z IN IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                     (integral_finite_adeles(ring_of_integers k)) <=>
          z P = ring_0(fraction_ring
                   (adic_completion_ring (ring_of_integers k) P)) \/
          &1 <= finite_adele_valuation (ring_of_integers k) P z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[subring_of; SUBSET]
   (ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)) THEN
  SUBGOAL_THEN
   `!Q (x:finite_adele) y.
      prime_ideal (ring_of_integers k) Q /\
      ~(Q = {ring_0(ring_of_integers k)})
      ==> ring_mul (finite_adele_ring(ring_of_integers k)) x y Q =
          ring_mul (fraction_ring(adic_completion_ring (ring_of_integers k)
              Q))
                   (x Q) (y Q)`
  ASSUME_TAC THENL
   [SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM]; ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN(X_CHOOSE_THEN
     `y:finite_adele` STRIP_ASSUME_TAC) THEN
    ASM_SIMP_TAC[] THEN
    ASM_SMT_TAC[RING_MUL_RZERO; HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_UNIT_COMP;
      FINITE_ADELE_VALUATION_MUL; RING_UNIT_IN_CARRIER;
      HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_INTEGRAL_VAL; DEDEKIND_RING_OF_INTEGERS];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  EXISTS_TAC `ring_mul (finite_adele_ring(ring_of_integers k))
    (ring_inv (finite_adele_ring(ring_of_integers k))
      (e:finite_adele))
    (z:finite_adele)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_ASSOC; RING_UNIT_IN_CARRIER; RING_MUL_RINV;
                 RING_MUL_LID; RING_UNIT_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`;
    `ring_mul (finite_adele_ring(ring_of_integers k))
      (ring_inv (finite_adele_ring(ring_of_integers k))
        (e:finite_adele))
      (z:finite_adele)`]
    HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_INTEGRAL_VAL) THEN
  ASM_SIMP_TAC[RING_MUL; RING_UNIT_IN_CARRIER; RING_UNIT_INV] THEN
  ASM_SMT_TAC[HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_UNIT_COMP; RING_UNIT_INV; RING_MUL_RZERO;
    FINITE_ADELE_VALUATION_MUL; RING_UNIT_IN_CARRIER; FINITE_ADELE_VALUATION_INV;
    HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_INTEGRAL_VAL; DEDEKIND_RING_OF_INTEGERS]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_RESIDUE_CARD = prove
 (`!(k:A ring) P.
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0(ring_of_integers k)})
     ==> FINITE(ring_carrier(quotient_ring
                 (adic_completion_ring (ring_of_integers k) P)
                 (ideal_generated (adic_completion_ring (ring_of_integers k)
                     P)
                   (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                          P)))) /\
         CARD(ring_carrier(quotient_ring
                 (adic_completion_ring (ring_of_integers k) P)
                 (ideal_generated (adic_completion_ring (ring_of_integers k)
                     P)
                   (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
                          P)))) =
         ideal_norm (ring_of_integers k) P`,
  ASM_SMT_TAC[ring_of_integers; SUBRING_GENERATED;
    NUMBER_FIELD_PRIME_IDEAL_NORM_GE_2; DEDEKIND_ADIC_COMPLETION_RESIDUE_FIELD;
    DEDEKIND_RING_OF_INTEGERS; ISOMORPHIC_RING_CARD_EQ; ideal_norm;
    CARD_FINITE_CONG; CARD_EQ_CARD_IMP]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_RESIDUE_VAL = prove
 (`!(k:A ring) P (x:finite_adele)
    (u:num->A->bool).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0(ring_of_integers k)}) /\
     u IN ring_carrier(adic_completion_ring (ring_of_integers k) P) /\
     x P = ring_fractionate (adic_completion_ring (ring_of_integers k) P)
            {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}
            u
     ==> (x P = ring_0(fraction_ring
                  (adic_completion_ring (ring_of_integers k) P)) \/
          &1 <= finite_adele_valuation (ring_of_integers k) P x <=>
          u IN ideal_generated (adic_completion_ring (ring_of_integers k) P)
                (IMAGE (adic_completion_ring_map (ring_of_integers k) P) P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`adic_completion_ring (ring_of_integers k) (P:A->bool)`;
    `fraction_ring(adic_completion_ring (ring_of_integers k) (P:A->bool))`;
    `ring_fractionate (adic_completion_ring (ring_of_integers k) P)
      {a | ring_regular (adic_completion_ring (ring_of_integers k)
                          (P:A->bool)) a}`;
    `ideal_generated (adic_completion_ring (ring_of_integers k) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P)
             (P:A->bool))`;
    `1`] DVR_DEDEKIND_VALUATION_IDEAL_POW) THEN
  ASM_SIMP_TAC[IDEAL_POW_1; MAXIMAL_IMP_RING_IDEAL; EXTENSION; IN_ELIM_THM] THEN
  ASM_SMT_TAC[finite_adele_valuation; field_of_fractions; ring_monomorphism;
    RING_HOMOMORPHISM_IN_CARRIER; IN_IMAGE; RING_IDEAL_IMP_SUBSET;
    MAXIMAL_IMP_RING_IDEAL]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_COSET_COUNT = prove
 (`!(k:A ring) P (e:finite_adele)
    (s:(num->A->bool)->finite_adele).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0(ring_of_integers k)}) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     finite_adele_valuation (ring_of_integers k) P e = &1 /\
     (!Q. prime_ideal (ring_of_integers k) Q /\
          ~(Q = {ring_0(ring_of_integers k)}) /\ ~(Q = P)
          ==> finite_adele_valuation (ring_of_integers k) Q e = &0) /\
     (!w. w IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
          ==> s w IN integral_finite_adeles(ring_of_integers k) /\
              s w P =
              ring_fractionate (adic_completion_ring (ring_of_integers k) P)
               {a | ring_regular
                     (adic_completion_ring (ring_of_integers k) P) a} w)
     ==> FINITE {left_coset
         (ring_additive_group(finite_adele_ring(ring_of_integers k))) x
          (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                  (integral_finite_adeles(ring_of_integers k))) | x |
          x IN integral_finite_adeles(ring_of_integers k)} /\
         CARD {left_coset
             (ring_additive_group(finite_adele_ring(ring_of_integers k))) x
          (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                  (integral_finite_adeles(ring_of_integers k))) | x |
          x IN integral_finite_adeles(ring_of_integers k)} =
         ideal_norm (ring_of_integers k) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ring_of_integers(k:A ring)`; `P:A->bool`]
    DEDEKIND_ADIC_COMPLETION_FRACTION_FIELD) THEN
  ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [field_of_fractions]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [ring_homomorphism])
      THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `IMAGE (ring_mul (finite_adele_ring(ring_of_integers k))
            (e:finite_adele))
          (integral_finite_adeles(ring_of_integers k)) subgroup_of
    ring_additive_group(finite_adele_ring(ring_of_integers(k:A ring)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FINITE_ADELE_RING_HAAR_SETTING)
    THEN ASM_SIMP_TAC[RING_UNIT_MUL_IMAGE_OPEN_COMPACT_SUBGROUP];
    ALL_TAC] THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[subring_of; SUBSET]
   (ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)) THEN
  SUBGOAL_THEN
   `{left_coset (ring_additive_group(finite_adele_ring(ring_of_integers k))) x
          (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                  (integral_finite_adeles(ring_of_integers k))) | x |
          x IN integral_finite_adeles(ring_of_integers k)} =
    IMAGE (\u. left_coset
        (ring_additive_group(finite_adele_ring(ring_of_integers k)))
        ((s:(num->A->bool)->finite_adele) u)
               (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                  (integral_finite_adeles(ring_of_integers k))))
          (ring_carrier(adic_completion_ring (ring_of_integers(k:A ring))
              (P:A->bool)))`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `c:finite_adele->bool` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `(x:finite_adele)` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN
       `?w. w IN ring_carrier(adic_completion_ring (ring_of_integers(k:A
           ring)) (P:A->bool)) /\
            (x:finite_adele) P =
            ring_fractionate (adic_completion_ring (ring_of_integers(k:A
                ring)) (P:A->bool))
             {a | ring_regular (adic_completion_ring (ring_of_integers k) P)
                 a}
             w`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `(x:finite_adele) IN
           integral_finite_adeles(ring_of_integers k)` THEN
        REWRITE_TAC[integral_finite_adeles; cartesian_product; IN_ELIM_THM]
            THEN
        ASM_SMT_TAC[IN_IMAGE];
        ALL_TAC] THEN
      EXISTS_TAC `w:num->A->bool` THEN ASM_REWRITE_TAC[] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_EQ o snd) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[RING_ADDITIVE_GROUP]; DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
      MP_TAC(ISPECL
       [`k:A ring`; `P:A->bool`; `(e:finite_adele)`;
        `ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
          (ring_neg (finite_adele_ring(ring_of_integers k))
              (x:finite_adele))
          ((s:(num->A->bool)->finite_adele)
              (w:num->A->bool))`]
                HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_EP_KERNEL) THEN
      ASM_SIMP_TAC[FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM; RING_ADD_LNEG];
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_RESIDUE_CARD) THEN
  ASM_SIMP_TAC[QUOTIENT_RING_CARRIER; MAXIMAL_IMP_RING_IDEAL; SIMPLE_IMAGE;
    ETA_AX] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\u. left_coset (ring_additive_group(finite_adele_ring(ring_of_integers
       k)))
           ((s:(num->A->bool)->finite_adele)
               u)
               (IMAGE (ring_mul (finite_adele_ring(ring_of_integers k)) e)
                  (integral_finite_adeles(ring_of_integers k)))`;
    `ring_coset (adic_completion_ring (ring_of_integers(k:A ring))
        (P:A->bool))
      (ideal_generated (adic_completion_ring (ring_of_integers(k:A ring)) P)
      (IMAGE (adic_completion_ring_map (ring_of_integers k) P) (P:A->bool)))`;
    `ring_carrier(adic_completion_ring (ring_of_integers(k:A ring))
        (P:A->bool))`] CARD_EQ_IMAGES) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:num->A->bool`; `v:num->A->bool`] THEN
    STRIP_TAC THEN REWRITE_TAC[] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) LEFT_COSET_EQ o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_ADDITIVE_GROUP]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`; `e:finite_adele`;
      `ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
        (ring_neg (finite_adele_ring(ring_of_integers k))
          ((s:(num->A->bool)->finite_adele)
           u))
        (s (v:num->A->bool))`] HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_EP_KERNEL)
          THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`k:A ring`; `P:A->bool`;
      `ring_add (finite_adele_ring(ring_of_integers(k:A ring)))
        (ring_neg (finite_adele_ring(ring_of_integers k))
          ((s:(num->A->bool)->finite_adele)
           u))
        (s (v:num->A->bool))`;
      `ring_sub (adic_completion_ring (ring_of_integers(k:A ring)) P)
        (v:num->A->bool) u`] HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_RESIDUE_VAL)
          THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RING_SUB] THEN MP_TAC(ISPECL
       [`adic_completion_ring (ring_of_integers(k:A ring)) (P:A->bool)`;
        `fraction_ring(adic_completion_ring (ring_of_integers(k:A ring))
                        (P:A->bool))`;
        `ring_fractionate (adic_completion_ring (ring_of_integers(k:A ring))
                            (P:A->bool))
          {a | ring_regular (adic_completion_ring (ring_of_integers k) P) a}`]
       RING_HOMOMORPHISM_SUB) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th ->
        ASM_SIMP_TAC[th; FINITE_ADELE_RING; RESTRICTION; IN_ELIM_THM]) THEN
      ASM_SMT_TAC[ring_sub; RING_ADD_SYM; RING_NEG];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SMT_TAC[RING_COSET_EQ; MAXIMAL_IMP_RING_IDEAL];
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP CARD_FINITE_CONG th) THEN
                         ASSUME_TAC th)] THEN
  ASM_SMT_TAC[CARD_EQ_CARD_IMP]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_HAAR_INDEX = prove
 (`!G (top:B topology) m h c.
        haar_measure G top m /\ h subgroup_of G /\ open_in top h /\
        c subgroup_of G /\ h SUBSET c /\
        FINITE {left_coset G x h |x| x IN c} /\ c IN measure_finite m
        ==> measure_value m c =
            &(CARD {left_coset G x h |x| x IN c}) * measure_value m h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(c:B->bool) SUBSET group_carrier G` ASSUME_TAC THENL
   [ASM_SMT_TAC[subgroup_of]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN c ==> left_coset G x h SUBSET c` ASSUME_TAC THENL
   [X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REWRITE_TAC[left_coset; group_setmul; SUBSET; IN_ELIM_THM; IN_SING] THEN
    ASM_SMT_TAC[subgroup_of];
    ALL_TAC] THEN
  SUBGOAL_THEN `UNIONS {left_coset G x h |x| (x:B) IN c} = c` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN
    ASM_REWRITE_TAC[UNIONS_SUBSET; FORALL_IN_GSPEC] THEN
    REWRITE_TAC[SUBSET; UNIONS_GSPEC; IN_ELIM_THM] THEN
    ASM_SMT_TAC[IN_LEFT_COSET_SELF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`m:B measure_space`; `\s:B->bool. s`;
                 `{left_coset G x h |x| (x:B) IN c}`]
         MEASURE_VALUE_FINITE_DISJOINT_UNIONS) THEN
  ASM_REWRITE_TAC[IMAGE_ID] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[MEASURE_FINITE_SUBSET; HAAR_MEASURE_LEFT_COSET];
      ASM_SMT_TAC[LEFT_COSETS_EQ]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[SUM_CONST; SUM_EQ; HAAR_MEASURE_LEFT_COSET]);;

let HAAR_MODULUS_RING_MUL_INDEX = prove
 (`!(r:A ring) top m s b.
        topological_ring r top /\ second_countable top /\
        haar_measure (ring_additive_group r) top m /\
        s subring_of r /\ open_in top s /\ compact_in top s /\
        ~(measure_value m s = &0) /\
        ring_unit r b /\ IMAGE (ring_mul r b) s SUBSET s /\
        FINITE {left_coset (ring_additive_group r) x
                  (IMAGE (ring_mul r b) s) |x| x IN s}
        ==> haar_modulus (ring_additive_group r) top (ring_mul r b) =
            inv(&(CARD {left_coset (ring_additive_group r) x
                          (IMAGE (ring_mul r b) s) |x| x IN s}))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAAR_MODULUS_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`m:A measure_space`; `s:A->bool`] THEN
  SUBGOAL_THEN `(s:A->bool) IN measure_finite m` ASSUME_TAC THENL
   [ASM_MESON_TAC[HAAR_MODULUS_FINITE_ADELE_MUL_HCF]; ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM;
               TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP] THEN
  MP_TAC(ISPECL
   [`ring_additive_group(r:A ring)`; `top:A topology`; `m:A measure_space`;
    `IMAGE (ring_mul r (b:A)) s`; `s:A->bool`]
   HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_HAAR_INDEX) THEN
  ASM_SIMP_TAC[SUBRING_IMP_SUBGROUP_ADDITIVE; RING_UNIT_MUL_IMAGE_OPEN_COMPACT_SUBGROUP] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC(REAL_FIELD `~((n:real) = &0) ==> (x:real) = inv n * (n * x)`)
  THEN
  ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0; SIMPLE_IMAGE; IMAGE_EQ_EMPTY] THEN
  ASM_MESON_TAC[IN_SUBRING_0; MEMBER_NOT_EMPTY]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_SECTION_INTEGRAL = prove
 (`!(k:A ring) P (u:num->A->bool).
     prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0(ring_of_integers k)}) /\
     u IN ring_carrier(adic_completion_ring (ring_of_integers k) P)
     ==> RESTRICTION {Q | prime_ideal (ring_of_integers k) Q /\
                          ~(Q = {ring_0(ring_of_integers k)})}
          (\Q. if Q = P
               then ring_fractionate (adic_completion_ring (ring_of_integers
                   k) P)
                     {a | ring_regular
                           (adic_completion_ring (ring_of_integers k) P) a} u
               else ring_0(fraction_ring
                            (adic_completion_ring (ring_of_integers k) Q)))
         IN integral_finite_adeles(ring_of_integers k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[integral_finite_adeles; RESTRICTION_IN_CARTESIAN_PRODUCT] THEN
  X_GEN_TAC `Q:A->bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[IN_IMAGE; RING_FRACTIONATE_EQ_0; RING_0]]);;

let HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_UNIFORMIZER_MODULUS = prove
 (`!(k:A ring) P (e:finite_adele).
     number_field k /\ prime_ideal (ring_of_integers k) P /\
     ~(P = {ring_0(ring_of_integers k)}) /\
     ring_unit (finite_adele_ring(ring_of_integers k)) e /\
     finite_adele_valuation (ring_of_integers k) P e = &1 /\
     (!Q. prime_ideal (ring_of_integers k) Q /\
          ~(Q = {ring_0(ring_of_integers k)}) /\ ~(Q = P)
          ==> finite_adele_valuation (ring_of_integers k) Q e = &0)
     ==> haar_modulus
          (ring_additive_group(finite_adele_ring(ring_of_integers k)))
          (finite_adele_topology(ring_of_integers k))
          (ring_mul (finite_adele_ring(ring_of_integers k)) e) =
         inv(&(ideal_norm (ring_of_integers k) P))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:A ring`; `P:A->bool`; `e:finite_adele`;
    `\u:num->A->bool.
      RESTRICTION {Q | prime_ideal (ring_of_integers(k:A ring)) Q /\
                       ~(Q = {ring_0(ring_of_integers k)})}
       (\Q. if Q = (P:A->bool)
            then ring_fractionate (adic_completion_ring (ring_of_integers k)
                P)
                  {a | ring_regular
                        (adic_completion_ring (ring_of_integers k) P) a} u
            else ring_0(fraction_ring
                         (adic_completion_ring (ring_of_integers k) Q)))`]
    HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_COSET_COUNT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_SECTION_INTEGRAL; RESTRICTION];
    STRIP_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m:finite_adele measure_space`
   STRIP_ASSUME_TAC o MATCH_MP FINITE_ADELE_RING_HAAR_SETTING) THEN
  MP_TAC(ISPECL
   [`finite_adele_ring(ring_of_integers(k:A ring))`;
    `finite_adele_topology(ring_of_integers(k:A ring))`;
    `m:finite_adele measure_space`;
    `integral_finite_adeles(ring_of_integers(k:A ring))`; `e:finite_adele`]
   HAAR_MODULUS_RING_MUL_INDEX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SUBGOAL_THEN
     `(e:finite_adele) IN integral_finite_adeles(ring_of_integers(k:A ring))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_INTEGRAL_VAL; ring_unit];
      ALL_TAC] THEN
    MP_TAC(ISPEC `ring_of_integers(k:A ring)` INTEGRAL_FINITE_ADELES_SUBRING)
        THEN
    REWRITE_TAC[subring_of; SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MODULUS_FINITE_ADELE_MUL                                             *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_FINITE_ADELE_MUL =
  prove
   (`!(k:A ring) b.
          number_field k /\ ring_unit (finite_adele_ring(ring_of_integers k)) b
          ==> haar_modulus
               (ring_additive_group(finite_adele_ring(ring_of_integers k)))
               (finite_adele_topology(ring_of_integers k))
               (ring_mul (finite_adele_ring(ring_of_integers k)) b) =
              finite_idele_norm (ring_of_integers k) b`,
    GEN_TAC THEN ASM_CASES_TAC `number_field(k:A ring)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_IDELE_NORM_UNIQUE THEN
    ASM_SIMP_TAC[DEDEKIND_RING_OF_INTEGERS; HAAR_MODULUS_RING_MUL_MUL;
      RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; FINITE_ADELE_RING_HAAR_EXISTS;
      TOPOLOGICAL_RING_FINITE_ADELE_RING; COUNTABLE_RING_OF_INTEGERS;
      SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
      HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_FA_MOD_INTEGRAL_UNIT;
      HAAR_MODULUS_FINITE_ADELE_MUL_FAHM_UNIFORMIZER_MODULUS]);;

let MEASURE_REAL_INTEGRAL_SCALE_POS = prove
 (`!(m:B measure_space) m' a (g:B->real).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
     (!x. x IN measure_carrier m ==> &0 <= g x)
     ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
         measure_real_integral m' g = a * measure_real_integral m g`,
  MATCH_ACCEPT_TAC HAAR_QUOTIENT_DENSITY_INTEGRAL_HAAR_SCALE_HQ_SCALE);;

let MEASURE_REAL_INTEGRAL_SCALE = prove
 (`!(m:B measure_space) m' a (f:B->real).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m (lift o f) /\ measure_measurable m' (lift o f)
     ==> (measure_real_integrable m' f <=> measure_real_integrable m f) /\
         measure_real_integral m' f = a * measure_real_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:B->real.
      measure_measurable m (lift o g) /\ measure_measurable m' (lift o g) /\
      (!x. x IN measure_carrier m ==> &0 <= g x)
      ==> (measure_real_integrable m' g <=> measure_real_integrable m g) /\
          measure_real_integral m' g = a * measure_real_integral m g`
  (LABEL_TAC "pos") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC
    MEASURE_REAL_INTEGRAL_SCALE_POS THEN
     ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ; MEASURE_MEASURABLE_REAL_ABS;
    measure_real_integral; MEASURE_REAL_INTEGRAL_POSNEG; REAL_SUB_LDISTRIB]);;

let MEASURE_INTEGRAL_SCALE = prove
 (`!(m:B measure_space) m' a (f:B->real^N).
     &0 < a /\ measure_carrier m' = measure_carrier m /\
     (!s. s IN measure_sets m /\ s IN measure_sets m'
          ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
              measure_value m' s = a * measure_value m s) /\
     measure_measurable m f /\ measure_measurable m' f
     ==> (measure_integrable m' f <=> measure_integrable m f) /\
         measure_integral m' f = a % measure_integral m f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> measure_measurable m (lift o (\x. (f:B->real^N) x$i)) /\
            measure_measurable m' (lift o (\x. f x$i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[MEASURE_MEASURABLE_REAL] THEN
    ASM_SMT_TAC[MEASURE_MEASURABLE_COMPONENTWISE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= dimindex(:N)
        ==> (measure_real_integrable m' (\x. (f:B->real^N) x$i) <=>
             measure_real_integrable m (\x. f x$i)) /\
            measure_real_integral m' (\x. f x$i) =
            a * measure_real_integral m (\x. f x$i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC
    MEASURE_REAL_INTEGRAL_SCALE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[measure_integrable; measure_integral; VECTOR_MUL_RZERO; CART_EQ;
    LAMBDA_BETA; VECTOR_MUL_COMPONENT]);;

(* A measurable function dominated in norm by an integrable real function   *)
(* is integrable.                                                           *)
let MEASURE_INTEGRABLE_REAL_DOMINATED = prove
 (`!(m:A measure_space) (g:A->real) (q:A->real^N).
     measure_real_integrable m g
     ==> measure_measurable m q /\
         (!x. x IN measure_carrier m ==> norm(q x) <= g x)
         ==> measure_integrable m q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `measure_real_integrable m (\x. norm((q:A->real^N) x))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`m:A measure_space`; `\x:A. norm((q:A->real^N) x)`;
                   `g:A->real`] MEASURE_REAL_INTEGRABLE_POS_MONO) THEN
    ASM_SIMP_TAC[NORM_POS_LE] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    SUBGOAL_THEN `lift o (\x. norm((q:A->real^N) x)) = (lift o norm) o q`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
    ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
    ALL_TAC] THEN
  REWRITE_TAC[measure_integrable] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC MEASURE_REAL_INTEGRABLE_COMPONENT_NORM THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lift o (\x. (q:A->real^N) x$i) = (\v:real^N. lift(v$i)) o q`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_MEASURABLE_COMPOSE_CONTINUOUS; LINEAR_CONTINUOUS_AT;
    LINEAR_LIFT_COMPONENT]);;

let FINITE_ADELE_SET_INTEGRAL_CHARACTER_COMPACT_SUBGROUP_FASI_GENERAL = prove
 (`!(r:B ring) top (m:B measure_space) (psi:B->complex) K xi.
        haar_measure (ring_additive_group r) top m /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> psi(ring_add r x y) = psi x * psi y) /\
        K subgroup_of ring_additive_group r /\ compact_in top K /\
        xi IN ring_carrier r
        ==> measure_integral m
             (\z. if z IN K then psi(ring_mul r xi z) else Cx(&0)) =
            (if (!z. z IN K ==> psi(ring_mul r xi z) = Cx(&1))
             then Cx(measure_value m K) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  SUBGOAL_THEN `(K:B->bool) IN measure_finite m` ASSUME_TAC THENL
   [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(K:B->bool) SUBSET ring_carrier r /\
    (!x y. x IN K /\ y IN K ==> ring_add r x y IN K) /\
    (!x. x IN K ==> ring_neg r x IN K)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[subgroup_of; RING_ADDITIVE_GROUP]) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`m:B measure_space`; `K:B->bool`; `Cx(&1)`]
           MEASURE_INTEGRAL_INDICATOR_CONST) THEN
    ASM_SMT_TAC[FUN_EQ_THM; COMPLEX_VEC_0; COMPLEX_CMUL; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM]) THEN
  REWRITE_TAC[NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `z0:B` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `g = \z:B. if z IN K then (psi:B->complex)(ring_mul r xi z) else Cx(&0)`
       THEN
  ASM_CASES_TAC `measure_integrable m (g:B->complex)` THENL
   [ALL_TAC; ASM_REWRITE_TAC[measure_integral; COMPLEX_VEC_0]] THEN
  SUBGOAL_THEN `(z0:B) IN ring_carrier r` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:B. z IN ring_carrier r
          ==> (g:B->complex)(ring_add r z0 z) = psi(ring_mul r xi z0) * g z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_SUBGROUP_MUL_CANCEL; RING_ADDITIVE_GROUP; COMPLEX_MUL_RZERO;
     RING_ADD_LDISTRIB; RING_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_additive_group r:B group`; `m:B measure_space`;
                 `z0:B`; `g:B->complex`]
                   LEFT_INVARIANT_MEASURE_INTEGRAL_LEFT_TRANSLATE)
                   THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `measure_integral m (\x. (g:B->complex)(ring_add r z0 x)) =
    psi(ring_mul r xi z0) * measure_integral m g`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL; MEASURE_INTEGRAL_EQ_ON;
     left_invariant_measure; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `!c i:complex. ~(c = Cx(&1)) ==> c * i = i ==> i = Cx(&0)`) THEN
  ASM_REWRITE_TAC[]);;

let
  ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY_AFC_COMPLEX_LMUL
  = prove
 (`!m (f:A->complex) a.
        measure_integral m (\x. a * f x) = a * measure_integral m f`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRAL_COMPLEX_LMUL_UNCONDITIONAL);;

let
  ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY_AFC_PSI_NEG_EQ_1
  = prove
 (`!(r:B ring) (psi:B->complex) x.
     (!x y. x IN ring_carrier r /\ y IN ring_carrier r
            ==> psi(ring_add r x y) = psi x * psi y) /\
     x IN ring_carrier r
     ==> (psi(ring_neg r x) = Cx(&1) <=> psi x = Cx(&1))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(let tm1 = `ring_0 r:B` and tm2 = `x:B` and tm3 = `ring_neg r x:B` in fun th ->
    MP_TAC(SPECL [tm1; tm1] th) THEN
    MP_TAC(SPECL [tm2; tm1] th) THEN
    MP_TAC(SPECL [tm3; tm1] th) THEN
    MP_TAC(SPECL [tm2; tm3] th)) THEN
  ASM_SIMP_TAC[RING_ADD_RZERO; RING_NEG; RING_0; RING_ADD_RNEG] THEN
  CONV_TAC COMPLEX_RING);;

let
  ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY_AFC_IMAGE_MUL
  = prove
 (`!(r:B ring) top O u.
        topological_ring r top /\ O subgroup_of ring_additive_group r /\
        compact_in top O /\ u IN ring_carrier r
        ==> IMAGE (ring_mul r u) O subgroup_of ring_additive_group r /\
            compact_in top (IMAGE (ring_mul r u) O)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `topspace top = ring_carrier (r:B ring)` ASSUME_TAC THENL
   [ASM_MESON_TAC[topological_ring]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUBGROUP_OF_HOMOMORPHIC_IMAGE THEN
    EXISTS_TAC `ring_additive_group (r:B ring)` THEN
    ASM_SIMP_TAC[group_homomorphism; RING_ADDITIVE_GROUP; SUBSET;
      FORALL_IN_IMAGE; RING_MUL; RING_MUL_RZERO; RING_MUL_RNEG;
      RING_ADD_LDISTRIB];
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN EXISTS_TAC `top:B topology` THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`r:B ring`; `top:B topology`; `top:B topology`;
                   `(\x. u):B->B`; `(\x. x):B->B`]
                 CONTINUOUS_MAP_RING_MUL) THEN
    ASM_REWRITE_TAC[CONTINUOUS_MAP_ID; CONTINUOUS_MAP_CONST; ETA_AX]]);;

let
  ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY_AFC_TRANSLATE_MEASURE
  = prove
 (`!(r:B ring) top (m:B measure_space) K y.
        haar_measure (ring_additive_group r) top m /\
        K SUBSET ring_carrier r /\ y IN ring_carrier r
        ==> measure_value m (IMAGE (ring_add r y) K) = measure_value m K`,
  ASM_SMT_TAC[haar_measure; LEFT_INVARIANT_MEASURE_TRANSLATE;
    LEFT_COSET_AS_IMAGE; RING_ADDITIVE_GROUP]);;

let ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY_AFC_GENERAL
  = prove
 (`!(r:B ring) top (m:B measure_space) (psi:B->complex) O y u w.
        topological_ring r top /\
        haar_measure (ring_additive_group r) top m /\
        (!x y. x IN ring_carrier r /\ y IN ring_carrier r
               ==> psi(ring_add r x y) = psi x * psi y) /\
        O subgroup_of ring_additive_group r /\ compact_in top O /\
        y IN ring_carrier r /\ u IN ring_carrier r /\ w IN ring_carrier r
        ==> measure_integral m
             (\v. psi(ring_neg r (ring_mul r v w)) *
                  (if v IN IMAGE (\z. ring_add r y (ring_mul r u z)) O
                   then Cx(&1) else Cx(&0))) =
            psi(ring_neg r (ring_mul r y w)) *
            Cx(measure_value m
               (IMAGE (\z. ring_add r y (ring_mul r u z)) O)) *
            (if !z. z IN O ==> psi(ring_mul r (ring_mul r u w) z) = Cx(&1)
             then Cx(&1) else Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  MP_TAC(SPEC_ALL
    ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY_AFC_IMAGE_MUL)
           THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `K = IMAGE (ring_mul r u) (O:B->bool)` THEN
  SUBGOAL_THEN `(O:B->bool) SUBSET ring_carrier r /\
                (K:B->bool) SUBSET ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[SUBGROUP_OF_IMP_SUBSET; RING_ADDITIVE_GROUP]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\z. ring_add r y (ring_mul r u z)) O =
                IMAGE (ring_add r y) (K:B->bool)`
  SUBST1_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[GSYM IMAGE_o; o_DEF]; ALL_TAC] THEN
  ASM_SIMP_TAC[ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY_AFC_TRANSLATE_MEASURE]
    THEN
  TRANS_TAC EQ_TRANS
   `measure_integral m
     (\x. (psi:B->complex)(ring_neg r (ring_mul r y w)) *
          (if x IN K then psi(ring_mul r (ring_neg r w) x) else Cx(&0)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ring_additive_group (r:B ring)`; `m:B measure_space`;
      `y:B`; `\v. (psi:B->complex)(ring_neg r (ring_mul r v w)) *
                  (if v IN IMAGE (ring_add r y) K then Cx(&1) else Cx(&0))`]
       LEFT_INVARIANT_MEASURE_INTEGRAL_LEFT_TRANSLATE)
         THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC(MESON[MEASURE_INTEGRAL_EQ_ON]
     `!m (f:B->complex) g.
        (!x. x IN measure_carrier m ==> f x = g x)
        ==> measure_integral m f = measure_integral m g`) THEN
    BETA_TAC THEN
    SUBGOAL_THEN `measure_carrier m = ring_carrier(r:B ring)` SUBST1_TAC THENL
     [ASM_SMT_TAC[left_invariant_measure; RING_ADDITIVE_GROUP];
      ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ring_add r y x IN IMAGE (ring_add r y) K <=> (x:B) IN K`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[IN_IMAGE; RING_ADD_LCANCEL];
      ALL_TAC] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_RID] THEN
    MP_TAC(RING_RULE
     `ring_neg r (ring_mul r (ring_add r y x) w) =
      ring_add r (ring_neg r (ring_mul r y w))
                 (ring_mul r (ring_neg r w) (x:B))`) THEN
    ASM_SMT_TAC[RING_NEG; RING_MUL];
    ALL_TAC] THEN
  SIMP_TAC[ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY_AFC_COMPLEX_LMUL] THEN
  MP_TAC(ISPECL
   [`r:B ring`; `top:B topology`; `m:B measure_space`; `psi:B->complex`;
    `K:B->bool`; `ring_neg r (w:B)`]
   FINITE_ADELE_SET_INTEGRAL_CHARACTER_COMPACT_SUBGROUP_FASI_GENERAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[RING_NEG]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(!z. z IN K
        ==> (psi:B->complex)(ring_mul r (ring_neg r w) z) = Cx(&1)) <=>
    (!z. z IN O ==> psi(ring_mul r (ring_mul r u w) z) = Cx(&1))`
  SUBST1_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    SUBGOAL_THEN
     `!z. z IN O
          ==> ((psi:B->complex)(ring_mul r (ring_neg r w) (ring_mul r u z)) =
               Cx(&1) <=> psi(ring_mul r (ring_mul r u w) z) = Cx(&1))`
     (fun th -> MESON_TAC[th]) THEN
    X_GEN_TAC `z:B` THEN DISCH_TAC THEN
    MP_TAC(RING_RULE
     `ring_mul r (ring_neg r w) (ring_mul r u z) =
      ring_neg r (ring_mul r (ring_mul r u w) (z:B))`) THEN
    ASM_SMT_TAC[ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY_AFC_PSI_NEG_EQ_1;
      RING_MUL];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY. For a    *)
(* Haar measure m of the finite adeles, psi with psi(x + y) = psi x * psi y  *)
(* and finite adeles y, u, w, the Fourier integral at w of the indicator of  *)
(* the coset y + u * O-hat (O-hat = the integral finite adeles) is psi(-(y * *)
(* w)) times the measure of the coset times (1 if psi(u * w * z) = 1 on      *)
(* O-hat, else 0): translate by y, then the character integral over the      *)
(* compact subgroup u * O-hat                                                *)
(* (FINITE_ADELE_SET_INTEGRAL_CHARACTER_COMPACT_SUBGROUP_FASI_GENERAL).      *)
(* ------------------------------------------------------------------------- *)

let ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY =
  prove
   (`!(k:A ring) m psi y u w.
       number_field k /\
       haar_measure (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                    (finite_adele_topology(ring_of_integers k)) m /\
       (!x y. x IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
              y IN ring_carrier(finite_adele_ring(ring_of_integers k))
              ==> psi(ring_add (finite_adele_ring(ring_of_integers k)) x y) =
                  psi x * psi y) /\
       y IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
       u IN ring_carrier(finite_adele_ring(ring_of_integers k)) /\
       w IN ring_carrier(finite_adele_ring(ring_of_integers k))
       ==> measure_integral m
            (\v. psi(ring_neg (finite_adele_ring(ring_of_integers k))
                      (ring_mul (finite_adele_ring(ring_of_integers k)) v w)) *
                 (if v IN IMAGE (\z. ring_add
                           (finite_adele_ring(ring_of_integers k)) y
                           (ring_mul (finite_adele_ring(ring_of_integers k))
                              u z))
                          (integral_finite_adeles(ring_of_integers k))
                  then Cx(&1) else Cx(&0))) =
           psi(ring_neg (finite_adele_ring(ring_of_integers k))
                 (ring_mul (finite_adele_ring(ring_of_integers k)) y w)) *
           Cx(measure_value m
               (IMAGE (\z. ring_add (finite_adele_ring(ring_of_integers k)) y
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                               u z))
                      (integral_finite_adeles(ring_of_integers k)))) *
           (if !z. z IN integral_finite_adeles(ring_of_integers k)
                   ==> psi(ring_mul (finite_adele_ring(ring_of_integers k))
                            (ring_mul (finite_adele_ring(ring_of_integers k))
                               u w) z) = Cx(&1)
            then Cx(&1) else Cx(&0))`,
    REPEAT STRIP_TAC THEN MATCH_MP_TAC
      ADELIC_FOURIER_INTEGRAL_INDICATOR_COSET_FINITE_ADELE_RING_APPLY_AFC_GENERAL
      THEN
    EXISTS_TAC `finite_adele_topology(ring_of_integers(k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TOPOLOGICAL_RING_FINITE_ADELE_RING; RING_OF_INTEGERS_FRACTION_FIELD];
      REWRITE_TAC[subgroup_of; RING_ADDITIVE_GROUP] THEN
      SMT_TAC[INTEGRAL_FINITE_ADELES_SUBRING; subring_of];
      MATCH_MP_TAC COMPACT_IN_INTEGRAL_FINITE_ADELES THEN
      ASM_SIMP_TAC[RING_OF_INTEGERS_FINITE_RESIDUE_FIELDS; RING_OF_INTEGERS_FRACTION_FIELD]]);;

let ADELE_RING_HAAR_EXISTS_ADH_HAAR_EXISTS_PROD = prove
 (`!(G:A group) (H:B group) top top'.
     (?m. haar_measure G top m) /\ (?m. haar_measure H top' m) /\
     second_countable top /\ second_countable top'
     ==> ?m. haar_measure (prod_group G H) (prod_topology top top') m`,
  ASM_SMT_TAC[HAAR_MEASURE_PROD_GROUP]);;

let ADELE_RING_HAAR_EXISTS_ADH_H10_FROM_9 = prove
 (mk_imp(`!k:A ring.
        number_field k
        ==> ?m. haar_measure
                 (ring_additive_group(finite_adele_ring(ring_of_integers k)))
                 (finite_adele_topology(ring_of_integers k)) m /\
                measure_value m (integral_finite_adeles(ring_of_integers k)) =
                &1`, `!k:A ring.
        number_field k
        ==> ?m. haar_measure (ring_additive_group(adele_ring k))
                             (adele_topology k) m`),
  DISCH_TAC THEN X_GEN_TAC `k:A ring` THEN DISCH_TAC THEN
  REWRITE_TAC[adele_ring; adele_topology; RING_ADDITIVE_GROUP_PROD_RING] THEN
  MATCH_MP_TAC ADELE_RING_HAAR_EXISTS_ADH_HAAR_EXISTS_PROD THEN
  ASM_SIMP_TAC[INFINITE_ADELE_RING_HAAR;
      SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
               SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                   DEDEKIND_RING_OF_INTEGERS;
               COUNTABLE_RING_OF_INTEGERS] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:A ring`) THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_RING_HAAR_EXISTS                                                    *)
(* ------------------------------------------------------------------------- *)

let ADELE_RING_HAAR_EXISTS =
  prove
   (`!k:A ring.
          number_field k
          ==> ?m. haar_measure (ring_additive_group(adele_ring k))
                               (adele_topology k) m`,
    ACCEPT_TAC(MP ADELE_RING_HAAR_EXISTS_ADH_H10_FROM_9
               FINITE_ADELE_RING_HAAR));;

(* ------------------------------------------------------------------------- *)
(* ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE                          *)
(* ------------------------------------------------------------------------- *)

(* Two Haar measures on the adele ring agree up to one positive factor (the  *)
(* form of mu = c nu of HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE:               *)
(* same carrier, same finite sets, measure_value m' = a * measure_value m on *)
(* the sets measurable for both); the adeles are second countable.           *)
let ADELE_RING_HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE = prove
 (`!(k:A ring) m m'.
        number_field k /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
        haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m'
        ==> ?a. &0 < a /\ measure_carrier m' = measure_carrier m /\
                !s. s IN measure_sets m /\ s IN measure_sets m'
                    ==> (s IN measure_finite m' <=> s IN measure_finite m) /\
                        measure_value m' s = a * measure_value m s`,
  ASM_SMT_TAC[HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE;
    SECOND_COUNTABLE_ADELE_TOPOLOGY]);;

(* A continuous function is measurable for a Radon measure.                  *)
let RADON_MEASURE_CONTINUOUS_IMP_MEASURABLE = prove
 (`!(top:A topology) m (q:A->real^N).
     radon_measure top m /\ continuous_map (top,euclidean) q
     ==> measure_measurable m q`,
  ASM_SIMP_TAC[radon_measure; measure_measurable; OPEN_IMP_BOREL_IN;
    OPEN_IN_CONTINUOUS_MAP_PREIMAGE; OPEN_IN]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_MEAS = prove
 (`!(top:A topology) m (q:A->real^N).
     radon_measure top m /\ continuous_map (top,euclidean) q
     ==> measure_measurable m q`,
  MATCH_ACCEPT_TAC RADON_MEASURE_CONTINUOUS_IMP_MEASURABLE);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_BDD = prove
 (`!m (q:A->real^N) k B.
     measure_measurable m q /\ k IN measure_finite m /\
     (!x. x IN measure_carrier m ==> norm(q x) <= B) /\
     (!x. x IN measure_carrier m /\ ~(x IN k) ==> q x = vec 0)
     ==> measure_integrable m q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[measure_integrable] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[MEASURE_REAL_INTEGRABLE_ABS_EQ] THEN
  SUBGOAL_THEN `measure_measurable m (lift o (\x. (q:A->real^N) x$i))`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MEASURE_MEASURABLE_COMPONENTWISE]) THEN
    ASM_SIMP_TAC[MEASURE_MEASURABLE_REAL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:A measure_space`; `\x:A. (&0:real)`; `k:A->bool`;
                 `abs(B:real) + &1`] MEASURE_REAL_INTEGRAL_POS_STEP) THEN
  ASM_SMT_TAC[MEASURE_REAL_INTEGRAL_ZERO; MEASURE_REAL_INTEGRABLE_POS_MONO;
    MEASURE_MEASURABLE_REAL_ABS; COMPONENT_LE_NORM; VEC_COMPONENT]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_FIN = prove
 (`!(top:A topology) m (h:A->complex).
     radon_measure top m /\
     (!s. open_in top {x | x IN topspace top /\ h x IN s}) /\
     compact_in top
      (top closure_of {x | x IN topspace top /\ ~(h x = Cx(&0))})
     ==> measure_integrable m h`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `kk = top closure_of {x | x IN topspace top /\ ~((h:A->complex) x =
     Cx(&0))}` THEN
  SUBGOAL_THEN `continuous_map (top,euclidean) (h:A->complex)` ASSUME_TAC
    THENL
   [ASM_REWRITE_TAC[continuous_map; TOPSPACE_EUCLIDEAN; IN_UNIV]; ALL_TAC]
     THEN
  MP_TAC(ISPECL [`top:A topology`; `euclidean:complex topology`;
                 `h:A->complex`; `kk:A->bool`] IMAGE_COMPACT_IN) THEN
  ASM_SIMP_TAC[COMPACT_IN_EUCLIDEAN] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_BDD; COMPLEX_VEC_0;
    ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_MEAS; COMPLEX_NORM_CX;
      radon_measure; CLOSURE_OF_SUBSET]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_TRANSFER =
  prove
 (`!(G:A group) top m m0 (f:A->real^N).
     haar_measure G top m /\ haar_measure G top m0 /\ second_countable top /\
     continuous_map (top,euclidean) f /\ measure_integrable m0 f
     ==> measure_integrable m f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A group`; `top:A topology`; `m0:A measure_space`;
                 `m:A measure_space`] HAAR_MEASURE_UNIQUE_POSITIVE_MULTIPLE)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC)
    THEN
  SUBGOAL_THEN `radon_measure top (m:A measure_space) /\
                radon_measure top (m0:A measure_space)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_carrier (m0:A measure_space) = topspace top`
  ASSUME_TAC THENL [ASM_SMT_TAC[radon_measure]; ALL_TAC] THEN
  SUBGOAL_THEN `measure_measurable m (f:A->real^N)` MP_TAC THENL
   [ASM_MESON_TAC[ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_MEAS];
    ALL_TAC] THEN
  REWRITE_TAC[MEASURE_MEASURABLE_COMPONENTWISE] THEN DISCH_TAC THEN
  UNDISCH_TAC `measure_integrable m0 (f:A->real^N)` THEN
  REWRITE_TAC[measure_integrable] THEN MATCH_MP_TAC MONO_FORALL THEN
  X_GEN_TAC `i:num` THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!t. {x | x IN topspace top /\ t < abs((f:A->real^N) x$i)} IN
        measure_sets m /\
        {x | x IN topspace top /\ t < abs(f x$i)} IN measure_sets m0`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN
    SUBGOAL_THEN
     `open_in top {x | x IN topspace top /\ t < abs((f:A->real^N) x$i)}`
    MP_TAC THENL
     [MP_TAC(ISPECL [`\x:A. abs((f:A->real^N) x$i)`; `top:A topology`;
                     `euclideanreal`; `{y:real | y > t}`]
                    OPEN_IN_CONTINUOUS_MAP_PREIMAGE) THEN
      REWRITE_TAC[GSYM REAL_OPEN_IN; REAL_OPEN_HALFSPACE_GT; IN_ELIM_THM;
        real_gt] THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_REAL_ABS; CONTINUOUS_MAP_COMPONENTWISE_REAL];
      ASM_SMT_TAC[radon_measure; OPEN_IMP_BOREL_IN]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[measure_real_integrable; MEASURE_MEASURABLE_REAL] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `t:real`]) THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[REAL_INTEGRABLE_LMUL]]);;

(* The norm of an integrable function is integrable.                         *)
let MEASURE_INTEGRABLE_IMP_NORM_REAL_INTEGRABLE = prove
 (`!m (f:A->real^N).
     measure_integrable m f ==> measure_real_integrable m (\x. norm(f x))`,
  MATCH_ACCEPT_TAC MEASURE_INTEGRABLE_NORM);;

let ADELIC_FOURIER_PURE_TENSOR_AFP_TENSOR = prove
 (`!(m1:A measure_space) (m2:B measure_space) (G:A->complex) (H:B->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_integrable m1 G /\ measure_integrable m2 H /\
     measure_measurable (prod_measure m1 m2) (\z. G(FST z) * H(SND z))
     ==> measure_integrable (prod_measure m1 m2) (\z. G(FST z) * H(SND z)) /\
         measure_integral (prod_measure m1 m2) (\z. G(FST z) * H(SND z)) =
         measure_integral m1 G * measure_integral m2 H`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `measure_real_integrable (prod_measure (m1:A measure_space)
                                          (m2:B measure_space))
      (\z. norm((G:A->complex)(FST z)) * norm((H:B->complex)(SND z)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC PROD_TONELLI THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN
       `lift o (\z. norm((G:A->complex)(FST z)) * norm((H:B->complex)(SND
         z))) =
        (lift o norm) o (\z. G(FST z) * H(SND z))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; COMPLEX_NORM_MUL]; ALL_TAC] THEN
      MATCH_MP_TAC MEASURE_MEASURABLE_COMPOSE_CONTINUOUS THEN
      ASM_REWRITE_TAC[CONTINUOUS_AT_LIFT_NORM];
      SIMP_TAC[REAL_LE_MUL; NORM_POS_LE];
      MATCH_MP_TAC MEASURE_AE_TRIVIAL THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL;
        MEASURE_INTEGRABLE_IMP_NORM_REAL_INTEGRABLE];
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL;
                   MEASURE_INTEGRABLE_IMP_NORM_REAL_INTEGRABLE] THEN
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_LMUL;
                   MEASURE_INTEGRABLE_IMP_NORM_REAL_INTEGRABLE]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[MEASURE_INTEGRABLE_REAL_DOMINATED; COMPLEX_NORM_MUL];
    DISCH_THEN(MP_TAC o MATCH_MP PROD_FUBINI_VECTOR)] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2 o CONJUNCT2) THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL] THEN
  ONCE_REWRITE_TAC[COMPLEX_MUL_SYM] THEN
  ASM_SIMP_TAC[MEASURE_INTEGRAL_COMPLEX_LMUL]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_PROD = prove
 (`!(m1:A measure_space) (m2:B measure_space) (f:A->complex) (g:B->complex).
     sigma_finite_measure m1 /\ sigma_finite_measure m2 /\
     measure_integrable m1 f /\ measure_integrable m2 g /\
     measure_measurable (prod_measure m1 m2) (\z. f(FST z) * g(SND z))
     ==> measure_integrable (prod_measure m1 m2) (\z. f(FST z) * g(SND z))`,
  ASM_SMT_TAC[ADELIC_FOURIER_PURE_TENSOR_AFP_TENSOR]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_TRR = prove
 (`topological_ring real_ring euclideanreal`,
  REWRITE_TAC[topological_ring; TOPSPACE_EUCLIDEANREAL;
              REAL_RING_CLAUSES] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_REAL_NEG; CONTINUOUS_MAP_ID; ETA_AX;
    CONTINUOUS_MAP_REAL_ADD; CONTINUOUS_MAP_REAL_MUL; CONTINUOUS_MAP_FST;
    CONTINUOUS_MAP_SND]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_POW2 = prove
 (`!x:real. &0 <= x ==> ?j. x <= &2 pow j /\ &2 pow j <= &2 * (&1 + x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `&1 + (x:real)` REAL_ARCH_POW2) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `j:num` THEN
  DISJ_CASES_TAC(SPEC `j:num` num_CASES) THENL
  [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_SMT_TAC[];
   ASM_SMT_TAC[real_pow]]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_GEO = prove
 (`!X C M n j.
     &0 <= X /\ &0 <= M /\ (&1 + M) pow n * X <= C /\ &2 pow j <= &2 * (&1 +
       M)
     ==> X <= abs C * &2 pow n * inv(&2 pow n) pow j`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_POW_INV; REAL_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[GSYM REAL_POW_POW; REAL_MUL_ASSOC; GSYM real_div;
    REAL_LE_RDIV_EQ; REAL_POW_LT; REAL_LT_POW2] THEN
  TRANS_TAC REAL_LE_TRANS `(X:real) * (&2 * (&1 + M)) pow n` THEN
  CONJ_TAC THENL
  [ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE2; REAL_POW_LE];
   REWRITE_TAC[REAL_POW_MUL] THEN
   SUBGOAL_THEN `(X:real) * &2 pow n * (&1 + M) pow n = &2 pow n * ((&1 + M)
     pow n * X) /\
                 abs(C:real) * &2 pow n = &2 pow n * abs C` (CONJUNCTS_THEN
                   SUBST1_TAC) THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
   MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [SIMP_TAC[REAL_POW_LE; REAL_POS]; ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Integrability of a continuous function with polynomial decay on a mixed   *)
(* space of shape (rpl,cpl): the boxes of radius 2^j have Haar measure       *)
(* 2^(j d) times that of the unit box, and the function is dominated on the  *)
(* j-th box by a geometric sequence. The number field forms below are the    *)
(* instances at the real and the complex infinite places.                    *)
(* ------------------------------------------------------------------------- *)

(* Integrability on a mixed shape of a continuous function that decays       *)
(* like (1 + sup) pow (--n), n above the dimension: the lemmas with          *)
(* _ADH_L198_ in their names.                                                *)
let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_RMUL = prove
 (`!(r:A ring) top a.
     topological_ring r top /\ ring_unit r a
     ==> group_automorphism (ring_additive_group r) (ring_mul r a) /\
         homeomorphic_map (top,top) (ring_mul r a)`,
  SIMP_TAC[RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM;
           TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_TRR = prove
 (`topological_ring real_ring euclideanreal`,
  MATCH_ACCEPT_TAC ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_TRR);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_MIXTOP =
  prove
   (`!(rpl:I->bool) (cpl:I->bool). topological_ring (mixed_shape_ring rpl cpl)
       (mixed_shape_topology rpl cpl)`,
    GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[mixed_shape_ring;
        mixed_shape_topology] THEN
    MATCH_MP_TAC TOPOLOGICAL_RING_PROD_RING THEN CONJ_TAC THEN
    MATCH_MP_TAC TOPOLOGICAL_RING_PRODUCT_RING THEN
    REWRITE_TAC[TOPOLOGICAL_RING_COMPLEX_RING;
                MIXED_SHAPE_FOURIER_SCHWARTZ_TRR]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_SCR = prove
 (`second_countable euclideanreal`,
  MATCH_ACCEPT_TAC EUCLIDEANREAL_SECOND_COUNTABLE);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_MIXSC =
  prove
   (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible rpl cpl ==>
       second_countable (mixed_shape_topology rpl cpl)`,
    X_GEN_TAC `rpl:I->bool` THEN X_GEN_TAC `cpl:I->bool` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MIXED_SHAPE_ADMISSIBLE_FINITE) THEN
    REWRITE_TAC[mixed_shape_topology] THEN MATCH_MP_TAC
      SECOND_COUNTABLE_PROD_TOPOLOGY THEN
    CONJ_TAC THEN MATCH_MP_TAC SECOND_COUNTABLE_PRODUCT_TOPOLOGY THEN
    ASM_SIMP_TAC[FINITE_IMP_COUNTABLE; MIXED_SHAPE_FOURIER_SCHWARTZ_SCR;
                 SECOND_COUNTABLE_EUCLIDEAN]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_SCALE = prove
 (`!(rpl:I->bool) (cpl:I->bool) m r s.
     mixed_shape_admissible rpl cpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
       (mixed_shape_topology rpl cpl) m /\
     &0 < r /\ s IN measure_sets m
     ==> IMAGE (ring_mul (mixed_shape_ring rpl cpl) (RESTRICTION rpl (\v. r),
                  RESTRICTION cpl (\v. Cx r))) s IN measure_sets m /\
         measure_value m (IMAGE (ring_mul (mixed_shape_ring rpl cpl)
                 (RESTRICTION rpl (\v. r),
                  RESTRICTION cpl (\v. Cx r))) s) = r pow (CARD rpl + 2 * CARD
           cpl) * measure_value m s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MIXED_SHAPE_ADMISSIBLE_FINITE) THEN
  ABBREV_TAC `w:mixed_point = (RESTRICTION ((rpl:I->bool)) (\v. r),
     RESTRICTION ((cpl:I->bool)) (\v. Cx r))` THEN
  SUBGOAL_THEN `ring_unit (mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) w`
      ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN
    SIMP_TAC[mixed_shape_ring; RING_UNIT_PROD_RING; RING_UNIT_PRODUCT_RING;
      IN_CARTESIAN_PRODUCT; IN_ELIM_THM; RESTRICTION] THEN
    REWRITE_TAC[ring_unit; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_UNIV]
      THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    ASM_SMT_TAC[REAL_MUL_RINV; CX_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`mixed_shape_ring (rpl:I->bool) (cpl:I->bool)`;
      `mixed_shape_topology (rpl:I->bool) (cpl:I->bool)`; `w:mixed_point`]
                   MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_RMUL)
                   THEN
  ASM_REWRITE_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_MIXTOP] THEN STRIP_TAC
    THEN
  MP_TAC(ISPECL [`ring_additive_group(mixed_shape_ring (rpl:I->bool)
      (cpl:I->bool))`;
                 `mixed_shape_topology (rpl:I->bool) (cpl:I->bool)`;
                 `m:mixed_point measure_space`;
                 `ring_mul (mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) w`]
                     HAAR_MODULUS)
                   THEN
  ASM_SIMP_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_MIXSC;
               HAAR_MODULUS_MIXED_SHAPE_MUL] THEN
  DISCH_THEN(MP_TAC o SPEC `s:mixed_point->bool` o
             CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN REWRITE_TAC[]
    THEN
  SUBGOAL_THEN
   `product ((rpl:I->bool)) (\v. abs(RESTRICTION rpl (\v. r) v)) = product rpl
    (\v. r) /\
    product ((cpl:I->bool)) (\v. norm(RESTRICTION cpl (\v. Cx r) v) pow 2) =
    product cpl (\v. r pow 2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[PRODUCT_EQ; RESTRICTION; COMPLEX_NORM_CX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_CONST; REAL_POW_ADD; REAL_POW_POW]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_PLACES = prove
 (`!(rpl:I->bool) (cpl:I->bool). mixed_shape_admissible rpl cpl
     ==> ~(rpl UNION cpl = {})`,
  GEN_TAC THEN SIMP_TAC[mixed_shape_admissible]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_BOXCPT = prove
 (`!(rpl:I->bool) (cpl:I->bool) r.
     compact_in (mixed_shape_topology rpl cpl)
      {y | y IN topspace(mixed_shape_topology rpl cpl) /\
           (!v. v IN rpl ==> abs(FST y v) <= r) /\
           (!w. w IN cpl ==> norm(SND y w) <= r)}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool)) /\
         (!v. v IN rpl ==> abs(FST y v) <= r) /\
         (!w. w IN cpl ==> norm(SND y w) <= r)} = cartesian_product rpl (\v.
    real_interval[--r,r]) CROSS cartesian_product cpl (\w. cball(vec
      0:complex,r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS;
                mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY;
                TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_THM;
                TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV;
                IN_REAL_INTERVAL; IN_CBALL_0; REAL_ABS_BOUNDS] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[mixed_shape_topology; COMPACT_IN_CROSS;
              COMPACT_IN_CARTESIAN_PRODUCT; COMPACT_IN_EUCLIDEANREAL_INTERVAL;
              COMPACT_IN_EUCLIDEAN; COMPACT_CBALL]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_BOXMEAS = prove
 (`!(rpl:I->bool) (cpl:I->bool) m r.
     mixed_shape_admissible rpl cpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
       (mixed_shape_topology rpl cpl) m /\
     &0 < r
     ==> {y | y IN topspace(mixed_shape_topology rpl cpl) /\
              (!v. v IN rpl ==> abs(FST y v) <= r) /\
              (!w. w IN cpl ==> norm(SND y w) <= r)} IN measure_finite m /\
         measure_value m {y | y IN topspace(mixed_shape_topology rpl cpl) /\
               (!v. v IN rpl ==> abs(FST y v) <= r) /\
               (!w. w IN cpl ==> norm(SND y w) <= r)} = r pow (CARD rpl + 2 *
           CARD cpl) * measure_value m {y | y IN topspace(mixed_shape_topology
          rpl cpl) /\
               (!v. v IN rpl ==> abs(FST y v) <= &1) /\
               (!w. w IN cpl ==> norm(SND y w) <= &1)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(r:real) = r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `radon_measure (mixed_shape_topology (rpl:I->bool)
      (cpl:I->bool)) m`
    ASSUME_TAC THENL
   [ASM_MESON_TAC[haar_measure]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. {y | y IN topspace(mixed_shape_topology (rpl:I->bool) (cpl:I->bool))
       /\
             (!v. v IN rpl ==> abs(FST y v) <= t) /\
             (!w. w IN cpl ==> norm(SND y w) <= t)}
        IN measure_finite m` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC(prove
     (`!top (m:C measure_space) s.
         radon_measure top m /\ compact_in top s ==> s IN measure_finite m`,
      SIMP_TAC[radon_measure])) THEN
    EXISTS_TAC `mixed_shape_topology (rpl:I->bool) (cpl:I->bool)` THEN
    ASM_REWRITE_TAC[MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_BOXCPT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rpl:I->bool`; `cpl:I->bool`; `m:mixed_point measure_space`;
     `r:real`; `{y | y IN topspace(mixed_shape_topology (rpl:I->bool)
         (cpl:I->bool)) /\
               (!v. v IN rpl ==> abs(FST y v) <= &1) /\
               (!w. w IN cpl ==> norm(SND y w) <= &1)}`]
     MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_SCALE) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[MEASURE_FINITE_IMP_SETS]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ring_mul (mixed_shape_ring (rpl:I->bool) (cpl:I->bool)) (RESTRICTION rpl
      (\v. r),
       RESTRICTION cpl (\v. Cx r)) = (\y. RESTRICTION rpl (\v. r * FST y v),
         RESTRICTION cpl (\v. Cx r * SND y v))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[FUN_EQ_THM; FORALL_PAIR_THM; mixed_shape_ring; PROD_RING;
      PRODUCT_RING; REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; PAIR_EQ;
      RESTRICTION];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; FORALL_PAIR_THM;
    EXISTS_PAIR_THM;
              PAIR_EQ; mixed_shape_topology; TOPSPACE_PROD_TOPOLOGY;
              TOPSPACE_PRODUCT_TOPOLOGY; IN_CROSS; IN_CARTESIAN_PRODUCT;
                o_THM;
              TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`x:I->real`; `y:I->complex`] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`RESTRICTION ((rpl:I->bool)) (\v. inv(r:real) * x v)`;
      `RESTRICTION ((cpl:I->bool)) (\v. Cx(inv r) * y v)`] THEN
    REWRITE_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN
    ASM_SIMP_TAC[RESTRICTION; FUN_EQ_THM; REAL_ABS_MUL; COMPLEX_NORM_MUL;
                 COMPLEX_NORM_CX; REAL_ABS_INV; COMPLEX_MUL_ASSOC; GSYM
                   CX_MUL;
                 REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID;
                 COMPLEX_MUL_LID] THEN
    ASM_SMT_TAC[REAL_MUL_SYM; real_div; REAL_LE_LDIV_EQ];
    STRIP_TAC THEN ASM_SIMP_TAC[REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
      RESTRICTION; REAL_ABS_MUL; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_POW2 = prove
 (`!x:real. &0 <= x ==> ?j. x <= &2 pow j /\ &2 pow j <= &2 * (&1 + x)`,
  MATCH_ACCEPT_TAC ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_POW2);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_SUPF = prove
 (`!(rpl:I->bool) (cpl:I->bool) (y:mixed_point).
     mixed_shape_admissible rpl cpl
     ==> &0 <= sup({abs(FST y v) | v IN rpl} UNION {norm(SND y w) | w IN cpl})
                   /\
         (!v. v IN rpl
              ==> abs(FST y v) <= sup({abs(FST y v) | v IN rpl} UNION {norm(SND
                                      y w) | w IN cpl})) /\
         (!w. w IN cpl
              ==> norm(SND y w) <= sup({abs(FST y v) | v IN rpl} UNION
                                       {norm(SND y w) | w IN cpl}))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MIXED_SHAPE_ADMISSIBLE_FINITE) THEN
  SUBGOAL_THEN
   `FINITE({abs(FST (y:mixed_point) v) | v IN (rpl:I->bool)} UNION
           {norm(SND y w) | w IN (cpl:I->bool)}) /\
    ~({abs(FST y v) | v IN rpl} UNION {norm(SND y w) | w IN cpl} = {})`
  STRIP_ASSUME_TAC THENL
  [CONJ_TAC THENL
   [ASM_SIMP_TAC[FINITE_UNION; SIMPLE_IMAGE; FINITE_IMAGE];
    MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_PLACES) THEN
        ASM_REWRITE_TAC[] THEN
      SET_TAC[]];
   ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_SUP_FINITE; IN_UNION; IN_ELIM_THM] THEN
  MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_PLACES) THEN
  ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_UNION] THEN
  MESON_TAC[REAL_LE_REFL; REAL_ABS_POS; NORM_POS_LE]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_GEO = prove
 (`!X C M n j.
     &0 <= X /\ &0 <= M /\ (&1 + M) pow n * X <= C /\ &2 pow j <= &2 * (&1 +
       M)
     ==> X <= abs C * &2 pow n * inv(&2 pow n) pow j`,
  MATCH_ACCEPT_TAC ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_GEO);;

(* A measurable function that is bounded by c j on the j-th set of a         *)
(* countable cover is integrable if c and c j * measure(set j) are summable. *)
let MEASURE_INTEGRABLE_COUNTABLE_COVER_BOUND = prove
 (`!m (G:A->real^N) (P:num->A->bool) (c:num->real).
     measure_measurable m G /\ (!j. &0 <= c j) /\ real_summable (from 0) c /\
     (!j. {x | x IN measure_carrier m /\ P j x} IN measure_finite m) /\
     real_summable (from 0)
      (\j. c j * measure_value m {x | x IN measure_carrier m /\ P j x}) /\
     (!x. x IN measure_carrier m ==> ?j. P j x /\ norm(G x) <= c j)
     ==> measure_integrable m G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!(j:num) (x:A). &0 <= c j * (if P j x then &1 else &0) /\
                    c j * (if P j x then &1 else &0) <= c j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:A. real_summable (from 0) (\j. c j * (if P j x then &1 else &0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_SUMMABLE_COMPARISON];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] MEASURE_INTEGRABLE_REAL_DOMINATED) THEN
  EXISTS_TAC
   `\x:A. real_infsum (from 0) (\j. c j * (if P j x then &1 else &0))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MEASURE_REAL_INTEGRAL_SERIES_POS;
     MEASURE_REAL_INTEGRAL_CMUL_INDICATOR];
    X_GEN_TAC `x:A` THEN ASM_SMT_TAC[REAL_TERM_LE_INFSUM; IN_FROM]]);;

let MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_MIXINT = prove
 (`!(rpl:I->bool) (cpl:I->bool) m (G:mixed_point->complex) n C.
     mixed_shape_admissible rpl cpl /\
     haar_measure (ring_additive_group(mixed_shape_ring rpl cpl))
                  (mixed_shape_topology rpl cpl) m /\
     continuous_map (mixed_shape_topology rpl cpl,euclidean) G /\
     CARD rpl + 2 * CARD cpl < n /\
     (!y. y IN topspace(mixed_shape_topology rpl cpl)
          ==> (&1 + sup({abs(FST y v) | v IN rpl} UNION
                        {norm(SND y w) | w IN cpl})) pow n * norm(G y) <= C)
     ==> measure_integrable m G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "dec")))))
  THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
  THEN
  MP_TAC(GEN `j:num` (ISPECL
   [`rpl:I->bool`; `cpl:I->bool`; `m:mixed_point measure_space`;
    `(&2:real) pow j`] MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_BOXMEAS)) THEN
  ASM_REWRITE_TAC[REAL_LT_POW2] THEN
  ABBREV_TAC `d = CARD(rpl:I->bool) + 2 * CARD(cpl:I->bool)` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&1 < (&2:real) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT_1 THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURE_INTEGRABLE_COUNTABLE_COVER_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`\j (y:mixed_point).
        (!v. v IN rpl ==> abs(FST y v) <= &2 pow j) /\
        (!w. w IN cpl ==> norm(SND y w) <= &2 pow j)`;
    `\j. abs C * &2 pow n * inv(&2 pow n) pow j`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RADON_MEASURE_CONTINUOUS_IMP_MEASURABLE];
    GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_ABS_POS;
      REAL_LE_MUL; REAL_POW_LE; REAL_LE_INV_EQ; REAL_POS];
    REPEAT(MATCH_MP_TAC REAL_SUMMABLE_LMUL) THEN
    ASM_SIMP_TAC[REAL_SUMMABLE_GP; REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM;
      REAL_INV_LT_1];
    REWRITE_TAC[REAL_POW_POW] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[GSYM REAL_POW_POW; GSYM REAL_POW_MUL; REAL_ARITH
     `(c * e * x) * y * B:real = (c * e * B) * y * x`] THEN
    MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN
    SIMP_TAC[REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_POW; REAL_ABS_NUM;
      GSYM real_div; REAL_LT_LDIV_EQ; REAL_LT_POW2; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_POW_MONO_LT THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    X_GEN_TAC `y:mixed_point` THEN DISCH_TAC THEN
    MP_TAC(SPEC_ALL MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_SUPF) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> ASSUME_TAC th THEN
      X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC (MATCH_MP
        MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_POW2 th)) STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `j:num` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
    REMOVE_THEN "dec" (MP_TAC o SPEC `y:mixed_point`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
     [TAUT `a /\ b /\ c /\ d ==> e <=> c ==> a /\ b /\ d ==> e`]
     MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_GEO)) THEN
    ASM_REWRITE_TAC[NORM_POS_LE]]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_SUPF = prove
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
  SIMP_TAC[NUMBER_FIELD_MIXED_SHAPE; MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_SUPF]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_MIXINT =
  prove
 (`!(k:A ring) m (G:mixed_space_point->complex) n C.
     number_field k /\
     haar_measure (ring_additive_group(mixed_space_ring k))
       (mixed_space_topology k) m /\
     continuous_map (mixed_space_topology k,euclidean) G /\
     CARD(real_infinite_places k) + 2 * CARD(complex_infinite_places k) < n /\
     (!y. y IN topspace(mixed_space_topology k)
          ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k} UNION
                        {norm(SND y w) | w IN complex_infinite_places k}))
              pow n * norm(G y) <= C)
     ==> measure_integrable m G`,
  REWRITE_TAC[MIXED_SPACE_RING_SHAPE; MIXED_SPACE_TOPOLOGY_SHAPE] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MIXED_SHAPE_FOURIER_SCHWARTZ_ADH_L198_MIXINT THEN
  ASM_SMT_TAC[NUMBER_FIELD_MIXED_SHAPE]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_ADDISO =
  prove
 (`!r r' (f:A->B). ring_isomorphism(r,r') f
     ==> group_isomorphism(ring_additive_group r,ring_additive_group r') f`,
  ASM_SMT_TAC[ring_isomorphism; group_isomorphism; ring_isomorphisms;
    group_isomorphisms; RING_ADDITIVE_GROUP;
    GROUP_HOMOMORPHISM_RING_ADDITIVE_GROUP]);;

let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_INF = prove
 (`!(k:A ring) m (G:mixed_space_point->complex) n C.
     number_field k /\
     haar_measure (ring_additive_group(infinite_adele_ring k))
       (infinite_adele_topology k) m /\
     continuous_map (mixed_space_topology k,euclidean) G /\
     CARD(real_infinite_places k) + 2 * CARD(complex_infinite_places k) < n /\
     (!y. y IN topspace(mixed_space_topology k)
          ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k} UNION
                        {norm(SND y w) | w IN complex_infinite_places k}))
              pow n * norm(G y) <= C)
     ==> measure_integrable m (\x. G(mixed_space_map k x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM) THEN
    STRIP_TAC THEN
  MP_TAC(ISPECL [`mixed_space_map (k:A ring)`;
                 `group_carrier(ring_additive_group(mixed_space_ring (k:A
                   ring)))`;
                 `m:((A->complex)->complex)measure_space`;
                 `G:mixed_space_point->complex`]
         MEASURE_INTEGRAL_PUSHFORWARD) THEN
  ANTS_TAC THENL
  [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [haar_measure]) THEN
   FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [radon_measure])
     THEN
   REWRITE_TAC[RING_ADDITIVE_GROUP; TOPSPACE_INFINITE_ADELE_MIXED_SPACE] THEN
   FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [RING_ISOMORPHISM])
     THEN
   SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE];
   ALL_TAC] THEN
  ASM_SMT_TAC[o_DEF; ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_MIXINT;
    HAAR_MEASURE_PUSHFORWARD_ISOMORPHISM;
    ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_ADDISO]);;

(* ------------------------------------------------------------------------- *)
(* ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT                    *)
(* ------------------------------------------------------------------------- *)

(* For any Haar measure m on the adele ring, G continuous on the mixed       *)
(* space with (1 + sup norm)^n |G| <= C there, n > r1 + 2 r2, and H locally  *)
(* constant with compact support on the finite adeles, the function          *)
(* x |-> G(x_inf) H(x_fin) is integrable: the decay gives a geometric box    *)
(* majorant on the mixed space, the pushforward to the infinite adeles,      *)
(* Tonelli on the product of the two Haar measures, then any m.              *)
let ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT =
  prove
   (`!(k:A ring) m (G:mixed_space_point->complex) n C
     (H:finite_adele->complex).
      number_field k /\
      haar_measure (ring_additive_group(adele_ring k)) (adele_topology k) m /\
      continuous_map (mixed_space_topology k,euclidean) G /\
      CARD(real_infinite_places k) + 2 * CARD(complex_infinite_places k) < n /\
      (!y. y IN topspace(mixed_space_topology k)
           ==> (&1 + sup({abs(FST y v) | v IN real_infinite_places k} UNION
                         {norm(SND y w) | w IN complex_infinite_places k}))
               pow n * norm(G y) <= C) /\
      (!s. open_in (finite_adele_topology (ring_of_integers k))
            {x | x IN topspace(finite_adele_topology (ring_of_integers k)) /\
                 H x IN s}) /\
      compact_in (finite_adele_topology (ring_of_integers k))
       (finite_adele_topology (ring_of_integers k) closure_of
        {x | x IN topspace(finite_adele_topology (ring_of_integers k)) /\
             ~(H x = Cx(&0))})
      ==> measure_integrable m (\x. G(mixed_space_map k (FST x)) * H(SND x))`,
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(X_CHOOSE_TAC `m1:((A->complex)->complex)measure_space` o
                MATCH_MP INFINITE_ADELE_RING_HAAR) THEN
    FIRST_ASSUM(X_CHOOSE_THEN `m2:finite_adele measure_space`
      (ASSUME_TAC o CONJUNCT1) o MATCH_MP FINITE_ADELE_RING_HAAR) THEN
    SUBGOAL_THEN `second_countable(infinite_adele_topology(k:A ring)) /\
                  second_countable(finite_adele_topology(ring_of_integers k))`
    STRIP_ASSUME_TAC THENL
    [ASM_SIMP_TAC[SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
                  SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY;
                  DEDEKIND_RING_OF_INTEGERS; COUNTABLE_RING_OF_INTEGERS];
     ALL_TAC] THEN
    SUBGOAL_THEN
     `continuous_map (adele_topology (k:A ring),euclidean)
       (\x.
         (G:mixed_space_point->complex)(mixed_space_map k
           (FST x)) *
            (H:finite_adele->complex)(SND
              x))`
    ASSUME_TAC THENL
    [REWRITE_TAC[adele_topology] THEN
     MATCH_MP_TAC CONTINUOUS_MAP_COMPLEX_MUL THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\x. (G:mixed_space_point->complex)
                           (mixed_space_map (k:A ring) (FST x))) =
                    G o (mixed_space_map k o
                         (FST:adele
                              ->((A->complex)->complex)))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_FST;
        INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM; HOMEOMORPHIC_IMP_CONTINUOUS_MAP];
      SUBGOAL_THEN `(\x.
        (H:finite_adele->complex)(SND x)) =
                    H o (SND:adele
                            ->finite_adele)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_SND; CONTINUOUS_MAP; TOPSPACE_EUCLIDEAN]];
     ALL_TAC] THEN
    MATCH_MP_TAC
      ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_TRANSFER
      THEN
    MAP_EVERY EXISTS_TAC [`ring_additive_group(adele_ring(k:A ring))`;
                          `adele_topology(k:A ring)`;
                          `prod_measure
                            (m1:((A->complex)->complex)measure_space)
         (m2:finite_adele measure_space)`]
           THEN
    ASM_SIMP_TAC[adele_ring; adele_topology; RING_ADDITIVE_GROUP_PROD_RING;
      HAAR_MEASURE_PROD_GROUP] THEN CONJ_TAC THENL
    [ASM_SMT_TAC[SECOND_COUNTABLE_PROD_TOPOLOGY];
     ALL_TAC] THEN
    MP_TAC(ISPECL [`m1:((A->complex)->complex)measure_space`;
             `m2:finite_adele measure_space`;
                   `\x. (G:mixed_space_point->complex)
                          (mixed_space_map (k:A ring) x)`;
                  `H:finite_adele->complex`]
           ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_PROD)
             THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[HAAR_MEASURE_SIGMA_FINITE;
      ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_INF;
      ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_FIN; haar_measure;
      ADELE_INTEGRABLE_MUL_CONTINUOUS_DECAY_LOCALLY_CONSTANT_ADH_L198_MEAS; adele_topology;
        HAAR_MEASURE_PROD_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* HAAR_MODULUS_ADELE_MUL                                                    *)
(* ------------------------------------------------------------------------- *)

let HAAR_MODULUS_ADELE_MUL =
  prove
   (`!(k:A ring) a.
        number_field k /\ ring_unit (adele_ring k) a
        ==> haar_modulus (ring_additive_group(adele_ring k)) (adele_topology k)
                         (ring_mul (adele_ring k) a) =
            idele_norm k a`,
    REWRITE_TAC[FORALL_PAIR_THM; adele_ring; adele_topology;
                RING_UNIT_PROD_RING; RING_MUL_PROD_RING_PAIR;
                  RING_ADDITIVE_GROUP_PROD_RING; idele_norm] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand)
      HAAR_MODULUS_PROD_EXISTS o
      lhand o snd) THEN
    ASM_SIMP_TAC[FINITE_ADELE_RING_HAAR_EXISTS; INFINITE_ADELE_RING_HAAR;
      SECOND_COUNTABLE_INFINITE_ADELE_TOPOLOGY;
      SECOND_COUNTABLE_FINITE_ADELE_TOPOLOGY; DEDEKIND_RING_OF_INTEGERS;
      COUNTABLE_RING_OF_INTEGERS; ETA_AX; RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM;
      TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP;
      TOPOLOGICAL_RING_INFINITE_ADELE_RING; TOPOLOGICAL_RING_FINITE_ADELE_RING;
      HAAR_MODULUS_INFINITE_ADELE_MUL; HAAR_MODULUS_FINITE_ADELE_MUL]);;

(* For mutually inverse automorphisms f and g that are homeomorphisms, the   *)
(* pushforward of a Haar measure m by f is m scaled by the modulus of g      *)
(* (the inverse of the modulus of f, as a set of finite positive measure     *)
(* shows).                                                                   *)
let ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_HAAR_PUSHFORWARD = prove
 (`!G top (m:A measure_space) f g.
     haar_measure G top m /\ second_countable top /\
     group_automorphism G f /\ homeomorphic_map (top,top) f /\
     group_automorphism G g /\ homeomorphic_map (top,top) g /\
     (!x. x IN group_carrier G ==> f x IN group_carrier G /\ g(f x) = x) /\
     (!y. y IN group_carrier G ==> g y IN group_carrier G /\ f(g y) = y)
     ==> &0 < haar_modulus G top g /\
         (!x. x IN measure_carrier m ==> f x IN measure_carrier m) /\
         pushforward_measure f (measure_carrier m) m =
         measure_scale (haar_modulus G top g) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL HAAR_MEASURE_PUSHFORWARD_AUTOMORPHISM_SCALE) THEN
  MP_TAC(SPEC_ALL HAAR_MEASURE_AUTOMORPHISM_INVERSE_IMAGE_SCALE) THEN
  ASM_SIMP_TAC[] THEN
  ASM_SMT_TAC[HAAR_MEASURE_OPEN_FINITE_POS; HAAR_MODULUS_UNIQUE;
    REAL_LT_IMP_NZ; REAL_LT_INV; MEASURE_SETS_SUBSET_CARRIER;
    MEASURE_FINITE_IMP_SETS]);;

let ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_HAAR_INTEGRAL_TRANSPORT = prove
 (`!G top (m:A measure_space) f g.
     haar_measure G top m /\ second_countable top /\
     group_automorphism G f /\ homeomorphic_map (top,top) f /\
     group_automorphism G g /\ homeomorphic_map (top,top) g /\
     (!x. x IN group_carrier G ==> f x IN group_carrier G /\ g(f x) = x) /\
     (!y. y IN group_carrier G ==> g y IN group_carrier G /\ f(g y) = y)
     ==> !h:A->real^N.
           (measure_integrable m (h o f) <=> measure_integrable m h) /\
           measure_integral m (h o f) =
           haar_modulus G top g % measure_integral m h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP
    ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_HAAR_PUSHFORWARD) THEN
  ASM_SMT_TAC[MEASURE_INTEGRAL_PUSHFORWARD; MEASURE_INTEGRAL_MEASURE_SCALE]);;

let ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_IDELE_NORM_1 = prove
 (`!k:A ring. number_field k ==> idele_norm k (ring_1 (adele_ring k)) = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 (adele_ring (k:A ring))`;
                 `ring_1 (adele_ring (k:A ring))`] IDELE_NORM_MUL) THEN
  ASM_SIMP_TAC[RING_MUL_LID; RING_1; RING_UNIT_1] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_1 (adele_ring (k:A ring))`]
    IDELE_NORM_POS) THEN
  ASM_SIMP_TAC[RING_UNIT_1] THEN
  SPEC_TAC(`idele_norm k (ring_1 (adele_ring (k:A ring)))`,`n:real`) THEN
  CONV_TAC REAL_FIELD);;

let ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_RING_INTEGRAL_COMP_MUL = prove
 (`!(r:B ring) top (m:B measure_space) (psi:B->complex) (f:B->complex) a w.
     topological_ring r top /\ second_countable top /\
     haar_measure (ring_additive_group r) top m /\
     ring_unit r a /\ w IN ring_carrier r
     ==> measure_integral m
          (\v. psi(ring_neg r (ring_mul r v w)) * f(ring_mul r a v)) =
         haar_modulus (ring_additive_group r) top
           (ring_mul r (ring_inv r a)) %
         measure_integral m
          (\v. psi(ring_neg r (ring_mul r v (ring_mul r (ring_inv r a) w))) *
               f v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(a:B) IN ring_carrier r /\ ring_inv r a IN ring_carrier r /\
    ring_unit r (ring_inv r a) /\
    ring_mul r a (ring_inv r a) = ring_1 r /\
    ring_mul r (ring_inv r a) a = ring_1 r`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[ring_unit; RING_MUL_LINV; RING_MUL_RINV;
                  RING_UNIT_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ring_additive_group (r:B ring)`; `top:B topology`;
                 `m:B measure_space`; `ring_mul (r:B ring) a`;
                 `ring_mul (r:B ring) (ring_inv r a)`]
    (INST_TYPE [`:2`,`:N`]
     ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_HAAR_INTEGRAL_TRANSPORT)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RING_MUL_UNIT_ADDITIVE_AUTOMORPHISM;
     TOPOLOGICAL_RING_MUL_UNIT_HOMEOMORPHIC_MAP;
                 RING_ADDITIVE_GROUP;
                 RING_MUL; RING_MUL_ASSOC; RING_MUL_LID];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o ISPEC
   `\u:B. (psi:B->complex)
            (ring_neg r (ring_mul r u (ring_mul r (ring_inv r a) w))) *
          (f:B->complex) u`) THEN
  ASM_SMT_TAC[MEASURE_INTEGRAL_EQ_ON; o_THM; haar_measure;
    left_invariant_measure; RING_ADDITIVE_GROUP; RING_MUL_ASSOC; RING_MUL_LID;
    RING_MUL_SYM; RING_MUL]);;

let ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_IDELE_NORM_INV = prove
 (`!(k:A ring) x.
     number_field k /\ ring_unit (adele_ring k) x
     ==> idele_norm k (ring_inv (adele_ring k) x) = inv(idele_norm k x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `idele_norm (k:A ring)
      (ring_mul (adele_ring k) x (ring_inv (adele_ring k) x)) =
    idele_norm k x * idele_norm k (ring_inv (adele_ring k) x)`
  MP_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_MUL THEN ASM_SIMP_TAC[RING_UNIT_INV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_MUL_RINV;
               ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_IDELE_NORM_1] THEN
  SUBGOAL_THEN `&0 < idele_norm (k:A ring) x` MP_TAC THENL
   [MATCH_MP_TAC IDELE_NORM_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT. For a Haar measure m of the        *)
(* adeles, a unit a and an adele w, the Fourier integral of v |-> f(a *      *)
(* v) at w is the inverse Haar modulus of x |-> a * x times the Fourier      *)
(* integral of f at inv a * w (Bochner integrals, 0 if not integrable;       *)
(* psi and f need no laws).                                                  *)
(* ------------------------------------------------------------------------- *)

let ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT =
  prove
   (`!(k:A ring) m psi f a w.
       number_field k /\
       haar_measure (ring_additive_group (adele_ring k)) (adele_topology k) m /\
       ring_unit (adele_ring k) a /\ w IN ring_carrier (adele_ring k)
       ==> measure_integral m
            (\v. psi(ring_neg (adele_ring k) (ring_mul (adele_ring k) v w)) *
                 f(ring_mul (adele_ring k) a v)) =
           Cx(inv(haar_modulus (ring_additive_group (adele_ring k))
                    (adele_topology k) (ring_mul (adele_ring k) a))) *
           measure_integral m
            (\v. psi(ring_neg (adele_ring k)
                       (ring_mul (adele_ring k) v
                          (ring_mul (adele_ring k) (ring_inv (adele_ring k) a)
                             w))) *
                 f v)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPEC_ALL(ISPECL
     [`adele_ring (k:A ring)`; `adele_topology (k:A ring)`]
      ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_RING_INTEGRAL_COMP_MUL)) THEN
    ASM_SMT_TAC[TOPOLOGICAL_RING_ADELE_RING; SECOND_COUNTABLE_ADELE_TOPOLOGY; COMPLEX_CMUL;
      HAAR_MODULUS_ADELE_MUL; RING_UNIT_INV;
      ADELIC_FOURIER_INTEGRAL_COMP_MUL_LEFT_AFI_IDELE_NORM_INV]);;
