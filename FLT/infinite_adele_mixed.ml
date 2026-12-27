(* ========================================================================= *)
(* The infinite adeles as a mixed space. For a ring k, the infinite adele    *)
(* ring of k (FLT/adele_ring.ml) is the ring of conjugation-equivariant maps *)
(* from the complex embeddings of k to C. The map mixed_space_map k is an    *)
(* isomorphism of rings and a homeomorphism onto the product of R over the   *)
(* real places and C over the complex places                                 *)
(* (INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM; here for ANY ring k).          *)
(* ========================================================================= *)
(* Pruned for this repository: 75 of the 167 theorems of this file are kept. *)

needs "Algebra/linear_groups.ml";;
needs "Multivariate/profinite_groups.ml";;
needs "FLT/adele_ring.ml";;
needs "ANT/fractional_ideals.ml";;
needs "ANT/different.ml";;

(* ------------------------------------------------------------------------- *)
(* Infinite places as embeddings; the mixed space.                           *)
(* ------------------------------------------------------------------------- *)

let infinite_place_embedding = new_definition
 `!(k:A ring) (v:A->real).
     infinite_place_embedding k v =
       @f. f IN complex_embeddings k /\ (\x. norm(f x)) = v`;;

let real_infinite_places = new_definition
 `!k:A ring.
     real_infinite_places k =
       IMAGE (\f:A->complex. \x. norm(f x)) (real_embeddings k)`;;

let complex_infinite_places = new_definition
 `!k:A ring.
     complex_infinite_places k =
       infinite_places k DIFF real_infinite_places k`;;

let mixed_space_ring = new_definition
 `!k:A ring.
     mixed_space_ring k =
       prod_ring (product_ring (real_infinite_places k) (\v. real_ring))
                 (product_ring (complex_infinite_places k)
                               (\v. complex_ring))`;;

let mixed_space_topology = new_definition
 `!k:A ring.
     mixed_space_topology k =
       prod_topology
        (product_topology (real_infinite_places k) (\v. euclideanreal))
        (product_topology (complex_infinite_places k)
                          (\v. (euclidean:(complex)topology)))`;;

(* The type of a point of the mixed space of a number field.                 *)
new_type_abbrev("mixed_space_point",
  `:((A->real)->real)#((A->real)->complex)`);;

(* ------------------------------------------------------------------------- *)
(* Mixed spaces of shape (R,C): the real coordinates indexed by a finite set *)
(* R and the complex ones by a finite set C, disjoint, not both empty. The   *)
(* mixed space of a number field is the shape of its real and complex        *)
(* places.                                                                   *)
(* ------------------------------------------------------------------------- *)

let mixed_shape_ring = new_definition
 `!(rpl:I->bool) (cpl:I->bool).
     mixed_shape_ring rpl cpl =
       prod_ring (product_ring rpl (\v. real_ring))
                 (product_ring cpl (\v. complex_ring))`;;

let mixed_shape_topology = new_definition
 `!(rpl:I->bool) (cpl:I->bool).
     mixed_shape_topology rpl cpl =
       prod_topology (product_topology rpl (\v. euclideanreal))
                     (product_topology cpl (\v.
                         (euclidean:(complex)topology)))`;;

let mixed_shape_admissible = new_definition
 `mixed_shape_admissible (rpl:I->bool) (cpl:I->bool) <=>
    FINITE rpl /\ FINITE cpl /\ DISJOINT rpl cpl /\ ~(rpl UNION cpl = {})`;;

(* The type of a point of a mixed space of shape (R,C).                      *)
new_type_abbrev("mixed_point",`:(I->real)#(I->complex)`);;

let mixed_space_map = new_definition
 `!(k:A ring) (z:(A->complex)->complex).
     mixed_space_map k z =
       (RESTRICTION (real_infinite_places k)
         (\v. Re(z(infinite_place_embedding k v))),
        RESTRICTION (complex_infinite_places k)
         (\v. z(infinite_place_embedding k v)))`;;

(* ------------------------------------------------------------------------- *)
(* Places and embeddings.                                                    *)
(* ------------------------------------------------------------------------- *)

let INFINITE_PLACE_EMBEDDING = prove
 (`!(k:A ring) (v:A->real).
     v IN infinite_places k
     ==> infinite_place_embedding k v IN complex_embeddings k /\
         (\x. norm(infinite_place_embedding k v x)) = v`,
  GEN_TAC THEN REWRITE_TAC[infinite_places; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[infinite_place_embedding]);;

let REAL_COMPLEX_INFINITE_PLACES_SUBSET = prove
 (`!k:A ring.
     real_infinite_places k SUBSET infinite_places k /\
     complex_infinite_places k SUBSET infinite_places k`,
  REWRITE_TAC[real_infinite_places; complex_infinite_places;
              infinite_places; real_embeddings] THEN
  SET_TAC[]);;

let FINITE_INFINITE_PLACES_REAL_COMPLEX = prove
 (`!k:A ring.
     number_field k
     ==> FINITE(real_infinite_places k) /\
         FINITE(complex_infinite_places k)`,
  MESON_TAC[FINITE_SUBSET; FINITE_INFINITE_PLACES;
            REAL_COMPLEX_INFINITE_PLACES_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The mixed space of a number field as a mixed space of shape (R,C).        *)
(* ------------------------------------------------------------------------- *)

let MIXED_SPACE_RING_SHAPE = prove
 (`!k:A ring.
     mixed_space_ring k =
     mixed_shape_ring (real_infinite_places k) (complex_infinite_places k)`,
  REWRITE_TAC[mixed_space_ring; mixed_shape_ring]);;

let MIXED_SPACE_TOPOLOGY_SHAPE = prove
 (`!k:A ring.
     mixed_space_topology k =
     mixed_shape_topology (real_infinite_places k) (complex_infinite_places k)`,
  REWRITE_TAC[mixed_space_topology; mixed_shape_topology]);;

let TOPSPACE_MIXED_SHAPE = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     topspace(mixed_shape_topology rpl cpl) = ring_carrier(mixed_shape_ring rpl
         cpl)`,
  ASM_SIMP_TAC[mixed_shape_topology; mixed_shape_ring; TOPSPACE_PROD_TOPOLOGY;
    TOPSPACE_PRODUCT_TOPOLOGY; PROD_RING; PRODUCT_RING; REAL_RING_CLAUSES;
    COMPLEX_RING_CLAUSES; o_DEF; TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN]);;

let NUMBER_FIELD_MIXED_SHAPE = prove
 (`!k:A ring.
     number_field k
     ==> mixed_shape_admissible (real_infinite_places k)
                                (complex_infinite_places k)`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[mixed_shape_admissible; FINITE_INFINITE_PLACES_REAL_COMPLEX] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[complex_infinite_places] THEN SET_TAC[];
    ASM_SMT_TAC[complex_infinite_places; infinite_places; IMAGE_EQ_EMPTY;
      COMPLEX_EMBEDDINGS_NONEMPTY]]);;

(* The index sets of an admissible mixed shape are finite.                   *)
let MIXED_SHAPE_ADMISSIBLE_FINITE = prove
 (`!(rpl:I->bool) (cpl:I->bool).
     mixed_shape_admissible rpl cpl ==> FINITE rpl /\ FINITE cpl`,
  SIMP_TAC[mixed_shape_admissible]);;

let INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS = prove
 (`!k:A ring.
     (!v. v IN real_infinite_places k
          ==> infinite_place_embedding k v IN complex_embeddings k) /\
     (!v. v IN complex_infinite_places k
          ==> infinite_place_embedding k v IN complex_embeddings k)`,
  MESON_TAC[INFINITE_PLACE_EMBEDDING; REAL_COMPLEX_INFINITE_PLACES_SUBSET;
      SUBSET]);;

let INFINITE_PLACE_EMBEDDING_CASES = prove
 (`!(k:A ring) (g:A->complex).
     g IN complex_embeddings k
     ==> infinite_place_embedding k (\x. norm(g x)) = g \/
         infinite_place_embedding k (\x. norm(g x)) =
         RESTRICTION (ring_carrier k) (cnj o g)`,
  ASM_SMT_TAC[INFINITE_PLACE_EMBEDDING; infinite_places; IN_IMAGE;
    COMPLEX_EMBEDDINGS_NORM_FUN_EQ]);;

let IN_REAL_INFINITE_PLACES_NORM = prove
 (`!(k:A ring) (g:A->complex).
     g IN complex_embeddings k
     ==> ((\x. norm(g x)) IN real_infinite_places k <=>
          g IN real_embeddings k)`,
  ASM_SMT_TAC[real_infinite_places; IN_IMAGE; REAL_EMBEDDINGS_CNJ;
    COMPLEX_EMBEDDINGS_NORM_FUN_EQ]);;

let REAL_INFINITE_PLACE_EMBEDDING = prove
 (`!(k:A ring) (v:A->real).
     v IN real_infinite_places k
     ==> infinite_place_embedding k v IN real_embeddings k`,
  ASM_SMT_TAC[INFINITE_PLACE_EMBEDDING; REAL_COMPLEX_INFINITE_PLACES_SUBSET;
    IN_REAL_INFINITE_PLACES_NORM]);;

let COMPLEX_INFINITE_PLACE_EMBEDDING = prove
 (`!(k:A ring) (v:A->real).
     v IN complex_infinite_places k
     ==> ~(infinite_place_embedding k v IN real_embeddings k)`,
  ASM_SMT_TAC[INFINITE_PLACE_EMBEDDING; IN_REAL_INFINITE_PLACES_NORM;
    complex_infinite_places]);;

let NORM_CONJUGATE_EMBEDDING = prove
 (`!(k:A ring) (g:A->complex).
     g IN complex_embeddings k
     ==> (\x. norm(RESTRICTION (ring_carrier k) (cnj o g) x)) =
         (\x. norm(g x))`,
  ASM_SMT_TAC[COMPLEX_EMBEDDINGS_NORM_FUN_EQ; COMPLEX_EMBEDDINGS_CNJ]);;

let REAL_RE_MUL = prove
 (`!a b. real a /\ real b ==> Re(a * b) = Re a * Re b`,
  ASM_SMT_TAC[real; complex_mul; RE]);;

let CX_RE_OF_REAL = prove
 (`!z. real z ==> Cx(Re z) = z`,
  ASM_SMT_TAC[real; COMPLEX_EQ; RE_CX; IM_CX]);;

let REAL_INFINITE_PLACE_ADELE_REAL = prove
 (`!(k:A ring) (v:A->real) z.
     v IN real_infinite_places k /\
     z IN ring_carrier(infinite_adele_ring k)
     ==> real(z(infinite_place_embedding k v))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN STRIP_TAC THEN
  UNDISCH_TAC
   `(z:(A->complex)->complex) IN ring_carrier(infinite_adele_ring k)` THEN
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN
  ASM_SMT_TAC[REAL_CNJ]);;

let COMPLEX_RING_REAL_TRACE_NORM = prove
 (`ring_homomorphism(real_ring,complex_ring) Cx /\
   free_basis (real_ring,complex_ring) Cx 2
     (\i. if i = 0 then Cx(&1) else ii) /\
   (!w. algebra_trace(real_ring,complex_ring) Cx w = &2 * Re w) /\
   (!w. algebra_norm(real_ring,complex_ring) Cx w = norm w pow 2)`,
  ASSUME_TAC RING_HOMOMORPHISM_CX THEN
  SUBGOAL_THEN
   `projective_basis (real_ring,complex_ring) Cx 2
      (\i. if i = 0 then Cx(&1) else ii)
      (\i x. if i = 0 then Re x else Im x)`
  ASSUME_TAC THENL
   [SIMP_TAC[projective_basis; COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES; IN_UNIV;
      RING_SUM_LT_2; ARITH_EQ] THEN
    ASM_SMT_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX;
      RE_CX; IM_CX; RE_MUL_II; IM_MUL_II];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [SIMP_TAC[free_basis; RING_SUM_LT_2; COMPLEX_RING_CLAUSES; REAL_RING_CLAUSES;
      IN_UNIV; ARITH_EQ] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:complex` THEN
      EXISTS_TAC `\i. if i = 0 then Re x else Im x` THEN
      ASM_SMT_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_MUL_CX;
        IM_MUL_CX; RE_CX; IM_CX; RE_II; IM_II];
      ASM_SMT_TAC[RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX; RE_CX;
        RE_II; IM_II]];
    X_GEN_TAC `w:complex` THEN
    ASM_SIMP_TAC[ALGEBRA_TRACE_PROJECTIVE_BASIS; COMPLEX_RING_CLAUSES;
      REAL_RING_CLAUSES; IN_UNIV; RING_SUM_LT_2; ARITH_EQ; COMPLEX_MUL_RID;
      IM_MUL_II] THEN REAL_ARITH_TAC;
    X_GEN_TAC `w:complex` THEN
    ASM_SIMP_TAC[ALGEBRA_NORM_PROJECTIVE_BASIS; COMPLEX_RING_CLAUSES;
      REAL_RING_CLAUSES; IN_UNIV] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) RING_DET_NUMSEG_LT_2 o
      lhand o snd) THEN
    REWRITE_TAC[REAL_RING_CLAUSES; IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ARITH_EQ; COMPLEX_MUL_RID; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX;
      RE_II; IM_II; COMPLEX_SQNORM; REAL_RING_SUB] THEN CONV_TAC REAL_RING]);;

let REAL_RING_REAL_TRACE_NORM = prove
 (`ring_homomorphism(real_ring,real_ring) (\a:real. a) /\
   free_basis (real_ring,real_ring) (\a:real. a) 1 (\i. &1) /\
   (!x. algebra_trace(real_ring,real_ring) (\a:real. a) x = x) /\
   (!x. algebra_norm(real_ring,real_ring) (\a:real. a) x = x)`,
  SUBGOAL_THEN `{i:num | i < 1} = {0}` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `projective_basis (real_ring,real_ring) (\a:real. a) 1 (\i. &1)
      (\i x. x)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[projective_basis; REAL_RING_CLAUSES; IN_UNIV;
                 RING_SUM_SING; REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ring_homomorphism; REAL_RING_CLAUSES; SUBSET_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[free_basis; REAL_RING_CLAUSES; IN_UNIV; RING_SUM_SING;
                 REAL_MUL_RID] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:real` THEN EXISTS_TAC `\i:num. (x:real)` THEN
      REWRITE_TAC[];
      REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN MESON_TAC[]];
    ASM_SIMP_TAC[ALGEBRA_TRACE_PROJECTIVE_BASIS; REAL_RING_CLAUSES; IN_UNIV;
      RING_SUM_SING; REAL_MUL_RID; ring_homomorphism; SUBSET_UNIV];
    ASM_SIMP_TAC[ALGEBRA_NORM_PROJECTIVE_BASIS; REAL_RING_CLAUSES; IN_UNIV;
      RING_DET_SING; REAL_RING_SUB; REAL_MUL_RID; ring_homomorphism;
      SUBSET_UNIV] THEN
    REAL_ARITH_TAC]);;

let MIXED_SHAPE_ALGEBRA_TRACE_NORM = prove
 (`!(R:K->bool) (C:K->bool) (x:K->real) (y:K->complex).
        FINITE R /\ FINITE C /\
        x IN ring_carrier(product_ring R (\v. real_ring)) /\
        y IN ring_carrier(product_ring C (\v. complex_ring))
        ==> algebra_trace(real_ring,
                          prod_ring (product_ring R (\v. real_ring))
                                    (product_ring C (\v. complex_ring)))
             (\a. RESTRICTION R (\v. a),RESTRICTION C (\v. Cx a)) (x,y) =
            sum R x + sum C (\v. &2 * Re(y v)) /\
            algebra_norm(real_ring,
                          prod_ring (product_ring R (\v. real_ring))
                                    (product_ring C (\v. complex_ring)))
             (\a. RESTRICTION R (\v. a),RESTRICTION C (\v. Cx a)) (x,y) =
            product R x * product C (\v. norm(y v) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC COMPLEX_RING_REAL_TRACE_NORM THEN
  STRIP_ASSUME_TAC REAL_RING_REAL_TRACE_NORM THEN
  SUBGOAL_THEN
   `(?n g. free_basis (real_ring,real_ring) (\a:real. a) n g) /\
    (?n g. free_basis (real_ring,complex_ring) Cx n g)`
  (CONJUNCTS_THEN ASSUME_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_homomorphism(real_ring,product_ring R (\v:K. real_ring))
      (\a. RESTRICTION R (\v:K. a)) /\
    ring_homomorphism(real_ring,product_ring C (\v:K. complex_ring))
      (\a. RESTRICTION C (\v:K. Cx a))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
                 RESTRICTION_IN_EXTENSIONAL; RESTRICTION; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(?n e f. projective_basis (real_ring,product_ring R (\v:K. real_ring))
               (\a. RESTRICTION R (\v:K. a)) n e f) /\
    (?n e f. projective_basis (real_ring,product_ring C (\v:K. complex_ring))
               (\a. RESTRICTION C (\v:K. Cx a)) n e f)`
  (CONJUNCTS_THEN ASSUME_TAC) THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`real_ring`; `\v:K. real_ring`; `\v:K a:real. a`;
                     `R:K->bool`; `\v:K. 1`; `\v:K i:num. (&1:real)`]
             FREE_BASIS_PRODUCT_RING);
      MP_TAC(ISPECL [`real_ring`; `\v:K. complex_ring`; `\v:K. Cx`;
                     `C:K->bool`; `\v:K. 2`;
                     `\v:K i:num. if i = 0 then Cx(&1) else ii`]
             FREE_BASIS_PRODUCT_RING)] THEN
    ASM_SMT_TAC[FREE_BASIS_PROJECTIVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\a:real. RESTRICTION R (\v:K. a)`;
                 `\a:real. RESTRICTION C (\v:K. Cx a)`; `real_ring`;
                 `product_ring R (\v:K. real_ring)`;
                 `product_ring C (\v:K. complex_ring)`;
                 `x:K->real`; `y:K->complex`] ALGEBRA_TRACE_NORM_PROD_RING) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`real_ring`; `\v:K. real_ring`; `\v:K a:real. a`;
                 `R:K->bool`; `x:K->real`] ALGEBRA_TRACE_NORM_PRODUCT_RING) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`real_ring`; `\v:K. complex_ring`; `\v:K. Cx`;
                 `C:K->bool`; `y:K->complex`]
         ALGEBRA_TRACE_NORM_PRODUCT_RING) THEN
  ASM_SIMP_TAC[REAL_RING_SUM; REAL_RING_PRODUCT; REAL_RING_CLAUSES]);;

(* The trace of the mixed space over the reals (embedded diagonally) is      *)
(* the sum of the real coordinates plus twice the sum of the real parts of   *)
(* the complex coordinates; the absolute value of its norm is the product    *)
(* of the absolute values of the real coordinates and the squared norms of   *)
(* the complex coordinates. C over R has the basis 1, ii with trace 2 Re     *)
(* and norm the squared norm (COMPLEX_RING_REAL_TRACE_NORM); the places are  *)
(* finite; ALGEBRA_TRACE_NORM_PRODUCT_RING of FLT/adele_ring.ml gives        *)
(* the trace and the norm on each product factor                             *)
(* (MIXED_SHAPE_ALGEBRA_TRACE_NORM).                                         *)
let MIXED_SPACE_ALGEBRA_TRACE, MIXED_SPACE_ABS_ALGEBRA_NORM =
  prove
   (`!(k:A ring) (z:mixed_space_point).
        number_field k /\ z IN ring_carrier(mixed_space_ring k)
        ==> algebra_trace(real_ring,mixed_space_ring k)
             (\a. RESTRICTION (real_infinite_places k) (\v. a),
                  RESTRICTION (complex_infinite_places k) (\v. Cx a)) z =
            sum (real_infinite_places k) (\v. FST z v) +
            sum (complex_infinite_places k) (\v. &2 * Re(SND z v))`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; IN_CROSS;
                FST; SND] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
                FINITE_INFINITE_PLACES_REAL_COMPLEX) THEN
    ASM_SIMP_TAC[MIXED_SHAPE_ALGEBRA_TRACE_NORM; ETA_AX]),
  prove
   (`!(k:A ring) (z:mixed_space_point).
        number_field k /\ z IN ring_carrier(mixed_space_ring k)
        ==> abs(algebra_norm(real_ring,mixed_space_ring k)
                 (\a. RESTRICTION (real_infinite_places k) (\v. a),
                      RESTRICTION (complex_infinite_places k) (\v. Cx a)) z) =
            product (real_infinite_places k) (\v. abs(FST z v)) *
            product (complex_infinite_places k) (\v. norm(SND z v) pow 2)`,
    REWRITE_TAC[FORALL_PAIR_THM; mixed_space_ring; PROD_RING; IN_CROSS;
                FST; SND] THEN
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
                FINITE_INFINITE_PLACES_REAL_COMPLEX) THEN
    ASM_SIMP_TAC[MIXED_SHAPE_ALGEBRA_TRACE_NORM; ETA_AX] THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; PRODUCT_ABS; REAL_ABS_POW; REAL_ABS_NORM] THEN
    AP_TERM_TAC THEN REWRITE_TAC[REAL_ABS_REFL] THEN
    MATCH_MP_TAC PRODUCT_POS_LE THEN ASM_SIMP_TAC[REAL_LE_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation at an embedding; the mixed space map.                          *)
(* ------------------------------------------------------------------------- *)

let RING_HOMOMORPHISM_INFINITE_ADELE_EVAL = prove
 (`!(k:A ring) (s:A->complex).
     s IN complex_embeddings k
     ==> ring_homomorphism(infinite_adele_ring k,complex_ring) (\z. z s)`,
  ASM_SIMP_TAC[ring_homomorphism; COMPLEX_RING_CLAUSES; SUBSET_UNIV;
    INFINITE_ADELE_RING; RESTRICTION]);;

let RING_HOMOMORPHISM_INFINITE_ADELE_REAL_EVAL = prove
 (`!(k:A ring) (v:A->real).
     v IN real_infinite_places k
     ==> ring_homomorphism(infinite_adele_ring k,real_ring)
                          (\z. Re(z(infinite_place_embedding k v)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP REAL_INFINITE_PLACE_EMBEDDING) THEN
  ASM_SIMP_TAC[REAL_EMBEDDINGS_CNJ; ring_homomorphism; REAL_RING_CLAUSES;
    SUBSET_UNIV; INFINITE_ADELE_RING; RESTRICTION; RE_CX; RE_NEG; RE_ADD;
    REAL_RE_MUL; REAL_INFINITE_PLACE_ADELE_REAL]);;

let RING_HOMOMORPHISM_MIXED_SPACE_MAP = prove
 (`!k:A ring.
     ring_homomorphism (infinite_adele_ring k,mixed_space_ring k)
                       (mixed_space_map k)`,
  ASM_SIMP_TAC[mixed_space_ring; RING_HOMOMORPHISM_PAIRWISE;
    RING_HOMOMORPHISM_COMPONENTWISE; o_DEF; mixed_space_map; SUBSET;
    FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL; RESTRICTION;
    RING_HOMOMORPHISM_INFINITE_ADELE_REAL_EVAL;
    RING_HOMOMORPHISM_INFINITE_ADELE_EVAL;
    INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS]);;

let RING_HOMOMORPHISM_MIXED_SPACE_DIAGONAL = prove
 (`!k:A ring.
     ring_homomorphism(real_ring,mixed_space_ring k)
      (\a. RESTRICTION (real_infinite_places k) (\v. a),
           RESTRICTION (complex_infinite_places k) (\v. Cx a))`,
  SIMP_TAC[mixed_space_ring; RING_HOMOMORPHISM_PAIRWISE;
    RING_HOMOMORPHISM_COMPONENTWISE; o_DEF; SUBSET; FORALL_IN_IMAGE;
    RESTRICTION_IN_EXTENSIONAL; RESTRICTION; RING_HOMOMORPHISM_ID;
    RING_HOMOMORPHISM_CX; ETA_AX]);;

let RING_HOMOMORPHISM_MIXED_EMBEDDING = prove
 (`!k:A ring.
     ring_homomorphism(k,mixed_space_ring k)
      (mixed_space_map k o infinite_adele_map k)`,
  ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
    RING_HOMOMORPHISM_MIXED_SPACE_MAP]);;

(* The trace over the reals of the image of an infinite adele z in the      *)
(* mixed space is the sum of the values of z at the complex embeddings,      *)
(* summed over the fibres of the infinite places (INFINITE_PLACE_EMBEDDINGS):*)
(* a real place has one embedding, where z is real, and a complex place has  *)
(* two conjugate ones.                                                       *)
let MIXED_SPACE_MAP_ALGEBRA_TRACE = prove
 (`!(k:A ring) z.
     number_field k /\ z IN ring_carrier(infinite_adele_ring k)
     ==> Cx(algebra_trace(real_ring,mixed_space_ring k)
             (\a. RESTRICTION (real_infinite_places k) (\v. a),
                  RESTRICTION (complex_infinite_places k) (\v. Cx a))
             (mixed_space_map k z)) =
         vsum (complex_embeddings k) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `mixed_space_map k z IN ring_carrier(mixed_space_ring (k:A ring))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_MIXED_SPACE_MAP;
                  RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SIMP_TAC[MIXED_SPACE_ALGEBRA_TRACE]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FINITE_INFINITE_PLACES_REAL_COMPLEX) THEN
  MP_TAC(ISPECL [`\h:A->complex. \y:A. norm(h y)`;
                 `z:(A->complex)->complex`;
                 `complex_embeddings(k:A ring)`; `infinite_places(k:A ring)`]
         VSUM_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[infinite_places; SUBSET_REFL]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `infinite_places(k:A ring) =
    real_infinite_places k UNION complex_infinite_places k /\
    DISJOINT (real_infinite_places k) (complex_infinite_places k)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[complex_infinite_places] THEN
    MP_TAC(SPEC_ALL REAL_COMPLEX_INFINITE_PLACES_SUBSET) THEN
    SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_UNION; CX_ADD; GSYM VSUM_CX] THEN
  BINOP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `v:A->real` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[mixed_space_map; RESTRICTION] THEN
  (SUBGOAL_THEN `(v:A->real) IN infinite_places k` MP_TAC THENL
    [ASM SET_TAC[]; ALL_TAC] THEN
   DISCH_THEN(MP_TAC o MATCH_MP INFINITE_PLACE_EMBEDDING) THEN
   ABBREV_TAC `s = infinite_place_embedding (k:A ring) v` THEN
   DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
   ASM_SIMP_TAC[INFINITE_PLACE_EMBEDDINGS])
  THENL
   [SUBGOAL_THEN `(s:A->complex) IN real_embeddings k` MP_TAC THENL
     [ASM_MESON_TAC[REAL_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[SET_RULE `{a:A->complex,a} = {a}`; VSUM_SING] THEN
    MATCH_MP_TAC CX_RE_OF_REAL THEN
    ASM_MESON_TAC[REAL_INFINITE_PLACE_ADELE_REAL];
    SUBGOAL_THEN `~((s:A->complex) IN real_embeddings k)` MP_TAC THENL
     [ASM_MESON_TAC[COMPLEX_INFINITE_PLACE_EMBEDDING]; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_EMBEDDINGS_CNJ] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(z:(A->complex)->complex) (RESTRICTION (ring_carrier k) (cnj o s)) =
      cnj(z s)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `z IN ring_carrier(infinite_adele_ring (k:A ring))` THEN
      ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM];
      ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
        NOT_IN_EMPTY; VECTOR_ADD_RID; COMPLEX_ADD_CNJ]]]);;

(* The trace over the reals of the mixed embedding of x is the trace of x    *)
(* over the rationals (the prime subfield), read in C by any complex         *)
(* embedding g (MIXED_SPACE_MAP_ALGEBRA_TRACE at the principal adele of x).  *)
let MIXED_EMBEDDING_ALGEBRA_TRACE =
  prove
   (`!(k:A ring) (g:A->complex) x.
        number_field k /\ g IN complex_embeddings k /\ x IN ring_carrier k
        ==> Cx(algebra_trace(real_ring,mixed_space_ring k)
                (\a. RESTRICTION (real_infinite_places k) (\v. a),
                     RESTRICTION (complex_infinite_places k) (\v. Cx a))
                (mixed_space_map k (infinite_adele_map k x))) =
            g(algebra_trace (subfield_generated k {},k) I x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `infinite_adele_map k (x:A)`]
      MIXED_SPACE_MAP_ALGEBRA_TRACE) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                    RING_HOMOMORPHISM_IN_CARRIER];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS] THEN
    MATCH_MP_TAC VSUM_EQ THEN SIMP_TAC[infinite_adele_map; RESTRICTION]);;

let MIXED_EMBEDDING_ALGEBRA_TRACE_EQ_INT = prove
 (`!(k:A ring) x.
     number_field k /\ x IN ring_carrier k
     ==> !c. algebra_trace(real_ring,mixed_space_ring k)
              (\a. RESTRICTION (real_infinite_places k) (\v. a),
                   RESTRICTION (complex_infinite_places k) (\v. Cx a))
              (mixed_space_map k (infinite_adele_map k x)) =
             real_of_int c <=>
             algebra_trace (subfield_generated k {},k) I x =
             ring_of_int k c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:A->complex`) THEN
  MP_TAC(SPEC_ALL COMPLEX_EMBEDDINGS_MONOMORPHISM) THEN
  ASM_SIMP_TAC[NUMBER_FIELD_IMP_FIELD; ring_monomorphism] THEN
  ASM_SMT_TAC[CX_INJ; MIXED_EMBEDDING_ALGEBRA_TRACE; COMPLEX_RING_OF_INT;
    RING_HOMOMORPHISM_RING_OF_INT; ALGEBRA_TRACE_NORM_IN_CARRIER;
      RING_CARRIER_SUBFIELD_GENERATED_SUBSET; RING_OF_INT]);;

let CONTINUOUS_MAP_INFINITE_ADELE_EVAL = prove
 (`!(k:A ring) (s:A->complex).
     s IN complex_embeddings k
     ==> continuous_map (infinite_adele_topology k,euclidean) (\z. z s)`,
  ASM_SIMP_TAC[infinite_adele_topology; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
    CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

let CONTINUOUS_MAP_MIXED_SPACE_MAP = prove
 (`!k:A ring.
     continuous_map (infinite_adele_topology k,mixed_space_topology k)
                    (mixed_space_map k)`,
  GEN_TAC THEN
  ASM_SIMP_TAC[mixed_space_topology; CONTINUOUS_MAP_PAIRWISE;
    CONTINUOUS_MAP_COMPONENTWISE; o_DEF; mixed_space_map; SUBSET;
    FORALL_IN_IMAGE; RESTRICTION_IN_EXTENSIONAL; RESTRICTION; RE_DEF;
    CONTINUOUS_MAP_EUCLIDEAN_COMPONENT; CONTINUOUS_MAP_INFINITE_ADELE_EVAL;
    INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS]);;

let TOPSPACE_INFINITE_ADELE_MIXED_SPACE = prove
 (`!k:A ring.
     topspace(infinite_adele_topology k) =
     ring_carrier(infinite_adele_ring k) /\
     topspace(mixed_space_topology k) = ring_carrier(mixed_space_ring k)`,
  GEN_TAC THEN
  REWRITE_TAC[infinite_adele_topology; mixed_space_topology;
              mixed_space_ring; TOPSPACE_SUBTOPOLOGY; TOPSPACE_PROD_TOPOLOGY;
              TOPSPACE_PRODUCT_TOPOLOGY; PROD_RING; PRODUCT_RING;
              REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; o_DEF;
              TOPSPACE_EUCLIDEANREAL; TOPSPACE_EUCLIDEAN] THEN
  REWRITE_TAC[INFINITE_ADELE_RING] THEN SET_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The inverse of the mixed space map; the homeomorphism.                    *)
(* ------------------------------------------------------------------------- *)

let MIXED_SPACE_INVERSE_CNJ = prove
 (`!(k:A ring) (a:(A->real)->real) (b:(A->real)->complex) (g:A->complex).
     g IN complex_embeddings k
     ==> (\h:A->complex.
            if (\x. norm(h x)) IN real_infinite_places k
            then Cx(a(\x. norm(h x)))
            else if infinite_place_embedding k (\x. norm(h x)) = h
            then b(\x. norm(h x))
            else cnj(b(\x. norm(h x))))
         (RESTRICTION (ring_carrier k) (cnj o g)) =
         cnj((\h:A->complex.
            if (\x. norm(h x)) IN real_infinite_places k
            then Cx(a(\x. norm(h x)))
            else if infinite_place_embedding k (\x. norm(h x)) = h
            then b(\x. norm(h x))
            else cnj(b(\x. norm(h x)))) g)`,
  ASM_SMT_TAC[NORM_CONJUGATE_EMBEDDING; CNJ_CX; IN_REAL_INFINITE_PLACES_NORM;
    REAL_EMBEDDINGS_CNJ; INFINITE_PLACE_EMBEDDING_CASES; CNJ_CNJ]);;

let MIXED_SPACE_INVERSE_LEFT = prove
 (`!(k:A ring) z.
     z IN ring_carrier(infinite_adele_ring k)
     ==> RESTRICTION (complex_embeddings k)
          (\g:A->complex.
             if (\x. norm(g x)) IN real_infinite_places k
             then Cx(FST(mixed_space_map k z) (\x. norm(g x)))
             else if infinite_place_embedding k (\x. norm(g x)) = g
             then SND(mixed_space_map k z) (\x. norm(g x))
             else cnj(SND(mixed_space_map k z) (\x. norm(g x)))) = z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[INFINITE_ADELE_RING; IN_ELIM_THM; IN_CARTESIAN_PRODUCT;
                 IN_UNIV]) THEN
  ASM_REWRITE_TAC[RESTRICTION_UNIQUE; mixed_space_map] THEN
  ASM_SMT_TAC[RESTRICTION; IN_REAL_INFINITE_PLACES_NORM; REAL_EMBEDDINGS_CNJ;
    INFINITE_PLACE_EMBEDDING_CASES; CX_RE_OF_REAL; REAL_CNJ;
    complex_infinite_places; infinite_places; IN_IMAGE; CNJ_CNJ]);;

let CONTINUOUS_MAP_MIXED_SPACE_PROJ = prove
 (`!(k:A ring) (v:A->real).
     (v IN real_infinite_places k
      ==> continuous_map (mixed_space_topology k,euclideanreal)
                         (\p. FST p v)) /\
     (v IN complex_infinite_places k
      ==> continuous_map (mixed_space_topology k,euclidean)
                         (\p. SND p v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[mixed_space_topology] THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(\p:mixed_space_point. FST p v) = (\y. y (v:A->real)) o FST`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_FST;
      CONTINUOUS_MAP_PRODUCT_PROJECTION];
    SUBGOAL_THEN `(\p:mixed_space_point. SND p v) = (\y. y (v:A->real)) o SND`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; CONTINUOUS_MAP_SND;
      CONTINUOUS_MAP_PRODUCT_PROJECTION]]);;

let MIXED_SPACE_INVERSE_RIGHT = prove
 (`!(k:A ring) p.
     p IN ring_carrier(mixed_space_ring k)
     ==> RESTRICTION (complex_embeddings k)
          (\g:A->complex.
             if (\x. norm(g x)) IN real_infinite_places k
             then Cx(FST p (\x. norm(g x)))
             else if infinite_place_embedding k (\x. norm(g x)) = g
             then SND p (\x. norm(g x))
             else cnj(SND p (\x. norm(g x))))
         IN ring_carrier(infinite_adele_ring k) /\
         mixed_space_map k
          (RESTRICTION (complex_embeddings k)
            (\g:A->complex.
               if (\x. norm(g x)) IN real_infinite_places k
               then Cx(FST p (\x. norm(g x)))
               else if infinite_place_embedding k (\x. norm(g x)) = g
               then SND p (\x. norm(g x))
               else cnj(SND p (\x. norm(g x))))) = p`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:(A->real)->real`; `b:(A->real)->complex`] THEN
  REWRITE_TAC[mixed_space_ring; PROD_RING; PRODUCT_RING; IN_CROSS;
              REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; IN_CARTESIAN_PRODUCT;
              IN_UNIV] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM;
      RESTRICTION_IN_CARTESIAN_PRODUCT; IN_UNIV; RESTRICTION_DEFINED;
      COMPLEX_EMBEDDINGS_CNJ; MIXED_SPACE_INVERSE_CNJ];
    ALL_TAC] THEN
  ASM_SMT_TAC[mixed_space_map; PAIR_EQ; RESTRICTION_UNIQUE;
    INFINITE_PLACE_EMBEDDING; REAL_COMPLEX_INFINITE_PLACES_SUBSET; RE_CX;
      complex_infinite_places]);;

let CONTINUOUS_MAP_MIXED_SPACE_INVERSE = prove
 (`!k:A ring.
     continuous_map (mixed_space_topology k,infinite_adele_topology k)
      (\p:mixed_space_point.
         RESTRICTION (complex_embeddings k)
          (\g:A->complex.
             if (\x. norm(g x)) IN real_infinite_places k
             then Cx(FST p (\x. norm(g x)))
             else if infinite_place_embedding k (\x. norm(g x)) = g
             then SND p (\x. norm(g x))
             else cnj(SND p (\x. norm(g x)))))`,
  GEN_TAC THEN REWRITE_TAC[infinite_adele_topology] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_INTO_SUBTOPOLOGY THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SIMP_TAC[TOPSPACE_INFINITE_ADELE_MIXED_SPACE; SUBSET; FORALL_IN_IMAGE;
      MIXED_SPACE_INVERSE_RIGHT]] THEN
  REWRITE_TAC[CONTINUOUS_MAP_COMPONENTWISE; SUBSET; FORALL_IN_IMAGE;
              RESTRICTION_IN_EXTENSIONAL] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_CX; CONTINUOUS_MAP_MIXED_SPACE_PROJ;
    complex_infinite_places; infinite_places; IN_IMAGE;
    CONTINUOUS_MAP_CNJ]);;

let MIXED_SPACE_MAP_INVERSE = prove
 (`!k:A ring.
     ?G. continuous_map (mixed_space_topology k,infinite_adele_topology k) G /\
         (!z. z IN ring_carrier(infinite_adele_ring k)
              ==> G(mixed_space_map k z) = z) /\
         (!p. p IN ring_carrier(mixed_space_ring k)
              ==> G p IN ring_carrier(infinite_adele_ring k) /\
                  mixed_space_map k (G p) = p)`,
  ASM_SMT_TAC[CONTINUOUS_MAP_MIXED_SPACE_INVERSE; MIXED_SPACE_INVERSE_LEFT;
    MIXED_SPACE_INVERSE_RIGHT]);;

(* Every complex function b on the complex embeddings of k is a complex     *)
(* combination of the columns g |-> g(w j) of an integral basis w: the       *)
(* matrix has nonzero determinant (NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS).    *)
let COMPLEX_EMBEDDINGS_INTEGRAL_BASIS_SPAN = prove
 (`!(k:A ring) w (b:(A->complex)->complex).
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
      (extension_degree (subfield_generated k {},k) I) w
     ==> ?t. !g. g IN complex_embeddings k
                 ==> b g =
                     vsum {j | j < extension_degree
                                    (subfield_generated k {},k) I}
                          (\j. g(w j) * t j)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `n = extension_degree (subfield_generated k {},k:A ring) I` THEN
  MP_TAC(SPEC_ALL COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_SIZE_INDEX) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->A->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`{i:num | i < n}`;
                 `\i j. (e:num->A->complex) i ((w:num->A) j)`;
                 `\i. (b:(A->complex)->complex) ((e:num->A->complex) i)`]
    COMPLEX_MATRIX_SOLVE) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS;
     NUMBER_FIELD_DISCRIMINANT_NONZERO; COMPLEX_POW_ZERO; CX_INJ];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:num->complex` THEN
    DISCH_TAC THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC] THEN
  SUBGOAL_THEN `?i. i < n /\ (e:num->A->complex) i = g`
   (X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))
  THENL [ASM_MESON_TAC[]; ASM_SIMP_TAC[]]);;

(* An element u of the mixed space whose trace against the images of an     *)
(* integral basis vanishes is 0: u is the image of an infinite adele U, the  *)
(* traces are the sums over the embeddings g of U g * g(w j), and the        *)
(* indicator of each embedding is a combination of the columns g |-> g(w j). *)
let MIXED_SPACE_TRACE_ORTHOGONAL_INTEGRAL_BASIS = prove
 (`!(k:A ring) w u.
     number_field k /\
     free_basis (integer_ring,ring_of_integers k) (ring_of_int k)
      (extension_degree (subfield_generated k {},k) I) w /\
     u IN ring_carrier(mixed_space_ring k) /\
     (!j. j < extension_degree (subfield_generated k {},k) I
          ==> algebra_trace(real_ring,mixed_space_ring k)
                (\a. RESTRICTION (real_infinite_places k) (\v. a),
                     RESTRICTION (complex_infinite_places k) (\v. Cx a))
                (ring_mul (mixed_space_ring k) u
                   (mixed_space_map k (infinite_adele_map k (w j)))) = &0)
     ==> u = ring_0(mixed_space_ring k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "tr0")))) THEN
  X_CHOOSE_THEN `G:mixed_space_point->(A->complex)->complex`
   STRIP_ASSUME_TAC (SPEC `k:A ring` MIXED_SPACE_MAP_INVERSE) THEN
  SUBGOAL_THEN
   `?U. U IN ring_carrier(infinite_adele_ring k) /\
        u = mixed_space_map (k:A ring) U`
   (X_CHOOSE_THEN `U:(A->complex)->complex`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))
  THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  SUBGOAL_THEN
   `!j. j < extension_degree (subfield_generated k {},k:A ring) I
        ==> vsum (complex_embeddings k)
                 (\g. (U:(A->complex)->complex) g * g((w:num->A) j)) =
            Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `infinite_adele_map k ((w:num->A) j) IN
      ring_carrier(infinite_adele_ring k)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_HOMOMORPHISM_INFINITE_ADELE_MAP;
                    RING_HOMOMORPHISM_IN_CARRIER; FREE_BASIS_IN_CARRIER;
                      RING_OF_INTEGERS_SUBSET; SUBSET];
      ALL_TAC] THEN
    REMOVE_THEN "tr0" (MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[GSYM(MATCH_MP RING_HOMOMORPHISM_MUL
      (SPEC_ALL RING_HOMOMORPHISM_MIXED_SPACE_MAP))] THEN
    DISCH_THEN(MP_TAC o AP_TERM `Cx`) THEN
    ASM_SIMP_TAC[MIXED_SPACE_MAP_ALGEBRA_TRACE; RING_MUL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC VSUM_EQ THEN
    SIMP_TAC[INFINITE_ADELE_RING; infinite_adele_map; RESTRICTION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g. g IN complex_embeddings k
        ==> (U:(A->complex)->complex) g = Cx(&0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `g0:A->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:A ring`; `w:num->A`;
                   `\g:A->complex. if g = g0 then Cx(&1) else Cx(&0)`]
      COMPLEX_EMBEDDINGS_INTEGRAL_BASIS_SPAN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num->complex` (ASSUME_TAC o GSYM)) THEN
    SUBGOAL_THEN
     `vsum (complex_embeddings k)
           (\g:A->complex.
              if g = g0 then (U:(A->complex)->complex) g0 else vec 0) =
      Cx(&0)`
    MP_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[VSUM_DELTA]] THEN
    TRANS_TAC EQ_TRANS
     `vsum (complex_embeddings k)
        (\g:A->complex.
           vsum {j | j < extension_degree (subfield_generated k {},k) I}
             (\j. ((U:(A->complex)->complex) g * g((w:num->A) j)) *
                  (t:num->complex) j))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL;
                   FINITE_NUMSEG_LT] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
      W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; COMPLEX_VEC_0; VSUM_EQ_0;
        VSUM_COMPLEX_RMUL; COMPLEX_MUL_LZERO]];
    ASM_SIMP_TAC[mixed_space_map; mixed_space_ring; PROD_RING; PRODUCT_RING;
      REAL_RING_CLAUSES; COMPLEX_RING_CLAUSES; PAIR_EQ; RESTRICTION_EXTENSION;
      INFINITE_PLACE_EMBEDDING_IN_COMPLEX_EMBEDDINGS; RE_CX]]);;

(* The trace form (x,y) |-> trace(x * y) of the mixed space over the reals   *)
(* is nondegenerate: the images of an integral basis are among the y, and an *)
(* element whose trace against all of them vanishes is 0.                    *)
let MIXED_SPACE_TRACE_FORM_NONDEGENERATE = prove
 (`!(k:A ring) x.
      number_field k /\ x IN ring_carrier(mixed_space_ring k) /\
      (!y. y IN ring_carrier(mixed_space_ring k)
           ==> algebra_trace(real_ring,mixed_space_ring k)
                 (\a. RESTRICTION (real_infinite_places k) (\v. a),
                      RESTRICTION (complex_infinite_places k) (\v. Cx a))
                 (ring_mul (mixed_space_ring k) x y) = &0)
      ==> x = ring_0(mixed_space_ring k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  MATCH_MP_TAC MIXED_SPACE_TRACE_ORTHOGONAL_INTEGRAL_BASIS THEN
  EXISTS_TAC `w:num->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MP_TAC(SPEC_ALL RING_HOMOMORPHISM_MIXED_EMBEDDING) THEN
  REWRITE_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; o_THM] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
  ASM_MESON_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET; SUBSET]);;

let NUMBER_FIELD_TRACE_DUAL_BASIS_LINCOMB = prove
 (`!(k:A ring) n (w:num->A) w' (c:num->int) j.
     number_field k /\
     (!i. i < n ==> w i IN ring_carrier k /\ w' i IN ring_carrier k) /\
     (!i j. i < n /\ j < n
            ==> algebra_trace (subfield_generated k {},k) I
                  (ring_mul k (w i) (w' j)) =
                if i = j then ring_1 k else ring_0 k) /\
     j < n
     ==> algebra_trace (subfield_generated k {},k) I
           (ring_mul k (w j)
              (ring_sum k {i | i < n}
                 (\i. ring_mul k (ring_of_int k (c i)) (w' i)))) =
         ring_of_int k (c j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`;
                 `k:A ring`; `{i:num | i < n}`;
                 `\i. ring_of_int (k:A ring) ((c:num->int) i)`; `w':num->A`;
                 `(w:num->A) j`] ALGEBRA_TRACE_MUL_LINCOMB) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_SUBFIELD_INCLUSION; FINITE_NUMSEG_LT;
               IN_ELIM_THM; RING_OF_INT_IN_SUBFIELD_GENERATED; I_THM] THEN
  DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_sum (subfield_generated k {}) {i | i < n}
      (\p. if p = j then ring_of_int (k:A ring) ((c:num->int) j)
           else ring_0 (subfield_generated k {}))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_SUM_EQ; SUBFIELD_GENERATED; RING_MUL_RID;
     RING_OF_INT; RING_MUL_RZERO];
    ASM_SIMP_TAC[RING_SUM_DELTA; IN_ELIM_THM;
      RING_OF_INT_IN_SUBFIELD_GENERATED]]);;

let RING_OF_INTEGERS_TRACE_DUAL_BASIS = prove
 (`!k:A ring n w.
        number_field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n w
        ==> ?w'. (!j. j < n ==> w' j IN ring_carrier k) /\
                 (!i j. i < n /\ j < n
                        ==> algebra_trace (subfield_generated k {},k) I
                              (ring_mul k (w i) (w' j)) =
                            if i = j then ring_1 k else ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(ISPECL [`I:A->A`; `subfield_generated k {}:A ring`; `k:A ring`;
                 `n:num`; `w:num->A`] ALGEBRA_TRACE_DUAL_BASIS_EXISTS) THEN
  ASM_SMT_TAC[SUBFIELD_GENERATED; NUMBER_FIELD_DISCRIMINANT_BASIS_FIELD;
    RING_HOMOMORPHISM_SUBFIELD_INCLUSION; FIELD_UNIT; FIELD_SUBFIELD_GENERATED;
    RING_OF_INT_IN_SUBFIELD_GENERATED; FREE_BASIS_IN_CARRIER;
    RING_OF_INTEGERS_SUBSET; number_field; RING_OF_INT_EQ_0_CHAR_0;
    NUMBER_FIELD_DISCRIMINANT_NONZERO]);;

(* A ring m with an additive functional tr, a field k with a functional tq  *)
(* and a homomorphism f : k -> m such that tr(f x) is the integer c exactly  *)
(* when tq x is c in k. If the f(w j), j < n, separate the points of m under *)
(* u |-> tr(u * f(w j)), the w' i are dual to the w j for tq, and J is a     *)
(* subset of k with a nonzero a such that every w j * a lies in J, then the  *)
(* z in m with tr(z * f y) integral for all y in J are the images of the x   *)
(* in k with tq(x * y) integral for all y in J: such a z is f(x0 / a), where *)
(* x0 is the combination of the w' i with the integers tr(z * f(w i * a)).   *)
let TRACE_DUAL_LATTICE_IMAGE = prove
 (`!(k:A ring) (m:B ring) (f:A->B) (tr:B->real) (tq:A->A) J (n:num) (w:num->A)
   (w':num->A) a.
     field k /\ ring_homomorphism(k,m) f /\
     (!p q. p IN ring_carrier m /\ q IN ring_carrier m
            ==> tr(ring_sub m p q) = tr p - tr q) /\
     (!x. x IN ring_carrier k
          ==> !c. tr(f x) = real_of_int c <=> tq x = ring_of_int k c) /\
     (!u. u IN ring_carrier m /\
          (!j. j < n ==> tr(ring_mul m u (f(w j))) = &0)
          ==> u = ring_0 m) /\
     (!j. j < n ==> w j IN ring_carrier k) /\
     (!c j. j < n
            ==> tq(ring_mul k (w j)
                     (ring_sum k {i | i < n}
                        (\i. ring_mul k (ring_of_int k (c i)) (w' i)))) =
                ring_of_int k (c j)) /\
     J SUBSET ring_carrier k /\ a IN J /\ ~(a = ring_0 k) /\
     (!j. j < n ==> ring_mul k (w j) a IN J)
     ==> {z | z IN ring_carrier m /\
              !y. y IN J ==> integer(tr(ring_mul m z (f y)))} =
         IMAGE f {x | x IN ring_carrier k /\
                      !y. y IN J
                          ==> ?c. tq(ring_mul k x y) = ring_of_int k c}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sub") (CONJUNCTS_THEN2 (LABEL_TAC "iff")
     (CONJUNCTS_THEN2
       (LABEL_TAC "orth" o CONV_RULE(BINDER_CONV(RAND_CONV SYM_CONV)))
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "lin") STRIP_ASSUME_TAC))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN
  SUBGOAL_THEN `!x. x IN ring_carrier k ==> (f:A->B) x IN ring_carrier m`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier k /\ ring_inv k a IN ring_carrier k`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN ring_carrier k /\ y IN ring_carrier k
          ==> (integer(tr(ring_mul m ((f:A->B) x) (f y))) <=>
               ?c. (tq:A->A)(ring_mul k x y) = ring_of_int k c)`
  (LABEL_TAC "int") THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_MUL; int_tybij];
    ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `z:B` THEN
  EQ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[]] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `c = \j. int_of_real(tr(ring_mul m z
                             ((f:A->B)(ring_mul k ((w:num->A) j) a))))` THEN
  USE_THEN "lin" (MP_TAC o SPEC `c:num->int`) THEN
  ABBREV_TAC
   `x0 = ring_sum k {i | i < n}
           (\i. ring_mul k (ring_of_int k ((c:num->int) i))
                           ((w':num->A) i))` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(x0:A) IN ring_carrier k` ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN REWRITE_TAC[RING_SUM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < n
        ==> tr(ring_mul m (ring_sub m (ring_mul m ((f:A->B) a) z) (f(x0:A)))
                          (f((w:num->A) j))) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `ring_mul m (ring_sub m (ring_mul m ((f:A->B) a) z) (f(x0:A)))
                 (f((w:num->A) j)) =
      ring_sub m (ring_mul m z (f(ring_mul k (w j) a)))
                 (f(ring_mul k (w j) x0))`
    SUBST1_TAC THENL
     [FIRST_ASSUM(fun th ->
        ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th]) THEN
      RING_TAC THEN
      ASM_SIMP_TAC[];
      ASM_SMT_TAC[RING_MUL; int_tybij]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_sub m (ring_mul m ((f:A->B) a) z) (f(x0:A)) = ring_0 m`
  MP_TAC THENL
   [ASM_SMT_TAC[RING_SUB; RING_MUL];
    ASM_SIMP_TAC[RING_SUB_EQ_0; RING_MUL] THEN
    DISCH_THEN(ASSUME_TAC o SYM)] THEN
  SUBGOAL_THEN `z = (f:A->B)(ring_mul k (ring_inv k a) x0)` SUBST_ALL_TAC
  THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_MUL_ASSOC; RING_HOMOMORPHISM_1;
     RING_MUL_LINV; FIELD_UNIT; RING_MUL_LID];
    ALL_TAC] THEN
  EXISTS_TAC `ring_mul k (ring_inv k a) (x0:A)` THEN
  ASM_SMT_TAC[RING_MUL]);;

(* For a nonzero fractional ideal J of the number field k, the dual of the   *)
(* lattice of J in the mixed space for the trace form is the image of the    *)
(* trace dual of J (the x with trace(x * y) in Z for all y in J).            *)
let MIXED_SPACE_TRACE_DUAL_IDEAL_LATTICE =
  prove
   (`!(k:A ring) J.
        number_field k /\ fractional_ideal (ring_of_integers k,k) I J
        ==> {z | z IN ring_carrier(mixed_space_ring k) /\
                 !y. y IN J
                     ==> integer
                          (algebra_trace(real_ring,mixed_space_ring k)
                            (\a. RESTRICTION (real_infinite_places k) (\v. a),
                                 RESTRICTION (complex_infinite_places k)
                                             (\v. Cx a))
                            (ring_mul (mixed_space_ring k) z
                              (mixed_space_map k (infinite_adele_map k y))))} =
            IMAGE (\x. mixed_space_map k (infinite_adele_map k x))
                  {x | x IN ring_carrier k /\
                       !y. y IN J
                           ==> ?n. algebra_trace
                                     (subfield_generated k {},k) I
                                     (ring_mul k x y) =
                                   ring_of_int k n}`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[I_THM] o
      GEN_REWRITE_RULE I [fractional_ideal]) THEN
    SUBGOAL_THEN `?a:A. a IN J /\ ~(a = ring_0 k)` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
    ABBREV_TAC `n = extension_degree (subfield_generated k {},k)
                      (I:A->A)` THEN
    MP_TAC(SPEC_ALL RING_OF_INTEGERS_TRACE_DUAL_BASIS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `w':num->A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     `!j. j < n ==> (w:num->A) j IN ring_carrier(ring_of_integers k) /\
                    w j IN ring_carrier k`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
     [`k:A ring`; `mixed_space_ring (k:A ring)`;
      `\x:A. mixed_space_map k (infinite_adele_map k x)`;
      `algebra_trace(real_ring,mixed_space_ring k)
        (\a. RESTRICTION (real_infinite_places k) (\v. a),
             RESTRICTION (complex_infinite_places (k:A ring)) (\v. Cx a))`;
      `algebra_trace (subfield_generated k {},k) (I:A->A)`]
     TRACE_DUAL_LATTICE_IMAGE)) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `w:num->A`; `w':num->A`; `a:A`] THEN
    ASM_SIMP_TAC[REWRITE_RULE[o_DEF] RING_HOMOMORPHISM_MIXED_EMBEDDING;
      ALGEBRA_TRACE_SUB; RING_HOMOMORPHISM_MIXED_SPACE_DIAGONAL;
      REAL_RING_SUB; MIXED_EMBEDDING_ALGEBRA_TRACE_EQ_INT] THEN
    CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ASM_SMT_TAC[MIXED_SPACE_TRACE_ORTHOGONAL_INTEGRAL_BASIS];
      ASM_SIMP_TAC[NUMBER_FIELD_TRACE_DUAL_BASIS_LINCOMB]]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_EMB_HOM = prove
 (`!(k:A ring) h. h IN complex_embeddings k
                  ==> ring_homomorphism(k,complex_ring) h`,
  SIMP_TAC[complex_embeddings; IN_ELIM_THM]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_TRACE_BOUND = prove
 (`!(k:A ring) a x z M.
      number_field k /\ a IN ring_carrier k /\ x IN ring_carrier k /\
      ring_of_int k z =
      algebra_trace (subfield_generated k {},k) I (ring_mul k a x) /\
      (!v. v IN infinite_places k ==> v x <= M)
      ==> abs(real_of_int z) <=
          sum (complex_embeddings k) (\h. norm(h a)) * M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_NONEMPTY) THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; LEFT_IMP_EXISTS_THM] THEN
  X_GEN_TAC `g:A->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_EMB_HOM) THEN
  UNDISCH_TAC
   `ring_of_int k z =
    algebra_trace (subfield_generated k {},k) I
      (ring_mul k a (x:A))` THEN
  DISCH_THEN(MP_TAC o AP_TERM `g:A->complex`) THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th]) THEN
  ASM_SIMP_TAC[COMPLEX_RING_OF_INT;
               NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS; RING_MUL] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th] ORELSE REWRITE_TAC[SYM th]) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_NORM o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `(b:real) <= (c:real) ==> (a:real) <= b
               ==> a <= c`) THEN
  REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:A->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_EMB_HOM) THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
               COMPLEX_RING_CLAUSES; COMPLEX_NORM_MUL]) THEN
  ASM_SMT_TAC[REAL_LE_LMUL; NORM_POS_LE; infinite_places; IN_IMAGE]);;

let SUM_MEMBER_LE = prove
 (`!s (f:B->real) a.
      FINITE s /\ a IN s /\ (!x. x IN s ==> &0 <= f x) ==> f a <= sum s f`,
  ASM_SMT_TAC[SUM_SING; SUM_SUBSET_SIMPLE]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_COORDS = prove
 (`!(k:A ring) J.
      number_field k /\ fractional_ideal (ring_of_integers k,k) I J
      ==> ?n D (c:A->num->int).
            &0 < D /\
            (!x y. x IN J /\ y IN J /\ (!i. i < n ==> c x i = c y i)
                   ==> x = y) /\
            (!x. x IN J /\ ~(x = ring_0 k) ==> ?i. i < n /\ ~(c x i = &0)) /\
            (!x M i. x IN J /\ (!v. v IN infinite_places k ==> v x <= M) /\
                     i < n
                     ==> abs(real_of_int(c x i)) <= D * M)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[I_THM; IMAGE_I] o
    GEN_REWRITE_RULE I [fractional_ideal]) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->A` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  ABBREV_TAC `n = extension_degree (subfield_generated k {},k)
                    (I:A->A)` THEN
  MP_TAC(SPEC_ALL
    RING_OF_INTEGERS_TRACE_DUAL_BASIS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w':num->A` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!j. j < n ==> (w:num->A) j IN ring_carrier(ring_of_integers k) /\
                  w j IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FREE_BASIS_IN_CARRIER; RING_OF_INTEGERS_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `(d:A) IN ring_carrier k /\ ~(d = ring_0 k)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_OF_INTEGERS_SUBSET; RING_OF_INTEGERS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN J
        ==> ?c. ring_mul k d x =
                ring_sum k {i | i < n}
                  (\i. ring_mul k (ring_of_int k (c i)) ((w:num->A) i))`
  MP_TAC THENL
   [X_GEN_TAC `x:A` THEN DISCH_TAC THEN
    UNDISCH_TAC
     `free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n
                 (w:num->A)` THEN
    REWRITE_TAC[free_basis] THEN
    DISCH_THEN(MP_TAC o SPEC `ring_mul k d (x:A)` o CONJUNCT1
               o CONJUNCT2) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->int` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:num->int` THEN ASM_REWRITE_TAC[RING_OF_INTEGERS] THEN
    ASM_SMT_TAC[RING_SUM_RING_OF_INTEGERS; RING_MUL; RING_OF_INT;
      RING_OF_INTEGERS];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:A->num->int`) THEN
  EXISTS_TAC `n:num` THEN
  EXISTS_TAC `&1 + sum {i | i < n}
                 (\i. sum (complex_embeddings k)
                        (\h. norm(h(ring_mul k ((w':num->A) i) d))))` THEN
  EXISTS_TAC `c:A->num->int` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP FINITE_COMPLEX_EMBEDDINGS) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; NORM_POS_LE];
  REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ring_mul k d (x:A) = ring_mul k d y` MP_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ];
      ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_LCANCEL; FIELD_IMP_INTEGRAL_DOMAIN]];
  ASM_SMT_TAC[RING_SUM_EQ_0; RING_OF_INT_0; INTEGRAL_DOMAIN_MUL_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN];
  REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (M:real)` ASSUME_TAC THENL
     [ASM_SMT_TAC[COMPLEX_EMBEDDINGS_NONEMPTY; NORM_POS_LE; infinite_places;
       IN_IMAGE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(x:A) IN ring_carrier k` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum (complex_embeddings k)
          (\h. norm(h(ring_mul k ((w':num->A) i) d))) * M` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_TRACE_BOUND THEN
      EXISTS_TAC `x:A` THEN
      ASM_SIMP_TAC[RING_MUL; GSYM RING_MUL_ASSOC] THEN
      CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC NUMBER_FIELD_TRACE_DUAL_BASIS_LINCOMB THEN
      ASM_SMT_TAC[RING_MUL_SYM];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `(a:real) <= (s:real) ==> a <= &1 + s`) THEN
      MP_TAC(ISPECL [`{i:num | i < n}`;
                     `\i:num. sum (complex_embeddings k)
                         (\h:A->complex.
                          norm(h(ring_mul k ((w':num->A) i) d)))`;
                     `i:num`] SUM_MEMBER_LE) THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; SUM_POS_LE; NORM_POS_LE]]]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_PROD_SUM_LE = prove
 (`!(a:B->real) t s.
      FINITE s /\ &0 <= t /\ (!v. v IN s ==> &0 <= a v)
      ==> &1 + t * sum s a <= product s (\v. &1 + t * a v)`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[SUM_CLAUSES; PRODUCT_CLAUSES; FORALL_IN_INSERT] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:B`; `s:B->bool`] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(&1 + t * (a:B->real) y) * (&1 + t * sum s a)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; SUM_POS_LE];
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_ADD; REAL_LE_MUL; REAL_POS]]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_NUM_TELESCOPE = prove
 (`!a m. &0 < a
         ==> sum (0..m) (\n. inv((&1 + a * &n) pow 2)) <= &1 + inv a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. &1 <= x
                    ==> inv(x pow 2) <= (&1 + inv a) * (inv x - inv(x + a))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (x:real) /\ &0 < x + (a:real)` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&1 + inv a) * (inv x - inv(x + a)) =
                  (&1 + a) / (x * (x + a))` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < (a:real)` THEN UNDISCH_TAC `&0 < (x:real)` THEN
      CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL] THEN
    SUBGOAL_THEN `inv(x pow 2) * (x * (x + a)) = &1 + a / x` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < (x:real)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LADD; REAL_LE_LDIV_EQ] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(0..m) (\n. (&1 + inv a) *
                   (inv(&1 + a * &n) - inv(&1 + a * &(n + 1))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_LE_NUMSEG; REAL_LE_MUL];
    REWRITE_TAC[SUM_LMUL; SUM_DIFFS; LE_0; REAL_MUL_RZERO; REAL_ADD_RID;
      REAL_INV_1] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (c:real) * (y:real)
                 ==> c * (&1 - y) <= c`) THEN
    ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ]]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_INT_SUM_BOUND = prove
 (`!a tt. &0 < a /\ FINITE tt
         ==> sum tt (\j:int. inv((&1 + a * abs(real_of_int j)) pow 2))
             <= &2 * (&1 + inv a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?m. !j:int. j IN tt ==> num_of_int(abs j) <= m`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\j:int. num_of_int(abs j)`; `tt:int->bool`]
           FINITE_IMAGE) THEN
    ASM_REWRITE_TAC[num_FINITE; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(tt:int->bool) SUBSET IMAGE (\n. &n) (0..m)
       UNION IMAGE (\n. --(&n)) (0..m)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; IN_NUMSEG];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (\n. &n) (0..m) UNION IMAGE (\n. --(&n)) (0..m))
        (\j:int. inv((&1 + a * abs(real_of_int j)) pow 2))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_SUBSET_SIMPLE; FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG;
     REAL_LE_INV_EQ; REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE (\n. &n) (0..m):int->bool`;
                 `IMAGE (\n. --(&n)) (0..m):int->bool`;
                 `\j:int. inv((&1 + a * abs(real_of_int j)) pow 2)`]
         SUM_INCL_EXCL) THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG] THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= (i:real) /\ (x:real) <= (c:real) /\ (y:real) <= c
       ==> x + y = (u:real) + i ==> u <= &2 * c`) THEN
  ASM_SIMP_TAC[SUM_POS_LE; REAL_LE_INV_EQ; REAL_LE_POW_2; SUM_IMAGE; INT_OF_NUM_EQ; o_DEF;
    int_of_num_th; REAL_ABS_NUM;
    MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_NUM_TELESCOPE; INT_EQ_NEG2; int_neg_th;
    REAL_ABS_NEG]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_PRODUCT_SUM_BOUND =
  prove
 (`!n a (s:B->bool) (f:B->num->int).
      &0 < a /\ FINITE s /\
      (!x y. x IN s /\ y IN s /\ (!i. i < n ==> f x i = f y i) ==> x = y)
      ==> sum s (\x. product {i | i < n}
                       (\i. inv((&1 + a * abs(real_of_int(f x i))) pow 2)))
          <= (&2 * (&1 + inv a)) pow n`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[NUMSEG_CLAUSES_LT; PRODUCT_CLAUSES; real_pow] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LT]) THEN
    ASM_CASES_TAC `s:B->bool = {}` THENL
     [ASM_REWRITE_TAC[SUM_CLAUSES; REAL_POS]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `z:B` o
      GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    SUBGOAL_THEN `s = {z:B}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[SUM_SING; REAL_LE_REFL]];
    ALL_TAC] THEN
  X_GEN_TAC `a:real` THEN X_GEN_TAC `s:B->bool` THEN
  X_GEN_TAC `f:B->num->int` THEN STRIP_TAC THEN
  SIMP_TAC[NUMSEG_CLAUSES_LT; PRODUCT_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM;
    LT_REFL; real_pow] THEN
  MP_TAC(ISPECL
   [`\x:B. (f:B->num->int) x n`;
    `\x:B. inv((&1 + a * abs(real_of_int((f:B->num->int) x n))) pow 2) *
           product {i | i < n}
             (\i. inv((&1 + a * abs(real_of_int(f x i))) pow 2))`;
    `s:B->bool`; `IMAGE (\x:B. (f:B->num->int) x n) s`] SUM_GROUP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (\x:B. (f:B->num->int) x n) s)
        (\j. inv((&1 + a * abs(real_of_int j)) pow 2) *
             (&2 * (&1 + inv a)) pow n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
    X_GEN_TAC `j:int` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `sum {x | x IN s /\ (f:B->num->int) x n = j}
          (\x. inv((&1 + a * abs(real_of_int j)) pow 2) *
               product {i | i < n}
                 (\i. inv((&1 + a * abs(real_of_int(f x i))) pow 2)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
      ASM_SMT_TAC[]];
    REWRITE_TAC[SUM_RMUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SMT_TAC[MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_INT_SUM_BOUND; FINITE_IMAGE;
      REAL_POW_LE; REAL_LE_INV_EQ]]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_P_LOWER = prove
 (`!(R:(A->real)->bool) Cs (x:A) t.
      FINITE R /\ FINITE Cs /\ (!v. v IN R ==> &0 <= v x) /\
      (!v. v IN Cs ==> &0 <= v x) /\ &0 <= t
      ==> &1 + t * (sum R (\v. v x) + sum Cs (\v. v x)) <=
          product R (\v. &1 + t * v x) * product Cs (\v. &1 + t * v x) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\v:A->real. v x`; `t:real`; `R:(A->real)->bool`]
         MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_PROD_SUM_LE) THEN
  MP_TAC(ISPECL [`\v:A->real. v x`; `t:real`; `Cs:(A->real)->bool`]
         MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_PROD_SUM_LE) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&0 <= sum R (\v:A->real. v x) /\
                &0 <= sum Cs (\v:A->real. v x)`
  MP_TAC THENL [ASM_SIMP_TAC[SUM_POS_LE]; ALL_TAC] THEN
  ABBREV_TAC `sR = sum R (\v:A->real. v x)` THEN
  ABBREV_TAC `sC = sum Cs (\v:A->real. v x)` THEN
  ABBREV_TAC `p = product R (\v:A->real. &1 + t * v x)` THEN
  ABBREV_TAC `q = product Cs (\v:A->real. &1 + t * v x)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (t:real) * (sR:real) /\ &0
      <= t * (sC:real)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:real) <= q pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&1 + (t:real) * (sR:real)) * (&1 + t * (sC:real))`
      THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_TPOW_NORM = prove
 (`!(R:(A->real)->bool) Cs (x:A) t.
      FINITE R /\ FINITE Cs /\ (!v. v IN R ==> &0 <= v x) /\
      (!v. v IN Cs ==> &0 <= v x) /\ &0 <= t
      ==> t pow (CARD R + 2 * CARD Cs) *
          (product R (\v. v x) * product Cs (\v. v x pow 2)) <=
          product R (\v. &1 + t * v x) * product Cs (\v. &1 + t * v x) pow 2`,
  REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[PRODUCT_POW]
    THEN
  SUBGOAL_THEN
   `t pow (CARD(R:(A->real)->bool) + 2 * CARD(Cs:(A->real)->bool)) *
    (product R (\v. v x) * product Cs (\v. v x) pow 2) =
    product R (\v. t * v x) * product Cs (\v. t * v x) pow 2`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[PRODUCT_MUL; PRODUCT_CONST] THEN
    ASM_SMT_TAC[REAL_POW_ADD; REAL_POW_POW];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_MUL2; PRODUCT_POS_LE; REAL_LE_MUL; PRODUCT_LE;
    REAL_POW_LE; REAL_POW_LE2]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_NORM_LE = prove
 (`!(R:(A->real)->bool) Cs (x:A) t0 t.
      FINITE R /\ FINITE Cs /\ (!v. v IN R ==> &0 <= v x) /\
      (!v. v IN Cs ==> &0 <= v x) /\ &0 < t0 /\ t0 <= t
      ==> max (&1) (product R (\v. v x) * product Cs (\v. v x pow 2)) <=
          max (&1) (inv(t0 pow (CARD R + 2 * CARD Cs))) *
          (product R (\v. &1 + t * v x) *
           product Cs (\v. &1 + t * v x) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (t:real)` ASSUME_TAC
      THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL
    MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_TPOW_NORM) THEN
  MP_TAC(SPEC_ALL MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_P_LOWER)
    THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= sum R (\v:A->real. v x) + sum Cs (\v. v x)` MP_TAC THENL
   [ASM_SIMP_TAC[SUM_POS_LE; REAL_LE_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= product R (\v:A->real. v x) * product Cs (\v. v x pow 2)`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; PRODUCT_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(t0:real) pow (CARD(R:(A->real)->bool) + 2 * CARD(Cs:(A->real)->bool)) <=
    (t:real) pow (CARD R + 2 * CARD Cs) /\
    &0 < t0 pow (CARD R + 2 * CARD Cs)`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE2; REAL_LT_IMP_LE; REAL_POW_LT]; ALL_TAC] THEN
  ABBREV_TAC `d = CARD(R:(A->real)->bool) + 2 * CARD(Cs:(A->real)->bool)` THEN
  ABBREV_TAC `nx = product R (\v:A->real. v x) *
      product Cs (\v. v x pow 2)` THEN
  ABBREV_TAC `p = product R (\v:A->real. &1 + t * v x) *
                  product Cs (\v. &1 + t * v x) pow 2` THEN
  ABBREV_TAC `sx = sum R (\v:A->real. v x) + sum Cs (\v. v x)` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= (p:real)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&1 + (t:real) * (sx:real)` THEN
    ASM_SIMP_TAC[REAL_LE_ADDR; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `nx <= inv(t0 pow d) * p` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN ASM_SIMP_TAC[GSYM real_div;
      REAL_LE_RDIV_EQ] THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MAX_LE] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `(&1:real) = &1 * &1`] THEN
    ASM_SIMP_TAC[REAL_LE_MUL2; REAL_LE_MAX; REAL_LE_REFL; REAL_POS];
    ASM_SMT_TAC[REAL_LE_TRANS; REAL_LE_RMUL]]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_PLACES_BASIC = prove
 (`!k:A ring.
      number_field k
      ==> FINITE(real_infinite_places k) /\
          FINITE(complex_infinite_places k) /\
          (!v x. v IN real_infinite_places k ==> &0 <= v x) /\
          (!v x. v IN complex_infinite_places k ==> &0 <= v x) /\
          (!v x. v IN infinite_places k
                 ==> v x <= sum (real_infinite_places k) (\v. v x) +
                            sum (complex_infinite_places k) (\v. v x))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    FINITE_INFINITE_PLACES_REAL_COMPLEX) THEN
  SUBGOAL_THEN `!v (x:A). v IN infinite_places k ==> &0 <= v x` ASSUME_TAC
  THENL [REWRITE_TAC[RIGHT_FORALL_IMP_THM; infinite_places; FORALL_IN_IMAGE;
                      NORM_POS_LE];
         ALL_TAC] THEN
  ASM_SMT_TAC[SUM_MEMBER_LE; SUM_POS_LE; complex_infinite_places;
    REAL_COMPLEX_INFINITE_PLACES_SUBSET]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_P_MONO = prove
 (`!(R:(A->real)->bool) Cs (x:A) t0 t.
      FINITE R /\ FINITE Cs /\ (!v. v IN R ==> &0 <= v x) /\
      (!v. v IN Cs ==> &0 <= v x) /\ &0 <= t0 /\ t0 <= t
      ==> product R (\v. &1 + t0 * v x) * product Cs (\v. &1 + t0 * v x) pow 2
          <= product R (\v. &1 + t * v x) *
             product Cs (\v. &1 + t * v x) pow 2`,
  ASM_SMT_TAC[REAL_LE_MUL2; PRODUCT_POS_LE; REAL_LE_MUL;
    PRODUCT_LE; REAL_LE_LADD; REAL_POW_LE; REAL_POW_LE2]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_POINT_ALG = prove
 (`!D t0 t p0 p S n (u:num->real).
      &0 < D /\ &0 < t0 /\ t0 <= t /\ &1 <= D * S /\ &0 <= S /\
      &1 + t * S <= p /\ &1 + t0 * S <= p0 /\ p0 <= p /\
      (!i. i < n ==> &0 <= u i /\ u i <= D * S)
      ==> inv p <= D * inv t /\
          inv(p pow (2 * n)) <=
          product {i | i < n} (\i. inv((&1 + t0 / D * u i) pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (t:real) /\ &0 <= (t0:real) * (S:real) /\ &0
      <= t * S` STRIP_ASSUME_TAC
  THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv D <= S` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LCANCEL_IMP; REAL_MUL_RINV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i < n ==> &0 <= t0 / D * u i` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_DIV];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `inv((t:real) * inv (D:real))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_INV];
        TRANS_TAC REAL_LE_TRANS `(t:real) * (S:real)` THEN
        ASM_SMT_TAC[REAL_LE_LMUL]];
      REWRITE_TAC[REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PRODUCT_INV; PRODUCT_POW; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT; PRODUCT_POS_LT; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN REWRITE_TAC[GSYM REAL_POW_POW] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
   [ASM_SMT_TAC[PRODUCT_POS_LE; FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `product {i:num | i < n} (\i. p0)`
      THEN CONJ_TAC THENL
   [MATCH_MP_TAC PRODUCT_LE THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= (x:real) ==> &0 <= &1 + x`) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&1 + (t0:real) * (S:real)`
        THEN ASM_REWRITE_TAC[REAL_LE_LADD;
          REAL_ARITH `(t0:real) / (D:real) * (u:real) = t0 * (u / D)`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_LDIV_EQ];
    SIMP_TAC[PRODUCT_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_POINT = prove
 (`!(k:A ring) J n D (c:A->num->int) x t0 t.
      number_field k /\ &0 < D /\
      (!x M i. x IN J /\ (!v. v IN infinite_places k ==> v x <= M) /\ i < n
               ==> abs(real_of_int(c x i)) <= D * M) /\
      (!x. x IN J /\ ~(x = ring_0 k) ==> ?i. i < n /\ ~(c x i = &0)) /\
      x IN J /\ ~(x = ring_0 k) /\ &0 < t0 /\ t0 <= t
      ==> inv(product (real_infinite_places k) (\v. &1 + t * v x) *
              product (complex_infinite_places k) (\v. &1 + t * v x) pow 2)
          <= D * inv t /\
          inv((product (real_infinite_places k) (\v. &1 + t * v x) *
               product (complex_infinite_places k) (\v. &1 + t * v x) pow 2)
              pow (2 * n))
          <= product {i | i < n}
               (\i. inv((&1 + t0 / D * abs(real_of_int(c x i))) pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
    MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_PLACES_BASIC) THEN
  ABBREV_TAC `S = sum (real_infinite_places k) (\v:A->real. v x) +
                  sum (complex_infinite_places k) (\v. v x)` THEN
  SUBGOAL_THEN `&1 <= (D:real) * (S:real)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (S:real)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`real_infinite_places(k:A ring)`;
                 `complex_infinite_places(k:A ring)`; `x:A`; `t0:real`;
                 `t:real`]
                   MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_P_MONO)
                   THEN
  MP_TAC(ISPECL [`real_infinite_places(k:A ring)`;
                 `complex_infinite_places(k:A ring)`; `x:A`; `t:real`]
         MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_P_LOWER) THEN
  MP_TAC(ISPECL [`real_infinite_places(k:A ring)`;
                 `complex_infinite_places(k:A ring)`; `x:A`; `t0:real`]
         MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_P_LOWER) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_POINT_ALG
    THEN
  ASM_SMT_TAC[]);;

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_FINAL_ALG = prove
 (`!m c0 P D t G kk N' n N.
      &1 <= m /\ m <= c0 * P /\ &1 <= c0 /\ &1 <= P /\ &0 < t /\
      inv P <= D * inv t /\ inv(P pow (2 * n)) <= G /\ kk + N' + 2 * n <= N
      ==> m pow kk * inv(P pow N)
          <= c0 pow kk * D pow N' * inv(t pow N') * G`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num` SUBST1_TAC o
    GEN_REWRITE_RULE I [LE_EXISTS]) THEN
  SUBGOAL_THEN `&0 < (P:real)` ASSUME_TAC
      THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `((c0:real) * (P:real)) pow kk * inv(P pow ((kk + N' + 2 * n) + e))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE2; REAL_LE_INV_EQ; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((c0:real) * (P:real)) pow kk * inv(P pow ((kk + N' + 2 * n) + e)) =
    c0 pow kk * (inv P pow N' * inv(P pow (2 * n)) * inv P pow e)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD; REAL_POW_MUL; REAL_INV_MUL;
                REAL_POW_INV] THEN
    MP_TAC(SPEC `(P:real) pow kk` REAL_MUL_RINV) THEN
    ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c0 pow kk * D pow N' * inv(t pow N') * G =
    c0 pow kk * ((D * inv t) pow N' * G * &1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; REAL_POW_INV] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_POW_LE; REAL_LE_MUL2; REAL_POW_LE2; REAL_LE_MUL;
    REAL_LE_INV_EQ; REAL_POW_1_LE; REAL_INV_LE_1]);;

(* ------------------------------------------------------------------------- *)
(* MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND.                           *)
(* For a fractional ideal J of a number field, kk, N' and t0 > 0 there is N0 *)
(* such that for N >= N0 some C bounds, for all t >= t0, the sum over x in J *)
(* minus 0 of max(1,|N x|)^kk * prod_(v real)(1 + t v x)^-N * prod_(v        *)
(* complex)(1 + t v x)^-2N by C * t^-N'. The form: the terms are >= 0, so    *)
(* summable + tsum bound = the bound for every finite partial sum; the real  *)
(* powers -N, -2N, -N' as inv of natural powers.                             *)
(* ------------------------------------------------------------------------- *)

let MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND =
  prove
   (`!(k:A ring) J kk N' t0.
        number_field k /\ fractional_ideal (ring_of_integers k,k) I J /\
        &0 < t0
        ==> ?N0. !N. N0 <= N
                 ==> ?C. !t s.
                       t0 <= t /\ FINITE s /\
                       s SUBSET {x | x IN J /\ ~(x = ring_0 k)}
                       ==> sum s
                            (\x. max (&1)
                                  (product (real_infinite_places k) (\v. v x) *
                                   product (complex_infinite_places k)
                                           (\v. v x pow 2)) pow kk *
                                 product (real_infinite_places k)
                                         (\v. inv((&1 + t * v x) pow N)) *
                                 product (complex_infinite_places k)
                                         (\v. inv((&1 + t * v x) pow (2 * N))))
                           <= C * inv(t pow N')`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP
      MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_PLACES_BASIC) THEN
    MP_TAC(SPEC_ALL
      MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_COORDS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `D:real`
      (X_CHOOSE_THEN `c:A->num->int` STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC `kk + N' + 2 * n` THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    EXISTS_TAC
     `max (&1) (inv(t0 pow (CARD(real_infinite_places(k:A ring)) +
                            2 * CARD(complex_infinite_places k)))) pow kk *
      D pow N' * (&2 * (&1 + inv(t0 / D))) pow n` THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < (t:real)` ASSUME_TAC
        THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum s (\x:A. max (&1) (inv(t0 pow (CARD(real_infinite_places(k:A ring)) +
                                2 * CARD(complex_infinite_places k)))) pow kk *
                   D pow N' * inv(t pow N') *
                   product {i:num | i < n}
                    (\i. inv((&1 + t0 / D *
                              abs(real_of_int((c:A->num->int) x i)))
                                  pow 2)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:A` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:A) IN J /\ ~(x = ring_0 k)` STRIP_ASSUME_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(SPEC_ALL
        MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_POINT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `&1 <= product (real_infinite_places k) (\v. &1 + t * (v:A->real) x) *
              product (complex_infinite_places k) (\v. &1 + t * v x) pow 2`
      ASSUME_TAC THENL
       [MP_TAC(ISPECL [`real_infinite_places(k:A ring)`;
                       `complex_infinite_places(k:A ring)`; `x:A`; `t:real`]
               MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_P_LOWER)
                 THEN
        ASM_SMT_TAC[REAL_LE_MUL; SUM_POS_LE];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `product (real_infinite_places k)
                (\v. inv((&1 + t * (v:A->real) x) pow N)) *
        product (complex_infinite_places k)
                (\v. inv((&1 + t * v x) pow (2 * N))) =
        inv((product (real_infinite_places k) (\v. &1 + t * v x) *
             product (complex_infinite_places k) (\v. &1 + t * v x) pow 2)
            pow N)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[PRODUCT_INV;
         PRODUCT_POW;
                     REAL_POW_MUL;
                     REAL_POW_POW; REAL_INV_MUL];
        ALL_TAC] THEN
      ASM_SIMP_TAC[MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_FINAL_ALG;
        REAL_LE_MAX; REAL_LE_REFL; MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_NORM_LE];
      ALL_TAC] THEN
    MP_TAC(ISPECL
           [`n:num`; `(t0:real) / (D:real)`; `s:A->bool`; `c:A->num->int`]
           MIXED_SPACE_FRACTIONAL_IDEAL_WEIGHT_TSUM_BOUND_IAM_WT_PRODUCT_SUM_BOUND)
             THEN
    ASM_SIMP_TAC[REAL_LT_DIV] THEN ANTS_TAC THENL
     [ASM_SMT_TAC[];
      DISCH_TAC] THEN
    REWRITE_TAC[SUM_LMUL] THEN
    MATCH_MP_TAC(REAL_ARITH `(a:real) * (b:real) * (c:real) * (x:real)
                 <= a * b * c * (y:real)
                             ==> a * b * c * x <= (a * b * y) * c`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE; REAL_LE_INV_EQ]);;

let INFINITE_ADELE_MIXED_SPACE_HOMEOMORPHISM = prove
 (`!k:A ring.
        ring_isomorphism (infinite_adele_ring k,mixed_space_ring k)
                         (mixed_space_map k) /\
        homeomorphic_map (infinite_adele_topology k,mixed_space_topology k)
                         (mixed_space_map k)`,
  GEN_TAC THEN
  X_CHOOSE_THEN `G:mixed_space_point->(A->complex)->complex`
    STRIP_ASSUME_TAC (SPEC `k:A ring` MIXED_SPACE_MAP_INVERSE) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISM; RING_HOMOMORPHISM_MIXED_SPACE_MAP;
     ring_homomorphism; IN_IMAGE];
    ASM_SMT_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps;
      CONTINUOUS_MAP_MIXED_SPACE_MAP; TOPSPACE_INFINITE_ADELE_MIXED_SPACE]]);;

(* ------------------------------------------------------------------------- *)
(* Infinite adeles, pointwise.                                               *)
(* ------------------------------------------------------------------------- *)

let INFINITE_ADELE_CNJ = prove
 (`!(k:A ring) z (s:A->complex).
     z IN ring_carrier(infinite_adele_ring k) /\ s IN complex_embeddings k
     ==> z(RESTRICTION (ring_carrier k) (cnj o s)) = cnj(z s)`,
  REWRITE_TAC[INFINITE_ADELE_RING; IN_ELIM_THM] THEN MESON_TAC[]);;

let INFINITE_ADELE_EXTENSIONAL = prove
 (`!(k:A ring) z.
     z IN ring_carrier(infinite_adele_ring k)
     ==> z IN EXTENSIONAL(complex_embeddings k)`,
  ASM_SIMP_TAC[INFINITE_ADELE_RING; IN_ELIM_THM; cartesian_product; IN]);;
