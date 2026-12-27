(* ========================================================================= *)
(* NORM, DETERMINANT, DISCRIMINANT AND THE UNIT CRITERION IN A FREE ALGEBRA  *)
(* WITH A BASIS INDEXED BY A FINITE SET, in particular in A tensor O_K with  *)
(* an integral basis indexed by the complex embeddings of K.                 *)
(*                                                                           *)
(* Definitions.                                                              *)
(*   beal_tensor_norm_basis (a,r) h s w    w:X->B is a basis of the          *)
(*       a-algebra r (structure map h:A->B) indexed by the finite set        *)
(*       s:X->bool. For s = {i | i < n} it is free_basis (a,r) h n w of      *)
(*       Library/ring_det.ml (BEAL_TENSOR_NORM_BASIS_NUM).                   *)
(*   beal_tensor_norm_coord (a,r) h s w x  the coordinates of x, a function  *)
(*       X->A that is ring_0 a outside s.                                    *)
(*   beal_tensor_norm_split (a,r) h t sg s w pt    the points pt i (i IN s)  *)
(*       of r over sg : a -> t split r: the pt i are ring homomorphisms      *)
(*       r -> t with pt i o h = sg, w is a basis indexed by the index set of *)
(*       the points, and the determinant of the matrix pt i (w j) is a unit  *)
(*       of t.                                                               *)
(* Statements.                                                               *)
(*   BEAL_TENSOR_NORM_BASIS_NUM        free_basis is the case s = {i | i<n}  *)
(*   BEAL_TENSOR_NORM_BASIS_REINDEX    reindexing along a bijection          *)
(*   BEAL_TENSOR_NORM_BASIS_FREE       a set-indexed basis gives a           *)
(*                                     free_basis with CARD s elements       *)
(*   BEAL_TENSOR_NORM_COORD            the coordinates expand x              *)
(*   BEAL_TENSOR_NORM_BASIS_OVER       base change to A tensor O_K           *)
(*   BEAL_TENSOR_NORM_INTEGRAL_BASIS   O_K has a Z-basis indexed by the      *)
(*                                     complex embeddings                    *)
(*   BEAL_TENSOR_NORM_DISCR            the square of det (g (w h)) over the  *)
(*                                     embeddings is the discriminant        *)
(*   BEAL_TENSOR_NORM_SPLIT_NORM       sg (norm y) = product of the pt i y   *)
(*   BEAL_TENSOR_NORM_SPLIT_KERNEL     if all pt i y = 0 then sg kills the   *)
(*                                     coordinates of y                      *)
(*   BEAL_TENSOR_NORM_DET_FACTOR       det (pt i (x j)) = det (pt i (w j)) * *)
(*                                     sg (det of the coordinates)           *)
(*   BEAL_TENSOR_NORM_REGULAR          h c is regular in r for c /= 0 in a   *)
(*                                     domain a                              *)
(*   BEAL_TENSOR_NORM_UNIT             a unit norm makes a unit              *)
(*   BEAL_TENSOR_NORM_DET_CONGRUENT_ROWS   two rows congruent modulo an      *)
(*                                     ideal: the determinant is in the      *)
(*                                     ideal                                 *)
(*   BEAL_TENSOR_NORM_DET_TRIANGULAR   the determinant of a matrix that is   *)
(*                                     triangular for a strict linear order  *)
(*                                     on the index set                      *)
(*                                     (RING_DET_LOWERTRIANGULAR: the order  *)
(*                                     of the natural numbers)               *)
(* Lemmas of the proofs.                                                     *)
(*   BEAL_TENSOR_NORM_BASIS_TYPING     FINITE s and w i IN ring_carrier r    *)
(*   BEAL_TENSOR_NORM_BASIS_CONG       a basis depends on the family only    *)
(*                                     through its values on the index set   *)
(*   BEAL_TENSOR_NORM_BASIS_REINDEX_REV   the converse of _BASIS_REINDEX     *)
(*   BEAL_TENSOR_NORM_OVER_FREE        base change of a free_basis, from the *)
(*                                     coordinate functionals of A tensor    *)
(*                                     O_K for a GIVEN free basis of O_K     *)
(*                                     (BEAL_TENSOR_NORM_OVER_COORD of       *)
(*                                     Beal/beal_jets_over.ml)               *)
(*   BEAL_TENSOR_NORM_POINT_EXPAND     a homomorphism q with q o h = sg on   *)
(*                                     an expansion: q (sum h (c j) * w j) = *)
(*                                     sum q (w j) * sg (c j)                *)
(*   BEAL_TENSOR_NORM_NORM_BASIS       algebra_norm is the determinant of    *)
(*                                     the matrix of multiplication in a     *)
(*                                     basis indexed by a finite set         *)
(*   BEAL_TENSOR_NORM_DET_UNIT_KERNEL  a square system with unit determinant *)
(*                                     has only the zero solution            *)
(*   BEAL_TENSOR_NORM_PERMUTES_ORDER   a permutation of a finite strictly    *)
(*                                     linearly ordered set that moves no    *)
(*                                     element up is the identity            *)
(* Encoding. Rings are a:A ring, r:B ring, t:C ring of any types; the index  *)
(* set is s:X->bool; matrices are functions X->X->C with ring_det            *)
(* (Library/ring_det.ml, defined for every index set); the norm is           *)
(* algebra_norm (a,r) h of the same file; units are those of ring_unit. The  *)
(* strict linear order of BEAL_TENSOR_NORM_DET_TRIANGULAR is written out     *)
(* (the three conditions of beal_jets_linear_order of                        *)
(* Beal/beal_jets_prism.ml, which this file does not load).                  *)
(* Inputs: Beal/beal_jets_over.ml (beal_jets_over, beal_jets_over_l,         *)
(* beal_jets_over_r: A tensor O_K; BEAL_TENSOR_NORM_OVER_COORD: its          *)
(* coordinate functionals for a given free basis); Library/ring_det.ml,      *)
(* ANT/discriminant.ml, ANT/complex_embeddings.ml, ANT/infinite_places.ml.   *)
(* Used in Beal/beal_jets_prism_tensor.ml and                                *)
(* (BEAL_TENSOR_NORM_DET_TRIANGULAR) in                                      *)
(* Beal/beal_jets_prism_construction.ml.                                     *)
(* Proofs. BEAL_TENSOR_NORM_BASIS_REINDEX, _BASIS_FREE, _COORD: unfolding    *)
(* and RING_SUM_IMAGE; _BASIS_OVER: the coordinate functionals of            *)
(* Beal/beal_jets_over.ml for a given free basis                             *)
(* (BEAL_TENSOR_NORM_OVER_COORD), through an enumeration of the index set,   *)
(* with NO hypothesis on k; _INTEGRAL_BASIS: RING_OF_INTEGERS_FREE,          *)
(* COMPLEX_EMBEDDINGS_HAS_SIZE and _BASIS_REINDEX; _DISCR:                   *)
(* NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS and RING_DET_REINDEX; _SPLIT_NORM:   *)
(* _NORM_BASIS (ALGEBRA_NORM_FREE_BASIS reindexed), the identity             *)
(* diag(pt i y) P = P sg(M_y) for P = (pt i (w j)), RING_DET_MUL,            *)
(* RING_DET_HOMOMORPHISM, RING_DET_DIAGONAL and cancellation of the unit     *)
(* det P; _SPLIT_KERNEL: RING_DET_CRAMER (through _DET_UNIT_KERNEL);         *)
(* _DET_FACTOR: RING_DET_MUL, RING_DET_HOMOMORPHISM; _UNIT:                  *)
(* ALGEBRA_NORM_UNIT; _DET_CONGRUENT_ROWS: RING_DET_CONGRUENCE against the   *)
(* matrix with row i1 replaced by row i2 and RING_DET_IDENTICAL_ROWS;        *)
(* _DET_TRIANGULAR: the proof of RING_DET_LOWERTRIANGULAR with               *)
(* _PERMUTES_ORDER (induction on the number of elements below) in place of   *)
(* PERMUTES_NUMSET_LE.                                                       *)
(* Arithmetic priority: num (the file has no real number; every              *)
(* natural-number binder is annotated all the same).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_jets_over.ml";;
prioritize_real();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Bases indexed by a finite set, coordinates, splittings.                   *)
(* ------------------------------------------------------------------------- *)

(* A basis of the a-algebra r indexed by the finite set s *)
let beal_tensor_norm_basis = new_definition
 `beal_tensor_norm_basis (a:A ring,r:B ring) (h:A->B) (s:X->bool)
                         (w:X->B) <=>
    FINITE s /\
    (!i. i IN s ==> w i IN ring_carrier r) /\
    (!x. x IN ring_carrier r
         ==> ?c. (!i. i IN s ==> c i IN ring_carrier a) /\
                 x = ring_sum r s (\i. ring_mul r (h (c i)) (w i))) /\
    (!c. (!i. i IN s ==> c i IN ring_carrier a) /\
         ring_sum r s (\i. ring_mul r (h (c i)) (w i)) = ring_0 r
         ==> !i. i IN s ==> c i = ring_0 a)`;;

(* The coordinates of x in the basis w (ring_0 a outside s) *)
let beal_tensor_norm_coord = new_definition
 `beal_tensor_norm_coord (a:A ring,r:B ring) (h:A->B) (s:X->bool)
                         (w:X->B) (x:B) =
    @c. (!i. i IN s ==> c i IN ring_carrier a) /\
        (!i. ~(i IN s) ==> c i = ring_0 a) /\
        ring_sum r s (\i. ring_mul r (h (c i)) (w i)) = x`;;

(* The points pt i (ring homomorphisms r -> t above sg) split r: the         *)
(* determinant of the matrix pt i (w j) is a unit of t                       *)
let beal_tensor_norm_split = new_definition
 `beal_tensor_norm_split (a:A ring,r:B ring) (h:A->B) (t:C ring) (sg:A->C)
                         (s:X->bool) (w:X->B) (pt:X->B->C) <=>
    ring_homomorphism (a,r) h /\
    ring_homomorphism (a,t) sg /\
    beal_tensor_norm_basis (a,r) h s w /\
    (!i. i IN s ==> ring_homomorphism (r,t) (pt i)) /\
    (!i c. i IN s /\ c IN ring_carrier a ==> pt i (h c) = sg c) /\
    ring_unit t (ring_det t s (\i j. pt i (w j)))`;;

(* ------------------------------------------------------------------------- *)
(* Bases.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* A free basis of Library/ring_det.ml is a basis indexed by {i | i < n} *)
let BEAL_TENSOR_NORM_BASIS_NUM = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (n:num) (w:num->B).
        free_basis (a,r) h n w <=>
        beal_tensor_norm_basis (a,r) h {i | i < n} w`,
  REWRITE_TAC[free_basis; beal_tensor_norm_basis; IN_ELIM_THM;
              FINITE_NUMSEG_LT]);;

(* The typing part of a basis *)
let BEAL_TENSOR_NORM_BASIS_TYPING = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (s:X->bool) (w:X->B).
        beal_tensor_norm_basis (a,r) h s w
        ==> FINITE s /\ (!i. i IN s ==> w i IN ring_carrier r)`,
  SIMP_TAC[beal_tensor_norm_basis]);;

let BEAL_TENSOR_NORM_BASIS_REINDEX = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (s:X->bool) (t:Y->bool) (idx:X->Y)
    (w:Y->B).
        BIJ idx s t /\ beal_tensor_norm_basis (a,r) h t w
        ==> beal_tensor_norm_basis (a,r) h s (\i. w (idx i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `t = IMAGE (idx:X->Y) s` SUBST_ALL_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:Y->A. ring_sum r (IMAGE (idx:X->Y) s)
                (\i. ring_mul r ((h:A->B) (c i)) (w i)) =
             ring_sum r s (\i. ring_mul r (h (c (idx i))) (w (idx i)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_SUM_IMAGE; o_DEF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_tensor_norm_basis; FORALL_IN_IMAGE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "span") (LABEL_TAC "indep")))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FINITE_IMAGE_INJ_EQ];
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN
    REMOVE_THEN "span" (MP_TAC o SPEC `x:B`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:Y->A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:X. (c:Y->A) (idx i)` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `c:X->A` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`idx:X->Y`; `s:X->bool`] INJECTIVE_ON_LEFT_INVERSE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `gg:Y->X`) THEN
    REMOVE_THEN "indep" (MP_TAC o SPEC `\j:Y. (c:X->A) (gg j)`) THEN
    ASM_SMT_TAC[RING_SUM_EQ]]);;

(* A basis indexed by a finite set gives a free basis of Library/ring_det.ml *)
(* (so that ALGEBRA_NORM_FREE_BASIS, ALGEBRA_NORM_UNIT, ... apply)           *)
let BEAL_TENSOR_NORM_BASIS_FREE = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (s:X->bool) (w:X->B).
        beal_tensor_norm_basis (a,r) h s w
        ==> ?(e:num->X).
                BIJ e {i | i < CARD s} s /\
                free_basis (a,r) h (CARD s) (\i. w (e i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE(s:X->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_tensor_norm_basis]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:X->bool`; `CARD(s:X->bool)`] HAS_SIZE_INDEX) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN MATCH_MP_TAC MONO_EXISTS THEN
  ASM_SMT_TAC[BIJ; INJ; SURJ; BEAL_TENSOR_NORM_BASIS_NUM;
    BEAL_TENSOR_NORM_BASIS_REINDEX]);;

(* The coordinates expand x; their typing *)
let BEAL_TENSOR_NORM_COORD = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (s:X->bool) (w:X->B) (x:B).
        beal_tensor_norm_basis (a,r) h s w /\ x IN ring_carrier r
        ==> (!i. i IN s
                 ==> beal_tensor_norm_coord (a,r) h s w x i IN
                     ring_carrier a) /\
            (!i. ~(i IN s)
                 ==> beal_tensor_norm_coord (a,r) h s w x i = ring_0 a) /\
            ring_sum r s
              (\i. ring_mul r (h (beal_tensor_norm_coord (a,r) h s w x i))
                              (w i)) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_tensor_norm_basis] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o SPEC `x:B` o el 2 o CONJUNCTS) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:X->A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[beal_tensor_norm_coord] THEN CONV_TAC SELECT_CONV THEN
  EXISTS_TAC `\i:X. if i IN s then (c:X->A) i else ring_0 a` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC RING_SUM_EQ THEN SIMP_TAC[]);;

(* A basis depends on the family only through its values on the index set *)
let BEAL_TENSOR_NORM_BASIS_CONG = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (s:X->bool) (w:X->B) (w':X->B).
        (!i. i IN s ==> w i = w' i)
        ==> (beal_tensor_norm_basis (a,r) h s w <=>
             beal_tensor_norm_basis (a,r) h s w')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_tensor_norm_basis] THEN
  SUBGOAL_THEN
   `!c:X->A. ring_sum r s (\i. ring_mul r ((h:A->B) (c i)) (w i)) =
             ring_sum r s (\i. ring_mul r (h (c i)) ((w':X->B) i))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[]]);;

(* The converse of BEAL_TENSOR_NORM_BASIS_REINDEX *)
let BEAL_TENSOR_NORM_BASIS_REINDEX_REV = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (s:X->bool) (t:Y->bool) (idx:X->Y)
    (w:Y->B).
        BIJ idx s t /\ beal_tensor_norm_basis (a,r) h s (\i. w (idx i))
        ==> beal_tensor_norm_basis (a,r) h t w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`idx:X->Y`; `s:X->bool`; `t:Y->bool`]
    BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x y. x IN s /\ y IN s /\ (idx:X->Y) x = idx y ==> x = y`
   (fun th -> REWRITE_TAC[])
  THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:Y->X` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`a:A ring`; `r:B ring`; `h:A->B`; `t:Y->bool`; `s:X->bool`; `gg:Y->X`;
    `\i:X. (w:Y->B) (idx i)`] BEAL_TENSOR_NORM_BASIS_REINDEX) THEN
  ASM_REWRITE_TAC[BIJ; INJ; SURJ] THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC BEAL_TENSOR_NORM_BASIS_CONG THEN
  ASM_SIMP_TAC[]);;

(* Base change of a free basis of the ring of integers (from the coordinate  *)
(* functionals of Beal/beal_jets_over.ml for a given basis,                  *)
(* BEAL_TENSOR_NORM_OVER_COORD)                                              *)
let BEAL_TENSOR_NORM_OVER_FREE = prove
 (`!(k:K ring) (a:A ring) (d:num) (w:num->K).
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) d w
        ==> free_basis (a,beal_jets_over k a) (beal_jets_over_l k a) d
                       (\i. beal_jets_over_r k a (w i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `a:A ring` o
    MATCH_MP BEAL_TENSOR_NORM_OVER_COORD) THEN
  DISCH_THEN(X_CHOOSE_THEN `P:num->((A#K->int)->bool)->A`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!i y. y IN ring_carrier (beal_jets_over (k:K ring) (a:A ring))
          ==> (P:num->((A#K->int)->bool)->A) i y IN ring_carrier a`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[GROUP_HOMOMORPHISM; RING_ADDITIVE_GROUP;
                                SUBSET; FORALL_IN_IMAGE]) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[free_basis] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_JETS_OVER_R_IN_CARRIER; FREE_BASIS_IN_CARRIER];
    X_GEN_TAC `y:(A#K->int)->bool` THEN DISCH_TAC THEN
    EXISTS_TAC `\i:num. (P:num->((A#K->int)->bool)->A) i y` THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[group_homomorphism; RING_ADDITIVE_GROUP]]);;

(* Base change: a Z-basis of O_K gives a basis of A tensor O_K over A (the   *)
(* ring beal_jets_over k a of Beal/beal_jets_over.ml)                        *)
let BEAL_TENSOR_NORM_BASIS_OVER = prove
 (`!(k:K ring) (a:A ring) (s:X->bool) (w:X->K).
        beal_tensor_norm_basis (integer_ring,ring_of_integers k)
                               (ring_of_int k) s w
        ==> beal_tensor_norm_basis (a,beal_jets_over k a)
              (beal_jets_over_l k a) s (\i. beal_jets_over_r k a (w i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:num->X` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_TENSOR_NORM_BASIS_FREE) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:A ring` o
    MATCH_MP BEAL_TENSOR_NORM_OVER_FREE) THEN
  REWRITE_TAC[BEAL_TENSOR_NORM_BASIS_NUM] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`a:A ring`; `beal_jets_over (k:K ring) (a:A ring)`;
    `beal_jets_over_l (k:K ring) (a:A ring)`; `{i:num | i < CARD(s:X->bool)}`;
    `s:X->bool`; `e:num->X`;
    `\i:X. beal_jets_over_r (k:K ring) (a:A ring) (w i)`]
   BEAL_TENSOR_NORM_BASIS_REINDEX_REV) THEN
  ASM_REWRITE_TAC[]);;

(* The ring of integers of a number field has a Z-basis indexed by its       *)
(* complex embeddings                                                        *)
let BEAL_TENSOR_NORM_INTEGRAL_BASIS = prove
 (`!(k:K ring).
        number_field k
        ==> ?w. beal_tensor_norm_basis (integer_ring,ring_of_integers k)
                  (ring_of_int k) (complex_embeddings k) w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `w:num->K` o MATCH_MP RING_OF_INTEGERS_FREE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  ABBREV_TAC `d = extension_degree (subfield_generated (k:K ring) {},k) I` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(MATCH_MP HAS_SIZE_INDEX th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num->K->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `BIJ (e:num->K->complex) {i | i < d} (complex_embeddings k)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BIJ; INJ; SURJ];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  REWRITE_TAC[INJ; SURJ; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:num->K->complex`; `{i:num | i < d}`;
                 `complex_embeddings (k:K ring)`]
    BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `gg:(K->complex)->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\g:K->complex. (w:num->K) (gg g)` THEN
  MATCH_MP_TAC BEAL_TENSOR_NORM_BASIS_REINDEX THEN
  EXISTS_TAC `{i:num | i < d}` THEN
  ASM_SMT_TAC[BEAL_TENSOR_NORM_BASIS_NUM; BIJ; INJ; SURJ]);;

(* The discriminant through the embeddings, for a basis indexed by them *)
let BEAL_TENSOR_NORM_DISCR = prove
 (`!(k:K ring) (w:(K->complex)->K).
        number_field k /\
        beal_tensor_norm_basis (integer_ring,ring_of_integers k)
                               (ring_of_int k) (complex_embeddings k) w
        ==> ring_det complex_ring (complex_embeddings k) (\g h. g (w h))
            pow 2 =
            Cx(real_of_int(number_field_discriminant k))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:num->K->complex` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_TENSOR_NORM_BASIS_FREE) THEN
  ABBREV_TAC `n = CARD(complex_embeddings (k:K ring))` THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  REWRITE_TAC[INJ; SURJ; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `complex_embeddings (k:K ring) = IMAGE (e:num->K->complex) {i | i < n}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_DET_REINDEX; FINITE_NUMSEG_LT; NUMBER_FIELD_DISCRIMINANT_EMBEDDINGS]);;

(* ------------------------------------------------------------------------- *)
(* Splittings: norm, kernel, determinants.                                   *)
(* ------------------------------------------------------------------------- *)

(* A homomorphism q : r -> t with q o h = sg on an expansion in the family w *)
let BEAL_TENSOR_NORM_POINT_EXPAND = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (t:C ring) (sg:A->C) (s:X->bool)
    (w:X->B) (q:B->C) (c:X->A).
        ring_homomorphism (a,r) h /\ ring_homomorphism (r,t) q /\
        FINITE s /\
        (!i. i IN s ==> w i IN ring_carrier r) /\
        (!x. x IN ring_carrier a ==> q (h x) = sg x) /\
        (!i. i IN s ==> c i IN ring_carrier a)
        ==> q (ring_sum r s (\j. ring_mul r (h (c j)) (w j))) =
            ring_sum t s (\j. ring_mul t (q (w j)) (sg (c j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:B ring`; `t:C ring`; `q:B->C`]
   (INST_TYPE [`:X`,`:K`] RING_HOMOMORPHISM_SUM)) THEN
  ASM_SMT_TAC[RING_MUL; o_DEF; RING_SUM_EQ; RING_HOMOMORPHISM_MUL; RING_MUL_SYM;
    RING_HOMOMORPHISM_IN_CARRIER]);;

(* The norm is the determinant of the matrix of multiplication in a basis    *)
(* indexed by a finite set                                                   *)
let BEAL_TENSOR_NORM_NORM_BASIS = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (s:X->bool) (w:X->B) (y:B).
        ring_homomorphism (a,r) h /\
        beal_tensor_norm_basis (a,r) h s w /\
        y IN ring_carrier r
        ==> algebra_norm (a,r) h y =
            ring_det a s
              (\i j. beal_tensor_norm_coord (a,r) h s w
                       (ring_mul r y (w j)) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:num->X` STRIP_ASSUME_TAC o
    MATCH_MP BEAL_TENSOR_NORM_BASIS_FREE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_TENSOR_NORM_BASIS_TYPING) THEN
  ABBREV_TAC `n = CARD(s:X->bool)` THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [BIJ]) THEN
  REWRITE_TAC[INJ; SURJ; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (e:num->X) {i | i < n} = s` ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ALGEBRA_NORM_FREE_BASIS] THEN
  MP_TAC(ISPECL
   [`a:A ring`; `e:num->X`; `{i:num | i < n}`;
    `\(i:X) (j:X). beal_tensor_norm_coord (a,r) (h:A->B) s w
                     (ring_mul r y (w j)) i`]
   RING_DET_REINDEX) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RING_DET_EQ THEN
  REWRITE_TAC[IN_ELIM_THM; mul_matrix] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `z:B = ring_mul r y ((w:X->B) (e (j:num)))` THEN
  SUBGOAL_THEN `(z:B) IN ring_carrier r` ASSUME_TAC THENL
   [EXPAND_TAC "z" THEN ASM_SIMP_TAC[RING_MUL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:A ring`; `r:B ring`; `h:A->B`; `s:X->bool`; `w:X->B`;
                 `z:B`] BEAL_TENSOR_NORM_COORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c = beal_tensor_norm_coord (a,r) (h:A->B) (s:X->bool) w z` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`h:A->B`; `a:A ring`; `r:B ring`; `n:num`; `\i:num. (w:X->B) (e i)`;
    `z:B`; `\i:num. (c:X->A) (e i)`] BASIS_COORDINATES_UNIQUE) THEN
  ASM_SMT_TAC[RING_SUM_IMAGE; o_DEF]);;

let BEAL_TENSOR_NORM_SPLIT_NORM = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (t:C ring) (sg:A->C) (s:X->bool)
    (w:X->B) (pt:X->B->C) (y:B).
        beal_tensor_norm_split (a,r) h t sg s w pt /\ y IN ring_carrier r
        ==> sg (algebra_norm (a,r) h y) = ring_product t s (\i. pt i y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_tensor_norm_split] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_TENSOR_NORM_BASIS_TYPING) THEN
  ASM_SIMP_TAC[BEAL_TENSOR_NORM_NORM_BASIS] THEN
  ABBREV_TAC
   `cm = \(i:X) (j:X). beal_tensor_norm_coord (a,r) (h:A->B) s w
                         (ring_mul r y (w j)) i` THEN
  SUBGOAL_THEN
   `(!l j:X. l IN s /\ j IN s ==> (cm:X->X->A) l j IN ring_carrier a) /\
    (!j:X. j IN s
           ==> ring_sum r s (\l. ring_mul r ((h:A->B) (cm l j)) (w l)) =
               ring_mul r y (w j))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cm" THEN ASM_SIMP_TAC[BEAL_TENSOR_NORM_COORD; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier a ==> (sg:A->C) c IN ring_carrier t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i (z:B). i IN s /\ z IN ring_carrier r
              ==> (pt:X->B->C) i z IN ring_carrier t`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:A ring`; `t:C ring`; `sg:A->C`; `s:X->bool`; `cm:X->X->A`]
   (INST_TYPE [`:X`,`:A`; `:A`,`:B`; `:C`,`:C`] RING_DET_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC RING_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`t:C ring`; `ring_det t (s:X->bool) (\i j. (pt:X->B->C) i (w j))`] THEN
  ASM_SIMP_TAC[RING_DET; RING_PRODUCT; RING_UNIT_IMP_REGULAR; GSYM RING_DET_MUL] THEN
  ABBREV_TAC
   `dm = \(i:X) (j:X). if i = j then (pt:X->B->C) i y else ring_0 t` THEN
  SUBGOAL_THEN
   `(!i j:X. i IN s /\ j IN s ==> (dm:X->X->C) i j IN ring_carrier t) /\
    (!i j:X. i IN s /\ j IN s /\ ~(i = j) ==> (dm:X->X->C) i j = ring_0 t) /\
    (!i:X. (dm:X->X->C) i i = pt i (y:B))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "dm" THEN ASM_SMT_TAC[RING_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_product t (s:X->bool) (\i. (pt:X->B->C) i y) =
    ring_det t s (dm:X->X->C)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RING_DET_DIAGONAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`t:C ring`; `ring_det t (s:X->bool) (\i j. (pt:X->B->C) i (w j))`;
    `ring_det t (s:X->bool) (dm:X->X->C)`]
   RING_MUL_SYM) THEN
  REWRITE_TAC[RING_DET] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM RING_DET_MUL] THEN
  MATCH_MP_TAC RING_DET_EQ THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `ring_mul t ((pt:X->B->C) i y) (pt i ((w:X->B) j))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`a:A ring`; `r:B ring`; `h:A->B`; `t:C ring`; `sg:A->C`; `s:X->bool`;
      `w:X->B`; `(pt:X->B->C) i`; `\l:X. (cm:X->X->A) l j`]
     BEAL_TENSOR_NORM_POINT_EXPAND) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_MUL];
    TRANS_TAC EQ_TRANS
     `ring_sum t (s:X->bool)
        (\k. if k = i then ring_mul t ((pt:X->B->C) i y) (pt i ((w:X->B) j))
             else ring_0 t)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[RING_SUM_DELTA; RING_MUL];
      ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_LZERO]]]);;

(* A square system with unit determinant has only the zero solution *)
let BEAL_TENSOR_NORM_DET_UNIT_KERNEL = prove
 (`!(t:C ring) (s:X->bool) (m:X->X->C) (v:X->C).
        FINITE s /\
        (!i j. i IN s /\ j IN s ==> m i j IN ring_carrier t) /\
        (!j. j IN s ==> v j IN ring_carrier t) /\
        ring_unit t (ring_det t s m) /\
        (!i. i IN s ==> ring_sum t s (\j. ring_mul t (m i j) (v j)) = ring_0 t)
        ==> !j. j IN s ==> v j = ring_0 t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`t:C ring`; `s:X->bool`; `m:X->X->C`; `v:X->C`; `\i:X. ring_0 (t:C ring)`]
   RING_DET_CRAMER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `j:X`) THEN
  ASM_SIMP_TAC[RING_MUL_RZERO; RING_COFACTOR; RING_SUM_0] THEN
  ASM_SMT_TAC[RING_MUL_LCANCEL; RING_0; RING_UNIT_IMP_REGULAR; RING_MUL_RZERO;
    RING_DET]);;

(* An element at which all points vanish has coordinates in the kernel of    *)
(* sg                                                                        *)
let BEAL_TENSOR_NORM_SPLIT_KERNEL = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (t:C ring) (sg:A->C) (s:X->bool)
    (w:X->B) (pt:X->B->C) (y:B).
        beal_tensor_norm_split (a,r) h t sg s w pt /\ y IN ring_carrier r /\
        (!i. i IN s ==> pt i y = ring_0 t)
        ==> !j. j IN s
                ==> sg (beal_tensor_norm_coord (a,r) h s w y j) = ring_0 t`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_tensor_norm_split] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_TENSOR_NORM_BASIS_TYPING) THEN
  MP_TAC(ISPECL [`a:A ring`; `r:B ring`; `h:A->B`; `s:X->bool`; `w:X->B`;
                 `y:B`] BEAL_TENSOR_NORM_COORD) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = beal_tensor_norm_coord (a,r) (h:A->B) (s:X->bool) w y` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier a ==> (sg:A->C) c IN ring_carrier t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j:X. i IN s /\ j IN s ==> (pt:X->B->C) i (w j) IN ring_carrier t`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_TENSOR_NORM_DET_UNIT_KERNEL THEN
  EXISTS_TAC `\(i:X) (j:X). (pt:X->B->C) i (w j)` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `i:X` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`a:A ring`; `r:B ring`; `h:A->B`; `t:C ring`; `sg:A->C`; `s:X->bool`;
    `w:X->B`; `(pt:X->B->C) i`; `c:X->A`]
   BEAL_TENSOR_NORM_POINT_EXPAND) THEN
  ASM_SIMP_TAC[]);;

(* The matrix of the values of the points on a family x is the matrix of     *)
(* their values on the basis times the image under sg of the coordinate      *)
(* matrix of x                                                               *)
let BEAL_TENSOR_NORM_DET_FACTOR = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (t:C ring) (sg:A->C) (s:X->bool)
    (w:X->B) (pt:X->B->C) (x:X->B).
        ring_homomorphism (a,r) h /\
        ring_homomorphism (a,t) sg /\
        beal_tensor_norm_basis (a,r) h s w /\
        (!i. i IN s ==> ring_homomorphism (r,t) (pt i)) /\
        (!i c. i IN s /\ c IN ring_carrier a ==> pt i (h c) = sg c) /\
        (!j. j IN s ==> x j IN ring_carrier r)
        ==> ring_det t s (\i j. pt i (x j)) =
            ring_mul t
              (ring_det t s (\i j. pt i (w j)))
              (sg (ring_det a s
                     (\l j. beal_tensor_norm_coord (a,r) h s w (x j) l)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_TENSOR_NORM_BASIS_TYPING) THEN
  ABBREV_TAC
   `cm = \(l:X) (j:X). beal_tensor_norm_coord (a,r) (h:A->B) s w
                         ((x:X->B) j) l` THEN
  SUBGOAL_THEN
   `(!l j:X. l IN s /\ j IN s ==> (cm:X->X->A) l j IN ring_carrier a) /\
    (!j:X. j IN s
           ==> ring_sum r s (\l. ring_mul r ((h:A->B) (cm l j)) (w l)) =
               x j)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cm" THEN ASM_SIMP_TAC[BEAL_TENSOR_NORM_COORD];
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:A. c IN ring_carrier a ==> (sg:A->C) c IN ring_carrier t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j:X. i IN s /\ j IN s ==> (pt:X->B->C) i (w j) IN ring_carrier t`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:A ring`; `t:C ring`; `sg:A->C`; `s:X->bool`; `cm:X->X->A`]
   (INST_TYPE [`:X`,`:A`; `:A`,`:B`; `:C`,`:C`] RING_DET_HOMOMORPHISM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM RING_DET_MUL] THEN
  MATCH_MP_TAC RING_DET_EQ THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(x:X->B) j =
    ring_sum r s (\l:X. ring_mul r ((h:A->B) (cm l j)) (w l))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`a:A ring`; `r:B ring`; `h:A->B`; `t:C ring`; `sg:A->C`; `s:X->bool`;
    `w:X->B`; `(pt:X->B->C) i`; `\l:X. (cm:X->X->A) l j`]
   BEAL_TENSOR_NORM_POINT_EXPAND) THEN
  ASM_SIMP_TAC[]);;

(* Over a domain a, the image of a nonzero element of a is not a zero        *)
(* divisor of a free algebra                                                 *)
let BEAL_TENSOR_NORM_REGULAR = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (s:X->bool) (w:X->B) (c:A).
        ring_homomorphism (a,r) h /\
        beal_tensor_norm_basis (a,r) h s w /\
        integral_domain a /\ c IN ring_carrier a /\ ~(c = ring_0 a)
        ==> ring_regular r (h c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_TENSOR_NORM_BASIS_TYPING) THEN
  ASM_SIMP_TAC[ring_regular; ring_zerodivisor; RING_HOMOMORPHISM_IN_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`a:A ring`; `r:B ring`; `h:A->B`; `s:X->bool`; `w:X->B`;
                 `y:B`] BEAL_TENSOR_NORM_COORD) THEN
  ASM_SIMP_TAC[] THEN
  ABBREV_TAC `cy = beal_tensor_norm_coord (a,r) (h:A->B) (s:X->bool) w y` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!i:X. i IN s ==> ring_mul a (c:A) (cy i) = ring_0 a`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `\i:X. ring_mul a c ((cy:X->A) i)` o
      el 3 o CONJUNCTS o GEN_REWRITE_RULE I [beal_tensor_norm_basis]) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[RING_MUL] THEN
    TRANS_TAC EQ_TRANS
     `ring_sum r (s:X->bool)
        (\i. ring_mul r ((h:A->B) c) (ring_mul r (h (cy i)) (w i)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_EQ; RING_HOMOMORPHISM_MUL; RING_MUL_ASSOC;
        RING_HOMOMORPHISM_IN_CARRIER];
      ASM_SMT_TAC[RING_SUM_LMUL; RING_MUL; RING_HOMOMORPHISM_IN_CARRIER]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i:X. i IN s ==> (cy:X->A) i = ring_0 a` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_MUL_EQ_0];
    ALL_TAC] THEN
  UNDISCH_TAC `~(y:B = ring_0 r)` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `y:B`)) THEN
  TRANS_TAC EQ_TRANS `ring_sum r (s:X->bool) (\i. ring_0 r:B)` THEN
  ASM_SMT_TAC[RING_SUM_EQ; RING_HOMOMORPHISM_0; RING_MUL_LZERO; RING_SUM_0]);;

(* The unit criterion: an element whose norm is a unit is a unit *)
let BEAL_TENSOR_NORM_UNIT = prove
 (`!(a:A ring) (r:B ring) (h:A->B) (s:X->bool) (w:X->B) (y:B).
        ring_homomorphism (a,r) h /\
        beal_tensor_norm_basis (a,r) h s w /\
        y IN ring_carrier r /\
        ring_unit a (algebra_norm (a,r) h y)
        ==> ring_unit r y`,
  ASM_SMT_TAC[BEAL_TENSOR_NORM_BASIS_FREE; ALGEBRA_NORM_UNIT]);;

(* Two rows that are congruent modulo an ideal: the determinant lies in the  *)
(* ideal                                                                     *)
let BEAL_TENSOR_NORM_DET_CONGRUENT_ROWS = prove
 (`!(r:B ring) (J:B->bool) (s:X->bool) (m:X->X->B) (i1:X) (i2:X).
        FINITE s /\ ring_ideal r J /\
        (!i j. i IN s /\ j IN s ==> m i j IN ring_carrier r) /\
        i1 IN s /\ i2 IN s /\ ~(i1 = i2) /\
        (!j. j IN s ==> ring_sub r (m i1 j) (m i2 j) IN J)
        ==> ring_det r s m IN J`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:B ring`; `J:B->bool`; `s:X->bool`; `m:X->X->B`;
    `\(i:X) (j:X). if i = i1 then (m:X->X->B) i2 j else m i j`]
   RING_DET_CONGRUENCE) THEN
  ASM_SMT_TAC[RING_SUB_REFL; IN_RING_IDEAL_0; RING_DET_IDENTICAL_ROWS; RING_SUB_RZERO;
    RING_DET]);;

(* A permutation of a finite linearly ordered set that moves no element up   *)
(* is the identity (PERMUTES_NUMSET_LE for an abstract strict linear order)  *)
let BEAL_TENSOR_NORM_PERMUTES_ORDER = prove
 (`!(s:X->bool) (lt:X->X->bool) (p:X->X).
        FINITE s /\
        (!x. x IN s ==> ~lt x x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s /\ lt x y /\ lt y z ==> lt x z) /\
        (!x y. x IN s /\ y IN s ==> lt x y \/ x = y \/ lt y x) /\
        p permutes s /\ (!i. i IN s ==> ~lt i (p i))
        ==> p = I`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i j:X. i IN s /\ j IN s /\ lt j i
            ==> CARD {k | k IN s /\ lt k j} < CARD {k | k IN s /\ lt k i}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_PSUBSET THEN
    ASM_SIMP_TAC[FINITE_RESTRICT] THEN
    REWRITE_TAC[PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; EXISTS_TAC `j:X` THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n (i:X). i IN s /\ CARD {k | k IN s /\ lt k i} = n ==> p i = i`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[num_WF; PERMUTES_IN_IMAGE; PERMUTES_INJECTIVE];
    ALL_TAC] THEN
  ASM_SMT_TAC[FUN_EQ_THM; I_THM; permutes]);;

(* The determinant of a matrix that is triangular for a strict linear order  *)
(* lt on the finite index set is the product of the diagonal                 *)
let BEAL_TENSOR_NORM_DET_TRIANGULAR = prove
 (`!(r:B ring) (s:X->bool) (lt:X->X->bool) (m:X->X->B).
        FINITE s /\
        (!x. x IN s ==> ~lt x x) /\
        (!x y z. x IN s /\ y IN s /\ z IN s /\ lt x y /\ lt y z ==> lt x z) /\
        (!x y. x IN s /\ y IN s ==> lt x y \/ x = y \/ lt y x) /\
        (!i j. i IN s /\ j IN s ==> m i j IN ring_carrier r) /\
        (!i j. i IN s /\ j IN s /\ lt i j ==> m i j = ring_0 r)
        ==> ring_det r s m = ring_product r s (\i. m i i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ring_det] THEN
  TRANS_TAC EQ_TRANS
   `ring_sum r {p | p permutes s}
      (\p. if p = I then ring_product r s (\i. (m:X->X->B) i i)
           else ring_0 r)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `p:X->X` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_SIGN_I; I_THM] THENL
     [SIMP_TAC[RING_MUL_LID; RING_PRODUCT]; ALL_TAC] THEN
    SUBGOAL_THEN `?i:X. i IN s /\ lt i ((p:X->X) i)` STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_TENSOR_NORM_PERMUTES_ORDER];
      ALL_TAC] THEN
    ASM_SMT_TAC[RING_PRODUCT_ZERO; PERMUTES_IN_IMAGE; RING_MUL_RZERO; RING_SIGN];
    REWRITE_TAC[RING_SUM_DELTA; IN_ELIM_THM; PERMUTES_I; RING_PRODUCT]]);;

type_invention_error := false;;
