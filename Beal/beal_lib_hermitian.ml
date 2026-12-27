(* ========================================================================= *)
(* Matrices over the complex numbers: products, conjugate transposes and     *)
(* inverses of matrices that are plain functions on index sets,              *)
(* determinants, block matrices, positive definite Hermitian matrices and    *)
(* the Gram-Schmidt elimination.                                             *)
(*                                                                           *)
(* WHAT THE TREE HAS:                                                        *)
(*   Library/rmatrix.ml              matrices over a ring indexed by sets:   *)
(*                                   rmatrix_mul, rmatrix_adjoint,           *)
(*                                   rmatrix_inv, rmatrix_map,               *)
(*                                   rmatrix_reindex, rmatrix_1, ...         *)
(*   Library/ring_det.ml             ring_det with RING_DET_MUL, _TRANSP,    *)
(*                                   _HOMOMORPHISM, _CMUL, _SING, _REINDEX,  *)
(*                                   _BLOCK_TRIANGULAR,                      *)
(*                                   _WEINSTEIN_ARONSZAJN                    *)
(*   Multivariate/rmatrix_posdef.ml  rmatrix_posdef s h (Hermitian positive  *)
(*                                   definite over C on an index set), Gram  *)
(*                                   matrices, principal submatrices,        *)
(*                                   RING_DET_POSDEF                         *)
(*   Multivariate/rmatrix_qr.ml      rmatrix_triangular, RMATRIX_CHOLESKY,   *)
(*                                   RMATRIX_TRIANGULAR_INV,                 *)
(*                                   RING_DET_COMPLEX_TRIANGULAR             *)
(* So nothing has to be reduced to real matrices of twice the size, and the  *)
(* real packages ANT/linear_forms.ml (QUADRATIC_FORM_SCHUR_POSITIVE,         *)
(* REAL_DET_SCHUR_COMPLEMENT) and Beal/pbeal_x4b.ml (PBEAL_X4B_GRAM_PD,      *)
(* _KRON_PD: real symmetric forms) are not used. The matrices of the tree    *)
(* are NORMALIZED (EXTENSIONAL: RESTRICTION to the index sets) and most of   *)
(* its theorems ask for a IN rmatrix r s t; the matrices of the Beal files   *)
(* are plain functions idx->idx->R that are constrained on the index sets    *)
(* only (Beal/beal_calibration_support_matrix.ml). This file is the bridge:  *)
(* the statements below are about the tree's operations applied to PLAIN     *)
(* functions (the operations read their arguments on the index sets only     *)
(* and return normalized matrices).                                          *)
(*                                                                           *)
(* The operations, as used in Beal/beal_calibration_move_costs.ml, _b.ml:    *)
(*   A * B (A on s x t, B on t x u)  rmatrix_mul complex_ring s t u a b      *)
(*   A^H (A on s x t)                rmatrix_adjoint cnj s t a               *)
(*   A^-1 (A on s x s; 0 if det = 0) rmatrix_inv complex_ring s a            *)
(*   det A                           ring_det complex_ring s a               *)
(*   A positive definite             rmatrix_posdef s a (a normalized)       *)
(*   A invertible (over C)           ~(ring_det complex_ring s a = Cx(&0))   *)
(*   submatrices, entrywise images, scalar multiples, matrices of two blocks *)
(*   (one above the other, or side by side): lambda terms;                   *)
(*   block matrices                  beal_cal_mat_from_blocks                *)
(*                                                                           *)
(* The statements, each with the tree theorem behind it.                     *)
(* A. Plain functions under the tree's operations.                           *)
(*   BEAL_HERMITIAN_MUL_COMPONENT    the entries of a product, as a vsum.    *)
(*   BEAL_HERMITIAN_MUL_CONG, _ADJOINT_CONG, _INV_CONG                       *)
(*                                   congruence: the operations depend on    *)
(*                                   the entries on the index sets only.     *)
(*                                   They turn a plain argument into its     *)
(*                                   normalization rmatrix_reindex (\i. i)   *)
(*                                   (\j. j) s t a, to which the theorems of *)
(*                                   the tree apply.                         *)
(*   BEAL_HERMITIAN_MUL_ASSOC        the product is associative.             *)
(*   BEAL_HERMITIAN_ADJOINT_MUL      the conjugate transpose of a product.   *)
(* B. Determinants.                                                          *)
(*   BEAL_HERMITIAN_DET_MUL          the determinant of a product, any ring. *)
(*                                   Tree: RING_DET_MUL.                     *)
(*   BEAL_HERMITIAN_DET_ADJOINT      the determinant of the conjugate        *)
(*                                   transpose. Tree: RING_DET_TRANSP,       *)
(*                                   RING_DET_HOMOMORPHISM.                  *)
(*   BEAL_HERMITIAN_DET_TRIANGULAR   the determinant of a matrix that is     *)
(*                                   lower triangular for the order of an    *)
(*                                   injective rank r. Tree:                 *)
(*                                   RING_DET_COMPLEX_TRIANGULAR.            *)
(*   BEAL_HERMITIAN_DET_ONE_ADD_MUL_COMM                                     *)
(*                                   det (1 + p q) = det (1 + q p). Tree:    *)
(*                                   RING_DET_WEINSTEIN_ARONSZAJN.           *)
(*   BEAL_HERMITIAN_DET_CMUL         the determinant of a scalar multiple.   *)
(*                                   Tree: RING_DET_CMUL.                    *)
(*   (The determinant on a one-point index set is RING_DET_SING and the      *)
(*   determinant of the image under a ring homomorphism is                   *)
(*   RING_DET_HOMOMORPHISM, both of Library/ring_det.ml.)                    *)
(* C. Inverses.                                                              *)
(*   BEAL_HERMITIAN_INV_MUL          a^-1 a = 1 and a a^-1 = 1 if det a is   *)
(*                                   not 0. Tree: RMATRIX_MUL_LINV,          *)
(*                                   RMATRIX_MUL_RINV.                       *)
(*   BEAL_HERMITIAN_DET_INV          the determinant of the inverse.         *)
(* D. Block matrices on ixsum (the determinant of a block matrix with zero   *)
(*    lower left block is BEAL_CAL_MAT_FROM_BLOCKS_DET of                    *)
(*    Beal/beal_calibration_support_matrix.ml).                              *)
(*   BEAL_HERMITIAN_RING_SUM_IXSUM, _VSUM_IXSUM                              *)
(*                                   a sum over ixsum X Y is the sum of the  *)
(*                                   two sums, for ring_sum and vsum (the    *)
(*                                   sum of reals is                         *)
(*                                   TR_TENSOR_SUM_IXSUM_LEMMA).             *)
(*   BEAL_HERMITIAN_FROM_BLOCKS_DET_LOWER                                    *)
(*                                   the determinant of a block matrix with  *)
(*                                   zero upper right block, any ring.       *)
(*                                   Tree: RING_DET_BLOCK_TRIANGULAR.        *)
(*   BEAL_HERMITIAN_FROM_BLOCKS_MUL  the product of two block matrices,      *)
(*                                   block by block, any ring. The products  *)
(*                                   of matrices of two blocks (one above    *)
(*                                   the other, or side by side) follow      *)
(*                                   from the two sum lemmas.                *)
(* E. Positive definite Hermitian matrices (the tree has RMATRIX_POSDEF_1    *)
(*    for the unit matrix, RMATRIX_POSDEF_DIAGONAL for the diagonal          *)
(*    entries, RING_DET_POSDEF for the determinant and                       *)
(*    RMATRIX_POSDEF_REINDEX for submatrices).                               *)
(*   BEAL_HERMITIAN_POSDEF_ONE_ADD_GRAM                                      *)
(*                                   1 + x^H x is positive definite. Tree:   *)
(*                                   RMATRIX_POSDEF_ADD,                     *)
(*                                   RMATRIX_POSSEMIDEF_GRAM.                *)
(*   BEAL_HERMITIAN_POSDEF_CONJ      l h l^H is positive definite for h      *)
(*                                   positive definite and l invertible.     *)
(*                                   Tree: RMATRIX_POSDEF_GRAM.              *)
(*   BEAL_HERMITIAN_LDL              the Gram-Schmidt elimination in the     *)
(*                                   order of an injective rank. Tree:       *)
(*                                   RMATRIX_CHOLESKY and                    *)
(*                                   RMATRIX_TRIANGULAR_INV (h = b^H b, b    *)
(*                                   upper triangular with positive          *)
(*                                   diagonal; take l = D (b^-1)^H with D    *)
(*                                   the diagonal of b).                     *)
(* F. Matrices on ixnums 2 (the codes Ixn 0, Ixn 1).                         *)
(*   BEAL_HERMITIAN_VSUM_IXNUMS_2    a sum over ixnums 2.                    *)
(*   BEAL_HERMITIAN_DET_2            the determinant of a 2 by 2 matrix (the *)
(*                                   formula of beal_spectral_det2).         *)
(*   BEAL_HERMITIAN_INV_2            the entries of the inverse of a 2 by 2  *)
(*                                   matrix (0 for a singular matrix);       *)
(*                                   beal_spectral_flag_fee is written with  *)
(*                                   the adjugate.                           *)
(* No Hadamard-type bound and no Kronecker product is stated here (for the   *)
(* latter the tree has BEAL_CAL_MAT_KRON_DET).                               *)
(*                                                                           *)
(* Encoding: index sets are sets of idx codes; matrices are functions        *)
(* idx->idx->complex, not normalized; an equation between a result of the    *)
(* tree's operations and a plain matrix is stated entry by entry.            *)
(* Constants: none.                                                          *)
(* Inputs: the preludes; Beal/beal_calibration_support_matrix.ml             *)
(* (beal_cal_mat_from_blocks); Multivariate/rmatrix_qr.ml and, through it,   *)
(* Multivariate/rmatrix_posdef.ml (the triangular and the positive definite  *)
(* matrices of the list above).                                              *)
(* Used in Beal/beal_calibration_move_costs.ml, _b.ml.                       *)
(* Lemmas: BEAL_HERMITIAN_DET_LIM (the determinant of a limit of matrices,   *)
(* for every net) and BEAL_HERMITIAN_NORMALIZE (a plain matrix agrees on     *)
(* the index sets with a normalized one).                                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 25 of the 27 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_support_matrix.ml";;
needs "Multivariate/rmatrix_qr.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A. Plain functions under the operations of Library/rmatrix.ml.            *)
(* ------------------------------------------------------------------------- *)

(* The entries of a product, as a vsum *)
let BEAL_HERMITIAN_MUL_COMPONENT = prove
 (`!(s:idx->bool) (t:idx->bool) (u:idx->bool) (a:idx->idx->complex) b i j.
        FINITE t /\ i IN s /\ j IN u
        ==> rmatrix_mul complex_ring s t u a b i j =
            vsum t (\l. a i l * b l j)`,
  SIMP_TAC[RMATRIX_MUL_COMPONENT; COMPLEX_RING_SUM; COMPLEX_RING_CLAUSES]);;

(* The product depends on the entries on the index sets only *)
let BEAL_HERMITIAN_MUL_CONG = prove
 (`!(r:A ring) (s:idx->bool) (t:idx->bool) (u:idx->bool) a a' b b'.
        (!i l. i IN s /\ l IN t ==> a i l = a' i l) /\
        (!l j. l IN t /\ j IN u ==> b l j = b' l j)
        ==> rmatrix_mul r s t u a b = rmatrix_mul r s t u a' b'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rmatrix_mul; RMATRIX_RESTRICTION_EQ] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC[]);;

(* The conjugate transpose depends on the entries on the index sets only *)
let BEAL_HERMITIAN_ADJOINT_CONG = prove
 (`!(c:A->A) (s:idx->bool) (t:idx->bool) a a'.
        (!i j. i IN s /\ j IN t ==> a i j = a' i j)
        ==> rmatrix_adjoint c s t a = rmatrix_adjoint c s t a'`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rmatrix_adjoint; rmatrix_map; RMATRIX_RESTRICTION_EQ;
    RMATRIX_TRANSP_COMPONENT]);;

(* The inverse depends on the entries on the index set only *)
let BEAL_HERMITIAN_INV_CONG = prove
 (`!(r:A ring) (s:idx->bool) a a'.
        (!i j. i IN s /\ j IN s ==> a i j = a' i j)
        ==> rmatrix_inv r s a = rmatrix_inv r s a'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rmatrix_inv; RMATRIX_RESTRICTION_EQ] THEN
  REPEAT STRIP_TAC THEN BINOP_TAC THENL
   [AP_TERM_TAC THEN MATCH_MP_TAC RING_DET_EQ THEN ASM_SIMP_TAC[];
    ASM_SMT_TAC[ring_cofactor; RING_DET_EQ]]);;

(* The product is associative, for plain functions *)
let BEAL_HERMITIAN_MUL_ASSOC = prove
 (`!(s:idx->bool) (t:idx->bool) (u:idx->bool) (v:idx->bool)
    (a:idx->idx->complex) b c.
        FINITE t /\ FINITE u
        ==> rmatrix_mul complex_ring s t v a
              (rmatrix_mul complex_ring t u v b c) =
            rmatrix_mul complex_ring s u v
              (rmatrix_mul complex_ring s t u a b) c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`complex_ring`; `s:idx->bool`; `v:idx->bool`] THEN
  REWRITE_TAC[RMATRIX_MUL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_HERMITIAN_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `vsum (t:idx->bool)
      (\l. vsum (u:idx->bool)
             (\q. (a:idx->idx->complex) i l *
                  (b:idx->idx->complex) l q * (c:idx->idx->complex) q j))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ; BEAL_HERMITIAN_MUL_COMPONENT; VSUM_COMPLEX_LMUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[VSUM_EQ; BEAL_HERMITIAN_MUL_COMPONENT; VSUM_COMPLEX_RMUL;
    COMPLEX_MUL_ASSOC]);;

(* The conjugate transpose of a product, for plain functions *)
let BEAL_HERMITIAN_ADJOINT_MUL = prove
 (`!(s:idx->bool) (t:idx->bool) (u:idx->bool) (a:idx->idx->complex) b.
        FINITE t
        ==> rmatrix_adjoint cnj s u (rmatrix_mul complex_ring s t u a b) =
            rmatrix_mul complex_ring u t s (rmatrix_adjoint cnj t u b)
                                           (rmatrix_adjoint cnj s t a)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_EQ THEN
  MAP_EVERY EXISTS_TAC [`complex_ring`; `u:idx->bool`; `s:idx->bool`] THEN
  REWRITE_TAC[RMATRIX_MUL] THEN CONJ_TAC THENL
   [REWRITE_TAC[rmatrix_adjoint; rmatrix_map; RMATRIX_RESTRICTION_COMPLEX];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_HERMITIAN_MUL_COMPONENT; RMATRIX_ADJOINT_COMPONENT; CNJ_VSUM;
    VSUM_EQ; CNJ_MUL; COMPLEX_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* B. Determinants.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The determinant of a product, over any ring, for plain functions *)
let BEAL_HERMITIAN_DET_MUL = prove
 (`!(r:A ring) (s:idx->bool) a b.
        FINITE s /\
        (!i j. i IN s /\ j IN s ==> a i j IN ring_carrier r) /\
        (!i j. i IN s /\ j IN s ==> b i j IN ring_carrier r)
        ==> ring_det r s (rmatrix_mul r s s s a b) =
            ring_mul r (ring_det r s a) (ring_det r s b)`,
  ASM_SMT_TAC[RING_DET_MUL; RING_DET_EQ; RMATRIX_MUL_COMPONENT]);;

let BEAL_HERMITIAN_DET_ADJOINT = prove
 (`!(s:idx->bool) (a:idx->idx->complex).
        FINITE s
        ==> ring_det complex_ring s (rmatrix_adjoint cnj s s a) =
            cnj (ring_det complex_ring s a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `complex_ring`; `cnj`; `s:idx->bool`;
                 `a:idx->idx->complex`] RING_DET_HOMOMORPHISM) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_CNJ; COMPLEX_RING_CLAUSES; RING_DET_TRANSP;
    RING_DET_EQ; RMATRIX_ADJOINT_COMPONENT]);;

(* The determinant of a lower triangular matrix, for the order of an         *)
(* injective rank function r: a matrix with a x y = 0 whenever r x < r y     *)
let BEAL_HERMITIAN_DET_TRIANGULAR = prove
 (`!(s:idx->bool) (r:idx->num) (a:idx->idx->complex).
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ r x = r y ==> x = y) /\
        (!x y. x IN s /\ y IN s /\ r x < r y ==> a x y = Cx(&0))
        ==> ring_det complex_ring s a = cproduct s (\x. a x x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_DET_COMPLEX_TRIANGULAR THEN
  EXISTS_TAC `\i:idx. --(&((r:idx->num) i))` THEN
  ASM_SMT_TAC[]);;

(* det (1 + p q) = det (1 + q p) (Weinstein-Aronszajn) *)
let BEAL_HERMITIAN_DET_ONE_ADD_MUL_COMM = prove
 (`!(s:idx->bool) (t:idx->bool) (p:idx->idx->complex)
    (q:idx->idx->complex).
        FINITE s /\ FINITE t
        ==> ring_det complex_ring s
              (rmatrix_add complex_ring s s (rmatrix_1 complex_ring s)
                 (rmatrix_mul complex_ring s t s p q)) =
            ring_det complex_ring t
              (rmatrix_add complex_ring t t (rmatrix_1 complex_ring t)
                 (rmatrix_mul complex_ring t s t q p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `s:idx->bool`; `t:idx->bool`;
                 `p:idx->idx->complex`; `q:idx->idx->complex`]
    RING_DET_WEINSTEIN_ARONSZAJN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN MATCH_MP_TAC RING_DET_EQ THEN
  SIMP_TAC[RMATRIX_ADD_COMPONENT; RMATRIX_1_COMPONENT;
           RMATRIX_MUL_COMPONENT]);;

let BEAL_HERMITIAN_DET_CMUL = prove
 (`!(s:idx->bool) (a:idx->idx->complex) z.
        FINITE s
        ==> ring_det complex_ring s (\i j. z * a i j) =
            z pow (CARD s) * ring_det complex_ring s a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `s:idx->bool`; `a:idx->idx->complex`;
                 `z:complex`] RING_DET_CMUL) THEN
  ASM_REWRITE_TAC[COMPLEX_RING_CLAUSES; IN_UNIV; COMPLEX_RING_POW]);;

(* The determinant of a limit of matrices (for every net; from the sum over  *)
(* the permutations of the products of entries)                              *)
let BEAL_HERMITIAN_DET_LIM = prove
 (`!(net:A net) (s:idx->bool) (b:A->idx->idx->complex) a.
        FINITE s /\
        (!i j. i IN s /\ j IN s ==> ((\x. b x i j) --> a i j) net)
        ==> ((\x. ring_det complex_ring s (b x)) -->
             ring_det complex_ring s a) net`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ring_det; COMPLEX_RING_SUM; FINITE_PERMUTATIONS;
    COMPLEX_RING_PRODUCT; COMPLEX_RING_CLAUSES] THEN
  MATCH_MP_TAC LIM_VSUM THEN ASM_SIMP_TAC[FINITE_PERMUTATIONS] THEN
  X_GEN_TAC `p:idx->idx` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_SIMP_TAC[LIM_CPRODUCT; PERMUTES_IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* C. Inverses.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_HERMITIAN_INV_MUL = prove
 (`!(s:idx->bool) (a:idx->idx->complex).
        FINITE s /\ ~(ring_det complex_ring s a = Cx(&0))
        ==> rmatrix_mul complex_ring s s s (rmatrix_inv complex_ring s a) a =
            rmatrix_1 complex_ring s /\
            rmatrix_mul complex_ring s s s a (rmatrix_inv complex_ring s a) =
            rmatrix_1 complex_ring s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `a0 = rmatrix_reindex (\i:idx. i) (\j:idx. j) s s
           (a:idx->idx->complex)` THEN
  SUBGOAL_THEN
   `!i j. i IN s /\ j IN s ==> (a:idx->idx->complex) i j = a0 i j`
  ASSUME_TAC THENL
   [EXPAND_TAC "a0" THEN SIMP_TAC[RMATRIX_REINDEX_COMPONENT]; ALL_TAC] THEN
  SUBGOAL_THEN `(a0:idx->idx->complex) IN rmatrix complex_ring s s`
  ASSUME_TAC THENL
   [EXPAND_TAC "a0" THEN
    REWRITE_TAC[rmatrix_reindex; RMATRIX_RESTRICTION_COMPLEX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_inv complex_ring s (a:idx->idx->complex) =
    rmatrix_inv complex_ring s a0 /\
    ring_det complex_ring s a = ring_det complex_ring s a0`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_HERMITIAN_INV_CONG; RING_DET_EQ];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_HERMITIAN_MUL_CONG; FIELD_UNIT; FIELD_COMPLEX_RING;
    COMPLEX_RING_CLAUSES; RMATRIX_MUL_LINV; RMATRIX_MUL_RINV]);;

let BEAL_HERMITIAN_DET_INV = prove
 (`!(s:idx->bool) (a:idx->idx->complex).
        FINITE s /\ ~(ring_det complex_ring s a = Cx(&0))
        ==> ring_det complex_ring s (rmatrix_inv complex_ring s a) =
            inv (ring_det complex_ring s a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`complex_ring`; `s:idx->bool`;
                 `rmatrix_inv complex_ring s (a:idx->idx->complex)`;
                 `a:idx->idx->complex`] BEAL_HERMITIAN_DET_MUL) THEN
  ASM_SIMP_TAC[BEAL_HERMITIAN_INV_MUL; RING_DET_RMATRIX_1;
               COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  UNDISCH_TAC `~(ring_det complex_ring s (a:idx->idx->complex) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* Every plain matrix agrees on s x t with a normalized one (to which the    *)
(* theorems of Library/rmatrix.ml apply)                                     *)
let BEAL_HERMITIAN_NORMALIZE = prove
 (`!(s:idx->bool) (t:idx->bool) (a:idx->idx->complex).
        ?a0. a0 IN rmatrix complex_ring s t /\
             (!i j. i IN s /\ j IN t ==> a i j = a0 i j)`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `rmatrix_reindex (\i:idx. i) (\j:idx. j) s t
                (a:idx->idx->complex)` THEN
  SIMP_TAC[RMATRIX_REINDEX_COMPONENT; rmatrix_reindex; RMATRIX_RESTRICTION_COMPLEX]);;

(* ------------------------------------------------------------------------- *)
(* D. Block matrices on ixsum.                                               *)
(* ------------------------------------------------------------------------- *)

(* A sum over ixsum X Y, for a sum in a ring *)
let BEAL_HERMITIAN_RING_SUM_IXSUM = prove
 (`!(r:A ring) X Y f.
        FINITE X /\ FINITE Y
        ==> ring_sum r (ixsum X Y) f =
            ring_add r (ring_sum r X (\x. f (ixinl x)))
                       (ring_sum r Y (\y. f (ixinr y)))`,
  MATCH_ACCEPT_TAC BEAL_CAL_RING_SUM_IXSUM);;

(* A sum over ixsum X Y, for a sum of complex numbers *)
let BEAL_HERMITIAN_VSUM_IXSUM = prove
 (`!X Y (f:idx->complex).
        FINITE X /\ FINITE Y
        ==> vsum (ixsum X Y) f =
            vsum X (\x. f (ixinl x)) + vsum Y (\y. f (ixinr y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ixsum] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_UNION o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_IMAGE; DISJOINT; IN_IMAGE;
    TR_BASIC_IXSUM_INJ; VSUM_IMAGE; o_DEF]);;

(* The determinant of a block lower triangular matrix (the block b vanishes  *)
(* on X x Y)                                                                 *)
let BEAL_HERMITIAN_FROM_BLOCKS_DET_LOWER = prove
 (`!(r:A ring) X Y a b c d.
        FINITE X /\ FINITE Y /\
        (!i j. i IN X /\ j IN X ==> a i j IN ring_carrier r) /\
        (!i j. i IN X /\ j IN Y ==> b i j = ring_0 r) /\
        (!i j. i IN Y /\ j IN X ==> c i j IN ring_carrier r) /\
        (!i j. i IN Y /\ j IN Y ==> d i j IN ring_carrier r)
        ==> ring_det r (ixsum X Y) (beal_cal_mat_from_blocks a b c d) =
            ring_mul r (ring_det r X a) (ring_det r Y d)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:A ring`; `IMAGE ixinl (X:idx->bool)`; `IMAGE ixinr (Y:idx->bool)`;
    `beal_cal_mat_from_blocks (a:idx->idx->A) b c d`]
   RING_DET_BLOCK_TRIANGULAR) THEN
  ASM_SIMP_TAC[FINITE_IMAGE] THEN ANTS_TAC THENL
   [REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE;
                IN_UNION] THEN
    ASM_SMT_TAC[TR_BASIC_IXSUM_INJ; BEAL_CAL_MAT_FROM_BLOCKS; RING_0];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ixsum; RING_DET_REINDEX; TR_BASIC_IXSUM_INJ; BEAL_CAL_MAT_FROM_BLOCKS;
    ETA_AX]);;

(* The product of two block matrices, block by block *)
let BEAL_HERMITIAN_FROM_BLOCKS_MUL = prove
 (`!(r:A ring) X1 X2 Y1 Y2 Z1 Z2 a b c d a' b' c' d'.
        FINITE Y1 /\ FINITE Y2
        ==> (!i j. i IN X1 /\ j IN Z1
                   ==> rmatrix_mul r (ixsum X1 X2) (ixsum Y1 Y2) (ixsum Z1 Z2)
                         (beal_cal_mat_from_blocks a b c d)
                         (beal_cal_mat_from_blocks a' b' c' d')
                         (ixinl i) (ixinl j) =
                       ring_add r (rmatrix_mul r X1 Y1 Z1 a a' i j)
                                  (rmatrix_mul r X1 Y2 Z1 b c' i j)) /\
            (!i j. i IN X1 /\ j IN Z2
                   ==> rmatrix_mul r (ixsum X1 X2) (ixsum Y1 Y2) (ixsum Z1 Z2)
                         (beal_cal_mat_from_blocks a b c d)
                         (beal_cal_mat_from_blocks a' b' c' d')
                         (ixinl i) (ixinr j) =
                       ring_add r (rmatrix_mul r X1 Y1 Z2 a b' i j)
                                  (rmatrix_mul r X1 Y2 Z2 b d' i j)) /\
            (!i j. i IN X2 /\ j IN Z1
                   ==> rmatrix_mul r (ixsum X1 X2) (ixsum Y1 Y2) (ixsum Z1 Z2)
                         (beal_cal_mat_from_blocks a b c d)
                         (beal_cal_mat_from_blocks a' b' c' d')
                         (ixinr i) (ixinl j) =
                       ring_add r (rmatrix_mul r X2 Y1 Z1 c a' i j)
                                  (rmatrix_mul r X2 Y2 Z1 d c' i j)) /\
            (!i j. i IN X2 /\ j IN Z2
                   ==> rmatrix_mul r (ixsum X1 X2) (ixsum Y1 Y2) (ixsum Z1 Z2)
                         (beal_cal_mat_from_blocks a b c d)
                         (beal_cal_mat_from_blocks a' b' c' d')
                         (ixinr i) (ixinr j) =
                       ring_add r (rmatrix_mul r X2 Y1 Z2 c b' i j)
                                  (rmatrix_mul r X2 Y2 Z2 d d' i j))`,
  ASM_SIMP_TAC[RMATRIX_MUL_COMPONENT; TR_BASIC_IXINL_IN_IXSUM;
    BEAL_HERMITIAN_RING_SUM_IXSUM; BEAL_CAL_MAT_FROM_BLOCKS]);;

(* ------------------------------------------------------------------------- *)
(* E. Positive definite Hermitian matrices.                                  *)
(* ------------------------------------------------------------------------- *)

(* 1 + x^H x is positive definite *)
let BEAL_HERMITIAN_POSDEF_ONE_ADD_GRAM = prove
 (`!(s:idx->bool) (t:idx->bool) (x:idx->idx->complex).
        FINITE s /\ FINITE t
        ==> rmatrix_posdef t
              (rmatrix_add complex_ring t t (rmatrix_1 complex_ring t)
                 (rmatrix_mul complex_ring t s t
                    (rmatrix_adjoint cnj s t x) x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RMATRIX_POSDEF_ADD THEN
  ASM_SIMP_TAC[RMATRIX_POSDEF_1] THEN
  ABBREV_TAC
   `x0 = rmatrix_reindex (\i:idx. i) (\j:idx. j) s t
           (x:idx->idx->complex)` THEN
  SUBGOAL_THEN
   `!i j. i IN s /\ j IN t ==> (x:idx->idx->complex) i j = x0 i j`
  ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN SIMP_TAC[RMATRIX_REINDEX_COMPONENT]; ALL_TAC] THEN
  SUBGOAL_THEN `(x0:idx->idx->complex) IN rmatrix complex_ring s t`
  ASSUME_TAC THENL
   [EXPAND_TAC "x0" THEN
    REWRITE_TAC[rmatrix_reindex; RMATRIX_RESTRICTION_COMPLEX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:idx->bool`; `t:idx->bool`; `rmatrix_1 complex_ring (s:idx->bool)`;
                 `x0:idx->idx->complex`] RMATRIX_POSSEMIDEF_GRAM) THEN
  ASM_SIMP_TAC[RMATRIX_POSDEF_IMP_POSSEMIDEF; RMATRIX_POSDEF_1; rmatrix_gram;
    RMATRIX_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MATCH_MP_TAC BEAL_HERMITIAN_MUL_CONG THEN
  ASM_SMT_TAC[BEAL_HERMITIAN_ADJOINT_CONG]);;

(* l h l^H is positive definite for h positive definite and l invertible:    *)
(* RMATRIX_POSDEF_GRAM for x the conjugate transpose of l (the Gram matrix   *)
(* of the tree is x^H h x); the kernel condition from RMATRIX_MUL_LINV.      *)
let BEAL_HERMITIAN_POSDEF_CONJ = prove
 (`!(s:idx->bool) (h:idx->idx->complex) (l:idx->idx->complex).
        FINITE s /\ rmatrix_posdef s h /\
        ~(ring_det complex_ring s l = Cx(&0))
        ==> rmatrix_posdef s
              (rmatrix_mul complex_ring s s s
                 (rmatrix_mul complex_ring s s s l h)
                 (rmatrix_adjoint cnj s s l))`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `l0:idx->idx->complex` STRIP_ASSUME_TAC
   (ISPECL [`s:idx->bool`; `s:idx->bool`; `l:idx->idx->complex`]
      BEAL_HERMITIAN_NORMALIZE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RMATRIX_POSDEF_IMP_RMATRIX) THEN
  ABBREV_TAC `x = rmatrix_adjoint cnj s s (l0:idx->idx->complex)` THEN
  SUBGOAL_THEN `(x:idx->idx->complex) IN rmatrix complex_ring s s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_ADJOINT; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_mul complex_ring s s s
      (rmatrix_mul complex_ring s s s l h)
      (rmatrix_adjoint cnj s s (l:idx->idx->complex)) =
    rmatrix_gram complex_ring cnj s s h x`
  SUBST1_TAC THENL
   [REWRITE_TAC[rmatrix_gram] THEN EXPAND_TAC "x" THEN
    ASM_SIMP_TAC[RMATRIX_ADJOINT_ADJOINT; CNJ_CNJ; RMATRIX_MUL_ASSOC] THEN
    BINOP_TAC THENL
     [MATCH_MP_TAC BEAL_HERMITIAN_MUL_CONG THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[BEAL_HERMITIAN_ADJOINT_CONG]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_POSDEF_GRAM] THEN
  X_GEN_TAC `v:idx->complex` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_det complex_ring s (x:idx->idx->complex) = Cx(&0))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_DET_RMATRIX_ADJOINT; RING_HOMOMORPHISM_CNJ; CNJ_EQ_0;
     RING_DET_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`complex_ring`; `s:idx->bool`; `s:idx->bool`; `s:idx->bool`;
    `rmatrix_inv complex_ring s (x:idx->idx->complex)`;
    `x:idx->idx->complex`; `v:idx->complex`] RMATRIX_APPLY_MUL) THEN
  ASM_SIMP_TAC[RMATRIX_INV; RMATRIX_MUL_LINV; RMATRIX_APPLY_1; FIELD_UNIT;
    FIELD_COMPLEX_RING; COMPLEX_RING_CLAUSES; IN_UNIV] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[RMATRIX_APPLY_COMPONENT; COMPLEX_RING_SUM;
    COMPLEX_RING_CLAUSES; COMPLEX_VEC_0; VSUM_EQ_0; COMPLEX_MUL_RZERO]);;

(* The Gram-Schmidt elimination of a positive definite Hermitian matrix in   *)
(* the order of an injective rank function r (l is lower triangular for r    *)
(* with unit diagonal and l h l^H is diagonal)                               *)
let BEAL_HERMITIAN_LDL = prove
 (`!(s:idx->bool) (r:idx->num) (h:idx->idx->complex).
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ r x = r y ==> x = y) /\
        rmatrix_posdef s h
        ==> ?l. (!x. x IN s ==> l x x = Cx(&1)) /\
                (!x y. x IN s /\ y IN s /\ r x < r y ==> l x y = Cx(&0)) /\
                (!x y. x IN s /\ y IN s /\ ~(x = y)
                       ==> rmatrix_mul complex_ring s s s
                             (rmatrix_mul complex_ring s s s l h)
                             (rmatrix_adjoint cnj s s l) x y = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:idx->bool`; `\i:idx. &((r:idx->num) i)`;
                 `h:idx->idx->complex`] RMATRIX_CHOLESKY) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:idx->idx->complex` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RMATRIX_TRIANGULAR_IMP_RMATRIX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RMATRIX_POSDEF_IMP_RMATRIX) THEN
  MP_TAC(ISPECL [`s:idx->bool`; `\i:idx. &((r:idx->num) i)`;
                 `b:idx->idx->complex`]
    RING_DET_RMATRIX_TRIANGULAR_POSITIVE) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:idx->bool`; `\i:idx. &((r:idx->num) i)`;
                 `b:idx->idx->complex`] RMATRIX_TRIANGULAR_INV) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_EQ] THEN
  ABBREV_TAC `c = rmatrix_inv complex_ring s (b:idx->idx->complex)` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RMATRIX_TRIANGULAR_IMP_RMATRIX) THEN
  SUBGOAL_THEN
   `rmatrix_mul complex_ring s s s (b:idx->idx->complex) c =
    rmatrix_1 complex_ring s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_MUL_RINV; FIELD_UNIT; FIELD_COMPLEX_RING;
      COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC
   `d = rmatrix_diagonal complex_ring s
          (\i:idx. (b:idx->idx->complex) i i)` THEN
  SUBGOAL_THEN `(d:idx->idx->complex) IN rmatrix complex_ring s s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_DIAGONAL; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. i IN s /\ j IN s
          ==> (d:idx->idx->complex) i j =
              if i = j then (b:idx->idx->complex) i i else Cx(&0)`
  ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN
    SIMP_TAC[RMATRIX_DIAGONAL_COMPONENT; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ABBREV_TAC `ch = rmatrix_adjoint cnj s s (c:idx->idx->complex)` THEN
  SUBGOAL_THEN `(ch:idx->idx->complex) IN rmatrix complex_ring s s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_ADJOINT; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  EXISTS_TAC `rmatrix_mul complex_ring s s s (d:idx->idx->complex) ch` THEN
  SUBGOAL_THEN
   `!x y. x IN s /\ y IN s
          ==> rmatrix_mul complex_ring s s s (d:idx->idx->complex) ch x y =
              (b:idx->idx->complex) x x * cnj ((c:idx->idx->complex) y x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_HERMITIAN_MUL_COMPONENT] THEN
    TRANS_TAC EQ_TRANS
     `vsum (s:idx->bool)
        (\p. if p = x
             then (b:idx->idx->complex) x x *
                  cnj ((c:idx->idx->complex) y x)
             else vec 0)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `p:idx` THEN DISCH_TAC THEN
      EXPAND_TAC "ch" THEN
      ASM_SMT_TAC[RMATRIX_ADJOINT_COMPONENT; COMPLEX_MUL_LZERO;
        COMPLEX_VEC_0];
      ASM_REWRITE_TAC[VSUM_DELTA]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_CNJ; CNJ_INV; COMPLEX_MUL_RINV; RE_CX];
    ASM_SMT_TAC[CNJ_CX; COMPLEX_MUL_RZERO; rmatrix_triangular];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_mul complex_ring s s s (ch:idx->idx->complex) h = b`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RMATRIX_MUL_ASSOC; RMATRIX_ADJOINT; COMPLEX_RING_CLAUSES;
     RMATRIX_ADJOINT_MUL; RING_HOMOMORPHISM_CNJ; RMATRIX_ADJOINT_1; RMATRIX_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `rmatrix_mul complex_ring s s s
     (rmatrix_mul complex_ring s s s
       (rmatrix_mul complex_ring s s s (d:idx->idx->complex) ch) h)
     (rmatrix_adjoint cnj s s (rmatrix_mul complex_ring s s s d ch)) =
    rmatrix_mul complex_ring s s s d (rmatrix_adjoint cnj s s d)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RMATRIX_MUL_ASSOC; RMATRIX_ADJOINT_MUL;
      RING_HOMOMORPHISM_CNJ] THEN
    ASM_SMT_TAC[RMATRIX_ADJOINT_ADJOINT; CNJ_CNJ; RMATRIX_MUL_ASSOC; RMATRIX_MUL;
      RMATRIX_MUL_LID; RMATRIX_ADJOINT; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_HERMITIAN_MUL_COMPONENT; COMPLEX_VEC_0; VSUM_EQ_0;
    RMATRIX_ADJOINT_COMPONENT; COMPLEX_MUL_LZERO; CNJ_CX;
    COMPLEX_MUL_RZERO]);;

(* ------------------------------------------------------------------------- *)
(* F. Matrices on ixnums 2.                                                  *)
(* ------------------------------------------------------------------------- *)

(* A sum over ixnums 2 *)
let BEAL_HERMITIAN_VSUM_IXNUMS_2 = prove
 (`!f:idx->complex. vsum (ixnums 2) f = f (Ixn 0) + f (Ixn 1)`,
  GEN_TAC THEN SIMP_TAC[ixnums; VSUM_IMAGE; FINITE_NUMSEG_LT; TR_BASIC_IDX_INJ;
    o_DEF] THEN
  REWRITE_TAC[NUMSEG_LT; ARITH_RULE `~(2 = 0) /\ 2 - 1 = 1`] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  ASM_SMT_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; VECTOR_ADD_RID]);;

let BEAL_HERMITIAN_DET_2 = prove
 (`!a:idx->idx->complex.
        ring_det complex_ring (ixnums 2) a =
        a (Ixn 0) (Ixn 0) * a (Ixn 1) (Ixn 1) -
        a (Ixn 0) (Ixn 1) * a (Ixn 1) (Ixn 0)`,
  GEN_TAC THEN SIMP_TAC[ixnums; RING_DET_REINDEX; FINITE_NUMSEG_LT;
    TR_BASIC_IDX_INJ] THEN
  ASM_SMT_TAC[RING_DET_NUMSEG_LT_2; COMPLEX_RING_CLAUSES; COMPLEX_RING_SUB]);;

(* The entries of the inverse of a 2 by 2 matrix; all are 0 when the         *)
(* determinant is 0                                                          *)
let BEAL_HERMITIAN_INV_2 = prove
 (`!a:idx->idx->complex.
        rmatrix_inv complex_ring (ixnums 2) a (Ixn 0) (Ixn 0) =
        a (Ixn 1) (Ixn 1) / ring_det complex_ring (ixnums 2) a /\
        rmatrix_inv complex_ring (ixnums 2) a (Ixn 0) (Ixn 1) =
        --(a (Ixn 0) (Ixn 1)) / ring_det complex_ring (ixnums 2) a /\
        rmatrix_inv complex_ring (ixnums 2) a (Ixn 1) (Ixn 0) =
        --(a (Ixn 1) (Ixn 0)) / ring_det complex_ring (ixnums 2) a /\
        rmatrix_inv complex_ring (ixnums 2) a (Ixn 1) (Ixn 1) =
        a (Ixn 0) (Ixn 0) / ring_det complex_ring (ixnums 2) a`,
  GEN_TAC THEN
  SUBGOAL_THEN `Ixn 0 IN ixnums 2 /\ Ixn 1 IN ixnums 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN
    MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RMATRIX_INV_COMPONENT] THEN
  REWRITE_TAC[ring_cofactor; BEAL_HERMITIAN_DET_2; TR_BASIC_IDX_INJ;
              COMPLEX_RING_CLAUSES; COMPLEX_RING_INV] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[complex_div] THEN
  CONV_TAC COMPLEX_RING);;

type_invention_error := false;;
