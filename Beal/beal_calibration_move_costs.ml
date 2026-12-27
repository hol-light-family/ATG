(* ========================================================================= *)
(* The archimedean costs of the pure, mixed and negative moves (the          *)
(* predicate beal_cal_moves_api k s of Beal/beal_calibration_move_bounds.ml) *)
(* by Gram-Schmidt elimination of the rows of the cipher matrices in a       *)
(* chosen order: certificates of lengths (beal_cal_act_vol) are built from   *)
(* an orthogonalization of the X block and lifted to the full alphabet.      *)
(* PART 1 OF 2: ALL the definitions, and the theorems on the Gram matrix and *)
(* orthogonalization and on the lift to the full alphabet. Part 2,           *)
(* Beal/beal_calibration_move_costs_b.ml, has the volumes via the graph      *)
(* metric, the costs of the pure and mixed moves, the negative move and the  *)
(* end statement BEAL_CAL_MOVES_API.                                         *)
(*                                                                           *)
(* The constants (prefix beal_cal_gs_). Index sets X (rows), Y (columns) are *)
(* sets of idx.                                                              *)
(*   beal_cal_gs_gram X Y A        the row Gram matrix A * A^H               *)
(*   beal_cal_gs_vol X Y A         the log covolume (over C)                 *)
(*   beal_cal_gs_orth X Y r A L    L is an orthogonalization of A in the     *)
(*                                 order r of the rows; the conditions are   *)
(*                                 BEAL_CAL_GS_ORTH_INJ, _POS, _DIAG, _TRI,  *)
(*                                 _OFF                                      *)
(*   beal_cal_gs_orth_len X Y A L x  the log lengths after elimination       *)
(*   beal_cal_gs_toll w c          the log-length increment from replicating *)
(*                                 a row on the Z columns with factor c      *)
(*   beal_cal_gs_corr w c          the factor of A^-1 in the lifted L        *)
(*   beal_cal_gs_lifted_l m A w c L  the lifted L                            *)
(*   beal_cal_gs_lengths m A w c L   the lengths on the full alphabet        *)
(*   beal_cal_gs_lifted_rank m r   the rank function on the full alphabet    *)
(*   beal_cal_gs_x_enum m          an enumeration of beal_cal_x_coord m      *)
(*   beal_cal_gs_front m, beal_cal_gs_back m                                 *)
(*                                 rank functions with the first, the second *)
(*                                 block up front                            *)
(*   beal_cal_gs_linear s sg       the matrix L of s under sg                *)
(*   beal_cal_gs_local_j s sg      lib_rlog of the norm of the determinant   *)
(*                                 of beal_spectral_input_xi s sg, halved    *)
(*   beal_cal_gs_xi s sg           beal_spectral_input_xi s sg as a matrix   *)
(*   beal_cal_gs_c s sg, beal_cal_gs_y, beal_cal_gs_h s sg                   *)
(*                                 C = [I, -L], Y = [0, I], H = Xi^-1 * L^H  *)
(*   beal_cal_gs_proj s sg         Y + H * C, the orthogonal residual of Y   *)
(*                                 after eliminating C                       *)
(*   beal_cal_gs_basis_a k s v sg  beal_cal_cipher_flag k s v under sg       *)
(*   beal_cal_gs_seg               a map into beal_cal_coord m               *)
(*   beal_cal_gs_alpha s v         the first row of the flag at v            *)
(*   beal_cal_gs_flg s v           the 1 by 2 matrix with that row           *)
(*   beal_cal_gs_shear_col k n     the rows 0 and (n - 1) . 1                *)
(*   beal_cal_gs_backward k s n B  a block matrix times beal_cal_cipher k s  *)
(*   beal_cal_gs_negative_move k s n B                                       *)
(*                                 the triple (N,A,mat) of the negative move *)
(*   beal_cal_gs_sent k s n B sg   the last two rows of                      *)
(*                                 beal_cal_gs_backward k s n B under sg     *)
(*                                                                           *)
(* The theorems.                                                             *)
(* - Unfoldings and first properties of the definitions:                     *)
(*   BEAL_CAL_GS_GRAM_COMPONENT, _GRAM_RMATRIX, _GRAM_CONG, _VOL_CONG (the   *)
(*   Gram matrix and the log covolume depend on the entries on the index     *)
(*   sets only), the five conditions of beal_cal_gs_orth, the unfoldings     *)
(*   _LIFTED_L_CLAUSES, _LENGTHS_CLAUSES, _LIFTED_RANK_CLAUSES, _X_ENUM,     *)
(*   _FRONT_CLAUSES, _BACK_CLAUSES, _LINEAR, _XI, _C_CLAUSES, _Y_CLAUSES,    *)
(*   _BASIS_A, _SEG_CLAUSES, _ALPHA, _FLG,                                   *)
(*   _NEGATIVE_MOVE_CLAUSES, _SENT; _LIFTED_RANK_LT, _X_ENUM_LT,             *)
(*   _X_ENUM_INJ, _XI_RMATRIX, _XI_DET, _XI_INV_FORM, _BACKWARD_INTEGER.     *)
(* - Orthogonalization with a given order of rows:                           *)
(*   BEAL_CAL_GS_NORM_GRAM_APPLY, _GRAM_ROWS, _GRAM_MUL, _GRAM_POS,          *)
(*   _DET_GRAM_MUL, _VOL_ZERO, _ORTH_EXISTS, _ORTH_DET, _ORTH_NZ,            *)
(*   _ORTH_NORM, _ORTH_TOTAL, _ORTH_INITIAL.                                 *)
(* - The lift to the full alphabet: BEAL_CAL_GS_TOLL_ZERO, _EXP_TOLL,        *)
(*   _CORR_NORM, _LIFTED_L_MUL, _NORM_LIFTED, _TOTAL_LIFTED, _TRI_LIFTED,    *)
(*   _EXISTS_LIFT, _FRONT_LT, _FRONT_INJECTIVE, _BACK_LT, _BACK_INJECTIVE,   *)
(*   _DET_MAP, _LIFT_X_ONLY, with the lemmas BEAL_CAL_GS_VSUM_DELTA (sums    *)
(*   against the entries of a unit matrix), BEAL_CAL_GS_SUM_DELTA_NORM and   *)
(*   BEAL_CAL_GS_EMBEDDING_01 (an embedding at the 0 and the 1 of the ring   *)
(*   of integers).                                                           *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - THE FIELD (as Beal/beal_calibration_move.ml): BEAL_CAL_GS_EXISTS_LIFT,  *)
(*   _DET_MAP, _LIFT_X_ONLY are over k:K ring with the type variable K;      *)
(*   everything with an input s is at the type complex, with the hypotheses  *)
(*   beal_spectral_field k /\ beal_spectral_input k emb s. The theorems on   *)
(*   the Gram matrix have no field. The embeddings sg are the elements of    *)
(*   complex_embeddings k, applied to the integers as they are; the degree   *)
(*   of the field is &(extension_degree (subfield_generated k {},k) I).      *)
(* - MATRICES over C are functions idx->idx->complex on index sets of idx    *)
(*   codes, NOT normalized. The operations are those of Library/rmatrix.ml,  *)
(*   applied to plain functions: A * B is                                    *)
(*   rmatrix_mul complex_ring X Y Z A B, A^H is rmatrix_adjoint cnj X Y A,   *)
(*   A^-1 is rmatrix_inv complex_ring X A (0 for a singular matrix), the     *)
(*   determinant is ring_det complex_ring X A, positive definite is          *)
(*   rmatrix_posdef X A of Multivariate/rmatrix_posdef.ml (its argument is   *)
(*   always a normalized matrix here: a Gram matrix or beal_cal_gs_xi),      *)
(*   invertible is ~(ring_det complex_ring X A = Cx(&0)). The results of     *)
(*   these operations are normalized; the matrix of the rows f z of A is     *)
(*   \z y. A (f z) y, the image of M under sg is \i j. sg (M i j), c . A is  *)
(*   \i j. Cx c * A i j; a matrix of four blocks is                          *)
(*   beal_cal_mat_from_blocks, of two blocks of rows ixcase A B, of two      *)
(*   blocks of columns \i. ixcase (A i) (B i); the unit and zero blocks are  *)
(*   written out. The bridge between plain functions and the theorems on     *)
(*   normalized matrices is Beal/beal_lib_hermitian.ml.                      *)
(* - EQUATIONS BETWEEN MATRICES: a literal equation when both sides are      *)
(*   results of these operations (BEAL_CAL_GS_GRAM_ROWS, _GRAM_MUL, _XI_EQ,  *)
(*   _ORTH_PROJ, _GRAM_PROJ, _H_STAR); entry by entry on the index sets when *)
(*   a side is a plain matrix (BEAL_CAL_GS_LIFTED_L_MUL, _ROWS_CIPHER,       *)
(*   _PROJ_EQ, _BASIS_A_HEAD, _SEG_ROWS, _SENT_EQ, and in the hypotheses of  *)
(*   _EXISTS_LIFT and _HEAD_LEN).                                            *)
(* - INDEX SETS are X, Y:idx->bool with FINITE: ixnums 2,                    *)
(*   ixnums (beal_spectral_input_m s), {ixunit}, sums ixsum with ixinl,      *)
(*   ixinr, ixcase; beal_cal_coord m, beal_cal_x_coord m, beal_cal_letter m  *)
(*   as in Beal/beal_calibration_move.ml. A rank function is r:idx->num;     *)
(*   that it is injective is stated on the index set.                        *)
(* - An orthogonalization is a matrix L with beal_cal_gs_orth X Y r A L, the *)
(*   conjunction of five conditions; that there is one is ?L. .., and a      *)
(*   statement for all orthogonalizations is a quantifier over L.            *)
(* - The logarithm is lib_rlog (log (abs x), 0 at 0) in beal_cal_gs_vol,     *)
(*   beal_cal_gs_orth_len and beal_cal_gs_local_j, whose arguments are norms *)
(*   that can vanish for junk matrices; log in beal_cal_gs_toll (the         *)
(*   argument is at least 1) and for log (norm z) with z not 0, log (&n)     *)
(*   with 0 < n.                                                             *)
(* - beal_spectral_input_xi s sg is in Beal/beal_spectral.ml the pair of its *)
(*   rows. Here the matrix on ixnums 2 with these rows is                    *)
(*   beal_cal_gs_xi s sg (normalized), with BEAL_CAL_GS_XI (entries),        *)
(*   _XI_DET (the determinant is beal_spectral_det2) and _XI_INV_FORM (the   *)
(*   form a Xi^-1 a^T is the adjugate expression in beal_spectral_flag_fee). *)
(* - beal_cal_gs_x_enum m is the explicit enumeration of beal_cal_x_coord m  *)
(*   in which the code of i < m goes to i and the code of the j-th padding   *)
(*   row to m + j; it is injective with values below m + 2                   *)
(*   (BEAL_CAL_GS_X_ENUM_INJ, _X_ENUM_LT).                                   *)
(* - In beal_cal_gs_lifted_rank the least upper bound of r on                *)
(*   beal_cal_coord m is written with minimal.                               *)
(* - beal_cal_gs_y, beal_cal_gs_seg, beal_cal_gs_shear_col do not take s or  *)
(*   m; beal_cal_gs_basis_a, beal_cal_gs_backward,                           *)
(*   beal_cal_gs_negative_move, beal_cal_gs_sent, beal_cal_gs_shear_col take *)
(*   k (the ring of the entries).                                            *)
(* Inputs: Beal/beal_calibration_move_bounds.ml (beal_cal_trans,             *)
(* beal_cal_act_neg, beal_cal_moves_api, BEAL_CAL_CIPHER_DET),               *)
(* Beal/beal_calibration_lattice_approximation.ml                            *)
(* (BEAL_CAL_ARCH_APPROX_APPROXIMATE, for BEAL_CAL_GS_APPROX_SENT in part    *)
(* 2), Beal/beal_spectral_support_field.ml (BEAL_SPECTRAL_FIELD_INT_CLAUSES, *)
(* _HOM_CLAUSES: the ring operations of the integers and the embeddings in   *)
(* complex arithmetic), Beal/beal_lib_hermitian.ml, Library/rmatrix.ml,      *)
(* Multivariate/rmatrix_posdef.ml, Tensor/lib_real_log.ml.                   *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 88 of the 89 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_calibration_move_bounds.ml";;
needs "Beal/beal_calibration_lattice_approximation.ml";;
needs "Beal/beal_spectral_support_field.ml";;
needs "Beal/beal_lib_hermitian.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

(* The row Gram matrix A * A^H of a matrix on X x Y *)
let beal_cal_gs_gram = new_definition
 `beal_cal_gs_gram (X:idx->bool) (Y:idx->bool) (A:idx->idx->complex) =
    rmatrix_mul complex_ring X Y X A (rmatrix_adjoint cnj X Y A)`;;

(* The log covolume (over C) *)
let beal_cal_gs_vol = new_definition
 `beal_cal_gs_vol (X:idx->bool) (Y:idx->bool) (A:idx->idx->complex) =
    lib_rlog (norm (ring_det complex_ring X (beal_cal_gs_gram X Y A))) / &2`;;

(* An orthogonalization L of A: eliminate below the diagonal, using rows in  *)
(* order of increasing rank. The conjuncts are the conditions                *)
(* BEAL_CAL_GS_ORTH_INJ, _POS, _DIAG, _TRI, _OFF.                            *)
let beal_cal_gs_orth = new_definition
 `beal_cal_gs_orth (X:idx->bool) (Y:idx->bool) (r:idx->num)
                   (A:idx->idx->complex) (L:idx->idx->complex) <=>
    (!x y. x IN X /\ y IN X /\ r x = r y ==> x = y) /\
    rmatrix_posdef X (beal_cal_gs_gram X Y A) /\
    (!x. x IN X ==> L x x = Cx(&1)) /\
    (!x y. x IN X /\ y IN X /\ r x < r y ==> L x y = Cx(&0)) /\
    (!x y. x IN X /\ y IN X /\ ~(x = y)
           ==> beal_cal_gs_gram X Y (rmatrix_mul complex_ring X X Y L A) x y =
               Cx(&0))`;;

(* The log lengths after elimination *)
let beal_cal_gs_orth_len = new_definition
 `beal_cal_gs_orth_len (X:idx->bool) (Y:idx->bool) (A:idx->idx->complex)
                       (L:idx->idx->complex) (x:idx) =
    lib_rlog (norm (beal_cal_gs_gram X Y
                      (rmatrix_mul complex_ring X X Y L A) x x)) / &2`;;

(* The log-length increment from replicating a row on the Z columns with     *)
(* factor c                                                                  *)
let beal_cal_gs_toll = new_definition
 `beal_cal_gs_toll (w:real) (c:real) =
    log (&1 + c pow 2 * exp (&2 * w)) / &2`;;

let beal_cal_gs_corr = new_definition
 `beal_cal_gs_corr (w:real) (c:real) =
    --(c * exp (&2 * w)) / (&1 + c pow 2 * exp (&2 * w))`;;

(* The lifted L: the blocks L, 0, beal_cal_gs_corr w c . A^-1 and 1 *)
let beal_cal_gs_lifted_l = new_definition
 `beal_cal_gs_lifted_l (m:num) (A:idx->idx->complex) (w:real) (c:real)
                       (L:idx->idx->complex) =
    beal_cal_mat_from_blocks L
      (\(i:idx) (j:idx). Cx(&0))
      (\i j. Cx(beal_cal_gs_corr w c) *
             rmatrix_inv complex_ring (beal_cal_coord m) A i j)
      (\(i:idx) (j:idx). if i = j then Cx(&1) else Cx(&0))`;;

(* The lengths on the full alphabet *)
let beal_cal_gs_lengths = new_definition
 `beal_cal_gs_lengths (m:num) (A:idx->idx->complex) (w:real) (c:real)
                      (L:idx->idx->complex) =
    ixcase (\i. beal_cal_gs_orth_len (beal_cal_coord m) (beal_cal_coord m)
                                     A L i + beal_cal_gs_toll w c)
           (\i:idx. w - beal_cal_gs_toll w c)`;;

(* The rank function on the full alphabet: r on the X letters; on the Z      *)
(* letters one more than the least upper bound of r on beal_cal_coord m      *)
let beal_cal_gs_lifted_rank = new_definition
 `beal_cal_gs_lifted_rank (m:num) (r:idx->num) =
    ixcase r
      (\i:idx. (minimal n. !j. j IN beal_cal_coord m ==> r j <= n) + 1)`;;

(* An explicit enumeration of beal_cal_x_coord m by the numbers below m + 2  *)
let beal_cal_gs_x_enum = new_definition
 `beal_cal_gs_x_enum (m:num) =
    ixcase (\a:idx. @n:num. a = Ixn n) (\b:idx. m + (@n:num. b = Ixn n))`;;

(* A rank function with the first block up front *)
let beal_cal_gs_front = new_definition
 `beal_cal_gs_front (m:num) =
    ixcase (\i:idx. beal_cal_gs_x_enum m i)
           (\j:idx. (m + 2) + (@n:num. j = Ixn n))`;;

(* A rank function with the second block up front *)
let beal_cal_gs_back = new_definition
 `beal_cal_gs_back (m:num) =
    ixcase (\i:idx. 2 + beal_cal_gs_x_enum m i) (\j:idx. @n:num. j = Ixn n)`;;

(* The matrix L of s under sg, on beal_cal_x_coord x ixnums 2 *)
let beal_cal_gs_linear = new_definition
 `beal_cal_gs_linear (s:beal_input) (sg:complex->complex) =
    \(i:idx) (j:idx). sg (beal_cal_mat_vec2 (beal_spectral_input_l_ix s i) j)`;;

let beal_cal_gs_local_j = new_definition
 `beal_cal_gs_local_j (s:beal_input) (sg:complex->complex) =
    lib_rlog (norm (beal_spectral_det2 (beal_spectral_input_xi s sg))) / &2`;;

(* beal_spectral_input_xi s sg as a matrix on ixnums 2 (in                   *)
(* Beal/beal_spectral.ml the matrix is the pair of its rows)                 *)
let beal_cal_gs_xi = new_definition
 `beal_cal_gs_xi (s:beal_input) (sg:complex->complex) =
    RESTRICTION (ixnums 2) (\i. RESTRICTION (ixnums 2)
      (\j. beal_cal_mat_vec2
             (beal_cal_mat_vec2 (beal_spectral_input_xi s sg) i) j))`;;

(* C = [I, -L] by columns (L is beal_cal_gs_linear s sg)                     *)
let beal_cal_gs_c = new_definition
 `beal_cal_gs_c (s:beal_input) (sg:complex->complex) =
    \(i:idx). ixcase (\j:idx. if i = j then Cx(&1) else Cx(&0))
                     (\j:idx. --(beal_cal_gs_linear s sg i j))`;;

(* Y = [0, I] by columns, on ixnums 2 x beal_cal_coord *)
let beal_cal_gs_y = new_definition
 `beal_cal_gs_y =
    \(i:idx). ixcase (\j:idx. Cx(&0))
                     (\j:idx. if i = j then Cx(&1) else Cx(&0))`;;

(* H = Xi^-1 * L^H, on ixnums 2 x beal_cal_x_coord *)
let beal_cal_gs_h = new_definition
 `beal_cal_gs_h (s:beal_input) (sg:complex->complex) =
    rmatrix_mul complex_ring (ixnums 2) (ixnums 2)
      (beal_cal_x_coord (beal_spectral_input_m s))
      (rmatrix_inv complex_ring (ixnums 2) (beal_cal_gs_xi s sg))
      (rmatrix_adjoint cnj (beal_cal_x_coord (beal_spectral_input_m s))
                       (ixnums 2) (beal_cal_gs_linear s sg))`;;

(* The matrix Y + H * C: the orthogonal residual of Y after eliminating C,   *)
(* on ixnums 2 x beal_cal_coord                                              *)
let beal_cal_gs_proj = new_definition
 `beal_cal_gs_proj (s:beal_input) (sg:complex->complex) =
    rmatrix_add complex_ring (ixnums 2)
      (beal_cal_coord (beal_spectral_input_m s))
      beal_cal_gs_y
      (rmatrix_mul complex_ring (ixnums 2)
         (beal_cal_x_coord (beal_spectral_input_m s))
         (beal_cal_coord (beal_spectral_input_m s))
         (beal_cal_gs_h s sg) (beal_cal_gs_c s sg))`;;

(* The image of beal_cal_cipher_flag k s v under sg *)
let beal_cal_gs_basis_a = new_definition
 `beal_cal_gs_basis_a (k:complex ring) (s:beal_input) (v:complex->bool)
                      (sg:complex->complex) =
    \(i:idx) (j:idx). sg (beal_cal_cipher_flag k s v i j)`;;

(* The map of ixsum (beal_cal_x_coord m) {ixunit} into beal_cal_coord m *)
let beal_cal_gs_seg = new_definition
 `beal_cal_gs_seg = ixcase (\i:idx. ixinl i) (\u:idx. ixinr (Ixn 0))`;;

(* The first row of the flag at v, cast into C                               *)
let beal_cal_gs_alpha = new_definition
 `beal_cal_gs_alpha (s:beal_input) (v:complex->bool) =
    \i:idx. Cx(real_of_int
                (beal_cal_mat_vec2
                   (beal_spectral_flag_alpha (beal_spectral_input_flag s v))
                   i))`;;

(* The 1 by 2 matrix with the row beal_cal_gs_alpha s v *)
let beal_cal_gs_flg = new_definition
 `beal_cal_gs_flg (s:beal_input) (v:complex->bool) =
    \(u:idx). beal_cal_gs_alpha s v`;;

(* The blocks of rows 0 and (n - 1) . 1, on beal_cal_x_coord x ixnums 2      *)
let beal_cal_gs_shear_col = new_definition
 `beal_cal_gs_shear_col (k:complex ring) (n:num) =
    ixcase (\(i:idx) (j:idx). ring_0 (ring_of_integers k))
           (\(i:idx) (j:idx).
                if i = j
                then ring_sub (ring_of_integers k)
                              (ring_of_num (ring_of_integers k) n)
                              (ring_1 (ring_of_integers k))
                else ring_0 (ring_of_integers k))`;;

(* The matrix with the blocks 1, beal_cal_gs_shear_col k n, [B, 1] (by       *)
(* columns) and n . 1, times beal_cal_cipher k s                             *)
let beal_cal_gs_backward = new_definition
 `beal_cal_gs_backward (k:complex ring) (s:beal_input) (n:num)
                       (B:idx->idx->complex) =
    rmatrix_mul (ring_of_integers k)
      (beal_cal_coord (beal_spectral_input_m s))
      (beal_cal_coord (beal_spectral_input_m s))
      (beal_cal_coord (beal_spectral_input_m s))
      (beal_cal_mat_from_blocks
         (\(i:idx) (j:idx). if i = j then ring_1 (ring_of_integers k)
                            else ring_0 (ring_of_integers k))
         (beal_cal_gs_shear_col k n)
         (\(i:idx). ixcase (B i)
                      (\j:idx. if i = j then ring_1 (ring_of_integers k)
                               else ring_0 (ring_of_integers k)))
         (\(i:idx) (j:idx). if i = j then ring_of_num (ring_of_integers k) n
                            else ring_0 (ring_of_integers k)))
      (beal_cal_cipher k s)`;;

(* The triple (N,A,mat) for the negative move *)
let beal_cal_gs_negative_move = new_definition
 `beal_cal_gs_negative_move (k:complex ring) (s:beal_input) (n:num)
                            (B:idx->idx->complex) =
    (n,
     (\(i:idx). ixcase (B i)
                  (\j:idx. if i = j then ring_1 (ring_of_integers k)
                           else ring_0 (ring_of_integers k))),
     beal_cal_gs_backward k s n B)`;;

(* The last two rows of the image of beal_cal_gs_backward k s n B under sg   *)
let beal_cal_gs_sent = new_definition
 `beal_cal_gs_sent (k:complex ring) (s:beal_input) (n:num)
                   (B:idx->idx->complex) (sg:complex->complex) =
    \(i:idx) (j:idx). sg (beal_cal_gs_backward k s n B (ixinr i) j)`;;

(* ------------------------------------------------------------------------- *)
(* Unfoldings and first properties of the definitions.                       *)
(* ------------------------------------------------------------------------- *)

(* The entries of the Gram matrix *)
let BEAL_CAL_GS_GRAM_COMPONENT = prove
 (`!X Y (A:idx->idx->complex) x x'.
        FINITE Y /\ x IN X /\ x' IN X
        ==> beal_cal_gs_gram X Y A x x' =
            vsum Y (\y. A x y * cnj (A x' y))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cal_gs_gram; BEAL_HERMITIAN_MUL_COMPONENT] THEN
  MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[RMATRIX_ADJOINT_COMPONENT]);;

(* The Gram matrix is a normalized matrix on X x X (Library/rmatrix.ml) *)
let BEAL_CAL_GS_GRAM_RMATRIX = prove
 (`!X Y (A:idx->idx->complex).
        beal_cal_gs_gram X Y A IN rmatrix complex_ring X X`,
  REWRITE_TAC[beal_cal_gs_gram; RMATRIX_MUL]);;

(* The Gram matrix depends on the entries on X x Y only *)
let BEAL_CAL_GS_GRAM_CONG = prove
 (`!X Y (A:idx->idx->complex) A'.
        (!x y. x IN X /\ y IN Y ==> A x y = A' x y)
        ==> beal_cal_gs_gram X Y A = beal_cal_gs_gram X Y A'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_cal_gs_gram] THEN
  MATCH_MP_TAC BEAL_HERMITIAN_MUL_CONG THEN
  ASM_SMT_TAC[BEAL_HERMITIAN_ADJOINT_CONG]);;

(* The log covolume depends on the entries on X x Y only *)
let BEAL_CAL_GS_VOL_CONG = prove
 (`!X Y (A:idx->idx->complex) A'.
        (!x y. x IN X /\ y IN Y ==> A x y = A' x y)
        ==> beal_cal_gs_vol X Y A = beal_cal_gs_vol X Y A'`,
  ASM_SMT_TAC[beal_cal_gs_vol; BEAL_CAL_GS_GRAM_CONG]);;

let BEAL_CAL_GS_ORTH_INJ = prove
 (`!X Y (r:idx->num) A L.
        beal_cal_gs_orth X Y r A L
        ==> (!x y. x IN X /\ y IN X /\ r x = r y ==> x = y)`,
  ASM_SMT_TAC[beal_cal_gs_orth]);;

let BEAL_CAL_GS_ORTH_POS = prove
 (`!X Y (r:idx->num) A L.
        beal_cal_gs_orth X Y r A L
        ==> rmatrix_posdef X (beal_cal_gs_gram X Y A)`,
  ASM_SMT_TAC[beal_cal_gs_orth]);;

let BEAL_CAL_GS_ORTH_DIAG = prove
 (`!X Y (r:idx->num) A L.
        beal_cal_gs_orth X Y r A L
        ==> (!x. x IN X ==> L x x = Cx(&1))`,
  ASM_SMT_TAC[beal_cal_gs_orth]);;

let BEAL_CAL_GS_ORTH_TRI = prove
 (`!X Y (r:idx->num) A L.
        beal_cal_gs_orth X Y r A L
        ==> (!x y. x IN X /\ y IN X /\ r x < r y ==> L x y = Cx(&0))`,
  ASM_SMT_TAC[beal_cal_gs_orth]);;

let BEAL_CAL_GS_ORTH_OFF = prove
 (`!X Y (r:idx->num) A L.
        beal_cal_gs_orth X Y r A L
        ==> (!x y. x IN X /\ y IN X /\ ~(x = y)
                   ==> beal_cal_gs_gram X Y
                         (rmatrix_mul complex_ring X X Y L A) x y = Cx(&0))`,
  ASM_SMT_TAC[beal_cal_gs_orth]);;

(* The entries of beal_cal_gs_lifted_l by blocks *)
let BEAL_CAL_GS_LIFTED_L_CLAUSES = prove
 (`(!(m:num) A w c L i j.
        beal_cal_gs_lifted_l m A w c L (ixinl i) (ixinl j) = L i j) /\
   (!(m:num) A w c L i j.
        beal_cal_gs_lifted_l m A w c L (ixinl i) (ixinr j) = Cx(&0)) /\
   (!(m:num) A w c L i j.
        beal_cal_gs_lifted_l m A w c L (ixinr i) (ixinl j) =
        Cx(beal_cal_gs_corr w c) *
        rmatrix_inv complex_ring (beal_cal_coord m) A i j) /\
   (!(m:num) A w c L i j.
        beal_cal_gs_lifted_l m A w c L (ixinr i) (ixinr j) =
        if i = j then Cx(&1) else Cx(&0))`,
  REWRITE_TAC[beal_cal_gs_lifted_l; BEAL_CAL_MAT_FROM_BLOCKS]);;

(* The values of beal_cal_gs_lengths *)
let BEAL_CAL_GS_LENGTHS_CLAUSES = prove
 (`(!(m:num) A w c L i.
        beal_cal_gs_lengths m A w c L (ixinl i) =
        beal_cal_gs_orth_len (beal_cal_coord m) (beal_cal_coord m) A L i +
        beal_cal_gs_toll w c) /\
   (!(m:num) A w c L i.
        beal_cal_gs_lengths m A w c L (ixinr i) = w - beal_cal_gs_toll w c)`,
  REWRITE_TAC[beal_cal_gs_lengths; TR_BASIC_IXCASE]);;

(* The values of beal_cal_gs_lifted_rank *)
let BEAL_CAL_GS_LIFTED_RANK_CLAUSES = prove
 (`(!(m:num) (r:idx->num) i. beal_cal_gs_lifted_rank m r (ixinl i) = r i) /\
   (!(m:num) (r:idx->num) i.
        beal_cal_gs_lifted_rank m r (ixinr i) =
        (minimal n. !j. j IN beal_cal_coord m ==> r j <= n) + 1)`,
  REWRITE_TAC[beal_cal_gs_lifted_rank; TR_BASIC_IXCASE]);;

(* The Z letters have a rank above the ranks of all X letters                *)
let BEAL_CAL_GS_LIFTED_RANK_LT = prove
 (`!(m:num) (r:idx->num) i j.
        j IN beal_cal_coord m
        ==> beal_cal_gs_lifted_rank m r (ixinl j) <
            beal_cal_gs_lifted_rank m r (ixinr i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[BEAL_CAL_GS_LIFTED_RANK_CLAUSES] THEN
  MP_TAC(ISPECL [`r:idx->num`; `beal_cal_coord m`] UPPER_BOUND_FINITE_SET) THEN
  ASM_SMT_TAC[BEAL_CAL_COORD_FINITE; MINIMAL]);;

(* The values of the enumeration of beal_cal_x_coord m *)
let BEAL_CAL_GS_X_ENUM = prove
 (`(!(m:num) (a:num). beal_cal_gs_x_enum m (ixinl (Ixn a)) = a) /\
   (!(m:num) (b:num). beal_cal_gs_x_enum m (ixinr (Ixn b)) = m + b)`,
  REWRITE_TAC[beal_cal_gs_x_enum; TR_BASIC_IXCASE; TR_BASIC_IDX_INJ] THEN
  REWRITE_TAC[prove(`!a:num. (@n. a = n) = a`,
    GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
    MESON_TAC[])]);;

(* The enumeration: values below m + 2, injective on beal_cal_x_coord m *)
let BEAL_CAL_GS_X_ENUM_LT = prove
 (`!(m:num) i. i IN beal_cal_x_coord m ==> beal_cal_gs_x_enum m i < m + 2`,
  ASM_SMT_TAC[beal_cal_x_coord; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS;
    BEAL_CAL_GS_X_ENUM]);;

let BEAL_CAL_GS_X_ENUM_INJ = prove
 (`!(m:num) i j.
        i IN beal_cal_x_coord m /\ j IN beal_cal_x_coord m /\
        beal_cal_gs_x_enum m i = beal_cal_gs_x_enum m j
        ==> i = j`,
  ASM_SMT_TAC[beal_cal_x_coord; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS;
    BEAL_CAL_GS_X_ENUM]);;

(* The values of beal_cal_gs_front *)
let BEAL_CAL_GS_FRONT_CLAUSES = prove
 (`(!(m:num) i. beal_cal_gs_front m (ixinl i) = beal_cal_gs_x_enum m i) /\
   (!(m:num) (b:num). beal_cal_gs_front m (ixinr (Ixn b)) = (m + 2) + b)`,
  REWRITE_TAC[beal_cal_gs_front; TR_BASIC_IXCASE; TR_BASIC_IDX_INJ] THEN
  REWRITE_TAC[prove(`!a:num. (@n. a = n) = a`,
    GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
    MESON_TAC[])]);;

(* The values of beal_cal_gs_back *)
let BEAL_CAL_GS_BACK_CLAUSES = prove
 (`(!(m:num) i. beal_cal_gs_back m (ixinl i) = 2 + beal_cal_gs_x_enum m i) /\
   (!(m:num) (b:num). beal_cal_gs_back m (ixinr (Ixn b)) = b)`,
  REWRITE_TAC[beal_cal_gs_back; TR_BASIC_IXCASE; TR_BASIC_IDX_INJ] THEN
  REWRITE_TAC[prove(`!a:num. (@n. a = n) = a`,
    GEN_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC[] THEN
    MESON_TAC[])]);;

(* The entries of beal_cal_gs_linear *)
let BEAL_CAL_GS_LINEAR = prove
 (`!s sg i j.
        beal_cal_gs_linear s sg i j =
        sg (beal_cal_mat_vec2 (beal_spectral_input_l_ix s i) j)`,
  REWRITE_TAC[beal_cal_gs_linear]);;

(* The entries of beal_cal_gs_xi s sg *)
let BEAL_CAL_GS_XI = prove
 (`!s sg i j.
        i IN ixnums 2 /\ j IN ixnums 2
        ==> beal_cal_gs_xi s sg i j =
            beal_cal_mat_vec2
              (beal_cal_mat_vec2 (beal_spectral_input_xi s sg) i) j`,
  SIMP_TAC[beal_cal_gs_xi; RMATRIX_RESTRICTION_COMPONENT]);;

(* beal_cal_gs_xi s sg is a normalized matrix on ixnums 2 x ixnums 2 *)
let BEAL_CAL_GS_XI_RMATRIX = prove
 (`!s sg. beal_cal_gs_xi s sg IN rmatrix complex_ring (ixnums 2) (ixnums 2)`,
  REWRITE_TAC[beal_cal_gs_xi; RMATRIX_RESTRICTION_COMPLEX]);;

(* Its determinant is the determinant of the pair of rows                    *)
let BEAL_CAL_GS_XI_DET = prove
 (`!s sg. ring_det complex_ring (ixnums 2) (beal_cal_gs_xi s sg) =
          beal_spectral_det2 (beal_spectral_input_xi s sg)`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS
   `ring_det complex_ring (ixnums 2)
      (\i j. beal_cal_mat_vec2
               (beal_cal_mat_vec2 (beal_spectral_input_xi s sg) i) j)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RING_DET_EQ THEN SIMP_TAC[BEAL_CAL_GS_XI]; ALL_TAC] THEN
  SIMP_TAC[ixnums; RING_DET_REINDEX; FINITE_NUMSEG_LT; TR_BASIC_IDX_INJ] THEN
  ASM_SMT_TAC[RING_DET_NUMSEG_LT_2; COMPLEX_RING_CLAUSES; beal_cal_mat_vec2;
    beal_spectral_det2; COMPLEX_RING_SUB]);;

(* The quadratic form of the inverse of beal_cal_gs_xi s sg at a vector al,  *)
(* in the form of beal_spectral_flag_fee in Beal/beal_spectral.ml (a M^-1    *)
(* a^T written with the adjugate; both sides are 0 when the determinant      *)
(* vanishes)                                                                 *)
let BEAL_CAL_GS_XI_INV_FORM = prove
 (`!s sg (al:complex#complex).
        vsum (ixnums 2)
             (\b. vsum (ixnums 2)
                       (\a. beal_cal_mat_vec2 al a *
                            rmatrix_inv complex_ring (ixnums 2)
                              (beal_cal_gs_xi s sg) a b) *
                  beal_cal_mat_vec2 al b) =
        (FST al pow 2 * SND(SND(beal_spectral_input_xi s sg)) -
         FST al * SND al *
         (SND(FST(beal_spectral_input_xi s sg)) +
          FST(SND(beal_spectral_input_xi s sg))) +
         SND al pow 2 * FST(FST(beal_spectral_input_xi s sg))) /
        beal_spectral_det2 (beal_spectral_input_xi s sg)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `Ixn 0 IN ixnums 2 /\ Ixn 1 IN ixnums 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TR_BASIC_IN_IXNUMS; TR_BASIC_IDX_INJ] THEN
    MESON_TAC[ARITH_RULE `0 < 2 /\ 1 < 2`];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_HERMITIAN_VSUM_IXNUMS_2; BEAL_HERMITIAN_INV_2;
    BEAL_CAL_GS_XI_DET; BEAL_CAL_GS_XI] THEN
  REWRITE_TAC[beal_cal_mat_vec2; TR_BASIC_IDX_INJ] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[complex_div] THEN
  CONV_TAC COMPLEX_RING);;

(* The entries of beal_cal_gs_c by blocks *)
let BEAL_CAL_GS_C_CLAUSES = prove
 (`(!s sg i j. beal_cal_gs_c s sg i (ixinl j) =
               if i = j then Cx(&1) else Cx(&0)) /\
   (!s sg i j. beal_cal_gs_c s sg i (ixinr j) =
               --(sg (beal_cal_mat_vec2 (beal_spectral_input_l_ix s i) j)))`,
  REWRITE_TAC[beal_cal_gs_c; TR_BASIC_IXCASE; beal_cal_gs_linear]);;

(* The entries of beal_cal_gs_y by blocks *)
let BEAL_CAL_GS_Y_CLAUSES = prove
 (`(!i j. beal_cal_gs_y i (ixinl j) = Cx(&0)) /\
   (!i j. beal_cal_gs_y i (ixinr j) = if i = j then Cx(&1) else Cx(&0))`,
  REWRITE_TAC[beal_cal_gs_y; TR_BASIC_IXCASE]);;

(* The entries of beal_cal_gs_basis_a *)
let BEAL_CAL_GS_BASIS_A = prove
 (`!k s v sg i j.
        beal_cal_gs_basis_a k s v sg i j = sg (beal_cal_cipher_flag k s v i j)`,
  REWRITE_TAC[beal_cal_gs_basis_a]);;

(* The values of beal_cal_gs_seg *)
let BEAL_CAL_GS_SEG_CLAUSES = prove
 (`(!i. beal_cal_gs_seg (ixinl i) = ixinl i) /\
   (!u. beal_cal_gs_seg (ixinr u) = ixinr (Ixn 0))`,
  REWRITE_TAC[beal_cal_gs_seg; TR_BASIC_IXCASE]);;

(* The two components of beal_cal_gs_alpha *)
let BEAL_CAL_GS_ALPHA = prove
 (`(!s v. beal_cal_gs_alpha s v (Ixn 0) =
          Cx(real_of_int
              (FST(beal_spectral_flag_alpha (beal_spectral_input_flag s v))))) /\
   (!s v. beal_cal_gs_alpha s v (Ixn 1) =
          Cx(real_of_int
              (SND(beal_spectral_flag_alpha (beal_spectral_input_flag s v)))))`,
  ASM_SMT_TAC[beal_cal_gs_alpha; beal_cal_mat_vec2]);;

(* The entries of beal_cal_gs_flg *)
let BEAL_CAL_GS_FLG = prove
 (`!s v u j. beal_cal_gs_flg s v u j = beal_cal_gs_alpha s v j`,
  REWRITE_TAC[beal_cal_gs_flg]);;

(* The entries of beal_cal_gs_backward k s n B are integers of k *)
let BEAL_CAL_GS_BACKWARD_INTEGER = prove
 (`!k s (n:num) B i j.
        i IN beal_cal_coord (beal_spectral_input_m s) /\
        j IN beal_cal_coord (beal_spectral_input_m s)
        ==> beal_cal_gs_backward k s n B i j IN
            ring_carrier (ring_of_integers k)`,
  SIMP_TAC[beal_cal_gs_backward; RMATRIX_MUL_COMPONENT; RING_SUM]);;

(* The components of beal_cal_gs_negative_move k s n B *)
let BEAL_CAL_GS_NEGATIVE_MOVE_CLAUSES = prove
 (`!k s (n:num) B.
        beal_cal_trans_n (beal_cal_gs_negative_move k s n B) = n /\
        beal_cal_trans_a (beal_cal_gs_negative_move k s n B) =
        (\i. ixcase (B i)
               (\j. if i = j then ring_1 (ring_of_integers k)
                    else ring_0 (ring_of_integers k))) /\
        beal_cal_trans_mat (beal_cal_gs_negative_move k s n B) =
        beal_cal_gs_backward k s n B`,
  REWRITE_TAC[beal_cal_gs_negative_move; BEAL_CAL_TRANS_CLAUSES]);;

(* The entries of beal_cal_gs_sent *)
let BEAL_CAL_GS_SENT = prove
 (`!k s (n:num) B sg i j.
        beal_cal_gs_sent k s n B sg i j =
        sg (beal_cal_gs_backward k s n B (ixinr i) j)`,
  REWRITE_TAC[beal_cal_gs_sent]);;

(* ------------------------------------------------------------------------- *)
(* The Gram matrix: orthogonalization with a given order of rows.            *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_GS_NORM_GRAM_APPLY = prove
 (`!X Y (A:idx->idx->complex) x.
        FINITE Y /\ x IN X
        ==> norm (beal_cal_gs_gram X Y A x x) =
            sum Y (\y. norm (A x y) pow 2)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_CAL_GS_GRAM_COMPONENT; COMPLEX_MUL_CNJ;
    GSYM CX_POW] THEN
  ASM_SMT_TAC[VSUM_CX; COMPLEX_NORM_CX; SUM_POS_LE; REAL_LE_POW_2]);;

(* The Gram matrix of the rows f z of A (f maps Z into X) *)
let BEAL_CAL_GS_GRAM_ROWS = prove
 (`!X Y Z (A:idx->idx->complex) f.
        (!z. z IN Z ==> f z IN X)
        ==> beal_cal_gs_gram Z Y (\z y. A (f z) y) =
            rmatrix_reindex f f Z Z (beal_cal_gs_gram X Y A)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_gs_gram; rmatrix_reindex; rmatrix_mul;
              RMATRIX_RESTRICTION_EQ] THEN
  MAP_EVERY X_GEN_TAC [`z:idx`; `z':idx`] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[RMATRIX_RESTRICTION_COMPONENT] THEN
  ASM_SMT_TAC[RING_SUM_EQ; RMATRIX_ADJOINT_COMPONENT]);;

(* The Gram matrix of a product (L on W x X, A on X x Y; W may be infinite) *)
let BEAL_CAL_GS_GRAM_MUL = prove
 (`!W X Y (L:idx->idx->complex) (A:idx->idx->complex).
        FINITE X /\ FINITE Y
        ==> beal_cal_gs_gram W Y (rmatrix_mul complex_ring W X Y L A) =
            rmatrix_mul complex_ring W X W
              (rmatrix_mul complex_ring W X X L (beal_cal_gs_gram X Y A))
              (rmatrix_adjoint cnj W X L)`,
  ASM_SMT_TAC[beal_cal_gs_gram; BEAL_HERMITIAN_ADJOINT_MUL;
    BEAL_HERMITIAN_MUL_ASSOC]);;

(* The Gram matrix of a matrix with determinant not 0 is positive definite *)
let BEAL_CAL_GS_GRAM_POS = prove
 (`!X (A:idx->idx->complex).
        FINITE X /\ ~(ring_det complex_ring X A = Cx(&0))
        ==> rmatrix_posdef X (beal_cal_gs_gram X X A)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`X:idx->bool`; `rmatrix_1 complex_ring (X:idx->bool)`;
                 `A:idx->idx->complex`] BEAL_HERMITIAN_POSDEF_CONJ) THEN
  ASM_SIMP_TAC[RMATRIX_POSDEF_1] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[beal_cal_gs_gram] THEN
  MATCH_MP_TAC BEAL_HERMITIAN_MUL_CONG THEN REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_HERMITIAN_MUL_COMPONENT] THEN
  TRANS_TAC EQ_TRANS
   `vsum (X:idx->bool)
         (\q. if q = l then (A:idx->idx->complex) i l else vec 0)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ; RMATRIX_1_COMPONENT; COMPLEX_RING_CLAUSES;
     COMPLEX_MUL_RID; COMPLEX_MUL_RZERO; COMPLEX_VEC_0];
    ASM_REWRITE_TAC[VSUM_DELTA]]);;

let BEAL_CAL_GS_DET_GRAM_MUL = prove
 (`!X Y (L:idx->idx->complex) (A:idx->idx->complex).
        FINITE X /\ FINITE Y /\ ring_det complex_ring X L = Cx(&1)
        ==> ring_det complex_ring X
              (beal_cal_gs_gram X Y (rmatrix_mul complex_ring X X Y L A)) =
            ring_det complex_ring X (beal_cal_gs_gram X Y A)`,
  ASM_SIMP_TAC[BEAL_CAL_GS_GRAM_MUL; BEAL_HERMITIAN_DET_MUL;
    COMPLEX_RING_CLAUSES; IN_UNIV; BEAL_HERMITIAN_DET_ADJOINT; CNJ_CX;
    COMPLEX_MUL_LID; COMPLEX_MUL_RID]);;

let BEAL_CAL_GS_VOL_ZERO = prove
 (`!X (A:idx->idx->complex).
        FINITE X /\ ring_det complex_ring X A = Cx(&1)
        ==> beal_cal_gs_vol X X A = &0`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[beal_cal_gs_vol; beal_cal_gs_gram; BEAL_HERMITIAN_DET_MUL;
               COMPLEX_RING_CLAUSES; IN_UNIV; BEAL_HERMITIAN_DET_ADJOINT] THEN
  ASM_SMT_TAC[CNJ_CX; COMPLEX_MUL_LID; COMPLEX_NORM_CX; lib_rlog; LOG_1]);;

(* There is an orthogonalization *)
let BEAL_CAL_GS_ORTH_EXISTS = prove
 (`!X Y (r:idx->num) (A:idx->idx->complex).
        FINITE X /\ FINITE Y /\
        (!x y. x IN X /\ y IN X /\ r x = r y ==> x = y) /\
        rmatrix_posdef X (beal_cal_gs_gram X Y A)
        ==> ?L. beal_cal_gs_orth X Y r A L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`X:idx->bool`; `r:idx->num`;
                 `beal_cal_gs_gram X Y (A:idx->idx->complex)`]
    BEAL_HERMITIAN_LDL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  ASM_SIMP_TAC[beal_cal_gs_orth; BEAL_CAL_GS_GRAM_MUL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let BEAL_CAL_GS_ORTH_DET = prove
 (`!X Y (r:idx->num) A L.
        FINITE X /\ FINITE Y /\ beal_cal_gs_orth X Y r A L
        ==> ring_det complex_ring X L = Cx(&1)`,
  ASM_SMT_TAC[BEAL_HERMITIAN_DET_TRIANGULAR; BEAL_CAL_GS_ORTH_INJ;
    BEAL_CAL_GS_ORTH_TRI; CPRODUCT_EQ_1; BEAL_CAL_GS_ORTH_DIAG]);;

let BEAL_CAL_GS_ORTH_NZ = prove
 (`!X Y (r:idx->num) A L x.
        FINITE X /\ FINITE Y /\ beal_cal_gs_orth X Y r A L /\ x IN X
        ==> &0 < norm (beal_cal_gs_gram X Y
                         (rmatrix_mul complex_ring X X Y L A) x x)`,
  ASM_SMT_TAC[BEAL_HERMITIAN_POSDEF_CONJ; BEAL_CAL_GS_ORTH_POS;
    BEAL_CAL_GS_ORTH_DET; BEAL_CAL_GS_GRAM_MUL; RMATRIX_POSDEF_DIAGONAL;
    COMPLEX_NORM_NZ; RE_CX]);;

let BEAL_CAL_GS_ORTH_NORM = prove
 (`!X Y (r:idx->num) A L x.
        FINITE X /\ FINITE Y /\ beal_cal_gs_orth X Y r A L /\ x IN X
        ==> sum Y (\y. norm (rmatrix_mul complex_ring X X Y L A x y) pow 2) =
            exp (&2 * beal_cal_gs_orth_len X Y A L x)`,
  ASM_SMT_TAC[BEAL_CAL_GS_ORTH_NZ; beal_cal_gs_orth_len; lib_rlog;
    BEAL_CAL_GS_NORM_GRAM_APPLY; EXP_LOG]);;

let BEAL_CAL_GS_ORTH_TOTAL = prove
 (`!X Y (r:idx->num) A L.
        FINITE X /\ FINITE Y /\ beal_cal_gs_orth X Y r A L
        ==> sum X (\x. beal_cal_gs_orth_len X Y A L x) = beal_cal_gs_vol X Y A`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_cal_gs_orth_len; beal_cal_gs_vol] THEN
  MP_TAC(SPEC_ALL BEAL_CAL_GS_ORTH_DET) THEN
  ASM_SMT_TAC[BEAL_CAL_GS_DET_GRAM_MUL; BEAL_HERMITIAN_DET_TRIANGULAR;
    BEAL_CAL_GS_ORTH_INJ; BEAL_CAL_GS_ORTH_OFF; BEAL_CAL_GS_ORTH_NZ;
    NORM_CPRODUCT; PRODUCT_POS_LT; LIB_RLOG_POS; LOG_PRODUCT; real_div; SUM_RMUL;
    SUM_EQ]);;

(* The sum of the lengths over an initial segment (f from Z into X           *)
(* injective; the rows outside the range of f come later)                    *)
let BEAL_CAL_GS_ORTH_INITIAL = prove
 (`!X Y Z (r:idx->num) A L f.
        FINITE X /\ FINITE Y /\ FINITE Z /\ beal_cal_gs_orth X Y r A L /\
        (!z. z IN Z ==> f z IN X) /\
        (!z z'. z IN Z /\ z' IN Z /\ f z = f z' ==> z = z') /\
        (!z y. z IN Z /\ y IN X /\ ~(y IN IMAGE f Z) ==> r (f z) < r y)
        ==> sum Z (\z. beal_cal_gs_orth_len X Y A L (f z)) =
            beal_cal_gs_vol Z Y (\z y. A (f z) y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `A' = \(z:idx) (y:idx). (A:idx->idx->complex) (f z) y` THEN
  ABBREV_TAC `L' = \(z:idx) (z':idx). (L:idx->idx->complex) (f z) (f z')` THEN
  SUBGOAL_THEN
   `!z y. z IN Z /\ y IN (Y:idx->bool)
          ==> rmatrix_mul complex_ring Z Z Y (L':idx->idx->complex)
                          (A':idx->idx->complex) z y =
              rmatrix_mul complex_ring X X Y (L:idx->idx->complex)
                          (A:idx->idx->complex) ((f:idx->idx) z) y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_HERMITIAN_MUL_COMPONENT] THEN
    MAP_EVERY EXPAND_TAC ["A'"; "L'"] THEN
    TRANS_TAC EQ_TRANS
     `vsum (IMAGE (f:idx->idx) Z)
           (\x. (L:idx->idx->complex) (f (z:idx)) x *
                (A:idx->idx->complex) x y)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[VSUM_IMAGE; o_DEF];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE]; ALL_TAC] THEN
      ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0; BEAL_CAL_GS_ORTH_TRI]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cal_gs_gram Z Y
      (rmatrix_mul complex_ring Z Z Y (L':idx->idx->complex)
                   (A':idx->idx->complex)) =
    rmatrix_reindex (f:idx->idx) f Z Z
      (beal_cal_gs_gram X Y
         (rmatrix_mul complex_ring X X Y (L:idx->idx->complex)
                      (A:idx->idx->complex)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CAL_GS_GRAM_ROWS; BEAL_CAL_GS_GRAM_CONG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cal_gs_orth Z Y (\z:idx. (r:idx->num) ((f:idx->idx) z))
                     (A':idx->idx->complex) (L':idx->idx->complex)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_cal_gs_orth] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [beal_cal_gs_orth]) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[];
      EXPAND_TAC "A'" THEN
      MP_TAC(SPEC_ALL BEAL_CAL_GS_GRAM_ROWS) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RMATRIX_POSDEF_REINDEX THEN
      EXISTS_TAC `X:idx->bool` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE];
      EXPAND_TAC "L'" THEN ASM_SIMP_TAC[];
      EXPAND_TAC "L'" THEN ASM_SIMP_TAC[];
      ASM_SMT_TAC[RMATRIX_REINDEX_COMPONENT]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_CAL_GS_ORTH_TOTAL; beal_cal_gs_orth_len;
    RMATRIX_REINDEX_COMPONENT]);;

(* ------------------------------------------------------------------------- *)
(* Lift lengths on the X alphabet to the full alphabet. The matrix has the   *)
(* blocks [A cA; 0 I], with c = 0 in the pure and negative moves and c = 1   *)
(* in the mixed move.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_CAL_GS_TOLL_ZERO = prove
 (`!w. beal_cal_gs_toll w (&0) = &0`,
  ASM_SMT_TAC[beal_cal_gs_toll; LOG_1]);;

let BEAL_CAL_GS_EXP_TOLL = prove
 (`!w c. exp (&2 * beal_cal_gs_toll w c) = &1 + c pow 2 * exp (&2 * w)`,
  ASM_SMT_TAC[beal_cal_gs_toll; EXP_LOG; REAL_LE_MUL; REAL_LE_POW_2;
    REAL_EXP_POS_LE]);;

let BEAL_CAL_GS_CORR_NORM = prove
 (`!w c. beal_cal_gs_corr w c pow 2 +
         (beal_cal_gs_corr w c * c + &1) pow 2 * exp (&2 * w) =
         exp (&2 * (w - beal_cal_gs_toll w c))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_SUB_LDISTRIB; REAL_EXP_SUB; BEAL_CAL_GS_EXP_TOLL;
    beal_cal_gs_corr] THEN
  MP_TAC(SPEC `&2 * w` REAL_EXP_POS_LT) THEN
  SPEC_TAC(`exp (&2 * w)`,`e:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &1 + c pow 2 * e` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_POW_2];
    CONV_TAC REAL_FIELD]);;

(* Sums against the entries of a unit matrix (in the four forms that the     *)
(* block computations produce)                                               *)
let BEAL_CAL_GS_VSUM_DELTA = prove
 (`(!(s:idx->bool) a (f:idx->complex).
        vsum s (\l. (if a = l then Cx(&1) else Cx(&0)) * f l) =
        if a IN s then f a else Cx(&0)) /\
   (!(s:idx->bool) a (f:idx->complex).
        vsum s (\l. f l * (if l = a then Cx(&1) else Cx(&0))) =
        if a IN s then f a else Cx(&0)) /\
   (!(s:idx->bool) a (f:idx->complex).
        vsum s (\l. (if l = a then Cx(&1) else Cx(&0)) * f l) =
        if a IN s then f a else Cx(&0)) /\
   (!(s:idx->bool) a (f:idx->complex).
        vsum s (\l. f l * (if a = l then Cx(&1) else Cx(&0))) =
        if a IN s then f a else Cx(&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_DELTA_MUL;
    GSYM VSUM_COMPLEX_DELTA] THEN ASM_SMT_TAC[EQ_SYM_EQ]);;

(* The lifted L times the matrix [A cA; 0 I] (an equation between matrices   *)
(* on beal_cal_letter m: stated entry by entry; c . A is \i j. Cx c * A i j) *)
let BEAL_CAL_GS_LIFTED_L_MUL = prove
 (`!(m:num) (r:idx->num) A L w c.
        beal_cal_gs_orth (beal_cal_coord m) (beal_cal_coord m) r A L /\
        ring_det complex_ring (beal_cal_coord m) A = Cx(&1)
        ==> !i j. i IN beal_cal_letter m /\ j IN beal_cal_letter m
                  ==> rmatrix_mul complex_ring (beal_cal_letter m)
                        (beal_cal_letter m) (beal_cal_letter m)
                        (beal_cal_gs_lifted_l m A w c L)
                        (beal_cal_mat_from_blocks A
                           (\p q. Cx c * A p q)
                           (\p q. Cx(&0))
                           (\p q. if p = q then Cx(&1) else Cx(&0))) i j =
                      beal_cal_mat_from_blocks
                        (rmatrix_mul complex_ring (beal_cal_coord m)
                           (beal_cal_coord m) (beal_cal_coord m) L A)
                        (\p q. Cx c *
                               rmatrix_mul complex_ring (beal_cal_coord m)
                                 (beal_cal_coord m) (beal_cal_coord m)
                                 L A p q)
                        (\p q. if p = q then Cx(beal_cal_gs_corr w c)
                               else Cx(&0))
                        (\p q. if p = q
                               then Cx(beal_cal_gs_corr w c * c + &1)
                               else Cx(&0)) i j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a b. a IN beal_cal_coord m /\ b IN beal_cal_coord m
          ==> vsum (beal_cal_coord m)
                (\l. rmatrix_inv complex_ring (beal_cal_coord m)
                       (A:idx->idx->complex) a l * A l b) =
              if a = b then Cx(&1) else Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`beal_cal_coord m`; `A:idx->idx->complex`]
      BEAL_HERMITIAN_INV_MUL) THEN
    ASM_REWRITE_TAC[BEAL_CAL_COORD_FINITE] THEN
    ANTS_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SMT_TAC[BEAL_HERMITIAN_MUL_COMPONENT; BEAL_CAL_COORD_FINITE;
      RMATRIX_1_COMPONENT; COMPLEX_RING_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[beal_cal_letter; TR_BASIC_IN_IXSUM; beal_cal_gs_lifted_l] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_HERMITIAN_FROM_BLOCKS_MUL; BEAL_CAL_COORD_FINITE;
               BEAL_CAL_MAT_FROM_BLOCKS; COMPLEX_RING_CLAUSES;
               BEAL_HERMITIAN_MUL_COMPONENT] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; GSYM COMPLEX_VEC_0;
              VSUM_0; VECTOR_ADD_RID] THEN
  REWRITE_TAC[COMPLEX_VEC_0] THENL
   [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; BEAL_CAL_COORD_FINITE] THEN
    MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL;
      BEAL_CAL_COORD_FINITE] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_MUL_RZERO];
    REWRITE_TAC[BEAL_CAL_GS_VSUM_DELTA] THEN
    SUBGOAL_THEN
     `vsum (beal_cal_coord m)
        (\x. (Cx (beal_cal_gs_corr w c) *
              rmatrix_inv complex_ring (beal_cal_coord m)
                (A:idx->idx->complex) y x) * Cx c * A x y') =
      (Cx (beal_cal_gs_corr w c) * Cx c) *
      vsum (beal_cal_coord m)
        (\x. rmatrix_inv complex_ring (beal_cal_coord m) A y x * A x y')`
    SUBST1_TAC THENL
     [SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; BEAL_CAL_COORD_FINITE] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    ASM_SMT_TAC[CX_ADD; CX_MUL]]);;

(* Sums of the squared norms of the entries of a row of a scalar matrix *)
let BEAL_CAL_GS_SUM_DELTA_NORM = prove
 (`(!(s:idx->bool) a b.
        sum s (\x. norm(if a = x then Cx b else Cx(&0)) pow 2) =
        if a IN s then b pow 2 else &0) /\
   (!(s:idx->bool) a b t.
        sum s (\x. norm(if a = x then Cx b else Cx(&0)) pow 2 * t) =
        if a IN s then b pow 2 * t else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_DELTA] THEN
  ASM_SMT_TAC[SUM_EQ; COMPLEX_NORM_CX; REAL_POW2_ABS]);;

let BEAL_CAL_GS_NORM_LIFTED = prove
 (`!(m:num) (r:idx->num) A L w c i.
        beal_cal_gs_orth (beal_cal_coord m) (beal_cal_coord m) r A L /\
        ring_det complex_ring (beal_cal_coord m) A = Cx(&1) /\
        i IN beal_cal_letter m
        ==> sum (beal_cal_letter m)
                (\j. norm (rmatrix_mul complex_ring (beal_cal_letter m)
                             (beal_cal_letter m) (beal_cal_letter m)
                             (beal_cal_gs_lifted_l m A w c L)
                             (beal_cal_mat_from_blocks A
                                (\p q. Cx c * A p q)
                                (\p q. Cx(&0))
                                (\p q. if p = q then Cx(&1) else Cx(&0)))
                             i j) pow 2 *
                     exp (&2 * beal_cal_act_log_scale w j)) =
            exp (&2 * beal_cal_gs_lengths m A w c L i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CAL_GS_LIFTED_L_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (beal_cal_letter m)
        (\j. norm (beal_cal_mat_from_blocks
                        (rmatrix_mul complex_ring (beal_cal_coord m)
                           (beal_cal_coord m) (beal_cal_coord m)
                           (L:idx->idx->complex) (A:idx->idx->complex))
                        (\p q. Cx c *
                               rmatrix_mul complex_ring (beal_cal_coord m)
                                 (beal_cal_coord m) (beal_cal_coord m)
                                 L A p q)
                        (\p q. if p = q then Cx(beal_cal_gs_corr w c)
                               else Cx(&0))
                        (\p q. if p = q
                               then Cx(beal_cal_gs_corr w c * c + &1)
                               else Cx(&0)) i j) pow 2 *
             exp (&2 * beal_cal_act_log_scale w j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  POP_ASSUM(K ALL_TAC) THEN
  UNDISCH_TAC `i IN beal_cal_letter m` THEN
  REWRITE_TAC[beal_cal_letter; TR_BASIC_IN_IXSUM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA; BEAL_CAL_COORD_FINITE;
    BEAL_CAL_MAT_FROM_BLOCKS; BEAL_CAL_ACT_LOG_SCALE;
    BEAL_CAL_GS_LENGTHS_CLAUSES; REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID] THENL
   [MP_TAC(ISPECL [`beal_cal_coord m`; `beal_cal_coord m`; `r:idx->num`;
                   `A:idx->idx->complex`; `L:idx->idx->complex`; `x:idx`]
      BEAL_CAL_GS_ORTH_NORM) THEN
    ASM_REWRITE_TAC[BEAL_CAL_COORD_FINITE; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
      REAL_POW_MUL; REAL_POW2_ABS; GSYM REAL_MUL_ASSOC; SUM_LMUL; SUM_RMUL] THEN
    ASM_SMT_TAC[REAL_ADD_LDISTRIB; REAL_EXP_ADD;
      BEAL_CAL_GS_EXP_TOLL];
    ASM_REWRITE_TAC[BEAL_CAL_GS_SUM_DELTA_NORM; BEAL_CAL_GS_CORR_NORM]]);;

let BEAL_CAL_GS_TOTAL_LIFTED = prove
 (`!(m:num) (r:idx->num) A L w c.
        beal_cal_gs_orth (beal_cal_coord m) (beal_cal_coord m) r A L /\
        ring_det complex_ring (beal_cal_coord m) A = Cx(&1)
        ==> sum (beal_cal_letter m) (\i. beal_cal_gs_lengths m A w c L i) =
            sum (beal_cal_letter m) (\i. beal_cal_act_log_scale w i)`,
  REPEAT STRIP_TAC THEN SIMP_TAC[beal_cal_letter;
    CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA; BEAL_CAL_COORD_FINITE;
    BEAL_CAL_GS_LENGTHS_CLAUSES; BEAL_CAL_ACT_LOG_SCALE; SUM_ADD; SUM_CONST;
    SUM_0] THEN
  ASM_SMT_TAC[BEAL_CAL_GS_ORTH_TOTAL; BEAL_CAL_COORD_FINITE;
    BEAL_CAL_GS_VOL_ZERO]);;

let BEAL_CAL_GS_TRI_LIFTED = prove
 (`!(m:num) (r:idx->num) A L w c (h:idx->real) i j.
        beal_cal_gs_orth (beal_cal_coord m) (beal_cal_coord m) r A L /\
        (!p q. p IN beal_cal_coord m /\ q IN beal_cal_coord m /\ r q < r p
               ==> h p <= h q) /\
        (~(c = &0) ==> !q. q IN beal_cal_coord m ==> &0 <= h q) /\
        i IN beal_cal_letter m /\ j IN beal_cal_letter m /\
        ~(beal_cal_gs_lifted_l m A w c L i j = Cx(&0))
        ==> i = j \/
            beal_cal_gs_lifted_rank m r j < beal_cal_gs_lifted_rank m r i /\
            ixcase h (\l. &0) i <= ixcase h (\l. &0) j`,
  ASM_SMT_TAC[beal_cal_letter; TR_BASIC_IN_IXSUM; BEAL_CAL_GS_LIFTED_L_CLAUSES;
    TR_BASIC_IXCASE; TR_BASIC_IXSUM_INJ; BEAL_CAL_GS_LIFTED_RANK_CLAUSES;
    BEAL_CAL_GS_ORTH_TRI; BEAL_CAL_GS_ORTH_INJ; BEAL_CAL_GS_LIFTED_RANK_LT;
    beal_cal_gs_corr; COMPLEX_MUL_LZERO]);;

(* A certificate for an action with the blocks [M cM; 0 I] under every       *)
(* embedding (for every number field k:K ring; the hypotheses on the matrix  *)
(* and on the depth increments of a are stated on the letters, the first     *)
(* entry by entry)                                                           *)
let BEAL_CAL_GS_EXISTS_LIFT = prove
 (`!(k:K ring) (m:num) (a:beal_cal_act) w c (h:idx->real) (r:idx->num)
    (M:(K->complex)->idx->idx->complex) (P:(K->complex)->real).
        number_field k /\ beal_cal_act k m a /\
        (!sg i j. sg IN complex_embeddings k /\
                  i IN beal_cal_letter m /\ j IN beal_cal_letter m
                  ==> sg (beal_cal_act_mat a i j) =
                      beal_cal_mat_from_blocks (M sg)
                        (\p q. Cx c * M sg p q)
                        (\p q. Cx(&0))
                        (\p q. if p = q then Cx(&1) else Cx(&0)) i j) /\
        (!sg. sg IN complex_embeddings k
              ==> ring_det complex_ring (beal_cal_coord m) (M sg) = Cx(&1)) /\
        (!i. i IN beal_cal_letter m
             ==> beal_cal_act_h a i = ixcase h (\l. &0) i) /\
        (~(c = &0) ==> !j. j IN beal_cal_coord m ==> &0 <= h j) /\
        (!i j. i IN beal_cal_coord m /\ j IN beal_cal_coord m /\ r i = r j
               ==> i = j) /\
        (!i j. i IN beal_cal_coord m /\ j IN beal_cal_coord m /\ r j < r i
               ==> h i <= h j) /\
        (!sg L. sg IN complex_embeddings k /\
                beal_cal_gs_orth (beal_cal_coord m) (beal_cal_coord m) r
                                 (M sg) L
                ==> sum (beal_cal_coord m)
                        (\i. h i *
                             beal_cal_gs_orth_len (beal_cal_coord m)
                               (beal_cal_coord m) (M sg) L i) = P sg)
        ==> ?V. beal_cal_act_vol k m a w V /\
                beal_cal_act_vol_pred k m a V =
                sum (complex_embeddings k) (\sg. P sg) +
                &(extension_degree (subfield_generated k {},k) I) *
                sum (beal_cal_coord m) (\i. h i) * beal_cal_gs_toll w c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?LL:(K->complex)->idx->idx->complex.
        !sg. sg IN complex_embeddings (k:K ring)
             ==> beal_cal_gs_orth (beal_cal_coord m) (beal_cal_coord m) r
                                  (M sg) (LL sg)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    X_GEN_TAC `sg:K->complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_CAL_GS_ORTH_EXISTS THEN
    ASM_REWRITE_TAC[BEAL_CAL_COORD_FINITE] THEN
    MATCH_MP_TAC BEAL_CAL_GS_GRAM_POS THEN
    ASM_SIMP_TAC[BEAL_CAL_COORD_FINITE] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  EXISTS_TAC
   `(\sg:K->complex. beal_cal_gs_lengths m (M sg) w c (LL sg)),
    (\sg:K->complex. beal_cal_gs_lifted_l m (M sg) w c (LL sg)),
    beal_cal_gs_lifted_rank m r` THEN
  REWRITE_TAC[beal_cal_act_vol; beal_cal_act_vol_pred;
              BEAL_CAL_ACT_VOL_CLAUSES] THEN
  CONJ_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[beal_cal_letter; TR_BASIC_IN_IXSUM;
       BEAL_CAL_GS_LIFTED_L_CLAUSES; BEAL_CAL_GS_ORTH_DIAG];
      ASM_SMT_TAC[BEAL_CAL_GS_TRI_LIFTED];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      MP_TAC(ISPECL
       [`m:num`; `r:idx->num`; `(M:(K->complex)->idx->idx->complex) sg`;
        `(LL:(K->complex)->idx->idx->complex) sg`; `w:real`; `c:real`;
        `i:idx`] BEAL_CAL_GS_NORM_LIFTED) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[BEAL_HERMITIAN_MUL_COMPONENT; BEAL_CAL_LETTER_FINITE] THEN
      ASM_SMT_TAC[VSUM_EQ];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_CAL_GS_TOTAL_LIFTED THEN
      EXISTS_TAC `r:idx->num` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPLEX_EMBEDDINGS_HAS_SIZE) THEN
  REWRITE_TAC[HAS_SIZE] THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `sum (beal_cal_letter m)
        (\i. ixcase (h:idx->real) (\l. &0) i *
             sum (complex_embeddings (k:K ring))
                 (\sg. beal_cal_gs_lengths m (M sg) w c
                         ((LL:(K->complex)->idx->idx->complex) sg) i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_cal_letter; CONJUNCT1 TR_TENSOR_SUM_IXSUM_LEMMA;
    BEAL_CAL_COORD_FINITE; TR_BASIC_IXCASE; BEAL_CAL_GS_LENGTHS_CLAUSES;
    REAL_MUL_LZERO; SUM_0; REAL_ADD_RID; SUM_ADD; SUM_CONST;
    REAL_ADD_LDISTRIB] THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o lhand o snd) THEN
  ASM_REWRITE_TAC[BEAL_CAL_COORD_FINITE] THEN DISCH_THEN SUBST1_TAC THEN
  BINOP_TAC THENL
   [ASM_SMT_TAC[SUM_EQ];
    REWRITE_TAC[SUM_RMUL; ETA_AX] THEN REAL_ARITH_TAC]);;

let BEAL_CAL_GS_FRONT_LT = prove
 (`!(m:num) i j.
        i IN beal_cal_x_coord m /\ j IN ixnums 2
        ==> beal_cal_gs_front m (ixinl i) < beal_cal_gs_front m (ixinr j)`,
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; BEAL_CAL_GS_FRONT_CLAUSES;
    BEAL_CAL_GS_X_ENUM_LT]);;

let BEAL_CAL_GS_FRONT_INJECTIVE = prove
 (`!(m:num) i j.
        i IN beal_cal_coord m /\ j IN beal_cal_coord m /\
        beal_cal_gs_front m i = beal_cal_gs_front m j
        ==> i = j`,
  ASM_SMT_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS;
    BEAL_CAL_GS_FRONT_CLAUSES; BEAL_CAL_GS_X_ENUM_INJ; BEAL_CAL_GS_X_ENUM_LT]);;

let BEAL_CAL_GS_BACK_LT = prove
 (`!(m:num) i j.
        i IN beal_cal_x_coord m /\ j IN ixnums 2
        ==> beal_cal_gs_back m (ixinr j) < beal_cal_gs_back m (ixinl i)`,
  ASM_SMT_TAC[TR_BASIC_IN_IXNUMS; BEAL_CAL_GS_BACK_CLAUSES]);;

let BEAL_CAL_GS_BACK_INJECTIVE = prove
 (`!(m:num) i j.
        i IN beal_cal_coord m /\ j IN beal_cal_coord m /\
        beal_cal_gs_back m i = beal_cal_gs_back m j
        ==> i = j`,
  ASM_SMT_TAC[beal_cal_coord; TR_BASIC_IN_IXSUM; TR_BASIC_IN_IXNUMS;
    BEAL_CAL_GS_BACK_CLAUSES; EQ_ADD_LCANCEL; BEAL_CAL_GS_X_ENUM_INJ]);;

(* The image under sg of an integer matrix of determinant 1 has determinant  *)
(* 1 (for every k:K ring: number_field k is not a hypothesis)                *)
let BEAL_CAL_GS_DET_MAP = prove
 (`!(k:K ring) (m:num) M sg.
        (!i j. i IN beal_cal_coord m /\ j IN beal_cal_coord m
               ==> M i j IN ring_carrier (ring_of_integers k)) /\
        ring_det (ring_of_integers k) (beal_cal_coord m) M =
        ring_1 (ring_of_integers k) /\
        sg IN complex_embeddings k
        ==> ring_det complex_ring (beal_cal_coord m) (\i j. sg (M i j)) =
            Cx(&1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism (ring_of_integers (k:K ring),complex_ring)
                      (sg:K->complex)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(sg:K->complex) IN complex_embeddings k` THEN
    ASM_SIMP_TAC[complex_embeddings; IN_ELIM_THM; ring_of_integers;
      RING_HOMOMORPHISM_FROM_SUBRING_GENERATED];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_DET_HOMOMORPHISM; BEAL_CAL_COORD_FINITE; ring_homomorphism;
    COMPLEX_RING_CLAUSES]);;

(* A complex embedding of k at the zero and the one of the ring of integers  *)
(* (for every k:K ring)                                                      *)
let BEAL_CAL_GS_EMBEDDING_01 = prove
 (`!(k:K ring) (sg:K->complex).
        sg IN complex_embeddings k
        ==> sg (ring_0 (ring_of_integers k)) = Cx(&0) /\
            sg (ring_1 (ring_of_integers k)) = Cx(&1)`,
  ASM_SIMP_TAC[complex_embeddings; IN_ELIM_THM; ring_of_integers;
    SUBRING_GENERATED; ring_homomorphism; COMPLEX_RING_CLAUSES]);;

(* A certificate for beal_cal_act_x_only k M h (any number field k:K ring) *)
let BEAL_CAL_GS_LIFT_X_ONLY = prove
 (`!(k:K ring) (m:num) M (h:idx->real) w (r:idx->num)
    (P:(K->complex)->real).
        number_field k /\
        (!i j. i IN beal_cal_coord m /\ j IN beal_cal_coord m
               ==> M i j IN ring_carrier (ring_of_integers k)) /\
        ring_det (ring_of_integers k) (beal_cal_coord m) M =
        ring_1 (ring_of_integers k) /\
        (!i j. i IN beal_cal_coord m /\ j IN beal_cal_coord m /\ r i = r j
               ==> i = j) /\
        (!i j. i IN beal_cal_coord m /\ j IN beal_cal_coord m /\ r j < r i
               ==> h i <= h j) /\
        (!sg L. sg IN complex_embeddings k /\
                beal_cal_gs_orth (beal_cal_coord m) (beal_cal_coord m) r
                                 (\p q. sg (M p q)) L
                ==> sum (beal_cal_coord m)
                        (\i. h i *
                             beal_cal_gs_orth_len (beal_cal_coord m)
                               (beal_cal_coord m) (\p q. sg (M p q)) L i) =
                    P sg)
        ==> ?V. beal_cal_act_vol k m (beal_cal_act_x_only k M h) w V /\
                beal_cal_act_vol_pred k m (beal_cal_act_x_only k M h) V =
                sum (complex_embeddings k) (\sg. P sg)`,
  REPEAT STRIP_TAC THEN
  UNDISCH_THEN
   `!i j. i IN beal_cal_coord m /\ j IN beal_cal_coord m /\
          (r:idx->num) i = r j ==> i = j`
   (fun rinj ->
  MP_TAC(ISPECL
   [`k:K ring`; `m:num`; `beal_cal_act_x_only (k:K ring) M h`; `w:real`;
    `&0`; `h:idx->real`; `r:idx->num`;
    `\(sg:K->complex) (p:idx) (q:idx). sg ((M:idx->idx->K) p q)`;
    `P:(K->complex)->real`] BEAL_CAL_GS_EXISTS_LIFT) THEN
  REWRITE_TAC[BEAL_CAL_GS_TOLL_ZERO; REAL_MUL_RZERO; REAL_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[BEAL_CAL_ACT_X_ONLY; BEAL_CAL_ACT_X_ONLY_CLAUSES] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_cal_letter; TR_BASIC_IN_IXSUM; BEAL_CAL_MAT_FROM_BLOCKS;
     COMPLEX_MUL_LZERO; BEAL_CAL_GS_EMBEDDING_01];
    ASM_SMT_TAC[BEAL_CAL_GS_DET_MAP];
    ACCEPT_TAC rinj]));;

type_invention_error := false;;
