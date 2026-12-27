(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): elementary identities in 3-space.   *)
(* Each statement of this file is a polynomial identity in the entries of    *)
(* vectors and matrices, at real or at int.                                  *)
(*                                                                           *)
(* The theorems are named by the operations, after the prefix                *)
(* BEAL_KLEIN_VEC_ or BEAL_KLEIN_MAT_ (BEAL_KLEIN_IVEC_, BEAL_KLEIN_IMAT_    *)
(* for the int versions):                                                    *)
(*   vectors    at real: laws of scale, dot, cross and sq and of addition    *)
(*              with zero, from BEAL_KLEIN_VEC_SCALE_SCALE to                *)
(*              BEAL_KLEIN_VEC_ADD_ZERO; at int: laws of dot and cross, from *)
(*              BEAL_KLEIN_IVEC_DOT_COMM to                                  *)
(*              BEAL_KLEIN_IVEC_DOT_CROSS_ROTATE;                            *)
(*   matrices   at real: the product with a vector, scale and det, from      *)
(*              BEAL_KLEIN_MAT_MULVEC_E1 to BEAL_KLEIN_MAT_DET_MUL; at int:  *)
(*              transpose, adj, the product with a vector and det, from      *)
(*              BEAL_KLEIN_IMAT_TRANSPOSE_SCALE to BEAL_KLEIN_IMAT_DET_MUL.  *)
(* The order of arguments is that of the definitions (the scalar first in    *)
(* scale).                                                                   *)
(*                                                                           *)
(* Tools for the later files: BEAL_KLEIN_VEC_DEFS, BEAL_KLEIN_MAT_DEFS and   *)
(* their int versions (the lists of defining equations) and                  *)
(* BEAL_KLEIN_LINEAR_REAL_TAC, BEAL_KLEIN_LINEAR_INT_TAC (expand everything  *)
(* into coordinates and call REAL_RING or INT_RING).                         *)
(*                                                                           *)
(* Priority: real (the int versions are annotated by their constants).       *)
(* ========================================================================= *)
(* Pruned for this repository: 50 of the 146 theorems of this file are kept. *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_definitions.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The defining equations, and the tactic that proves a polynomial identity  *)
(* between vectors and matrices coordinate by coordinate.                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_VEC_DEFS =
 [beal_klein_vec_neg; beal_klein_vec_add; beal_klein_vec_sub;
  beal_klein_vec_scale; beal_klein_vec_dot; beal_klein_vec_cross;
  beal_klein_vec_sq];;

let BEAL_KLEIN_MAT_DEFS =
 [beal_klein_mat_ofsymm; beal_klein_mat_one; beal_klein_mat_add;
  beal_klein_mat_transpose; beal_klein_mat_scale; beal_klein_mat_adj;
  beal_klein_mat_det; beal_klein_mat_dot; beal_klein_mat_mulvec;
  beal_klein_mat_mul];;

let BEAL_KLEIN_IVEC_DEFS =
 [beal_klein_ivec_neg; beal_klein_ivec_add; beal_klein_ivec_sub;
  beal_klein_ivec_scale; beal_klein_ivec_dot; beal_klein_ivec_cross;
  beal_klein_ivec_sq];;

let BEAL_KLEIN_IMAT_DEFS =
 [beal_klein_imat_ofsymm; beal_klein_imat_one; beal_klein_imat_add;
  beal_klein_imat_transpose; beal_klein_imat_scale; beal_klein_imat_adj;
  beal_klein_imat_det; beal_klein_imat_dot; beal_klein_imat_mulvec;
  beal_klein_imat_mul];;

let BEAL_KLEIN_LINEAR_REAL_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_MAT_DEFS @ BEAL_KLEIN_VEC_DEFS) THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN CONV_TAC REAL_RING;;

let BEAL_KLEIN_LINEAR_INT_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_IMAT_DEFS @ BEAL_KLEIN_IVEC_DEFS) THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN CONV_TAC INT_RING;;

(* ------------------------------------------------------------------------- *)
(* Vectors over real.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_VEC_SCALE_SCALE = prove
 (`!r s v. beal_klein_vec_scale r (beal_klein_vec_scale s v) =
    beal_klein_vec_scale (r * s) v`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_ONE_SCALE = prove
 (`!v. beal_klein_vec_scale (&1) v = v`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_ZERO_SCALE = prove
 (`!v. beal_klein_vec_scale (&0) v = (&0,&0,&0)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_SCALE_ZERO = prove
 (`!r. beal_klein_vec_scale r (&0,&0,&0) = (&0,&0,&0)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_SCALE_ADD = prove
 (`!r u v. beal_klein_vec_scale r (beal_klein_vec_add u v) =
    beal_klein_vec_add (beal_klein_vec_scale r u) (beal_klein_vec_scale r v)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_NEG_SCALE = prove
 (`!r v. beal_klein_vec_scale (--r) v = beal_klein_vec_neg
    (beal_klein_vec_scale r v)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_DOT_ADD = prove
 (`!u v w. beal_klein_vec_dot w (beal_klein_vec_add u v) =
    beal_klein_vec_dot w u + beal_klein_vec_dot w v`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_DOT_SCALE = prove
 (`!r u w. beal_klein_vec_dot w (beal_klein_vec_scale r u) = r *
    beal_klein_vec_dot w u`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_CROSS_ADD = prove
 (`!u v w. beal_klein_vec_cross w (beal_klein_vec_add u v) =
    beal_klein_vec_add (beal_klein_vec_cross w u) (beal_klein_vec_cross w v)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_CROSS_SCALE = prove
 (`!r u w. beal_klein_vec_cross w (beal_klein_vec_scale r u) =
    beal_klein_vec_scale r (beal_klein_vec_cross w u)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_CROSS_SELF = prove
 (`!v. beal_klein_vec_cross v v = (&0,&0,&0)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_SQ_SCALE = prove
 (`!r v. beal_klein_vec_sq (beal_klein_vec_scale r v) = r pow 2 *
    beal_klein_vec_sq v`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_SQ_CROSS = prove
 (`!u v. beal_klein_vec_sq (beal_klein_vec_cross u v) = beal_klein_vec_sq u
    * beal_klein_vec_sq v - beal_klein_vec_dot u v pow 2`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_ZERO_ADD = prove
 (`!v. beal_klein_vec_add (&0,&0,&0) v = v`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_VEC_ADD_ZERO = prove
 (`!v. beal_klein_vec_add v (&0,&0,&0) = v`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Matrices over real.                                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_MAT_MULVEC_E1 = prove
 (`!a b c. beal_klein_mat_mulvec (a,b,c) (&1,&0,&0) = a`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_MULVEC_E2 = prove
 (`!a b c. beal_klein_mat_mulvec (a,b,c) (&0,&1,&0) = b`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_MULVEC_E3 = prove
 (`!a b c. beal_klein_mat_mulvec (a,b,c) (&0,&0,&1) = c`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_MULVEC_ADD = prove
 (`!A u v. beal_klein_mat_mulvec A (beal_klein_vec_add u v) =
    beal_klein_vec_add (beal_klein_mat_mulvec A u) (beal_klein_mat_mulvec A
    v)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_MULVEC_NEG = prove
 (`!A v. beal_klein_mat_mulvec A (beal_klein_vec_neg v) = beal_klein_vec_neg
    (beal_klein_mat_mulvec A v)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_MULVEC_SCALE = prove
 (`!A r v. beal_klein_mat_mulvec A (beal_klein_vec_scale r v) =
    beal_klein_vec_scale r (beal_klein_mat_mulvec A v)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_SCALE_MULVEC = prove
 (`!A r v. beal_klein_mat_mulvec (beal_klein_mat_scale r A) v =
    beal_klein_vec_scale r (beal_klein_mat_mulvec A v)`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_MULVEC_MULVEC = prove
 (`!A B v. beal_klein_mat_mulvec A (beal_klein_mat_mulvec B v) =
    beal_klein_mat_mulvec (beal_klein_mat_mul A B) v`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_ONE_SCALE = prove
 (`!A. beal_klein_mat_scale (&1) A = A`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_SCALE_SCALE = prove
 (`!r s A. beal_klein_mat_scale r (beal_klein_mat_scale s A) =
    beal_klein_mat_scale (r * s) A`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_DET_TRANSPOSE = prove
 (`!A. beal_klein_mat_det (beal_klein_mat_transpose A) = beal_klein_mat_det
    A`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_DET_SCALE = prove
 (`!A r. beal_klein_mat_det (beal_klein_mat_scale r A) = r pow 3 *
    beal_klein_mat_det A`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

let BEAL_KLEIN_MAT_DET_MUL = prove
 (`!A B. beal_klein_mat_det (beal_klein_mat_mul A B) = beal_klein_mat_det A
    * beal_klein_mat_det B`,
  BEAL_KLEIN_LINEAR_REAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Vectors over int.                                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_IVEC_DOT_COMM = prove
 (`!u v. beal_klein_ivec_dot u v = beal_klein_ivec_dot v u`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IVEC_SCALE_DOT = prove
 (`!r u w. beal_klein_ivec_dot (beal_klein_ivec_scale r u) w = r *
    beal_klein_ivec_dot u w`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IVEC_NEG_DOT = prove
 (`!u w. beal_klein_ivec_dot (beal_klein_ivec_neg u) w =
    --(beal_klein_ivec_dot u w)`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IVEC_DOT_SCALE = prove
 (`!r u w. beal_klein_ivec_dot w (beal_klein_ivec_scale r u) = r *
    beal_klein_ivec_dot w u`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IVEC_DOT_NEG = prove
 (`!u w. beal_klein_ivec_dot w (beal_klein_ivec_neg u) =
    --(beal_klein_ivec_dot w u)`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IVEC_CROSS_ANTICOMM = prove
 (`!u v. beal_klein_ivec_neg (beal_klein_ivec_cross u v) =
    beal_klein_ivec_cross v u`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IVEC_DOT_CROSS_ROTATE = prove
 (`!u v w. beal_klein_ivec_dot u (beal_klein_ivec_cross v w) =
    beal_klein_ivec_dot v (beal_klein_ivec_cross w u)`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Matrices over int.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_IMAT_TRANSPOSE_SCALE = prove
 (`!r A. beal_klein_imat_transpose (beal_klein_imat_scale r A) =
    beal_klein_imat_scale r (beal_klein_imat_transpose A)`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_MULVEC_E1 = prove
 (`!a b c. beal_klein_imat_mulvec (a,b,c) (&1,&0,&0) = a`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_MULVEC_E2 = prove
 (`!a b c. beal_klein_imat_mulvec (a,b,c) (&0,&1,&0) = b`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_MULVEC_E3 = prove
 (`!a b c. beal_klein_imat_mulvec (a,b,c) (&0,&0,&1) = c`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_MULVEC_SCALE = prove
 (`!A r v. beal_klein_imat_mulvec A (beal_klein_ivec_scale r v) =
    beal_klein_ivec_scale r (beal_klein_imat_mulvec A v)`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_SCALE_MULVEC = prove
 (`!A r v. beal_klein_imat_mulvec (beal_klein_imat_scale r A) v =
    beal_klein_ivec_scale r (beal_klein_imat_mulvec A v)`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_MULVEC_MULVEC = prove
 (`!A B v. beal_klein_imat_mulvec A (beal_klein_imat_mulvec B v) =
    beal_klein_imat_mulvec (beal_klein_imat_mul A B) v`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_DOT_MULVEC = prove
 (`!A u v. beal_klein_ivec_dot u (beal_klein_imat_mulvec A v) =
    beal_klein_ivec_dot (beal_klein_imat_mulvec (beal_klein_imat_transpose
    A) u) v`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_TRANSPOSE_MULVEC = prove
 (`!a b c v. beal_klein_imat_mulvec (beal_klein_imat_transpose (a,b,c)) v =
    (beal_klein_ivec_dot a v,beal_klein_ivec_dot b v,beal_klein_ivec_dot c
    v)`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_DET_ONE = prove
 (`beal_klein_imat_det beal_klein_imat_one = &1`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_DET_TRANSPOSE = prove
 (`!A. beal_klein_imat_det (beal_klein_imat_transpose A) =
    beal_klein_imat_det A`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_DET_SCALE = prove
 (`!A r. beal_klein_imat_det (beal_klein_imat_scale r A) = r pow 3 *
    beal_klein_imat_det A`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_ADJ_SCALE = prove
 (`!A r. beal_klein_imat_adj (beal_klein_imat_scale r A) =
    beal_klein_imat_scale (r pow 2) (beal_klein_imat_adj A)`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_ADJ_MUL = prove
 (`!A B. beal_klein_imat_adj (beal_klein_imat_mul A B) = beal_klein_imat_mul
    (beal_klein_imat_adj B) (beal_klein_imat_adj A)`,
  BEAL_KLEIN_LINEAR_INT_TAC);;

let BEAL_KLEIN_IMAT_DET_MUL = prove
 (`!A B. beal_klein_imat_det (beal_klein_imat_mul A B) = beal_klein_imat_det
    A * beal_klein_imat_det B`,
  BEAL_KLEIN_LINEAR_INT_TAC);;
