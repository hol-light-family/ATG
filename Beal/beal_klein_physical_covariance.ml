(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the quartic tensor and its          *)
(* covariants under a change of basis, and three statements about models     *)
(* (BEAL_KLEIN_PHYS_EVAL_MODEL, BEAL_KLEIN_PHYS_CHANGEMODEL,                 *)
(* BEAL_KLEIN_PHYS_FRAMEQ) for the physical laws.                            *)
(*                                                                           *)
(* Definitions: beal_klein_cong, beal_klein_dual (congruence and dual        *)
(* transformation by X, with weight g), beal_klein_form_changebasis A X g    *)
(* (the pull-back of A by X, scaled by g), and the covariants                *)
(* beal_klein_form_contractvec, _contract, _bign, _d, _kcol, _wcol, _extra,  *)
(* _lcol.                                                                    *)
(*                                                                           *)
(* The chain: BEAL_KLEIN_FORM_PAIR_CHANGE is the key identity (the pairing   *)
(* of the pulled-back tensor is the congruence transform of the pairing);    *)
(* the change rules BEAL_KLEIN_FORM_BIGM_CHANGE to BEAL_KLEIN_FORM_T9_CHANGE *)
(* give the behaviour of beal_klein_form_bigm, _h, _d, _bign, _g3, _kcol,    *)
(* _wcol, _extra, _t9 under a change of basis X with weight g; specialized   *)
(* to the physical tensor (BEAL_KLEIN_PHYS_TENSOR_Q to                       *)
(* BEAL_KLEIN_PHYS_TENSOR_L) they give BEAL_KLEIN_PHYS_EVAL_MODEL,           *)
(* BEAL_KLEIN_PHYS_CHANGEMODEL and, for a lattice of volume one with an      *)
(* integral model, that k v, w v, l v are in the rational span               *)
(* (BEAL_KLEIN_PHYS_FRAMEQ, with denominators 3, 3, 9).                      *)
(*                                                                           *)
(* Proofs (a name that begins with _ has the prefix BEAL_KLEIN). The         *)
(* identities are proved by BEAL_KLEIN_PACK_TAC (definitions expanded,       *)
(* REAL_RING on each scalar equation); no special normalizer is needed. In   *)
(* this way:                                                                 *)
(* BEAL_KLEIN_DUAL_DOT, _CONG_APPLY, _CROSS_DUAL, _ADJ_DUAL, _MIXED_DET,     *)
(* _FORM_PAIR_CHANGE (9 entries in 31 variables, 315 to 402 terms each),     *)
(* _FORM_Q_CHANGE, _FORM_PULL_CHANGE, _FORM_CHANGE_SCALE,                    *)
(* _FORM_SCALE_SCALE, _FORM_CONTRACT_DOT, _FORM_BIGM_CHANGE, _FORM_D_CHANGE, *)
(* _FORM_G3_EQ, _PHYS_TENSOR_Q, _PHYS_TENSOR_H, _PHYS_TENSOR_T,              *)
(* _PHYS_TENSOR_K, _PHYS_TENSOR_W, _PHYS_TENSOR_L. The three cast lemmas     *)
(* (BEAL_KLEIN_ISMAP_CAST_FORM_...) are proved in the same way, by           *)
(* BEAL_KLEIN_COV_CAST_TAC.                                                  *)
(* Not provable in this way (tried, no result in 60 to 150 s; the degree in  *)
(* the entries of X is too high): _FORM_H_CHANGE, _FORM_BIGN_CHANGE,         *)
(* _FORM_G3_CHANGE, _FORM_WCOL_CHANGE, and by the same token                 *)
(* _FORM_KCOL_CHANGE, _FORM_EXTRA_CHANGE, _FORM_T9_CHANGE. These seven are   *)
(* derived by rewriting with the lower change rules and the identities       *)
(* above and one call of REAL_RING on the scalar weights (_FORM_G3_CHANGE    *)
(* by rewriting alone):                                                      *)
(*   _FORM_H_CHANGE      _FORM_BIGM_CHANGE, _MAT_DET_SCALE, _MAT_DET_MUL,    *)
(*                       _MAT_DET_TRANSPOSE;                                 *)
(*   _FORM_BIGN_CHANGE   _MAT_EXT, _VEC_EXT, _CONG_APPLY, _DUAL_DOT,         *)
(*                       _FORM_CONTRACT_DOT, _FORM_BIGM_CHANGE,              *)
(*                       _FORM_PAIR_CHANGE, _MIXED_DET;                      *)
(*   _FORM_G3_CHANGE     _FORM_G3_EQ, _FORM_BIGN_CHANGE, _CONG_APPLY;        *)
(*   _FORM_KCOL_CHANGE   _FORM_BIGM_CHANGE, _FORM_G3_CHANGE, _ADJ_DUAL;      *)
(*   _FORM_WCOL_CHANGE   _FORM_D_CHANGE, _FORM_G3_CHANGE, _CROSS_DUAL;       *)
(*   _FORM_EXTRA_CHANGE  _FORM_BIGN_CHANGE, _FORM_D_CHANGE, _ADJ_DUAL;       *)
(*   _FORM_T9_CHANGE     t9 = g3 . kcol                                      *)
(*                       (BEAL_KLEIN_PHYSICAL_COVARIANCE_T9_KCOL),           *)
(*                       _FORM_G3_CHANGE, _DUAL_DOT, _FORM_KCOL_CHANGE,      *)
(*                       _VEC_DOT_SCALE.                                     *)
(* _VEC_EXT, _MAT_EXT, _FORM_SCALE_INJ are elementary.                       *)
(*                                                                           *)
(* Encoding. The covariants are defined over real and over int               *)
(* (beal_klein_form_..., beal_klein_iform_...; the int versions are used in  *)
(* the proof of BEAL_KLEIN_PHYS_FRAMEQ); the three cast lemmas               *)
(* BEAL_KLEIN_ISMAP_CAST_FORM_... say that the casts commute with kcol,      *)
(* wcol, lcol.                                                               *)
(*                                                                           *)
(* Inputs: Beal/beal_klein_linear.ml, Beal/beal_klein_map.ml,                *)
(* Beal/beal_klein_lattice.ml.                                               *)
(* BEAL_KLEIN_PHYS_CHANGEMODEL and BEAL_KLEIN_PHYS_FRAMEQ are two of the     *)
(* twelve physical laws, and BEAL_KLEIN_PHYS_EVAL_MODEL gives a third,       *)
(* BEAL_KLEIN_PHYS_EVAL (Beal/beal_klein_physical.ml).                       *)
(* Priority: real (int quantities are annotated by their constants).         *)
(* ========================================================================= *)
(* Pruned for this repository: 56 of the 68 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_linear.ml";;
needs "Beal/beal_klein_map.ml";;
needs "Beal/beal_klein_lattice.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Congruence and dual transformations.                                      *)
(* ------------------------------------------------------------------------- *)

(* Congruence by X, with weight g.                                           *)

let beal_klein_cong = new_definition
 `beal_klein_cong (X:beal_klein_mat) (g:real) (M:beal_klein_mat) =
        beal_klein_mat_scale g (beal_klein_mat_mul (beal_klein_mat_mul
          (beal_klein_mat_transpose X) M) X)`;;

let beal_klein_dual = new_definition
 `beal_klein_dual (X:beal_klein_mat) (g:real) (w:beal_klein_vec) =
        beal_klein_vec_scale g (beal_klein_mat_mulvec
          (beal_klein_mat_transpose X) w)`;;

let beal_klein_form_changebasis = new_definition
 `beal_klein_form_changebasis (A:beal_klein_form) (X:beal_klein_mat) (g:real) =
        beal_klein_form_scale g (beal_klein_form_pull A X)`;;

(* ------------------------------------------------------------------------- *)
(* Covariants over real.                                                     *)
(* ------------------------------------------------------------------------- *)

let beal_klein_form_contractvec = new_definition
 `beal_klein_form_contractvec (A:beal_klein_form) (Sm:beal_klein_mat)
   (u:beal_klein_vec) =
        (--(beal_klein_mat_dot Sm (beal_klein_form_partial_x A u)),
         --(beal_klein_mat_dot Sm (beal_klein_form_partial_y A u)),
         --(beal_klein_mat_dot Sm (beal_klein_form_partial_z A u)))`;;

let beal_klein_form_contract = new_definition
 `beal_klein_form_contract (A:beal_klein_form) (Sm:beal_klein_mat) =
        (beal_klein_form_contractvec A Sm (&1,&0,&0),
         beal_klein_form_contractvec A Sm (&0,&1,&0),
         beal_klein_form_contractvec A Sm (&0,&0,&1))`;;

(* Contract the tensor against minus the adjugate of M.                      *)

let beal_klein_form_bign = new_definition
 `beal_klein_form_bign (A:beal_klein_form) (u:beal_klein_vec) =
        beal_klein_form_contract A (beal_klein_mat_transpose
          (beal_klein_mat_adj (beal_klein_form_bigm A u)))`;;

let beal_klein_form_d = new_definition
 `beal_klein_form_d (A:beal_klein_form) (u:beal_klein_vec) =
   beal_klein_mat_mulvec (beal_klein_form_bigm A u) u`;;

(* At volume 1, kcol is 3 k and wcol is 3 w.                                 *)

let beal_klein_form_kcol = new_definition
 `beal_klein_form_kcol (A:beal_klein_form) (u:beal_klein_vec) =
        beal_klein_mat_mulvec (beal_klein_mat_adj (beal_klein_form_bigm A u))
          (beal_klein_form_g3 A u)`;;

let beal_klein_form_wcol = new_definition
 `beal_klein_form_wcol (A:beal_klein_form) (u:beal_klein_vec) =
        beal_klein_vec_cross (beal_klein_form_d A u) (beal_klein_form_g3 A
          u)`;;

let beal_klein_form_extra = new_definition
 `beal_klein_form_extra (A:beal_klein_form) (u:beal_klein_vec) =
        beal_klein_mat_mulvec (beal_klein_mat_adj (beal_klein_form_bign A u))
          (beal_klein_form_d A u)`;;

(* At volume 1, 9 l (the two terms are separately covariant).                *)

let beal_klein_form_lcol = new_definition
 `beal_klein_form_lcol (A:beal_klein_form) (u:beal_klein_vec) =
        beal_klein_vec_add (beal_klein_vec_scale (-- &1)
          (beal_klein_form_extra A u))
                (beal_klein_vec_scale (-- &351 * beal_klein_form_q A u *
                  beal_klein_form_h A u) u)`;;

(* ------------------------------------------------------------------------- *)
(* Covariants over int.                                                      *)
(* ------------------------------------------------------------------------- *)

let beal_klein_iform_contractvec = new_definition
 `beal_klein_iform_contractvec (A:beal_klein_iform) (Sm:beal_klein_imat)
   (u:beal_klein_ivec) =
        (--(beal_klein_imat_dot Sm (beal_klein_iform_partial_x A u)),
         --(beal_klein_imat_dot Sm (beal_klein_iform_partial_y A u)),
         --(beal_klein_imat_dot Sm (beal_klein_iform_partial_z A u)))`;;

let beal_klein_iform_contract = new_definition
 `beal_klein_iform_contract (A:beal_klein_iform) (Sm:beal_klein_imat) =
        (beal_klein_iform_contractvec A Sm (&1,&0,&0),
         beal_klein_iform_contractvec A Sm (&0,&1,&0),
         beal_klein_iform_contractvec A Sm (&0,&0,&1))`;;

(* Contract the tensor against minus the adjugate of M.                      *)

let beal_klein_iform_bign = new_definition
 `beal_klein_iform_bign (A:beal_klein_iform) (u:beal_klein_ivec) =
        beal_klein_iform_contract A (beal_klein_imat_transpose
          (beal_klein_imat_adj (beal_klein_iform_bigm A u)))`;;

let beal_klein_iform_d = new_definition
 `beal_klein_iform_d (A:beal_klein_iform) (u:beal_klein_ivec) =
   beal_klein_imat_mulvec (beal_klein_iform_bigm A u) u`;;

(* At volume 1, kcol is 3 k and wcol is 3 w.                                 *)

let beal_klein_iform_kcol = new_definition
 `beal_klein_iform_kcol (A:beal_klein_iform) (u:beal_klein_ivec) =
        beal_klein_imat_mulvec (beal_klein_imat_adj (beal_klein_iform_bigm A
          u)) (beal_klein_iform_g3 A u)`;;

let beal_klein_iform_wcol = new_definition
 `beal_klein_iform_wcol (A:beal_klein_iform) (u:beal_klein_ivec) =
        beal_klein_ivec_cross (beal_klein_iform_d A u) (beal_klein_iform_g3 A
          u)`;;

let beal_klein_iform_extra = new_definition
 `beal_klein_iform_extra (A:beal_klein_iform) (u:beal_klein_ivec) =
        beal_klein_imat_mulvec (beal_klein_imat_adj (beal_klein_iform_bign A
          u)) (beal_klein_iform_d A u)`;;

(* At volume 1, 9 l (the two terms are separately covariant).                *)

let beal_klein_iform_lcol = new_definition
 `beal_klein_iform_lcol (A:beal_klein_iform) (u:beal_klein_ivec) =
        beal_klein_ivec_add (beal_klein_ivec_scale (-- &1)
          (beal_klein_iform_extra A u))
                (beal_klein_ivec_scale (-- &351 * beal_klein_iform_q A u *
                  beal_klein_iform_h A u) u)`;;

let BEAL_KLEIN_COV_DEFS =
 [beal_klein_cong; beal_klein_dual; beal_klein_form_changebasis;
   beal_klein_form_contractvec; beal_klein_form_contract; beal_klein_form_bign;
  beal_klein_form_d; beal_klein_form_kcol; beal_klein_form_wcol;
    beal_klein_form_extra; beal_klein_form_lcol];;

let BEAL_KLEIN_ICOV_DEFS =
 [beal_klein_iform_contractvec; beal_klein_iform_contract;
   beal_klein_iform_bign; beal_klein_iform_d; beal_klein_iform_kcol;
     beal_klein_iform_wcol;
  beal_klein_iform_extra; beal_klein_iform_lcol];;

(* ------------------------------------------------------------------------- *)
(* Congruence and dual transformations: lemmas.                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_DUAL_DOT = prove
 (`!X g v w. beal_klein_vec_dot (beal_klein_dual X g v) w = g *
   beal_klein_vec_dot v (beal_klein_mat_mulvec X w)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_CONG_APPLY = prove
 (`!X g M v.
        beal_klein_mat_mulvec (beal_klein_cong X g M) v =
        beal_klein_dual X g (beal_klein_mat_mulvec M (beal_klein_mat_mulvec X
          v))`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_CROSS_DUAL = prove
 (`!X g t v w.
        beal_klein_mat_mulvec X (beal_klein_vec_cross (beal_klein_dual X g v)
          (beal_klein_dual X t w)) =
        beal_klein_vec_scale (g * t * beal_klein_mat_det X)
          (beal_klein_vec_cross v w)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_ADJ_DUAL = prove
 (`!X g t M w.
        beal_klein_mat_mulvec X (beal_klein_mat_mulvec (beal_klein_mat_adj
          (beal_klein_cong X g M)) (beal_klein_dual X t w)) =
        beal_klein_vec_scale (t * (g pow 2 * beal_klein_mat_det X pow 2))
          (beal_klein_mat_mulvec (beal_klein_mat_adj M) w)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_MIXED_DET = prove
 (`!X g M N.
        beal_klein_mat_dot (beal_klein_mat_transpose (beal_klein_mat_adj
          (beal_klein_cong X g M))) (beal_klein_cong X g N) =
        g pow 3 * beal_klein_mat_det X pow 2 * beal_klein_mat_dot
          (beal_klein_mat_transpose (beal_klein_mat_adj M)) N`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_VEC_EXT = prove
 (`!a b. (!v. beal_klein_vec_dot a v = beal_klein_vec_dot b v) ==> a = b`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`&1:real`; `&0:real`; `&0:real`]) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`&0:real`; `&1:real`; `&0:real`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&0:real`; `&0:real`; `&1:real`]) THEN
  REWRITE_TAC[beal_klein_vec_dot; PAIR_EQ] THEN REAL_ARITH_TAC);;

let BEAL_KLEIN_MAT_EXT = prove
 (`!A B. (!v. beal_klein_mat_mulvec A v = beal_klein_mat_mulvec B v) ==> A =
   B`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`&1:real`; `&0:real`; `&0:real`]) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`&0:real`; `&1:real`; `&0:real`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&0:real`; `&0:real`; `&1:real`]) THEN
  ASM_SMT_TAC[BEAL_KLEIN_MAT_MULVEC_E1; BEAL_KLEIN_MAT_MULVEC_E2;
    BEAL_KLEIN_MAT_MULVEC_E3]);;

(* ------------------------------------------------------------------------- *)
(* The quartic tensor under a change of basis.                               *)
(* ------------------------------------------------------------------------- *)

(* The key tensor identity. Variables: A (15), u, v (3 each), X (9), g;      *)
(* nine scalar identities with 315 to 402 terms.                             *)

let BEAL_KLEIN_FORM_PAIR_CHANGE = prove
 (`!A X g u v.
        beal_klein_form_pair (beal_klein_form_changebasis A X g) u v =
        beal_klein_cong X g (beal_klein_form_pair A (beal_klein_mat_mulvec X
          u) (beal_klein_mat_mulvec X v))`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_FORM_Q_CHANGE = prove
 (`!A X g u. beal_klein_form_q (beal_klein_form_changebasis A X g) u = g *
   beal_klein_form_q A (beal_klein_mat_mulvec X u)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_FORM_PULL_CHANGE = prove
 (`!A X g Y.
        beal_klein_form_pull (beal_klein_form_changebasis A X g) Y =
          beal_klein_form_changebasis A (beal_klein_mat_mul X Y) g`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_FORM_CHANGE_SCALE = prove
 (`!A X g r.
        beal_klein_form_changebasis A (beal_klein_mat_scale r X) g =
        beal_klein_form_scale (r pow 4) (beal_klein_form_changebasis A X g)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_FORM_SCALE_SCALE = prove
 (`!A g r. beal_klein_form_scale r (beal_klein_form_scale g A) =
   beal_klein_form_scale (r * g) A`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_FORM_SCALE_INJ = prove
 (`!r A B. ~(r = &0) /\ beal_klein_form_scale r A = beal_klein_form_scale r B
   ==> A = B`,
  REWRITE_TAC[FORALL_PAIR_THM; beal_klein_form_scale; PAIR_EQ;
              REAL_EQ_MUL_LCANCEL] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Covariants.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_FORM_CONTRACT_DOT = prove
 (`!A Sm u v.
        beal_klein_vec_dot (beal_klein_mat_mulvec (beal_klein_form_contract A
          Sm) u) v =
        --(beal_klein_mat_dot Sm (beal_klein_form_pair A u v))`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_FORM_BIGM_CHANGE = prove
 (`!A X g u.
        beal_klein_form_bigm (beal_klein_form_changebasis A X g) u =
        beal_klein_cong X g (beal_klein_form_bigm A (beal_klein_mat_mulvec X
          u))`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_FORM_H_CHANGE = prove
 (`!A X g u.
        beal_klein_form_h (beal_klein_form_changebasis A X g) u =
        g pow 3 * beal_klein_mat_det X pow 2 * beal_klein_form_h A
          (beal_klein_mat_mulvec X u)`,
  ASM_SMT_TAC[beal_klein_form_h; BEAL_KLEIN_FORM_BIGM_CHANGE; beal_klein_cong;
    BEAL_KLEIN_MAT_DET_SCALE; BEAL_KLEIN_MAT_DET_MUL;
    BEAL_KLEIN_MAT_DET_TRANSPOSE]);;

let BEAL_KLEIN_FORM_D_CHANGE = prove
 (`!A X g u.
        beal_klein_form_d (beal_klein_form_changebasis A X g) u =
        beal_klein_dual X g (beal_klein_form_d A (beal_klein_mat_mulvec X u))`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_FORM_BIGN_CHANGE = prove
 (`!A X g u.
        beal_klein_form_bign (beal_klein_form_changebasis A X g) u =
        beal_klein_cong X (g pow 3 * beal_klein_mat_det X pow 2)
          (beal_klein_form_bign A (beal_klein_mat_mulvec X u))`,
  ASM_SMT_TAC[BEAL_KLEIN_MAT_EXT; BEAL_KLEIN_VEC_EXT; BEAL_KLEIN_CONG_APPLY;
    BEAL_KLEIN_DUAL_DOT; beal_klein_form_bign; BEAL_KLEIN_FORM_CONTRACT_DOT;
    BEAL_KLEIN_FORM_BIGM_CHANGE; BEAL_KLEIN_FORM_PAIR_CHANGE;
    BEAL_KLEIN_MIXED_DET]);;

let BEAL_KLEIN_FORM_G3_EQ = prove
 (`!A u. beal_klein_form_g3 A u = beal_klein_mat_mulvec (beal_klein_form_bign
   A u) u`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_FORM_G3_CHANGE = prove
 (`!A X g u.
        beal_klein_form_g3 (beal_klein_form_changebasis A X g) u =
        beal_klein_dual X (g pow 3 * beal_klein_mat_det X pow 2)
          (beal_klein_form_g3 A (beal_klein_mat_mulvec X u))`,
  REWRITE_TAC[BEAL_KLEIN_FORM_G3_EQ; BEAL_KLEIN_FORM_BIGN_CHANGE;
              BEAL_KLEIN_CONG_APPLY]);;

let BEAL_KLEIN_FORM_KCOL_CHANGE = prove
 (`!A X g u.
        beal_klein_mat_mulvec X (beal_klein_form_kcol
          (beal_klein_form_changebasis A X g) u) =
        beal_klein_vec_scale (g pow 5 * beal_klein_mat_det X pow 4)
          (beal_klein_form_kcol A (beal_klein_mat_mulvec X u))`,
  ASM_SMT_TAC[beal_klein_form_kcol; BEAL_KLEIN_FORM_BIGM_CHANGE;
    BEAL_KLEIN_FORM_G3_CHANGE; BEAL_KLEIN_ADJ_DUAL]);;

let BEAL_KLEIN_FORM_WCOL_CHANGE = prove
 (`!A X g u.
        beal_klein_mat_mulvec X (beal_klein_form_wcol
          (beal_klein_form_changebasis A X g) u) =
        beal_klein_vec_scale (g pow 4 * beal_klein_mat_det X pow 3)
          (beal_klein_form_wcol A (beal_klein_mat_mulvec X u))`,
  ASM_SMT_TAC[beal_klein_form_wcol; BEAL_KLEIN_FORM_D_CHANGE;
    BEAL_KLEIN_FORM_G3_CHANGE; BEAL_KLEIN_CROSS_DUAL]);;

let BEAL_KLEIN_FORM_EXTRA_CHANGE = prove
 (`!A X g u.
        beal_klein_mat_mulvec X (beal_klein_form_extra
          (beal_klein_form_changebasis A X g) u) =
        beal_klein_vec_scale (g pow 7 * beal_klein_mat_det X pow 6)
          (beal_klein_form_extra A (beal_klein_mat_mulvec X u))`,
  ASM_SMT_TAC[beal_klein_form_extra; BEAL_KLEIN_FORM_BIGN_CHANGE;
    BEAL_KLEIN_FORM_D_CHANGE; BEAL_KLEIN_ADJ_DUAL]);;

(* t9 is the pairing of g3 with kcol (for the proof of                       *)
(* BEAL_KLEIN_FORM_T9_CHANGE).                                               *)

let BEAL_KLEIN_PHYSICAL_COVARIANCE_T9_KCOL = prove
 (`!B v. beal_klein_form_t9 B v =
         beal_klein_vec_dot (beal_klein_form_g3 B v)
          (beal_klein_form_kcol B v)`,
  REWRITE_TAC[beal_klein_form_t9; beal_klein_form_kcol]);;

let BEAL_KLEIN_FORM_T9_CHANGE = prove
 (`!A X g u.
        beal_klein_form_t9 (beal_klein_form_changebasis A X g) u =
        g pow 8 * beal_klein_mat_det X pow 6 * beal_klein_form_t9 A
          (beal_klein_mat_mulvec X u)`,
  ASM_SMT_TAC[BEAL_KLEIN_PHYSICAL_COVARIANCE_T9_KCOL;
    BEAL_KLEIN_FORM_G3_CHANGE; BEAL_KLEIN_DUAL_DOT;
    BEAL_KLEIN_FORM_KCOL_CHANGE; BEAL_KLEIN_VEC_DOT_SCALE]);;

(* ------------------------------------------------------------------------- *)
(* Integral formulas: the casts from int to real commute with the            *)
(* covariants.                                                               *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_COV_CAST_TAC =
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(BEAL_KLEIN_CAST_DEFS @ BEAL_KLEIN_ICOV_DEFS @
              BEAL_KLEIN_COV_DEFS @
              BEAL_KLEIN_IFORM_DEFS @ BEAL_KLEIN_FORM_DEFS @
              BEAL_KLEIN_IMAT_DEFS @ BEAL_KLEIN_MAT_DEFS @
              BEAL_KLEIN_IVEC_DEFS @ BEAL_KLEIN_VEC_DEFS) THEN
  REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_neg_th; int_pow_th;
              int_of_num_th; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN CONV_TAC REAL_RING;;

let BEAL_KLEIN_ISMAP_CAST_FORM_KCOL = prove
 (`!A u. beal_klein_ivec_cast (beal_klein_iform_kcol A u) =
   beal_klein_form_kcol (beal_klein_iform_cast A) (beal_klein_ivec_cast u)`,
  BEAL_KLEIN_COV_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_FORM_WCOL = prove
 (`!A u. beal_klein_ivec_cast (beal_klein_iform_wcol A u) =
   beal_klein_form_wcol (beal_klein_iform_cast A) (beal_klein_ivec_cast u)`,
  BEAL_KLEIN_COV_CAST_TAC);;

let BEAL_KLEIN_ISMAP_CAST_FORM_LCOL = prove
 (`!A u. beal_klein_ivec_cast (beal_klein_iform_lcol A u) =
   beal_klein_form_lcol (beal_klein_iform_cast A) (beal_klein_ivec_cast u)`,
  BEAL_KLEIN_COV_CAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* Specializing to the Klein tensor.                                         *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_PHYS_TENSOR_Q = prove
 (`!v. beal_klein_form_q beal_klein_phys_tensor v = beal_klein_phys_q v`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_PHYS_TENSOR_H = prove
 (`!v. beal_klein_delta pow 2 * beal_klein_form_h beal_klein_phys_tensor v =
   beal_klein_phys_h v`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_PHYS_TENSOR_T = prove
 (`!v. beal_klein_delta pow 6 * beal_klein_form_t9 beal_klein_phys_tensor v =
   &9 * beal_klein_phys_t v`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_PHYS_TENSOR_K = prove
 (`!v. beal_klein_vec_scale (beal_klein_delta pow 4) (beal_klein_form_kcol
   beal_klein_phys_tensor v) =
       beal_klein_vec_scale (&3) (beal_klein_phys_k v)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_PHYS_TENSOR_W = prove
 (`!v. beal_klein_vec_scale (beal_klein_delta pow 3) (beal_klein_form_wcol
   beal_klein_phys_tensor v) =
       beal_klein_vec_scale (&3) (beal_klein_phys_w v)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

let BEAL_KLEIN_PHYS_TENSOR_L = prove
 (`!v. beal_klein_vec_add
        (beal_klein_vec_scale (-- &1) (beal_klein_vec_scale (beal_klein_delta
          pow 6) (beal_klein_form_extra beal_klein_phys_tensor v)))
        (beal_klein_vec_scale (-- &351 * beal_klein_phys_q v *
          beal_klein_phys_h v) v) =
       beal_klein_vec_scale (&9) (beal_klein_phys_l v)`,
  BEAL_KLEIN_PACK_TAC BEAL_KLEIN_COV_DEFS);;

(* ------------------------------------------------------------------------- *)
(* The three results on models.                                              *)
(* ------------------------------------------------------------------------- *)

(* The invariants of a model at a coordinate vector.                         *)

let BEAL_KLEIN_PHYS_EVAL_MODEL = prove
 (`!X g A u.
        beal_klein_model X g A
        ==> beal_klein_form_q A u = g * beal_klein_phys_q
          (beal_klein_mat_mulvec X u) /\
            beal_klein_form_h A u = g pow 3 * beal_klein_mat_vol X pow 2 *
              beal_klein_phys_h (beal_klein_mat_mulvec X u) /\
            beal_klein_form_t9 A u =
            &9 * g pow 8 * beal_klein_mat_vol X pow 6 * beal_klein_phys_t
              (beal_klein_mat_mulvec X u)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_model; GSYM beal_klein_form_changebasis] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BEAL_KLEIN_FORM_Q_CHANGE; BEAL_KLEIN_FORM_H_CHANGE;
              BEAL_KLEIN_FORM_T9_CHANGE; BEAL_KLEIN_PHYS_TENSOR_Q;
              GSYM BEAL_KLEIN_MAT_VOL_MUL_DELTA;
              GSYM BEAL_KLEIN_PHYS_TENSOR_H] THEN
  MP_TAC(SPEC `beal_klein_mat_mulvec X u` BEAL_KLEIN_PHYS_TENSOR_T) THEN
  CONV_TAC REAL_RING);;

(* A model in the basis X gives one in the basis Y when X P = r Y and the    *)
(* coefficients of the pulled-back tensor agree.                             *)

let BEAL_KLEIN_PHYS_CHANGEMODEL = prove
 (`!X Y P r g A B.
        ~(r = &0) /\
        beal_klein_mat_mul X P = beal_klein_mat_scale r Y /\
        beal_klein_model X (&1) A /\
        beal_klein_form_scale g (beal_klein_form_pull A P) =
          beal_klein_form_scale (r pow 4) B
        ==> beal_klein_model Y g B`,
  ASM_SMT_TAC[beal_klein_model; BEAL_KLEIN_FORM_SCALE_INJ; REAL_POW_EQ_0;
    beal_klein_form_changebasis; BEAL_KLEIN_FORM_PULL_CHANGE;
    BEAL_KLEIN_FORM_CHANGE_SCALE; BEAL_KLEIN_FORM_SCALE_SCALE]);;

(* The frame of a lattice vector is in the rational span.                    *)

let BEAL_KLEIN_PHYS_FRAMEQ = prove
 (`!L (A:beal_klein_iform) v.
        beal_klein_mat_vol L = &1 /\ beal_klein_model L (&1)
          (beal_klein_iform_cast A) /\ beal_klein_in_l L v
        ==> beal_klein_in_q L (beal_klein_phys_k v) /\ beal_klein_in_q L
          (beal_klein_phys_w v) /\ beal_klein_in_q L (beal_klein_phys_l v)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_klein_model; GSYM beal_klein_form_changebasis] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o MATCH_MP BEAL_KLEIN_MAT_DET_OF_VOL)
   (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC)) THEN
  REWRITE_TAC[beal_klein_in_l] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:beal_klein_ivec` (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[beal_klein_in_q; beal_klein_in_l] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[int_of_num_th;
      BEAL_KLEIN_ISMAP_CAST_FORM_KCOL; BEAL_KLEIN_FORM_KCOL_CHANGE;
      BEAL_KLEIN_PHYS_TENSOR_K];
    ASM_SMT_TAC[int_of_num_th;
      BEAL_KLEIN_ISMAP_CAST_FORM_WCOL; BEAL_KLEIN_FORM_WCOL_CHANGE;
      BEAL_KLEIN_PHYS_TENSOR_W];
    EXISTS_TAC `&9:int` THEN
    REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ; int_of_num_th] THEN
    ASM_SMT_TAC[BEAL_KLEIN_ISMAP_CAST_FORM_LCOL; beal_klein_form_lcol;
      BEAL_KLEIN_MAT_MULVEC_ADD; BEAL_KLEIN_MAT_MULVEC_SCALE;
      BEAL_KLEIN_FORM_EXTRA_CHANGE; BEAL_KLEIN_FORM_Q_CHANGE;
      BEAL_KLEIN_FORM_H_CHANGE; BEAL_KLEIN_PHYS_TENSOR_Q;
        BEAL_KLEIN_PHYS_TENSOR_H;
      BEAL_KLEIN_PHYS_TENSOR_L]]);;
