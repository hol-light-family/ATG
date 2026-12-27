(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): basic volumes and lattices.         *)
(*                                                                           *)
(* Tools: BEAL_KLEIN_PHYS_DEFS, BEAL_KLEIN_DELTA_RING_TAC,                   *)
(* BEAL_KLEIN_PACK_TAC.                                                      *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - That the cast of an integer is an integer is INTEGER_REAL_OF_INT of the *)
(*   library (|- !x. integer(real_of_int x)); it is not restated.            *)
(* - That the columns of X are lattice vectors of L is                       *)
(*   beal_klein_mat_cols X (beal_klein_in_l L); the scalar is the first      *)
(*   argument of beal_klein_vec_scale.                                       *)
(*                                                                           *)
(* Inputs: Beal/beal_klein_linear.ml (BEAL_KLEIN_MAT_DET_MUL, _DET_SCALE,    *)
(* _MULVEC_ADD, ...), Beal/beal_klein_map.ml (the casts).                    *)
(* Priority: real (int quantities are annotated).                            *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 21 theorems of this file are kept.  *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_linear.ml";;
needs "Beal/beal_klein_map.ml";;

prioritize_num();;
prioritize_real();;

let BEAL_KLEIN_DELTA_POS = prove
 (`&0 < beal_klein_delta`,
  ASM_SMT_TAC[beal_klein_delta; SQRT_POS_LT]);;

let BEAL_KLEIN_DELTA_SQ = prove
 (`beal_klein_delta pow 2 = &108`,
  ASM_SMT_TAC[beal_klein_delta; SQRT_POW_2]);;

(* ------------------------------------------------------------------------- *)
(* Tools for the later files: the defining equations of the physical model,  *)
(* and a tactic for polynomial identities that involve delta. It replaces    *)
(* delta by a variable d with d^2 = 108, a / d by a * d / 108, and calls     *)
(* REAL_RING.                                                                *)
(* ------------------------------------------------------------------------- *)

let BEAL_KLEIN_PHYS_DEFS =
 [beal_klein_phys_bigk; beal_klein_phys_h; beal_klein_phys_bigg;
  beal_klein_phys_bigc; beal_klein_phys_bigd; beal_klein_phys_bigt;
  beal_klein_phys_q; beal_klein_phys_t; beal_klein_phys_k;
  beal_klein_phys_w; beal_klein_phys_l; beal_klein_phys_j;
  beal_klein_phys_invs; beal_klein_phys_tensor; beal_klein_phys_mainbasis;
  beal_klein_phys_sidebasis; beal_klein_mat_vol; beal_klein_model];;

let BEAL_KLEIN_DELTA_DIV = prove
 (`!d a. d pow 2 = &108 ==> a / d = a * d / &108`,
  REPEAT STRIP_TAC THEN SUBGOAL_THEN `~(d = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD]);;

let BEAL_KLEIN_DELTA_RING_TAC =
  MP_TAC BEAL_KLEIN_DELTA_SQ THEN
  SPEC_TAC(`beal_klein_delta`,`beal_klein_delta_var:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_KLEIN_DELTA_DIV th]) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING;;

(* Expand everything into coordinates, split into scalar equations and call  *)
(* BEAL_KLEIN_DELTA_RING_TAC on each.                                        *)

let BEAL_KLEIN_PACK_TAC extra =
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC(extra @ BEAL_KLEIN_PHYS_DEFS @ BEAL_KLEIN_INVDATA_DEFS @
              BEAL_KLEIN_FORM_DEFS @ BEAL_KLEIN_MAT_DEFS @
              BEAL_KLEIN_VEC_DEFS) THEN
  REWRITE_TAC[PAIR_EQ] THEN REPEAT CONJ_TAC THEN BEAL_KLEIN_DELTA_RING_TAC;;

let BEAL_KLEIN_MAT_VOL_MUL = prove
 (`!X Y. beal_klein_mat_vol (beal_klein_mat_mul X Y) =
         beal_klein_mat_vol X * beal_klein_mat_det Y`,
  REWRITE_TAC[beal_klein_mat_vol; BEAL_KLEIN_MAT_DET_MUL; real_div] THEN
  CONV_TAC REAL_RING);;

let BEAL_KLEIN_MAT_VOL_SCALE = prove
 (`!s X. beal_klein_mat_vol (beal_klein_mat_scale s X) =
         s pow 3 * beal_klein_mat_vol X`,
  REWRITE_TAC[beal_klein_mat_vol; BEAL_KLEIN_MAT_DET_SCALE; real_div] THEN
  CONV_TAC REAL_RING);;

let BEAL_KLEIN_MAT_VOL_MUL_DELTA = prove
 (`!X. beal_klein_mat_vol X * beal_klein_delta = beal_klein_mat_det X`,
  GEN_TAC THEN REWRITE_TAC[beal_klein_mat_vol] THEN
  MP_TAC BEAL_KLEIN_DELTA_POS THEN CONV_TAC REAL_FIELD);;

let BEAL_KLEIN_MAT_DET_OF_VOL = prove
 (`!X. beal_klein_mat_vol X = &1 ==> beal_klein_mat_det X = beal_klein_delta`,
  ASM_SMT_TAC[BEAL_KLEIN_MAT_VOL_MUL_DELTA]);;

let BEAL_KLEIN_IN_L_IN_Q = prove
 (`!L u. beal_klein_in_l L u ==> beal_klein_in_q L u`,
  ASM_SMT_TAC[beal_klein_in_q; int_of_num_th; BEAL_KLEIN_VEC_ONE_SCALE]);;

let BEAL_KLEIN_IN_L_A = prove
 (`!a b c. beal_klein_in_l (a,b,c) a`,
  ASM_SMT_TAC[beal_klein_in_l; beal_klein_ivec_cast; int_of_num_th;
    BEAL_KLEIN_MAT_MULVEC_E1]);;

let BEAL_KLEIN_IN_L_B = prove
 (`!a b c. beal_klein_in_l (a,b,c) b`,
  ASM_SMT_TAC[beal_klein_in_l; beal_klein_ivec_cast; int_of_num_th;
    BEAL_KLEIN_MAT_MULVEC_E2]);;

let BEAL_KLEIN_IN_L_C = prove
 (`!a b c. beal_klein_in_l (a,b,c) c`,
  ASM_SMT_TAC[beal_klein_in_l; beal_klein_ivec_cast; int_of_num_th;
    BEAL_KLEIN_MAT_MULVEC_E3]);;

let BEAL_KLEIN_IN_L_ADD = prove
 (`!L u v. beal_klein_in_l L u /\ beal_klein_in_l L v
           ==> beal_klein_in_l L (beal_klein_vec_add u v)`,
  REWRITE_TAC[beal_klein_in_l] THEN
  MESON_TAC[BEAL_KLEIN_ISMAP_CAST_VEC_ADD; BEAL_KLEIN_MAT_MULVEC_ADD]);;

let BEAL_KLEIN_IN_L_SCALE = prove
 (`!L u (n:int).
        beal_klein_in_l L u
        ==> beal_klein_in_l L (beal_klein_vec_scale (real_of_int n) u)`,
  REWRITE_TAC[beal_klein_in_l] THEN
  MESON_TAC[BEAL_KLEIN_ISMAP_CAST_VEC_SCALE; BEAL_KLEIN_MAT_MULVEC_SCALE]);;

let BEAL_KLEIN_IN_Q_OF_SCALE = prove
 (`!L u (n:int).
        beal_klein_in_q L (beal_klein_vec_scale (real_of_int n) u) /\
        ~(n = &0)
        ==> beal_klein_in_q L u`,
  ASM_SMT_TAC[beal_klein_in_q; INT_ENTIRE; int_mul_th;
    BEAL_KLEIN_VEC_SCALE_SCALE]);;

let BEAL_KLEIN_IN_Q_SCALE = prove
 (`!L u (n:int).
        beal_klein_in_q L u
        ==> beal_klein_in_q L (beal_klein_vec_scale (real_of_int n) u)`,
  ASM_SMT_TAC[beal_klein_in_q; BEAL_KLEIN_VEC_SCALE_SCALE;
    BEAL_KLEIN_IN_L_SCALE]);;

let BEAL_KLEIN_IN_Q_SCALE_INV = prove
 (`!L u (n:int).
        beal_klein_in_q L u /\ ~(n = &0)
        ==> beal_klein_in_q L
             (beal_klein_vec_scale (inv(real_of_int n)) u)`,
  ASM_SMT_TAC[BEAL_KLEIN_IN_Q_OF_SCALE; BEAL_KLEIN_VEC_SCALE_SCALE;
    REAL_MUL_RINV; BEAL_KLEIN_VEC_ONE_SCALE]);;

let BEAL_KLEIN_IN_Q_ADD = prove
 (`!L u v. beal_klein_in_q L u /\ beal_klein_in_q L v
           ==> beal_klein_in_q L (beal_klein_vec_add u v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_klein_in_q] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `m:int` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `n:int` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `m * n:int` THEN
  ASM_SMT_TAC[INT_ENTIRE; int_mul_th; BEAL_KLEIN_VEC_SCALE_ADD;
    BEAL_KLEIN_IN_L_ADD; BEAL_KLEIN_VEC_SCALE_SCALE;
    BEAL_KLEIN_IN_L_SCALE]);;

let BEAL_KLEIN_IN_Q_MULVEC = prove
 (`!L X (v:beal_klein_ivec).
        beal_klein_mat_cols X (beal_klein_in_q L)
        ==> beal_klein_in_q L
             (beal_klein_mat_mulvec X (beal_klein_ivec_cast v))`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; beal_klein_mat_cols; beal_klein_mat_mulvec;
    beal_klein_ivec_cast; BEAL_KLEIN_IN_Q_ADD; BEAL_KLEIN_IN_Q_SCALE]);;

(* Cast convenience for volumes.                                             *)

let BEAL_KLEIN_MAT_VOL_MUL_INT = prove
 (`!X (U:beal_klein_imat).
        beal_klein_mat_vol (beal_klein_mat_mul X (beal_klein_imat_cast U)) =
        beal_klein_mat_vol X * real_of_int(beal_klein_imat_det U)`,
  REWRITE_TAC[BEAL_KLEIN_MAT_VOL_MUL; BEAL_KLEIN_ISMAP_CAST_DET]);;

(* A triple of vectors of the rational span of a lattice of volume one has   *)
(* rational volume.                                                          *)

let BEAL_KLEIN_IN_Q_VOL = prove
 (`!L X. beal_klein_mat_cols X (beal_klein_in_q L) /\
         beal_klein_mat_vol L = &1
         ==> ?(n:int) (d:int).
                ~(d = &0) /\
                beal_klein_mat_vol X * real_of_int d = real_of_int n`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`a1:real`; `a2:real`; `a3:real`; `b1:real`; `b2:real`; `b3:real`;
    `c1:real`; `c2:real`; `c3:real`] THEN
  REWRITE_TAC[beal_klein_mat_cols; beal_klein_in_q; beal_klein_in_l] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `m:int` (CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_TAC `x:beal_klein_ivec`)))
     (CONJUNCTS_THEN2
       (X_CHOOSE_THEN `n:int` (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_TAC `y:beal_klein_ivec`)))
       (X_CHOOSE_THEN `p:int` (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_TAC `z:beal_klein_ivec`)))))
   ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`beal_klein_imat_det (x,y,z)`; `(m * n) * p:int`] THEN
  ASM_REWRITE_TAC[INT_ENTIRE] THEN
  MP_TAC(ISPECL [`L:beal_klein_mat`; `(x,y,z):beal_klein_imat`]
    BEAL_KLEIN_MAT_VOL_MUL_INT) THEN
  ASM_SMT_TAC[beal_klein_imat_cast; beal_klein_mat_mul;
    beal_klein_mat_vol; beal_klein_mat_det; beal_klein_vec_scale;
    beal_klein_vec_cross; beal_klein_vec_dot; real_div]);;
