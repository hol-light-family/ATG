(* ========================================================================= *)
(* Beal's conjecture, signature (3,4,7): the laws of the physical Klein      *)
(* model (the physical laws); two of the twelve are proved here.             *)
(*                                                                           *)
(* The physical laws are twelve theorems (a file that cites one of them      *)
(* needs this file, which loads the three others):                           *)
(*   BEAL_KLEIN_PHYS_SYZYGY      Beal/beal_klein_physical_frames.ml          *)
(*   BEAL_KLEIN_PHYS_HOM                                                     *)
(*   BEAL_KLEIN_PHYS_UPPER       Beal/beal_klein_physical_bounds.ml          *)
(*   BEAL_KLEIN_PHYS_LOWER                                                   *)
(*   BEAL_KLEIN_PHYS_MAINVOL     Beal/beal_klein_physical_frames.ml          *)
(*   BEAL_KLEIN_PHYS_SIDEVOL                                                 *)
(*   BEAL_KLEIN_PHYS_MAINMODEL                                               *)
(*   BEAL_KLEIN_PHYS_SIDEMODEL                                               *)
(*   BEAL_KLEIN_PHYS_EVAL        below (from the theorem                     *)
(*                               BEAL_KLEIN_PHYS_EVAL_MODEL of               *)
(*                               Beal/beal_klein_physical_covariance.ml)     *)
(*   BEAL_KLEIN_PHYS_CHANGEMODEL Beal/beal_klein_physical_covariance.ml      *)
(*   BEAL_KLEIN_PHYS_FRAMEQ                                                  *)
(*   BEAL_KLEIN_INTEGRAL_J       below                                       *)
(*                                                                           *)
(* Proof of BEAL_KLEIN_INTEGRAL_J: by BEAL_KLEIN_PHYS_FRAMEQ the columns v,  *)
(* k v, l v are in the rational span of the lattice L of volume one, so      *)
(* j v = vol(v, k v, l v) is a rational number n / d (BEAL_KLEIN_IN_Q_VOL);  *)
(* by BEAL_KLEIN_PHYS_SYZYGY its square is rhs(q,h,t), an integer when q, h, *)
(* t are integers (BEAL_KLEIN_ISMAP_CAST_RHS at the integers int_of_real of  *)
(* q, h, t); hence d^2 divides n^2, d divides n (INT_DIVIDES_POW2_REV), and  *)
(* j v is an integer.                                                        *)
(*                                                                           *)
(* Loading this file loads Beal/beal_klein_physical_frames.ml, which is a    *)
(* computation.                                                              *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_klein_theory.ml";;
needs "Beal/beal_klein_map.ml";;
needs "Beal/beal_klein_lattice.ml";;
needs "Beal/beal_klein_physical_frames.ml";;
needs "Beal/beal_klein_physical_covariance.ml";;
needs "Beal/beal_klein_physical_bounds.ml";;

prioritize_num();;
prioritize_real();;

let BEAL_KLEIN_INTEGRAL_J = prove
 (`!L (A:beal_klein_iform) v.
        beal_klein_mat_vol L = &1 /\
        beal_klein_model L (&1) (beal_klein_iform_cast A) /\
        beal_klein_in_l L v /\
        integer(beal_klein_phys_q v) /\ integer(beal_klein_phys_h v) /\
        integer(beal_klein_phys_t v)
        ==> integer(beal_klein_phys_j v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`L:beal_klein_mat`;
                `(v,beal_klein_phys_k v,beal_klein_phys_l v):beal_klein_mat`]
        BEAL_KLEIN_IN_Q_VOL) THEN
  ASM_SIMP_TAC[beal_klein_mat_cols; BEAL_KLEIN_IN_L_IN_Q;
               GSYM beal_klein_phys_j; BEAL_KLEIN_PHYS_FRAMEQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:int` (X_CHOOSE_THEN `d:int`
   (CONJUNCTS_THEN2 (LABEL_TAC "d0") (LABEL_TAC "jd")))) THEN
  SUBGOAL_THEN `(d:int) divides n` MP_TAC THENL
   [MATCH_MP_TAC INT_DIVIDES_POW2_REV THEN EXISTS_TAC `2` THEN
    REWRITE_TAC[ARITH_EQ; int_divides] THEN
    EXISTS_TAC
     `beal_klein_iinvdata_rhs (int_of_real(beal_klein_phys_q v))
                              (int_of_real(beal_klein_phys_h v))
                              (int_of_real(beal_klein_phys_t v))` THEN
    ASM_SIMP_TAC[int_eq; int_pow_th; int_mul_th; BEAL_KLEIN_ISMAP_CAST_RHS;
      REAL_OF_INT_OF_REAL; GSYM BEAL_KLEIN_PHYS_SYZYGY] THEN
    REMOVE_THEN "jd" (SUBST1_TAC o SYM) THEN CONV_TAC REAL_RING;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:int` SUBST_ALL_TAC) THEN
    SUBGOAL_THEN `beal_klein_phys_j v = real_of_int z`
     (fun th -> REWRITE_TAC[th; INTEGER_REAL_OF_INT]) THEN
    REMOVE_THEN "jd" MP_TAC THEN REMOVE_THEN "d0" MP_TAC THEN
    REWRITE_TAC[int_eq; int_mul_th; int_of_num_th] THEN
    CONV_TAC REAL_FIELD]);;

(* This physical law follows from BEAL_KLEIN_PHYS_EVAL_MODEL, which does not *)
(* need the first hypothesis.                                                *)

let BEAL_KLEIN_PHYS_EVAL = prove
 (`!X g A u.
        ~(beal_klein_mat_vol X = &0) /\ beal_klein_model X g A
        ==> beal_klein_form_q A u =
            g * beal_klein_phys_q (beal_klein_mat_mulvec X u) /\
            beal_klein_form_h A u =
            g pow 3 * beal_klein_mat_vol X pow 2 *
            beal_klein_phys_h (beal_klein_mat_mulvec X u) /\
            beal_klein_form_t9 A u =
            &9 * g pow 8 * beal_klein_mat_vol X pow 6 *
            beal_klein_phys_t (beal_klein_mat_mulvec X u)`,
  ASM_SMT_TAC[BEAL_KLEIN_PHYS_EVAL_MODEL]);;
