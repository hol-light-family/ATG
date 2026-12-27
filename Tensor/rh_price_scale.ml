(* ========================================================================= *)
(* The flat width of a dilated finite set of points (homogeneity of degree   *)
(* one for nonnegative factors: TR_TENSOR_FLAT_WIDTH_IMAGE_SMUL), and the    *)
(* homogeneity of the soft maximum under positive scaling of the reals with  *)
(* a bottom element (RH_SCALE_BOT_SOFT).                                     *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_flat_defs.ml and                *)
(* Tensor/rh_price_soft.ml).                                                 *)
(* - The flat width of a finite set of the plane is tr_tensor_flat_width s   *)
(*   for a FINITE set s:real^2->bool; its dilation by a is                   *)
(*   IMAGE (\x. a % x) s.                                                    *)
(* - The soft maximum is rh_soft J w c over a FINITE set J of any type; the  *)
(*   scaling is rh_scale_bot.                                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_soft.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let TR_TENSOR_FLAT_WIDTH_IMAGE_SMUL = prove
 (`!(s:real^2->bool) a.
        FINITE s /\ &0 <= a
        ==> tr_tensor_flat_width (IMAGE (\x. a % x) s) =
            a * tr_tensor_flat_width s`,
  ASM_SMT_TAC[tr_tensor_flat_width; IMAGE_EQ_EMPTY;
    OAI_LINEAR_ALGEBRA_SPECTRAL_BOOKS_MEAN_WIDTH_SMUL]);;

let RH_SCALE_BOT_SOFT = prove
 (`!(J:B->bool) a w c.
        FINITE J /\ &0 < a
        ==> rh_scale_bot a (rh_soft J w c) =
            rh_soft J (a * w) (\i. rh_scale_bot a (c i))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_RZERO; RH_SOFT_ZERO] THEN
    MATCH_MP_TAC RH_PRICE_DEFS_LE_EXT THEN X_GEN_TAC `z:real option` THEN
    SUBGOAL_THEN
     `!x. rh_bot_le (rh_scale_bot a x) z <=>
          rh_bot_le x (rh_scale_bot (inv a) z)`
     ASSUME_TAC THENL
     [ASM_SMT_TAC[RH_SCALE_BOT_SCALE_BOT; REAL_MUL_RINV; RH_SCALE_BOT_LE_SCALE_BOT];
      ASM_SIMP_TAC[RH_PRICE_DEFS_SUP_LE_LEMMA]];
    ASM_SIMP_TAC[rh_soft; REAL_ENTIRE; REAL_LT_IMP_NZ; RH_SCALE_BOT_SCALE_BOT] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `~(w = &0)` THEN
    CONV_TAC REAL_FIELD]);;
