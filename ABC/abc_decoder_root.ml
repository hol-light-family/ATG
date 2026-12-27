(* ========================================================================= *)
(* Steps (heights) of positive roots and the decompositions of a root into   *)
(* two positive roots through an intermediate index k.                       *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Roots are pairs as in ABC/abc_decoder_group_defs.ml. The intermediate   *)
(*   indices of a root r are the set abc_decoder_root_mid r of the k with    *)
(*   FST r < k < SND r; the two parts of r at k are                          *)
(*   abc_decoder_root_left r k = (FST r,k) and abc_decoder_root_right r k =  *)
(*   (k,SND r). Their first components are restated as                       *)
(*   ABC_DECODER_ROOT_LEFT_I and _RIGHT_I.                                   *)
(* - The hypotheses on roots and indices are explicit                        *)
(*   (r IN abc_decoder_root s, k IN abc_decoder_root_mid r); the counts are  *)
(*   CARD.                                                                   *)
(* - ABC_DECODER_ROOT_LEFT_IN, ABC_DECODER_ROOT_RIGHT_IN: the parts of a     *)
(*   root are roots; FINITE_ABC_DECODER_ROOT_MID.                            *)
(* Priority: num.                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 19 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_decoder_group_defs.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Steps of the special roots.                                               *)
(* ------------------------------------------------------------------------- *)

let ABC_DECODER_ROOT_STEP_SIMPLE = prove
 (`!i. abc_decoder_root_step (abc_decoder_root_simple i) = 1`,
  REWRITE_TAC[abc_decoder_root_step; abc_decoder_root_simple] THEN ARITH_TAC);;

let ABC_DECODER_ROOT_STEP_TOP = prove
 (`!s. abc_decoder_root_step (abc_decoder_root_top s) = s`,
  REWRITE_TAC[abc_decoder_root_step; abc_decoder_root_top] THEN ARITH_TAC);;

let ABC_DECODER_ROOT_STEP_POS = prove
 (`!s rt. rt IN abc_decoder_root s ==> 0 < abc_decoder_root_step rt`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_root_step] THEN
  ARITH_TAC);;

let ABC_DECODER_ROOT_STEP_LE = prove
 (`!s rt. rt IN abc_decoder_root s ==> abc_decoder_root_step rt <= s`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_root_step] THEN
  ARITH_TAC);;

let ABC_DECODER_ROOT_CARD_LE = prove
 (`!s. CARD (abc_decoder_root s) <= s EXP 2`,
  GEN_TAC THEN
  TRANS_TAC LE_TRANS
   `CARD (IMAGE (\x:num#num. (FST x,SND x + 1))
                ({i:num | i < s} CROSS {j:num | j < s}))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG_LT; SUBSET;
      FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; IN_IMAGE; EXISTS_PAIR_THM;
      IN_CROSS; IN_ELIM_THM; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`i:num`; `j - 1`] THEN ASM_ARITH_TAC;
    ASM_SMT_TAC[CARD_IMAGE_LE; FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS;
      CARD_NUMSEG_LT; EXP_2]]);;

(* ------------------------------------------------------------------------- *)
(* Decompositions into two positive roots.                                   *)
(* ------------------------------------------------------------------------- *)

let abc_decoder_root_mid = new_definition
 `abc_decoder_root_mid (rt:num#num) = {k:num | FST rt < k /\ k < SND rt}`;;

let abc_decoder_root_left = new_definition
 `abc_decoder_root_left (rt:num#num) (k:num) = (FST rt,k)`;;

let abc_decoder_root_right = new_definition
 `abc_decoder_root_right (rt:num#num) (k:num) = (k,SND rt)`;;

let FINITE_ABC_DECODER_ROOT_MID = prove
 (`!rt. FINITE (abc_decoder_root_mid rt)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{k:num | k < SND(rt:num#num)}` THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; abc_decoder_root_mid; SUBSET; IN_ELIM_THM]);;

let ABC_DECODER_ROOT_LEFT_I = prove
 (`!rt k. FST (abc_decoder_root_left rt k) = FST rt`,
  REWRITE_TAC[abc_decoder_root_left]);;

let ABC_DECODER_ROOT_RIGHT_I = prove
 (`!rt k. FST (abc_decoder_root_right rt k) = k`,
  REWRITE_TAC[abc_decoder_root_right]);;

let ABC_DECODER_ROOT_LEFT_IN = prove
 (`!s rt k. rt IN abc_decoder_root s /\ k IN abc_decoder_root_mid rt
            ==> abc_decoder_root_left rt k IN abc_decoder_root s`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_root_mid;
              abc_decoder_root_left; IN_ELIM_THM] THEN
  ARITH_TAC);;

let ABC_DECODER_ROOT_RIGHT_IN = prove
 (`!s rt k. rt IN abc_decoder_root s /\ k IN abc_decoder_root_mid rt
            ==> abc_decoder_root_right rt k IN abc_decoder_root s`,
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_ABC_DECODER_ROOT; abc_decoder_root_mid;
    abc_decoder_root_right; IN_ELIM_THM]);;

let ABC_DECODER_ROOT_STEP_ADD = prove
 (`!rt k. k IN abc_decoder_root_mid rt
          ==> abc_decoder_root_step (abc_decoder_root_left rt k) +
              abc_decoder_root_step (abc_decoder_root_right rt k) =
              abc_decoder_root_step rt`,
  REWRITE_TAC[FORALL_PAIR_THM; abc_decoder_root_mid; abc_decoder_root_left;
              abc_decoder_root_right; abc_decoder_root_step; IN_ELIM_THM] THEN
  ARITH_TAC);;

let ABC_DECODER_ROOT_STEP_LEFT_LT = prove
 (`!rt k. k IN abc_decoder_root_mid rt
          ==> abc_decoder_root_step (abc_decoder_root_left rt k) <
              abc_decoder_root_step rt`,
  REWRITE_TAC[FORALL_PAIR_THM; abc_decoder_root_mid; abc_decoder_root_left;
              abc_decoder_root_step; IN_ELIM_THM] THEN
  ARITH_TAC);;

let ABC_DECODER_ROOT_STEP_RIGHT_LT = prove
 (`!rt k. k IN abc_decoder_root_mid rt
          ==> abc_decoder_root_step (abc_decoder_root_right rt k) <
              abc_decoder_root_step rt`,
  REWRITE_TAC[FORALL_PAIR_THM; abc_decoder_root_mid; abc_decoder_root_right;
              abc_decoder_root_step; IN_ELIM_THM] THEN
  ARITH_TAC);;
