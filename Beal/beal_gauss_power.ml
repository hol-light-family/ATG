(* ========================================================================= *)
(* Power and limit conveniences for price arguments: the real value of a     *)
(* tensor power (BEAL_GAUSS_REAL_TPOW) and of a scalar multiple              *)
(* (BEAL_GAUSS_REAL_SMUL), and the regularization (BEAL_GAUSS_LE_OF_POWER,   *)
(* with the limit BEAL_GAUSS_TENDSTO_LOG_LINEAR): an inequality for all n-th *)
(* powers up to a logarithmic error is an inequality.                        *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml,                         *)
(* Tensor/rh_price_basic.ml).                                                *)
(* - The price is its value function P with rh_flex_price k v P (k:A ring    *)
(*   the field, v:A->real); its real value is rh_flex_price_real P L TT; a   *)
(*   tensor is TT:idx->A with values in ring_carrier k on the format         *)
(*   tr_tensor_layout_fmt L; that it is not zero is                          *)
(*   ?x. x IN fmt L /\ ~(TT x = ring_0 k); its multiple by c is              *)
(*   \x. ring_mul k c (TT x); the powers of the layout and of the tensor are *)
(*   tr_tensor_layout_pow L n and tr_tensor_tpow k TT n.                     *)
(* - The limit of a sequence is ---> .. sequentially.                        *)
(* - The typing hypotheses are explicit (tensor and scalar in the carrier).  *)
(*   In BEAL_GAUSS_REAL_SMUL, c is a nonzero element of the carrier, so v c  *)
(*   is positive. In the last two statements the arguments of log are at     *)
(*   least 1.                                                                *)
(* Inputs: Tensor/rh_price_basic.ml (RH_FLEX_PRICE_REAL_TPI,                 *)
(* RH_FLEX_PRICE_VAL_SMUL, RH_FLEX_PRICE_VAL_EQ_REAL) through                *)
(* Beal/beal_prelude.ml.                                                     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_GAUSS_REAL_TPOW = prove
 (`!(k:A ring) v (P:flex_price) L TT (n:num).
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
        ==> rh_flex_price_real P (tr_tensor_layout_pow L n)
                               (tr_tensor_tpow k TT n) =
            &n * rh_flex_price_real P L TT`,
  ASM_SMT_TAC[tr_tensor_layout_pow; tr_tensor_tpow; RH_FLEX_PRICE_REAL_TPI;
    FINITE_NUMSEG_LT; SUM_CONST; CARD_NUMSEG_LT]);;

let BEAL_GAUSS_REAL_SMUL = prove
 (`!(k:A ring) v (P:flex_price) L TT c.
        rh_flex_price k v P /\
        c IN ring_carrier k /\ ~(c = ring_0 k) /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
        ==> rh_flex_price_real P L (\x. ring_mul k c (TT x)) =
            log (v c) + rh_flex_price_real P L TT`,
  ASM_SMT_TAC[RH_BASIC_FLEX; ABSOLUTE_VALUE_POS_LT; RH_FLEX_PRICE_VAL_SMUL;
    RH_FLEX_PRICE_VAL_EQ_REAL; RH_LOG_BOT_POS; RH_BOT_ADD; rh_flex_price_real;
    rh_bot_unbot]);;

let BEAL_GAUSS_TENDSTO_LOG_LINEAR = prove
 (`!d:real. &0 <= d
            ==> ((\n. log (&n * d + &1) / &n) ---> &0) sequentially`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. log (&n) / &n + log (d + &1) * inv (&n)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    ASM_SMT_TAC[REAL_LE_MUL; LOG_POS; LOG_MONO_LE_IMP; LOG_MUL; real_div;
      REAL_ADD_RDISTRIB; REAL_LE_RMUL; REAL_LE_INV_EQ];
    MATCH_MP_TAC REALLIM_NULL_ADD THEN REWRITE_TAC[REALLIM_LOG_OVER_N] THEN
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N]]);;

(* Regularization: an inequality up to a sublinear (here logarithmic) error  *)
let BEAL_GAUSS_LE_OF_POWER = prove
 (`!(a:real) b d c.
        &0 <= d /\
        (!n. 0 < n ==> &n * a <= &n * b + c * log (&n * d + &1))
        ==> a <= b`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL
   [`sequentially`; `\n. b + c * (log (&n * d + &1) / &n)`;
    `b:real`; `a:real`] REALLIM_LBOUND) THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `((\n. b + c * (log (&n * d + &1) / &n)) ---> b + c * &0) sequentially`
    MP_TAC THENL
     [MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
      MATCH_MP_TAC REALLIM_LMUL THEN ASM_SIMP_TAC[BEAL_GAUSS_TENDSTO_LOG_LINEAR];
      REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID]];
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `&n * a <= &n * (b + c * (log (&n * d + &1) / &n))`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_FIELD
       `&0 < n ==> n * (b + c * (l / n)) = n * b + c * l`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LMUL_EQ]]]);;

type_invention_error := false;;
