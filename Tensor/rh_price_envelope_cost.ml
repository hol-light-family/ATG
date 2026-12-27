(* ========================================================================= *)
(* The logarithm of the largest absolute value of the entries of a tensor    *)
(* (rh_envelope_log_sup) with its order, zero, product and scalar laws and   *)
(* the ultrametric bound for sums, and the raw cost of a tensor for a cold   *)
(* price H and a nonarchimedean absolute value v (H plus that logarithm),    *)
(* which is a flexible price for v.                                          *)
(*                                                                           *)
(*   rh_envelope_log_sup v X TT     the log of the largest entry of TT, X    *)
(*                                  the format of TT                         *)
(*   rh_envelope_cost v H           the raw cost                             *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml and                      *)
(* Tensor/rh_price_basic.ml).                                                *)
(* - rh_envelope_log_sup v X TT is the finite sup rh_bot_sup X of the        *)
(*   rh_log_bot (v (TT x)) over the format X (a set of any type C; NONE for  *)
(*   empty X).                                                               *)
(* - The field is a ring k:A ring and v:A->real; that v is an absolute       *)
(*   value is absolute_value k v where a lemma uses it, and that it is       *)
(*   nonarchimedean is nonarchimedean_absolute_value k v. Tensors take       *)
(*   values in ring_carrier k on X. That TT is zero is                       *)
(*   !x. x IN X ==> TT x = ring_0 k; the product of two tensors, a scalar    *)
(*   multiple and finite sums of tensors are tr_tensor_tmul k (on the        *)
(*   format ixprod X Y), \x. ring_mul k c (TT x) and pointwise ring sums     *)
(*   over a FINITE set J of any type.                                        *)
(* - FINITE X is a hypothesis where needed; RH_ENVELOPE_LOG_SUP_LE assumes   *)
(*   it (the HOL sup of an infinite family is unspecified);                  *)
(*   RH_ENVELOPE_LOG_SUP_EQ_BOT holds for all X.                             *)
(* - The raw cost is given by its value function, rh_envelope_cost v H =     *)
(*   \L TT. rh_bot_add (H L TT) (the log sup of TT on the format of L);      *)
(*   RH_ENVELOPE_COST states that it is a flexible price for v when H is     *)
(*   one for rh_triv_av k and v is nonarchimedean; RH_ENVELOPE_COST_VAL is   *)
(*   that equation applied to L and TT.                                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/rh_price_basic.ml";;
needs "Tensor/rh_price_soft.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The log of the largest entry.                                             *)
(* ------------------------------------------------------------------------- *)

let rh_envelope_log_sup = new_definition
 `rh_envelope_log_sup (v:A->real) (X:C->bool) (TT:C->A) =
    rh_bot_sup X (\x. rh_log_bot (v (TT x)))`;;

let RH_ENVELOPE_ENTRY_LE_LOG_SUP = prove
 (`!(v:A->real) (X:C->bool) TT x.
        FINITE X /\ x IN X
        ==> rh_bot_le (rh_log_bot (v (TT x))) (rh_envelope_log_sup v X TT)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_envelope_log_sup] THEN
  ASM_SMT_TAC[RH_BOT_LE_SUP]);;

let RH_ENVELOPE_LOG_SUP_LE = prove
 (`!(v:A->real) (X:C->bool) TT a.
        FINITE X /\ (!x. x IN X ==> rh_bot_le (rh_log_bot (v (TT x))) a)
        ==> rh_bot_le (rh_envelope_log_sup v X TT) a`,
  SIMP_TAC[rh_envelope_log_sup; RH_PRICE_DEFS_SUP_LE_LEMMA]);;

let RH_ENVELOPE_LOG_SUP_NONPOS = prove
 (`!(k:A ring) v (X:C->bool) TT.
        absolute_value k v /\ FINITE X /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!x. x IN X ==> v (TT x) <= &1)
        ==> rh_bot_le (rh_envelope_log_sup v X TT) (SOME(&0))`,
  ASM_SMT_TAC[RH_ENVELOPE_LOG_SUP_LE; RH_LOG_BOT_ONE; RH_LOG_BOT_MONO;
    ABSOLUTE_VALUE_POS]);;

let RH_ENVELOPE_LOG_SUP_EQ_BOT = prove
 (`!(k:A ring) v (X:C->bool) TT.
        absolute_value k v /\ (!x. x IN X ==> TT x IN ring_carrier k)
        ==> (rh_envelope_log_sup v X TT = NONE <=>
             !x. x IN X ==> TT x = ring_0 k)`,
  ASM_SMT_TAC[rh_envelope_log_sup; RH_BOT_SUP_EQ_NONE; RH_LOG_BOT_EQ_BOT;
    ABSOLUTE_VALUE_EQ_0]);;

let RH_ENVELOPE_ADD_LOG_SUP_LE = prove
 (`!(v:A->real) (X:C->bool) TT a b.
        FINITE X /\
        (!x. x IN X ==> rh_bot_le (rh_bot_add a (rh_log_bot (v (TT x)))) b)
        ==> rh_bot_le (rh_bot_add a (rh_envelope_log_sup v X TT)) b`,
  ASM_SMT_TAC[rh_envelope_log_sup; RH_BOT_ADD; RH_BOT_LE;
    RH_SOFT_BOT_SUP_ATTAINED]);;

let RH_ENVELOPE_LOG_SUP_TMUL = prove
 (`!(k:A ring) v (X:idx->bool) (Y:idx->bool) TT U.
        absolute_value k v /\ FINITE X /\ FINITE Y /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!y. y IN Y ==> U y IN ring_carrier k)
        ==> rh_envelope_log_sup v (ixprod X Y) (tr_tensor_tmul k TT U) =
            rh_bot_add (rh_envelope_log_sup v X TT)
                       (rh_envelope_log_sup v Y U)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC RH_ENVELOPE_LOG_SUP_LE THEN
    ASM_SIMP_TAC[TR_BASIC_FINITE_IXPROD; TR_BASIC_FORALL_IN_IXPROD;
                 TR_TENSOR_TMUL_APPLY; ABSOLUTE_VALUE_MUL; RH_LOG_BOT_MUL] THEN
    ASM_SMT_TAC[RH_BOT_LE_ADD2; RH_ENVELOPE_ENTRY_LE_LOG_SUP];
    MATCH_MP_TAC RH_ENVELOPE_ADD_LOG_SUP_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[RH_BOT_ADD_SYM] THEN
    MATCH_MP_TAC RH_ENVELOPE_ADD_LOG_SUP_LE THEN
    ASM_SMT_TAC[RH_ENVELOPE_ENTRY_LE_LOG_SUP; TR_BASIC_FINITE_IXPROD;
      TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_TMUL_APPLY; ABSOLUTE_VALUE_MUL;
      RH_LOG_BOT_MUL]]);;

let RH_ENVELOPE_LOG_SUP_SMUL = prove
 (`!(k:A ring) v (X:C->bool) c TT.
        absolute_value k v /\ FINITE X /\ c IN ring_carrier k /\
        (!x. x IN X ==> TT x IN ring_carrier k)
        ==> rh_envelope_log_sup v X (\x. ring_mul k c (TT x)) =
            rh_bot_add (rh_log_bot (v c)) (rh_envelope_log_sup v X TT)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ENVELOPE_LOG_SUP_LE; ABSOLUTE_VALUE_MUL; RH_LOG_BOT_MUL;
     RH_BOT_LE_ADD2; RH_ENVELOPE_ENTRY_LE_LOG_SUP; RH_BOT_LE_REFL];
    ASM_SMT_TAC[RH_ENVELOPE_ADD_LOG_SUP_LE; RH_ENVELOPE_ENTRY_LE_LOG_SUP;
      ABSOLUTE_VALUE_MUL; RH_LOG_BOT_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Ultrametric bounds for sums.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_ENVELOPE_LOG_BOT_SUM_LE = prove
 (`!(k:A ring) v (J:I->bool) t a.
        nonarchimedean_absolute_value k v /\ FINITE J /\
        (!i. i IN J ==> t i IN ring_carrier k) /\
        (!i. i IN J ==> rh_bot_le (rh_log_bot (v (t i))) a)
        ==> rh_bot_le (rh_log_bot (v (ring_sum k J t))) a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE) THEN
  ASM_CASES_TAC `J:I->bool = {}` THENL
   [ASM_SIMP_TAC[RING_SUM_CLAUSES; ABSOLUTE_VALUE_0; RH_LOG_BOT_ZERO; RH_BOT_LE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `IMAGE (\i. (v:A->real) ((t:I->A) i)) J` SUP_FINITE) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; FORALL_IN_IMAGE; IN_IMAGE] THEN
  ASM_SMT_TAC[RH_BOT_LE_TRANS; RH_LOG_BOT_MONO; ABSOLUTE_VALUE_POS; RING_SUM;
    NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_SUM_LE]);;

let RH_ENVELOPE_LOG_SUP_SUM_LE = prove
 (`!(k:A ring) v (X:C->bool) (J:I->bool) TT a.
        nonarchimedean_absolute_value k v /\ FINITE X /\ FINITE J /\
        (!i x. i IN J /\ x IN X ==> TT i x IN ring_carrier k) /\
        (!i. i IN J ==> rh_bot_le (rh_envelope_log_sup v X (TT i)) a)
        ==> rh_bot_le (rh_envelope_log_sup v X (\x. ring_sum k J (\i. TT i x)))
                      a`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_ENVELOPE_LOG_SUP_LE THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:C` THEN DISCH_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) RH_ENVELOPE_LOG_BOT_SUM_LE o
    lhand o snd) THEN
  ASM_SMT_TAC[RH_BOT_LE_TRANS; RH_ENVELOPE_ENTRY_LE_LOG_SUP]);;

(* ------------------------------------------------------------------------- *)
(* The raw cost.                                                             *)
(* ------------------------------------------------------------------------- *)

let rh_envelope_cost = new_definition
 `rh_envelope_cost (v:A->real) (H:flex_price) =
    \L TT. rh_bot_add (H L TT)
                      (rh_envelope_log_sup v (tr_tensor_layout_fmt L) TT)`;;

let RH_ENVELOPE_COST_VAL = prove
 (`!(v:A->real) (H:flex_price) L TT.
        rh_envelope_cost v H L TT =
        rh_bot_add (H L TT) (rh_envelope_log_sup v (tr_tensor_layout_fmt L) TT)`,
  REWRITE_TAC[rh_envelope_cost]);;

let RH_ENVELOPE_BOT_ADD_AC = prove
 (`(!a b c d. rh_bot_add (rh_bot_add a c) (rh_bot_add b d) =
              rh_bot_add (rh_bot_add a b) (rh_bot_add c d)) /\
   (!a b c. rh_bot_add a (rh_bot_add b c) = rh_bot_add b (rh_bot_add a c))`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; option_INJ] THEN REAL_ARITH_TAC);;

let RH_ENVELOPE_COST = prove
 (`!(k:A ring) v (H:flex_price).
        rh_flex_price k (rh_triv_av k) H /\
        nonarchimedean_absolute_value k v
        ==> rh_flex_price k v (rh_envelope_cost v H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASSUME_TAC(MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE
    (ASSUME `nonarchimedean_absolute_value (k:A ring) v`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [rh_flex_price]) THEN
  ASM_REWRITE_TAC[rh_flex_price; RH_ENVELOPE_COST_VAL] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_BOT_ADD_EQ_NONE; RH_ENVELOPE_LOG_SUP_EQ_BOT];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PROD; RH_ENVELOPE_LOG_SUP_TMUL;
      TR_TENSOR_LAYOUT_FINITE; RH_ENVELOPE_BOT_ADD_AC];
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RH_ENVELOPE_LOG_SUP_SMUL; TR_TENSOR_LAYOUT_FINITE] THEN
    ASM_SMT_TAC[ABSOLUTE_VALUE_0; RH_LOG_BOT_ZERO; RH_BOT_ADD;
      RH_TRIV_AV_EQ_ONE; RH_LOG_BOT_ONE; RH_BOT_ADD_LID; RH_ENVELOPE_BOT_ADD_AC];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_BOT_LE_ADD2 THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_TRIV_AV_LE_ONE];
      MATCH_MP_TAC RH_ENVELOPE_LOG_SUP_LE THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_FINITE] THEN X_GEN_TAC `y:idx` THEN
      DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_ASSUM(ASSUME_TAC o MATCH_MP
       (ONCE_REWRITE_RULE[IMP_CONJ] RH_PRICE_DEFS_KERNEL_CARRIER)) THEN
      MATCH_MP_TAC RH_ENVELOPE_LOG_BOT_SUM_LE THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_FINITE; RING_MUL] THEN
      X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
      TRANS_TAC RH_BOT_LE_TRANS `rh_log_bot ((v:A->real) ((TT:idx->A) x))` THEN
      ASM_SIMP_TAC[RH_ENVELOPE_ENTRY_LE_LOG_SUP; TR_TENSOR_LAYOUT_FINITE] THEN
      MATCH_MP_TAC RH_LOG_BOT_MONO THEN
      ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL] THEN CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LE_MUL; ABSOLUTE_VALUE_POS];
        MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ a * b <= a * &1 ==> a * b <= a`) THEN
        ASM_SMT_TAC[ABSOLUTE_VALUE_POS; REAL_LE_LMUL]]]]);;
