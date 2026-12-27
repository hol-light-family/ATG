(* ========================================================================= *)
(* Elementary reasoning with prices that does not need the direct sum law:   *)
(* the trivial absolute value, values at zero, real values, monotonicity     *)
(* under local pullbacks, pushes, contractions and restrictions, reindexing  *)
(* (equivalences, comap), constant, delta, pure and atom tensors, and n-ary  *)
(* tensor products (tr_tensor_tpi, tr_tensor_tpow).                          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml).                        *)
(* - A price without a direct sum law is its value function                  *)
(*   P:(S)layout->(idx->A)->real option with rh_flex_price k v P, the field  *)
(*   being a ring k:A ring and v:A->real. Its value at L and TT is P L TT    *)
(*   and its real value is rh_flex_price_real P L TT.                        *)
(* - Tensors are TT:idx->A with values in ring_carrier k on the format; the  *)
(*   theorems assume it. Pure tensors and kernels lie in the carrier by      *)
(*   TR_TENSOR_LAYOUT_PURE_IN_CARRIER.                                       *)
(* - The tensors 0 and 1 are \x. ring_0 k and \x. ring_1 k; that T is not    *)
(*   zero is ?x. x IN fmt L /\ ~(TT x = ring_0 k), fmt L being               *)
(*   tr_tensor_layout_fmt L; the multiple of T by c is                       *)
(*   \x. ring_mul k c (TT x); sums over a format are ring sums.              *)
(* - That the format is not empty is ~(fmt L = {}); a local equivalence e    *)
(*   of the formats of L and M is BIJ e (fmt L) (fmt M) with                 *)
(*   tr_tensor_layout_local L M e; L reindexed along e is                    *)
(*   tr_tensor_layout_comap Y L e with BIJ e Y (fmt L), and the reindexed    *)
(*   tensor is \y. TT (e y).                                                 *)
(* - The atom layout tr_tensor_layout_atom a X: FINITE X and TT in the       *)
(*   carrier on X.                                                           *)
(* - The n-fold multiple of a value x (RH_FLEX_PRICE_VAL_TPOW) is            *)
(*   rh_bot_sum over the numbers below n of the constant x                   *)
(*   (RH_SOFT_BOT_NSMUL_SOME in Tensor/rh_price_soft.ml evaluates it for a   *)
(*   value SOME a).                                                          *)
(* - The values of the trivial absolute value are RH_TRIV_AV_APPLY of        *)
(*   Tensor/rh_price_defs.ml (no new theorem).                               *)
(* - RH_TMUL_NE_ZERO, RH_TPI_NE_ZERO, RH_TPOW_NE_ZERO are stated for         *)
(*   formats given as sets X, Y of idx (ixprod, ixpi, ixpow), with values    *)
(*   in the carrier, over an integral domain.                                *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 34 of the 38 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
needs "Tensor/tr_tensor_layout_restrictions.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The trivial absolute value.                                               *)
(* ------------------------------------------------------------------------- *)

let RH_TRIV_AV_EQ_ONE = prove
 (`!(k:A ring) x. ~(x = ring_0 k) ==> rh_triv_av k x = &1`,
  SIMP_TAC[RH_TRIV_AV_APPLY]);;

let RH_TRIV_AV_LE_ONE = prove
 (`!(k:A ring) x. rh_triv_av k x <= &1`,
  REPEAT GEN_TAC THEN ASM_SMT_TAC[RH_TRIV_AV_APPLY]);;

(* ------------------------------------------------------------------------- *)
(* Zero tensors and real values.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_BASIC_FLEX = prove
 (`!(k:A ring) v (P:flex_price).
        rh_flex_price k v P
        ==> field k /\ absolute_value k v /\ ~(ring_1 k = ring_0 k) /\
            v (ring_1 k) = &1 /\ v (ring_0 k) = &0 /\
            (!x. x IN ring_carrier k ==> &0 <= v x)`,
  ASM_SMT_TAC[RH_FLEX_PRICE_SETTING; ABSOLUTE_VALUE_1; ABSOLUTE_VALUE_0; FIELD_NONTRIVIAL;
    ABSOLUTE_VALUE_POS]);;

let RH_FLEX_PRICE_VAL_ZERO = prove
 (`!(k:A ring) v (P:flex_price) L. rh_flex_price k v P ==> P L (\x. ring_0 k) = NONE`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_EQ_BOT; RING_0]);;

let RH_FLEX_PRICE_VAL_EQ_REAL = prove
 (`!(k:A ring) v (P:flex_price) L TT.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k))
        ==> P L TT = SOME(rh_flex_price_real P L TT)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[rh_flex_price_real] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_FLEX_PRICE_VAL_EQ_BOT) THEN
  SPEC_TAC(`(P:flex_price) L TT`,`y:real option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; rh_bot_unbot] THEN ASM_MESON_TAC[]);;

let RH_FLEX_PRICE_VAL_LE_REAL = prove
 (`!(P:flex_price) L TT. rh_bot_le (P L TT) (SOME(rh_flex_price_real P L TT))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_flex_price_real] THEN
  SPEC_TAC(`(P:flex_price) L TT`,`y:real option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; rh_bot_unbot; RH_BOT_LE; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Monotonicity under local operations.                                      *)
(* ------------------------------------------------------------------------- *)

let RH_FLEX_PRICE_VAL_LE_OF_PULL_MUL = prove
 (`!(k:A ring) v (P:flex_price) L M TT U f g.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_local M L f /\ tr_tensor_layout_pure k M g /\
        (!y. y IN tr_tensor_layout_fmt M ==> v (g y) <= &1) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y = ring_mul k (TT (f y)) (g y))
        ==> rh_bot_le (P M U) (P L TT)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  MATCH_MP_TAC RH_FLEX_PRICE_MONO_KERNEL THEN MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`;
    `\p. ring_mul (k:A ring) ((g:idx->A) (ixsnd p)) (if ixfst p = (f:idx->idx) (ixsnd p) then
    ring_1 k else ring_0 k)`] THEN ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_MUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_LAYOUT_PURE_PULL; TR_TENSOR_LAYOUT_LOCAL_SND];
      MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN EXISTS_TAC `L:(S)layout` THEN
      REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST] THEN
      ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_COMP; TR_TENSOR_LAYOUT_LOCAL_SND]];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER; RING_MUL_RID; RING_MUL_RZERO];
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_SUM_DELTA_LEMMA; TR_TENSOR_LAYOUT_PURE_IN_CARRIER;
                TR_TENSOR_LAYOUT_LOCAL_IN]]);;

let RH_FLEX_PRICE_VAL_LE_OF_PULL = prove
 (`!(k:A ring) v (P:flex_price) L M TT U f.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_local M L f /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y = TT (f y))
        ==> rh_bot_le (P M U) (P L TT)`,
  ASM_SMT_TAC[RH_BASIC_FLEX; RH_FLEX_PRICE_VAL_LE_OF_PULL_MUL; TR_TENSOR_LAYOUT_PURE_CONST;
    RING_1; RING_MUL_RID; TR_TENSOR_LAYOUT_LOCAL_IN]);;

let RH_FLEX_PRICE_VAL_PULL_LE = prove
 (`!(k:A ring) v (P:flex_price) L M TT f.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_local M L f
        ==> rh_bot_le (P M (\y. TT (f y))) (P L TT)`,
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_LE_OF_PULL]);;

let RH_FLEX_PRICE_VAL_EQUIV = prove
 (`!(k:A ring) v (P:flex_price) L M TT U e.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        BIJ e (tr_tensor_layout_fmt L) (tr_tensor_layout_fmt M) /\
        tr_tensor_layout_local L M e /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x = U (e x))
        ==> P L TT = P M U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`e:idx->idx`; `tr_tensor_layout_fmt (L:(S)layout)`;
                 `tr_tensor_layout_fmt (M:(S)layout)`]
         BIJECTIVE_ON_LEFT_RIGHT_INVERSE) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[BIJ; INJ; SURJ] o
    check (fun th -> try fst(dest_const(repeat rator (concl th))) = "BIJ"
                     with Failure _ -> false)) THEN
  ASM_SMT_TAC[RH_BOT_LE_ANTISYM; RH_FLEX_PRICE_VAL_LE_OF_PULL; TR_TENSOR_LAYOUT_LOCAL_SYMM]);;

let RH_FLEX_PRICE_VAL_COMAP = prove
 (`!(k:A ring) v (P:flex_price) L TT Y e.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        BIJ e Y (tr_tensor_layout_fmt L)
        ==> P (tr_tensor_layout_comap Y L e) (\y. TT (e y)) = P L TT`,
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_EQUIV; TR_TENSOR_LAYOUT_LOCAL_COMAP; TR_TENSOR_LAYOUT_REL_COMAP;
    BIJ; SURJ]);;

let RH_FLEX_PRICE_REAL_COMAP = prove
 (`!(k:A ring) v (P:flex_price) L TT Y e.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        BIJ e Y (tr_tensor_layout_fmt L)
        ==> rh_flex_price_real P (tr_tensor_layout_comap Y L e) (\y. TT (e y)) =
            rh_flex_price_real P L TT`,
  ASM_SMT_TAC[rh_flex_price_real; RH_FLEX_PRICE_VAL_COMAP]);;

let RH_FLEX_PRICE_VAL_LE_OF_RES = prove
 (`!(k:A ring) (P:flex_price) L M TT U.
        rh_flex_price k (rh_triv_av k) P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_res k L TT M U
        ==> rh_bot_le (P M U) (P L TT)`,
  ASM_SMT_TAC[TR_TENSOR_LAYOUT_RES_IFF; RH_FLEX_PRICE_MONO_KERNEL; RH_TRIV_AV_LE_ONE]);;

let RH_FLEX_PRICE_VAL_LE_OF_PUSH = prove
 (`!(k:A ring) v (P:flex_price) L M TT U f.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_local L M f /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y = ring_sum k (tr_tensor_layout_fmt L)
                         (\x. if f x = y then TT x else ring_0 k))
        ==> rh_bot_le (P M U) (P L TT)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  MATCH_MP_TAC RH_FLEX_PRICE_MONO_KERNEL THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `v:A->real`;
    `\p. if (f:idx->idx) (ixfst p) = ixsnd p then ring_1 (k:A ring)
         else ring_0 k`] THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_LAYOUT_PURE_EQ THEN EXISTS_TAC `M:(S)layout` THEN
    REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_SND] THEN
    ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_COMP; TR_TENSOR_LAYOUT_LOCAL_FST];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[RING_SUM_EQ; RING_MUL_RID; RING_MUL_RZERO]]);;

let RH_FLEX_PRICE_VAL_CONTRACT_LE = prove
 (`!(k:A ring) v (P:flex_price) L M TT.
        rh_flex_price k v P /\
        (!p. p IN tr_tensor_layout_fmt (tr_tensor_layout_prod L M)
             ==> TT p IN ring_carrier k)
        ==> rh_bot_le
              (P L (\x. ring_sum k (tr_tensor_layout_fmt M)
                          (\y. TT (ixpair x y))))
              (P (tr_tensor_layout_prod L M) TT)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PUSH THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`; `ixfst`] THEN
  ASM_REWRITE_TAC[TR_TENSOR_LAYOUT_LOCAL_FST] THEN
  X_GEN_TAC `x:idx` THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD)]) THEN
  REWRITE_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD)] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_LAYOUT_RING_SUM_IXPROD o
    rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_FINITE; RING_0; TR_BASIC_IXPAIR_IN_IXPROD];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_BASIC_IXPAIR] THEN
  TRANS_TAC EQ_TRANS `ring_sum k (tr_tensor_layout_fmt (L:(S)layout)) (\x'. if x' = x then
    ring_sum k (tr_tensor_layout_fmt (M:(S)layout)) (\y. (TT:idx->A) (ixpair x y)) else ring_0
    k)` THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[RING_SUM_DELTA; RING_SUM];
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `x':idx` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RING_SUM_0]]);;

let RH_FLEX_PRICE_VAL_LE_OF_PULL_CONTRACT = prove
 (`!(k:A ring) v (P:flex_price) L M N TT U f g.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        tr_tensor_layout_local (tr_tensor_layout_prod M N) L f /\
        tr_tensor_layout_pure k (tr_tensor_layout_prod M N) g /\
        (!p. p IN tr_tensor_layout_fmt (tr_tensor_layout_prod M N)
             ==> v (g p) <= &1) /\
        (!y. y IN tr_tensor_layout_fmt M
             ==> U y = ring_sum k (tr_tensor_layout_fmt N)
                         (\z. ring_mul k (TT (f (ixpair y z)))
                                         (g (ixpair y z))))
        ==> rh_bot_le (P M U) (P L TT)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC RH_BOT_LE_TRANS `(P:flex_price) (tr_tensor_layout_prod M N)
    (\p. ring_mul (k:A ring) ((TT:idx->A) ((f:idx->idx) p)) ((g:idx->A) p))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(P:flex_price) M U =
      P M (\y. ring_sum (k:A ring) (tr_tensor_layout_fmt (N:(S)layout))
                 (\z. (\p. ring_mul k ((TT:idx->A) ((f:idx->idx) p))
                                      ((g:idx->A) p)) (ixpair y z)))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[RH_FLEX_PRICE_CONGR; RING_SUM];
      MATCH_MP_TAC RH_FLEX_PRICE_VAL_CONTRACT_LE THEN
      EXISTS_TAC `v:A->real` THEN
      ASM_SMT_TAC[RING_MUL; TR_TENSOR_LAYOUT_LOCAL_IN; TR_TENSOR_LAYOUT_PURE_IN_CARRIER]];
    ASM_SMT_TAC[RH_FLEX_PRICE_VAL_LE_OF_PULL_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* Constant, entry, pure, delta and atom values.                             *)
(* ------------------------------------------------------------------------- *)

let RH_FLEX_PRICE_VAL_ONE = prove
 (`!(k:A ring) v (P:flex_price) L.
        rh_flex_price k v P /\ ~(tr_tensor_layout_fmt L = {})
        ==> P L (\x. ring_1 k) = SOME(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  SUBGOAL_THEN
   `(P:flex_price) (tr_tensor_layout_prod L L)
      (tr_tensor_tmul k (\x. ring_1 k) (\x. ring_1 k)) = P L (\x. ring_1 k)`
  MP_TAC THENL
   [REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THEN
    MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL THEN
    MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THENL
     [EXISTS_TAC `ixfst` THEN
      ASM_SMT_TAC[RING_1; TR_TENSOR_LAYOUT_LOCAL_FST; TR_TENSOR_TMUL_APPLY; RING_MUL_LID];
      EXISTS_TAC `\x:idx. ixpair x x` THEN
      ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; RING_MUL_LID; RING_1; TR_TENSOR_LAYOUT_LOCAL_PROD;
        TR_TENSOR_LAYOUT_LOCAL_ID]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_FLEX_PRICE_VAL_TMUL; RING_1]THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `L:(S)layout`; `\x:idx. ring_1 (k:A ring)`]
         RH_FLEX_PRICE_VAL_EQ_BOT) THEN
  ASM_REWRITE_TAC[RING_1] THEN
  SPEC_TAC(`(P:flex_price) L (\x. ring_1 k)`, `y:real option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; option_INJ; option_DISTINCT] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC]);;

let RH_FLEX_PRICE_VAL_CONST = prove
 (`!(k:A ring) v (P:flex_price) L c.
        rh_flex_price k v P /\ ~(tr_tensor_layout_fmt L = {}) /\
        c IN ring_carrier k
        ==> P L (\x. c) = rh_log_bot (v c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `L:(S)layout`; `c:A`; `\x:idx. ring_1 (k:A ring)`]
         RH_FLEX_PRICE_VAL_SMUL) THEN
  ASM_SIMP_TAC[RING_1; RING_MUL_RID; RH_FLEX_PRICE_VAL_ONE; RH_BOT_ADD_LID]);;

let RH_FLEX_PRICE_ENTRY_LE_VAL = prove
 (`!(k:A ring) v (P:flex_price) L TT x.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        x IN tr_tensor_layout_fmt L
        ==> rh_bot_le (rh_log_bot (v (TT x))) (P L TT)`,
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_CONST; RH_FLEX_PRICE_VAL_PULL_LE;
    TR_TENSOR_LAYOUT_LOCAL_CONST]);;

let RH_FLEX_PRICE_VAL_PURE_LE_ZERO = prove
 (`!(k:A ring) v (P:flex_price) L TT.
        rh_flex_price k v P /\ tr_tensor_layout_pure k L TT /\
        (!x. x IN tr_tensor_layout_fmt L ==> v (TT x) <= &1)
        ==> rh_bot_le (P L TT) (SOME(&0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  SUBGOAL_THEN
   `tr_tensor_layout_fmt (tr_tensor_layout_subsingle {ixunit}:(S)layout) =
    {ixunit}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_SUBSINGLE; FINITE_SING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_subsingle {ixunit}:(S)layout`]
         RH_FLEX_PRICE_VAL_ONE) THEN
  ASM_REWRITE_TAC[NOT_INSERT_EMPTY] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_MUL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`; `\x:idx. ixunit`;
                        `TT:idx->A`] THEN
  ASM_SIMP_TAC[RING_1; TR_TENSOR_LAYOUT_LOCAL_CONST; IN_SING] THEN
  ASM_SMT_TAC[RING_MUL_LID; TR_TENSOR_LAYOUT_PURE_IN_CARRIER]);;

let RH_FLEX_PRICE_VAL_PURE = prove
 (`!(k:A ring) v (P:flex_price) L TT x.
        rh_flex_price k v P /\ tr_tensor_layout_pure k L TT /\
        x IN tr_tensor_layout_fmt L /\
        (!y. y IN tr_tensor_layout_fmt L ==> v (TT y) <= v (TT x))
        ==> P L TT = rh_log_bot (v (TT x))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_BASIC_FLEX) THEN
  SUBGOAL_THEN `!y. y IN tr_tensor_layout_fmt (L:(S)layout) ==> (TT:idx->A) y IN ring_carrier k`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_LAYOUT_PURE_IN_CARRIER]; ALL_TAC] THEN
  ASM_CASES_TAC `(TT:idx->A) x = ring_0 k` THENL
   [ASM_SMT_TAC[ABSOLUTE_VALUE_EQ_0; RH_LOG_BOT;
     RH_FLEX_PRICE_VAL_EQ_BOT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[RH_FLEX_PRICE_ENTRY_LE_VAL]] THEN
  SUBGOAL_THEN `rh_log_bot (v ((TT:idx->A) x)) = (P:flex_price) L (\y. TT x)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RH_FLEX_PRICE_VAL_CONST]; ALL_TAC] THEN
  SUBGOAL_THEN `ring_inv k ((TT:idx->A) x) IN ring_carrier k` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV]; ALL_TAC] THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL_MUL THEN
  MAP_EVERY EXISTS_TAC
   [`k:A ring`; `v:A->real`; `\y:idx. y`;
    `\y. ring_mul (k:A ring) (ring_inv k ((TT:idx->A) x)) (TT y)`] THEN
  ASM_SIMP_TAC[TR_TENSOR_LAYOUT_LOCAL_ID] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_LAYOUT_PURE_MUL; TR_TENSOR_LAYOUT_PURE_CONST];
    X_GEN_TAC `y:idx` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ABSOLUTE_VALUE_MUL; ABSOLUTE_VALUE_INV] THEN
    ASM_SMT_TAC[REAL_MUL_SYM; GSYM real_div; REAL_LE_LDIV_EQ; ABSOLUTE_VALUE_POS_LT];
    ASM_SMT_TAC[RING_MUL_ASSOC; FIELD_MUL_RINV; RING_MUL_LID]]);;

let RH_FLEX_PRICE_VAL_DELTA = prove
 (`!(k:A ring) v (P:flex_price) L x.
        rh_flex_price k v P /\ x IN tr_tensor_layout_fmt L
        ==> P L (\y. if y = x then ring_1 k else ring_0 k) = SOME(&0)`,
  ASM_SMT_TAC[RH_BASIC_FLEX; RH_FLEX_PRICE_VAL_PURE; TR_TENSOR_LAYOUT_PURE_EQ;
    TR_TENSOR_LAYOUT_LOCAL_ID; TR_TENSOR_LAYOUT_LOCAL_CONST; rh_log_bot; LOG_1]);;

let RH_FLEX_PRICE_VAL_ATOM = prove
 (`!(k:A ring) v (P:flex_price) a X TT x.
        rh_flex_price k v P /\ FINITE X /\ x IN X /\
        (!y. y IN X ==> TT y IN ring_carrier k) /\
        (!y. y IN X ==> v (TT y) <= v (TT x))
        ==> P (tr_tensor_layout_atom a X) TT = rh_log_bot (v (TT x))`,
  ASM_SMT_TAC[RH_FLEX_PRICE_VAL_PURE; TR_TENSOR_LAYOUT_REL_ATOM; TR_TENSOR_LAYOUT_AT_PURE;
    TR_TENSOR_LAYOUT_AT_ATOM]);;

(* ------------------------------------------------------------------------- *)
(* n-ary tensor products.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_BASIC_PI_SPLIT_LOCAL = prove
 (`!(s:B->bool) a (D:B->(S)layout).
        FINITE s /\ ~(a IN s)
        ==> tr_tensor_layout_local (tr_tensor_layout_pi (a INSERT s) D)
              (tr_tensor_layout_prod (D a) (tr_tensor_layout_pi s D))
              (\x. ixpair (ixapp (a INSERT s) x a)
                          (ixfun s (\i. ixapp (a INSERT s) x i)))`,
  ASM_SMT_TAC[FINITE_INSERT; tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PI;
    TR_TENSOR_LAYOUT_REL_PROD_PAIR; TR_TENSOR_LAYOUT_REL_PI_FUN]);;

let RH_BASIC_PI_JOIN_LOCAL = prove
 (`!(s:B->bool) a (D:B->(S)layout).
        FINITE s /\ ~(a IN s)
        ==> tr_tensor_layout_local
              (tr_tensor_layout_prod (D a) (tr_tensor_layout_pi s D))
              (tr_tensor_layout_pi (a INSERT s) D)
              (\p. ixfun (a INSERT s)
                     (\i. if i = a then ixfst p else ixapp s (ixsnd p) i))`,
  ASM_SMT_TAC[FINITE_INSERT; tr_tensor_layout_local; TR_TENSOR_LAYOUT_REL_PROD;
    TR_TENSOR_LAYOUT_REL_PI; TR_TENSOR_LAYOUT_REL_PI_FUN]);;

let RH_BASIC_TPI_SPLIT = prove
 (`!(k:A ring) (s:B->bool) a (D:B->(S)layout) TT x.
        FINITE s /\ ~(a IN s) /\
        (!i y. i IN a INSERT s /\ y IN tr_tensor_layout_fmt (D i)
               ==> TT i y IN ring_carrier k) /\
        x IN tr_tensor_layout_fmt (tr_tensor_layout_pi (a INSERT s) D)
        ==> tr_tensor_tpi k (a INSERT s) TT x =
            tr_tensor_tmul k (TT a) (tr_tensor_tpi k s TT)
              (ixpair (ixapp (a INSERT s) x a)
                      (ixfun s (\i. ixapp (a INSERT s) x i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:idx) IN ixpi ((a:B) INSERT s)
                  (\i. tr_tensor_layout_fmt ((D:B->(S)layout) i))`
  ASSUME_TAC THENL [ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PI; FINITE_INSERT]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_BASIC_IXAPP_IN_IXPI; TR_TENSOR_TMUL_APPLY; TR_TENSOR_TPI_APPLY;
    RING_PRODUCT_CLAUSES; IN_INSERT; FINITE_INSERT]);;

let RH_BASIC_TPI_JOIN = prove
 (`!(k:A ring) (s:B->bool) a (D:B->(S)layout) TT p.
        FINITE s /\ ~(a IN s) /\
        (!i y. i IN a INSERT s /\ y IN tr_tensor_layout_fmt (D i)
               ==> TT i y IN ring_carrier k) /\
        p IN tr_tensor_layout_fmt
               (tr_tensor_layout_prod (D a) (tr_tensor_layout_pi s D))
        ==> tr_tensor_tmul k (TT a) (tr_tensor_tpi k s TT) p =
            tr_tensor_tpi k (a INSERT s) TT
              (ixfun (a INSERT s)
                 (\i. if i = a then ixfst p else ixapp s (ixsnd p) i))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD);
              TR_BASIC_IN_IXPROD] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_TMUL_APPLY; TR_TENSOR_TPI_APPLY; TR_BASIC_IXPAIR;
               RING_PRODUCT_CLAUSES; IN_INSERT; FINITE_INSERT] THEN
  ASM_SMT_TAC[RING_PRODUCT_EQ]);;

let RH_FLEX_PRICE_VAL_TPI = prove
 (`!(k:A ring) v (P:flex_price) (J:B->bool) D TT.
        rh_flex_price k v P /\ FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt (D i)
               ==> TT i x IN ring_carrier k)
        ==> P (tr_tensor_layout_pi J D) (tr_tensor_tpi k J TT) =
            rh_bot_sum J (\i. P (D i) (TT i))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RH_BOT_SUM_CLAUSES; tr_tensor_tpi;
      RING_PRODUCT_CLAUSES] THEN
    MATCH_MP_TAC RH_FLEX_PRICE_VAL_ONE THEN EXISTS_TAC `v:A->real` THEN
    ASM_SMT_TAC[TR_TENSOR_LAYOUT_REL_PI; FINITE_EMPTY; TR_BASIC_IXPI_EMPTY; NOT_INSERT_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:B`; `s:B->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_BOT_SUM_CLAUSES] THEN
  REMOVE_THEN "ih" (MP_TAC o SPECL [`D:B->(S)layout`; `TT:B->idx->A`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_INSERT]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN
   `!x. x IN tr_tensor_layout_fmt (tr_tensor_layout_pi s (D:B->(S)layout))
        ==> tr_tensor_tpi k s (TT:B->idx->A) x IN ring_carrier k`
  ASSUME_TAC THENL [REWRITE_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN tr_tensor_layout_fmt
               (tr_tensor_layout_prod ((D:B->(S)layout) a)
                                      (tr_tensor_layout_pi s D))
        ==> tr_tensor_tmul k ((TT:B->idx->A) a) (tr_tensor_tpi k s TT) p IN
            ring_carrier k`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD); TR_BASIC_IN_IXPROD;
                TR_TENSOR_TMUL_APPLY; RING_MUL; IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `(D:B->(S)layout) a`; `tr_tensor_layout_pi s (D:B->(S)layout)`;
                 `(TT:B->idx->A) a`; `tr_tensor_tpi k s (TT:B->idx->A)`]
         RH_FLEX_PRICE_VAL_TMUL) THEN
  ANTS_TAC THENL [ASM_SMT_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[GSYM RH_BOT_LE_ANTISYM] THEN CONJ_TAC THEN
  MATCH_MP_TAC RH_FLEX_PRICE_VAL_LE_OF_PULL THEN
  MAP_EVERY EXISTS_TAC [`k:A ring`; `v:A->real`] THENL
   [ASM_SMT_TAC[RH_BASIC_PI_SPLIT_LOCAL; RH_BASIC_TPI_SPLIT];
    EXISTS_TAC `\p. ixfun ((a:B) INSERT s)
                     (\i. if i = a then ixfst p else ixapp s (ixsnd p) i)` THEN
    ASM_SIMP_TAC[RH_BASIC_PI_JOIN_LOCAL] THEN CONJ_TAC THENL
     [REWRITE_TAC[TR_TENSOR_TPI_APPLY; RING_PRODUCT];
      ASM_SMT_TAC[RH_BASIC_TPI_JOIN]]]);;

let RH_FLEX_PRICE_VAL_TPOW = prove
 (`!(k:A ring) v (P:flex_price) L TT n.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k)
        ==> P (tr_tensor_layout_pow L n) (tr_tensor_tpow k TT n) =
            rh_bot_sum {i:num | i < n} (\i. P L TT)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tr_tensor_layout_pow; tr_tensor_tpow;
    RH_FLEX_PRICE_VAL_TPI; FINITE_NUMSEG_LT]);;

let RH_TMUL_NE_ZERO = prove
 (`!(k:A ring) X Y TT U.
        integral_domain k /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (!y. y IN Y ==> U y IN ring_carrier k) /\
        (?x. x IN X /\ ~(TT x = ring_0 k)) /\
        (?y. y IN Y /\ ~(U y = ring_0 k))
        ==> ?p. p IN ixprod X Y /\ ~(tr_tensor_tmul k TT U p = ring_0 k)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `ixpair x y` THEN
  ASM_SMT_TAC[TR_BASIC_IXPAIR_IN_IXPROD; TR_TENSOR_TMUL_APPLY; INTEGRAL_DOMAIN_MUL_EQ_0]);;

let RH_TPI_NE_ZERO = prove
 (`!(k:A ring) (J:B->bool) X TT.
        integral_domain k /\ FINITE J /\
        (!i x. i IN J /\ x IN X i ==> TT i x IN ring_carrier k) /\
        (!i. i IN J ==> ?x. x IN X i /\ ~(TT i x = ring_0 k))
        ==> ?x. x IN ixpi J X /\ ~(tr_tensor_tpi k J TT x = ring_0 k)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `g:B->idx`) THEN
  EXISTS_TAC `ixfun (J:B->bool) (g:B->idx)` THEN
  ASM_SMT_TAC[TR_BASIC_IXFUN_IN_IXPI; TR_TENSOR_TPI_APPLY; INTEGRAL_DOMAIN_PRODUCT_EQ_0]);;

let RH_TPOW_NE_ZERO = prove
 (`!(k:A ring) X TT n.
        integral_domain k /\
        (!x. x IN X ==> TT x IN ring_carrier k) /\
        (?x. x IN X /\ ~(TT x = ring_0 k))
        ==> ?x. x IN ixpow X n /\ ~(tr_tensor_tpow k TT n x = ring_0 k)`,
  ASM_SIMP_TAC[tr_tensor_tpow; ixpow; RH_TPI_NE_ZERO; FINITE_NUMSEG_LT]);;

let RH_FLEX_PRICE_REAL_TMUL = prove
 (`!(k:A ring) v (P:flex_price) L M TT U.
        rh_flex_price k v P /\
        (!x. x IN tr_tensor_layout_fmt L ==> TT x IN ring_carrier k) /\
        (!y. y IN tr_tensor_layout_fmt M ==> U y IN ring_carrier k) /\
        (?x. x IN tr_tensor_layout_fmt L /\ ~(TT x = ring_0 k)) /\
        (?y. y IN tr_tensor_layout_fmt M /\ ~(U y = ring_0 k))
        ==> rh_flex_price_real P (tr_tensor_layout_prod L M)
                               (tr_tensor_tmul k TT U) =
            rh_flex_price_real P L TT + rh_flex_price_real P M U`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `v:A->real`; `P:flex_price`;
                 `tr_tensor_layout_prod L M:(S)layout`;
                 `tr_tensor_tmul k (TT:idx->A) U`] RH_FLEX_PRICE_VAL_EQ_REAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[CONJUNCT1(SPEC_ALL TR_TENSOR_LAYOUT_REL_PROD)] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_BASIC_IN_IXPROD; TR_TENSOR_TMUL_APPLY; RING_MUL];
      ASM_SMT_TAC[RH_TMUL_NE_ZERO; RH_BASIC_FLEX; FIELD_IMP_INTEGRAL_DOMAIN]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASM_SIMP_TAC
   [MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_FLEX_PRICE_VAL_TMUL) th;
    MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ] RH_FLEX_PRICE_VAL_EQ_REAL) th;
    RH_BOT_ADD; option_INJ]));;

let RH_FLEX_PRICE_REAL_TPI = prove
 (`!(k:A ring) v (P:flex_price) (J:B->bool) D TT.
        rh_flex_price k v P /\ FINITE J /\
        (!i x. i IN J /\ x IN tr_tensor_layout_fmt (D i)
               ==> TT i x IN ring_carrier k) /\
        (!i. i IN J
             ==> ?x. x IN tr_tensor_layout_fmt (D i) /\ ~(TT i x = ring_0 k))
        ==> rh_flex_price_real P (tr_tensor_layout_pi J D)
                               (tr_tensor_tpi k J TT) =
            sum J (\i. rh_flex_price_real P (D i) (TT i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_FLEX_PRICE_VAL_TPI) THEN
  ASM_SMT_TAC[RH_BOT_SUM_SOME; RH_FLEX_PRICE_VAL_EQ_REAL; rh_flex_price_real; rh_bot_unbot]);;
