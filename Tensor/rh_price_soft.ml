(* ========================================================================= *)
(* Lemmas on the soft maximum on the reals with a bottom element (real       *)
(* option). Exponential, logarithm and scaling with the bottom (rh_exp_bot,  *)
(* rh_log_bot, rh_scale_bot), the soft maximum rh_soft J w c (the            *)
(* log-sum-exp at width w; the maximum at width 0): exponential transform,   *)
(* bounds, monotonicity, grouping (RH_SOFT_FIBERWISE), sums of soft maxima   *)
(* (RH_SUM_SOFT, RH_NSMUL_SOFT) and continuity in the entries.               *)
(*                                                                           *)
(*   rh_bot_topology                the topology of real option              *)
(*                                                                           *)
(* Encoding (conventions of Tensor/rh_price_defs.ml).                        *)
(* - The reals with a bottom element are real option (NONE the bottom);      *)
(*   the order, addition, finite sums and finite sups are rh_bot_le,         *)
(*   rh_bot_lt, rh_bot_add, rh_bot_sum s f and rh_bot_sup s c. Monotonicity  *)
(*   and injectivity are written out with these.                             *)
(* - The soft maximum is rh_soft J w c for a set J of any type (FINITE J in  *)
(*   the lemmas); the sup of the entries is rh_bot_sup J c.                  *)
(* - Index sets built from J: the fiber of f over j is the set of the        *)
(*   i IN J with f i = j; the product of a family K i is                     *)
(*   cartesian_product J K; the n-tuples over J are cartesian_product of     *)
(*   the numbers below n and J (as for words in                              *)
(*   Tensor/tr_tensor_robust_block_spec.ml).                                 *)
(* - The n-fold multiple of x is the sum over the numbers below n,           *)
(*   rh_bot_sum (i < n) (\i. x); RH_SOFT_BOT_NSMUL_SOME evaluates it for     *)
(*   x = SOME a.                                                             *)
(* - rh_log_bot is NONE at 0 and SOME(log(abs x)) otherwise, so              *)
(*   RH_LOG_BOT_MUL holds for all reals, with no sign hypothesis.            *)
(* - Topology: rh_bot_topology is the topology of the metric                 *)
(*   abs(rh_exp_bot x - rh_exp_bot y) on real option, for which rh_exp_bot   *)
(*   is a homeomorphism onto the nonnegative reals with the euclidean        *)
(*   topology (RH_BOT_TOPOLOGY_EXP_BOT); as rh_exp_bot is an order           *)
(*   isomorphism onto the nonnegative reals, it is the order topology.       *)
(*   RH_BOT_LIMIT characterizes limits along any net by real limits of       *)
(*   rh_exp_bot. Continuity is continuous_map; the product topology on the   *)
(*   families indexed by J is product_topology J (its points are             *)
(*   EXTENSIONAL on J); the continuity of the addition is                    *)
(*   RH_CONTINUOUS_BOT_ADD. The limit forms RH_LIMIT_SCALE_BOT,              *)
(*   RH_LIMIT_BOT_ADD and RH_LIMIT_SOFT are the continuity lemmas for        *)
(*   limits along a net. Further facts on this topology, used in             *)
(*   Tensor/rh_price_limit.ml, Tensor/rh_price_flex_topology.ml and          *)
(*   Tensor/rh_price_envelope_admissible.ml: RH_BOT_LIMIT_SOME (the limits   *)
(*   of reals), RH_BOT_TOPOLOGY_HAUSDORFF, RH_BOT_TOPOLOGY_COMPACT_LE (the   *)
(*   intervals from the bottom to SOME b are compact),                       *)
(*   RH_BOT_TOPOLOGY_CLOSED_LE (the order is closed) and                     *)
(*   RH_BOT_CONTINUOUS_ON_UNBOT (rh_bot_unbot d is continuous away from      *)
(*   the bottom).                                                            *)
(* - No constant names the order isomorphism of rh_exp_bot onto the          *)
(*   nonnegative reals: its content is RH_EXP_BOT_LE_EXP_BOT,                *)
(*   RH_LOG_BOT_EXP_BOT, RH_EXP_BOT_LOG_BOT and RH_BOT_TOPOLOGY_EXP_BOT.     *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 79 of the 87 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/rh_price_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Exponential.                                                              *)
(* ------------------------------------------------------------------------- *)

let RH_EXP_BOT_BOT = prove
 (`rh_exp_bot NONE = &0`,
  REWRITE_TAC[rh_exp_bot]);;

let RH_EXP_BOT_ADD = prove
 (`!x y. rh_exp_bot (rh_bot_add x y) = rh_exp_bot x * rh_exp_bot y`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; rh_exp_bot; REAL_EXP_ADD;
              REAL_MUL_LZERO; REAL_MUL_RZERO]);;

let RH_EXP_BOT_SUM = prove
 (`!(s:B->bool) f.
        FINITE s
        ==> rh_exp_bot (rh_bot_sum s f) = product s (\i. rh_exp_bot (f i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bot_sum] THEN COND_CASES_TAC THENL
   [ASM_SIMP_TAC[rh_exp_bot; REAL_EXP_SUM] THEN
    MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:B`) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(f:B->real option) i`,`y:real option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; rh_exp_bot; rh_bot_unbot];
    ASM_SMT_TAC[PRODUCT_EQ_0; rh_exp_bot]]);;

let RH_EXP_BOT_INJECTIVE = prove
 (`!x y. rh_exp_bot x = rh_exp_bot y ==> x = y`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; rh_exp_bot; REAL_EXP_INJ;
    REAL_EXP_NZ]);;

let RH_EXP_BOT_LE_EXP_BOT = prove
 (`!x y. rh_exp_bot x <= rh_exp_bot y <=> rh_bot_le x y`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; rh_exp_bot; REAL_EXP_MONO_LE;
              REAL_LE_REFL; REAL_EXP_POS_LE; REAL_NOT_LE; REAL_EXP_POS_LT]);;

let RH_EXP_BOT_EQ_EXP_BOT = prove
 (`!x y. rh_exp_bot x = rh_exp_bot y <=> x = y`,
  REWRITE_TAC[GSYM REAL_LE_ANTISYM; RH_EXP_BOT_LE_EXP_BOT; RH_BOT_LE_ANTISYM]);;

let RH_EXP_BOT_NONNEG = prove
 (`!x. &0 <= rh_exp_bot x`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_exp_bot; REAL_LE_REFL; REAL_EXP_POS_LE]);;

let RH_EXP_BOT_POS = prove
 (`!x. &0 < rh_exp_bot x <=> ~(x = NONE)`,
  ASM_SMT_TAC[FORALL_OPTION_THM; rh_exp_bot; REAL_LT_REFL; REAL_EXP_POS_LT; option_DISTINCT]);;

let RH_EXP_BOT_EQ_ZERO = prove
 (`!x. rh_exp_bot x = &0 <=> x = NONE`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_exp_bot; REAL_EXP_NZ; option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* Logarithm.                                                                *)
(* ------------------------------------------------------------------------- *)

let RH_LOG_BOT_ZERO = prove
 (`rh_log_bot (&0) = NONE`,
  REWRITE_TAC[rh_log_bot]);;

let RH_LOG_BOT_OF_NE_ZERO = prove
 (`!a. ~(a = &0) ==> rh_log_bot a = SOME(log(abs a))`,
  SIMP_TAC[rh_log_bot]);;

let RH_LOG_BOT_EQ_BOT = prove
 (`!a. rh_log_bot a = NONE <=> a = &0`,
  GEN_TAC THEN REWRITE_TAC[rh_log_bot] THEN ASM_SMT_TAC[option_DISTINCT]);;

let RH_LOG_BOT_ONE = prove
 (`rh_log_bot (&1) = SOME(&0)`,
  REWRITE_TAC[rh_log_bot; REAL_OF_NUM_EQ; ARITH_EQ; REAL_ABS_NUM; LOG_1]);;

let RH_LOG_BOT_EXP = prove
 (`!a. rh_log_bot (exp a) = SOME a`,
  ASM_SMT_TAC[rh_log_bot; REAL_EXP_POS_LT; LOG_EXP]);;

let RH_LOG_BOT_EXP_BOT = prove
 (`!x. rh_log_bot (rh_exp_bot x) = x`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_exp_bot; RH_LOG_BOT_EXP; RH_LOG_BOT_ZERO]);;

let RH_EXP_BOT_LOG_BOT = prove
 (`!a. &0 <= a ==> rh_exp_bot (rh_log_bot a) = a`,
  GEN_TAC THEN ASM_SMT_TAC[rh_log_bot; rh_exp_bot; REAL_ARITH `&0 <= x ==> abs x = x`; EXP_LOG]);;

let RH_LOG_BOT_LE_LOG_BOT = prove
 (`!a b. &0 <= a /\ &0 <= b
         ==> (rh_bot_le (rh_log_bot a) (rh_log_bot b) <=> a <= b)`,
  SIMP_TAC[GSYM RH_EXP_BOT_LE_EXP_BOT; RH_EXP_BOT_LOG_BOT]);;

let RH_LOG_BOT_MONO = prove
 (`!a b. &0 <= a /\ a <= b ==> rh_bot_le (rh_log_bot a) (rh_log_bot b)`,
  MESON_TAC[RH_LOG_BOT_LE_LOG_BOT; REAL_LE_TRANS]);;

let RH_LOG_BOT_MUL = prove
 (`!a b. rh_log_bot (a * b) = rh_bot_add (rh_log_bot a) (rh_log_bot b)`,
  ASM_SMT_TAC[rh_log_bot; REAL_ENTIRE; RH_BOT_ADD; option_INJ; REAL_ABS_MUL; LOG_MUL]);;

(* ------------------------------------------------------------------------- *)
(* Scaling.                                                                  *)
(* ------------------------------------------------------------------------- *)

let RH_SCALE_BOT_BOT = prove
 (`!a. rh_scale_bot a NONE = NONE`,
  REWRITE_TAC[rh_scale_bot]);;

let RH_SCALE_BOT_COE = prove
 (`!a b. rh_scale_bot a (SOME b) = SOME(a * b)`,
  REWRITE_TAC[rh_scale_bot]);;

let RH_SCALE_BOT_EQ_BOT = prove
 (`!a x. rh_scale_bot a x = NONE <=> x = NONE`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_scale_bot; option_DISTINCT]);;

let RH_SCALE_BOT_ONE = prove
 (`!x. rh_scale_bot (&1) x = x`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_scale_bot; REAL_MUL_LID]);;

let RH_SCALE_BOT_ZERO = prove
 (`!a. rh_scale_bot a (SOME(&0)) = SOME(&0)`,
  REWRITE_TAC[rh_scale_bot; REAL_MUL_RZERO]);;

let RH_SCALE_BOT_ADD = prove
 (`!a x y. rh_scale_bot a (rh_bot_add x y) =
           rh_bot_add (rh_scale_bot a x) (rh_scale_bot a y)`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_scale_bot; RH_BOT_ADD; REAL_ADD_LDISTRIB]);;

let RH_SCALE_BOT_SCALE_BOT = prove
 (`!a b x. rh_scale_bot a (rh_scale_bot b x) = rh_scale_bot (a * b) x`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_scale_bot; REAL_MUL_ASSOC]);;

let RH_SCALE_BOT_SUM = prove
 (`!(s:B->bool) a f.
        rh_scale_bot a (rh_bot_sum s f) =
        rh_bot_sum s (\i. rh_scale_bot a (f i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bot_sum; RH_SCALE_BOT_EQ_BOT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[rh_scale_bot; option_INJ; GSYM SUM_LMUL] THEN
  MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `i:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:B`) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(f:B->real option) i`,`y:real option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; rh_scale_bot; rh_bot_unbot]);;

let RH_SCALE_BOT_INJECTIVE = prove
 (`!a x y. ~(a = &0) /\ rh_scale_bot a x = rh_scale_bot a y ==> x = y`,
  REWRITE_TAC[FORALL_OPTION_THM; rh_scale_bot; option_DISTINCT; option_INJ] THEN
  MESON_TAC[REAL_EQ_MUL_LCANCEL]);;

let RH_SCALE_BOT_MONO = prove
 (`!a x y. &0 <= a /\ rh_bot_le x y
           ==> rh_bot_le (rh_scale_bot a x) (rh_scale_bot a y)`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; rh_scale_bot; RH_BOT_LE; REAL_LE_LMUL]);;

let RH_SCALE_BOT_LE_SCALE_BOT = prove
 (`!a x y. &0 < a
           ==> (rh_bot_le (rh_scale_bot a x) (rh_scale_bot a y) <=>
                rh_bot_le x y)`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; rh_scale_bot; RH_BOT_LE; REAL_LE_LMUL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Multiples in real option (n times x, as a sum over the i < n).            *)
(* ------------------------------------------------------------------------- *)

let RH_SOFT_BOT_NSMUL_SOME = prove
 (`!n a. rh_bot_sum {i:num | i < n} (\i. SOME a) = SOME(&n * a)`,
  SIMP_TAC[rh_bot_sum; option_DISTINCT; rh_bot_unbot; SUM_CONST; FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Basic soft maximum identities.                                            *)
(* ------------------------------------------------------------------------- *)

let RH_SOFT_PHI_INJ = prove
 (`!w x y. ~(w = &0)
           ==> (rh_exp_bot (rh_scale_bot (inv w) x) =
                rh_exp_bot (rh_scale_bot (inv w) y) <=> x = y)`,
  ASM_SMT_TAC[RH_EXP_BOT_EQ_EXP_BOT; RH_SCALE_BOT_INJECTIVE; REAL_INV_EQ_0]);;

let RH_SOFT_PHI_LE = prove
 (`!w x y. &0 < w
           ==> (rh_exp_bot (rh_scale_bot (inv w) x) <=
                rh_exp_bot (rh_scale_bot (inv w) y) <=> rh_bot_le x y)`,
  SIMP_TAC[RH_EXP_BOT_LE_EXP_BOT; RH_SCALE_BOT_LE_SCALE_BOT; REAL_LT_INV_EQ]);;

let RH_SOFT_ZERO = prove
 (`!(J:B->bool) c. rh_soft J (&0) c = rh_bot_sup J c`,
  REWRITE_TAC[rh_soft]);;

let RH_EXP_BOT_SOFT = prove
 (`!(J:B->bool) w c.
        FINITE J /\ ~(w = &0)
        ==> rh_exp_bot (rh_scale_bot (inv w) (rh_soft J w c)) =
            sum J (\i. rh_exp_bot (rh_scale_bot (inv w) (c i)))`,
  ASM_SMT_TAC[rh_soft; RH_SCALE_BOT_SCALE_BOT; REAL_MUL_LINV; RH_SCALE_BOT_ONE; RH_EXP_BOT_LOG_BOT;
              SUM_POS_LE; RH_EXP_BOT_NONNEG]);;

let RH_SOFT_EQ_BOT = prove
 (`!(J:B->bool) w c.
        FINITE J ==> (rh_soft J w c = NONE <=> !i. i IN J ==> c i = NONE)`,
  ASM_SMT_TAC[rh_soft; RH_BOT_SUP_EQ_NONE; RH_SCALE_BOT_EQ_BOT; RH_LOG_BOT_EQ_BOT; SUM_POS_EQ_0;
    RH_EXP_BOT_NONNEG; RH_EXP_BOT_EQ_ZERO; SUM_EQ_0]);;

let RH_SOFT_BOT = prove
 (`!(J:B->bool) w. FINITE J ==> rh_soft J w (\i. NONE) = NONE`,
  SIMP_TAC[RH_SOFT_EQ_BOT]);;

let RH_SOFT_EMPTY = prove
 (`!w (c:B->real option). rh_soft {} w c = NONE`,
  ASM_SMT_TAC[rh_soft; RH_BOT_SUP_EMPTY; SUM_CLAUSES; RH_LOG_BOT_ZERO; rh_scale_bot; COND_ID]);;

let RH_SOFT_EQUIV = prove
 (`!(J:B->bool) (K:C->bool) w (e:B->C) c.
        FINITE J /\ BIJ e J K
        ==> rh_soft J w (\i. c (e i)) = rh_soft K w c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `K = IMAGE (e:B->C) J` SUBST_ALL_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[BIJ; INJ; SURJ]) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[rh_soft; rh_bot_sup; FORALL_IN_IMAGE; EXISTS_IN_IMAGE] THEN
  ASM_SMT_TAC[SUM_IMAGE; BIJ; INJ; o_DEF]);;

let RH_SOFT_BOT_MAX_ADD = prove
 (`!x y z. rh_bot_max (rh_bot_add y x) (rh_bot_add z x) =
           rh_bot_add (rh_bot_max y z) x`,
  REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; RH_BOT_MAX; option_INJ] THEN
  REAL_ARITH_TAC);;

let RH_SOFT_BOT_SUP_ADD = prove
 (`!(s:B->bool) c x.
        FINITE s
        ==> rh_bot_sup s (\i. rh_bot_add (c i) x) =
            rh_bot_add (rh_bot_sup s c) x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`x:real option`,`x:real option`) THEN
  SPEC_TAC(`c:B->real option`,`c:B->real option`) THEN
  POP_ASSUM MP_TAC THEN SPEC_TAC(`s:B->bool`,`s:B->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SMT_TAC[RH_BOT_SUP_EMPTY; RH_BOT_SUP_INSERT; RH_BOT_ADD; RH_SOFT_BOT_MAX_ADD]);;

let RH_SOFT_ADD_CONST = prove
 (`!(J:B->bool) w c x.
        FINITE J
        ==> rh_soft J w (\i. rh_bot_add (c i) x) =
            rh_bot_add (rh_soft J w c) x`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = &0` THENL
   [ASM_SIMP_TAC[RH_SOFT_ZERO; RH_SOFT_BOT_SUP_ADD];
    ONCE_REWRITE_TAC[GSYM(MATCH_MP RH_SOFT_PHI_INJ (ASSUME `~(w = &0)`))] THEN
    ASM_SIMP_TAC[RH_EXP_BOT_SOFT; RH_SCALE_BOT_ADD; RH_EXP_BOT_ADD; SUM_RMUL]]);;

let RH_SOFT_CONST = prove
 (`!(J:B->bool) w x.
        FINITE J /\ ~(J = {})
        ==> rh_soft J w (\i. x) =
            rh_bot_add x (SOME(w * log(&(CARD J))))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `w = &0` THENL
   [ASM_REWRITE_TAC[RH_SOFT_ZERO; REAL_MUL_LZERO; rh_bot_sup] THEN
    SPEC_TAC(`x:real option`,`x:real option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_ADD; option_DISTINCT; REAL_ADD_RID] THEN
    X_GEN_TAC `a:real` THEN COND_CASES_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[option_INJ] THEN
    SUBGOAL_THEN `{b | ?i:B. i IN J /\ (a:real) = b} = {a}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[SUP_SING]];
    ONCE_REWRITE_TAC[GSYM(MATCH_MP RH_SOFT_PHI_INJ (ASSUME `~(w = &0)`))] THEN
    ASM_SIMP_TAC[RH_EXP_BOT_SOFT; RH_SCALE_BOT_ADD; RH_EXP_BOT_ADD; SUM_CONST;
                 rh_scale_bot; rh_exp_bot;
                 REAL_FIELD `~(w = &0) ==> inv w * w * l = l`] THEN
    ASM_SMT_TAC[CARD_EQ_0; EXP_LOG]]);;

let RH_SOFT_MONO = prove
 (`!(J:B->bool) w c d.
        FINITE J /\ &0 <= w /\ (!i. i IN J ==> rh_bot_le (c i) (d i))
        ==> rh_bot_le (rh_soft J w c) (rh_soft J w d)`,
  ASM_SMT_TAC[RH_SOFT_ZERO; RH_PRICE_DEFS_SUP_LE_LEMMA; RH_BOT_LE_TRANS; RH_BOT_LE_SUP;
    RH_SOFT_PHI_LE; RH_EXP_BOT_SOFT; SUM_LE]);;

let RH_LE_SOFT = prove
 (`!(J:B->bool) w c i.
        FINITE J /\ &0 <= w /\ i IN J ==> rh_bot_le (c i) (rh_soft J w c)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
    (REAL_ARITH `&0 <= w ==> w = &0 \/ &0 < w`)) THENL
   [ASM_SIMP_TAC[RH_SOFT_ZERO; RH_BOT_LE_SUP];
    ONCE_REWRITE_TAC[GSYM(MATCH_MP RH_SOFT_PHI_LE (ASSUME `&0 < w`))] THEN
    ASM_SIMP_TAC[RH_EXP_BOT_SOFT; REAL_LT_IMP_NZ] THEN
    ASM_SMT_TAC[SUM_SUBSET_SIMPLE; SUM_SING; RH_EXP_BOT_NONNEG]]);;

let RH_SOFT_LE_ADD_LOG_CARD = prove
 (`!(J:B->bool) w c x.
        FINITE J /\ &0 <= w /\ (!i. i IN J ==> rh_bot_le (c i) x)
        ==> rh_bot_le (rh_soft J w c)
                      (rh_bot_add x (SOME(w * log(&(CARD J)))))`,
  ASM_SMT_TAC[RH_SOFT_EMPTY; RH_BOT_LE; RH_SOFT_CONST; RH_SOFT_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Iterated soft maximum.                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_SOFT_FIBERWISE = prove
 (`!(J:B->bool) (K:C->bool) w (f:B->C) c.
        FINITE J /\ FINITE K /\ (!i. i IN J ==> f i IN K)
        ==> rh_soft J w c =
            rh_soft K w (\j. rh_soft {i | i IN J /\ f i = j} w c)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `w = &0` THENL
   [ASM_SIMP_TAC[RH_SOFT_ZERO] THEN MATCH_MP_TAC RH_PRICE_DEFS_LE_EXT THEN
    ASM_SIMP_TAC[RH_PRICE_DEFS_SUP_LE_LEMMA; IN_ELIM_THM; FINITE_RESTRICT] THEN
    ASM_SMT_TAC[];
    ONCE_REWRITE_TAC[GSYM(MATCH_MP RH_SOFT_PHI_INJ (ASSUME `~(w = &0)`))] THEN
    ASM_SIMP_TAC[RH_EXP_BOT_SOFT; FINITE_RESTRICT] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SUM_GROUP THEN ASM SET_TAC[]]);;

let RH_SOFT_BOT_SUM_EQ = prove
 (`!(s:B->bool) f g.
        (!i. i IN s ==> f i = g i) ==> rh_bot_sum s f = rh_bot_sum s g`,
  ASM_SMT_TAC[rh_bot_sum; option_INJ; SUM_EQ]);;

let RH_SOFT_BOT_SUM_MONO = prove
 (`!(s:B->bool) f g.
        FINITE s /\ (!i. i IN s ==> rh_bot_le (f i) (g i))
        ==> rh_bot_le (rh_bot_sum s f) (rh_bot_sum s g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_bot_sum] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RH_BOT_LE] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[RH_BOT_LE] THEN MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `i:B`)) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(f:B->real option) i`,`x:real option`) THEN
    SPEC_TAC(`(g:B->real option) i`,`y:real option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE; rh_bot_unbot; option_DISTINCT];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_FORALL_THM; NOT_IMP]) THEN
    DISCH_THEN(X_CHOOSE_THEN `i:B` STRIP_ASSUME_TAC) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `i:B`)) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`(f:B->real option) i`,`x:real option`) THEN
    REWRITE_TAC[FORALL_OPTION_THM; RH_BOT_LE]]);;

let RH_SOFT_BOT_SUP_ATTAINED = prove
 (`!(s:B->bool) c.
        FINITE s /\ ~(rh_bot_sup s c = NONE)
        ==> ?i. i IN s /\ c i = rh_bot_sup s c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_bot_sup] THEN COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `{a | ?i:B. i IN s /\ (c:B->real option) i = SOME a}` SUP_FINITE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `IMAGE (\i:B. rh_bot_unbot (&0) ((c:B->real option) i)) s` THEN
      ASM_SMT_TAC[FINITE_IMAGE; IN_IMAGE; rh_bot_unbot];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      UNDISCH_TAC `~(!i:B. i IN s ==> (c:B->real option) i = NONE)` THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:B` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPEC `(c:B->real option) i` (cases "option")) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

let RH_SUM_SOFT = prove
 (`!(J:B->bool) (K:B->C->bool) w c.
        FINITE J /\ (!i. i IN J ==> FINITE (K i))
        ==> rh_bot_sum J (\i. rh_soft (K i) w (c i)) =
            rh_soft (cartesian_product J K) w
                    (\f. rh_bot_sum J (\i. c i (f i)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (cartesian_product J (K:B->C->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CARTESIAN_PRODUCT_FINITE]; ALL_TAC] THEN
  ASM_CASES_TAC `w = &0` THENL
   [ASM_REWRITE_TAC[RH_SOFT_ZERO; GSYM RH_BOT_LE_ANTISYM] THEN
    CONJ_TAC THENL
     [ASM_CASES_TAC `?i. i IN J /\
                         rh_bot_sup ((K:B->C->bool) i)
                                    ((c:B->C->real option) i) = NONE`
      THENL
       [ASM_SMT_TAC[RH_BOT_SUM_EQ_NONE; RH_BOT_LE]; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[NOT_EXISTS_THM]) THEN
      SUBGOAL_THEN
       `?g:B->C. !i. i IN J
                     ==> g i IN K i /\
                         (c:B->C->real option) i (g i) =
                         rh_bot_sup (K i) (c i)`
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
        ASM_SMT_TAC[RH_SOFT_BOT_SUP_ATTAINED];
        ALL_TAC] THEN
      SUBGOAL_THEN `rh_bot_sum J (\i. rh_bot_sup ((K:B->C->bool) i)
                                                ((c:B->C->real option) i)) =
                    (\f. rh_bot_sum J (\i. c i (f i))) (RESTRICTION J (g:B->C))`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[RH_SOFT_BOT_SUM_EQ; RESTRICTION];
        MATCH_MP_TAC RH_BOT_LE_SUP THEN
        ASM_SIMP_TAC[IN_CARTESIAN_PRODUCT; RESTRICTION;
          REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL]];
      ASM_SMT_TAC[RH_PRICE_DEFS_SUP_LE_LEMMA; IN_CARTESIAN_PRODUCT; RH_SOFT_BOT_SUM_MONO;
        RH_BOT_LE_SUP]];
    ONCE_REWRITE_TAC[GSYM(MATCH_MP RH_SOFT_PHI_INJ (ASSUME `~(w = &0)`))] THEN
    ASM_SIMP_TAC[RH_EXP_BOT_SOFT; RH_SCALE_BOT_SUM; RH_EXP_BOT_SUM] THEN
    MP_TAC(ISPECL [`real_ring`; `J:B->bool`; `K:B->C->bool`;
                   `\i j. rh_exp_bot (rh_scale_bot (inv w)
                                        ((c:B->C->real option) i j))`]
           TR_TENSOR_LAYOUT_PRODUCT_SUM_LEMMA) THEN
    ASM_SIMP_TAC[REAL_RING_SUM; REAL_RING_PRODUCT; REAL_RING_CLAUSES; IN_UNIV]]);;

let RH_NSMUL_SOFT = prove
 (`!n (J:B->bool) w c.
        FINITE J
        ==> rh_bot_sum {i:num | i < n} (\i. rh_soft J w c) =
            rh_soft (cartesian_product {i:num | i < n} (\i. J)) w
                    (\f. rh_bot_sum {i:num | i < n} (\i. c (f i)))`,
  ASM_SIMP_TAC[RH_SUM_SOFT; FINITE_NUMSEG_LT]);;

(* ------------------------------------------------------------------------- *)
(* Continuity.                                                               *)
(* ------------------------------------------------------------------------- *)

let rh_bot_topology = new_definition
 `rh_bot_topology:(real option)topology =
    mtopology (metric((:real option),
                      \(x,y). abs(rh_exp_bot x - rh_exp_bot y)))`;;

let RH_SOFT_BOT_METRIC = prove
 (`mspace (metric((:real option),
                  \(x,y). abs(rh_exp_bot x - rh_exp_bot y))) = (:real option) /\
   (!x y. mdist (metric((:real option),
                        \(x,y). abs(rh_exp_bot x - rh_exp_bot y))) (x,y) =
          abs(rh_exp_bot x - rh_exp_bot y))`,
  MP_TAC(ISPECL [`(:real option)`;
                 `\(x,y). abs(rh_exp_bot x - rh_exp_bot y)`] METRIC) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[is_metric_space; RH_EXP_BOT_EQ_EXP_BOT];
    SIMP_TAC[]]);;

let RH_BOT_TOPOLOGY_TOPSPACE = prove
 (`topspace rh_bot_topology = (:real option)`,
  REWRITE_TAC[rh_bot_topology; TOPSPACE_MTOPOLOGY; RH_SOFT_BOT_METRIC]);;

let RH_BOT_TOPOLOGY_EXP_BOT = prove
 (`homeomorphic_map (rh_bot_topology,
                     subtopology euclideanreal {x | &0 <= x}) rh_exp_bot`,
  REWRITE_TAC[rh_bot_topology; GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC;
              GSYM MTOPOLOGY_SUBMETRIC] THEN
  ASM_SMT_TAC[ISOMETRY_IMP_HOMEOMORPHIC_MAP; RH_SOFT_BOT_METRIC; SUBMETRIC; REAL_EUCLIDEAN_METRIC;
    INTER_UNIV; IN_UNIV; IN_IMAGE; RH_EXP_BOT_NONNEG; RH_EXP_BOT_LOG_BOT]);;

let RH_BOT_LIMIT = prove
 (`!(f:A->real option) x net.
        limit rh_bot_topology f x net <=>
        limit euclideanreal (\n. rh_exp_bot (f n)) (rh_exp_bot x) net`,
  REWRITE_TAC[rh_bot_topology; GSYM MTOPOLOGY_REAL_EUCLIDEAN_METRIC; LIMIT_METRIC;
    RH_SOFT_BOT_METRIC; REAL_EUCLIDEAN_METRIC; IN_UNIV; REAL_ABS_SUB]);;

let RH_SOFT_CONTINUOUS_INTO_BOT = prove
 (`!top (g:A->real option).
        continuous_map (top,rh_bot_topology) g <=>
        continuous_map (top,euclideanreal) (\x. rh_exp_bot (g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC RH_BOT_TOPOLOGY_EXP_BOT THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->real option` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CONTINUOUS_MAP_IN_SUBTOPOLOGY;
                              RH_BOT_TOPOLOGY_TOPSPACE; IN_UNIV]) THEN
  EQ_TAC THEN DISCH_TAC THENL
   [ASM_SIMP_TAC[GSYM o_DEF; CONTINUOUS_MAP_COMPOSE];
    MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
    EXISTS_TAC `(h:real->real option) o (\x. rh_exp_bot ((g:A->real option) x))` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[o_DEF];
      MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
      EXISTS_TAC `subtopology euclideanreal {x | &0 <= x}` THEN
      ASM_REWRITE_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM;
        RH_EXP_BOT_NONNEG]]]);;

let RH_SOFT_REAL_CONTINUOUS_MAP = prove
 (`!f. f real_continuous_on (:real)
       ==> continuous_map (euclideanreal,euclideanreal) f`,
  REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP; SUBTOPOLOGY_UNIV]);;

let RH_SOFT_CONTINUOUS_EXP_BOT_LEMMA = prove
 (`continuous_map (rh_bot_topology,euclideanreal) rh_exp_bot`,
  ASM_SMT_TAC[RH_SOFT_CONTINUOUS_INTO_BOT; CONTINUOUS_MAP_ID; ETA_AX]);;

let RH_BOT_LIMIT_SOME = prove
 (`!(f:A->real) a net.
        limit rh_bot_topology (\n. SOME(f n)) (SOME a) net <=>
        limit euclideanreal f a net`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RH_BOT_LIMIT; rh_exp_bot] THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`net:(A)net`; `subtopology euclideanreal {x | &0 < x}`;
                   `euclideanreal`; `\n. exp((f:A->real) n)`; `log`; `exp a`]
           CONTINUOUS_MAP_LIMIT) THEN
    REWRITE_TAC[o_DEF; LOG_EXP; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP; REAL_CONTINUOUS_ON_LOG];
      ASM_REWRITE_TAC[LIMIT_SUBTOPOLOGY; IN_ELIM_THM; REAL_EXP_POS_LT;
                      EVENTUALLY_TRUE]];
    ASM_SMT_TAC[CONTINUOUS_MAP_LIMIT; o_DEF; RH_SOFT_REAL_CONTINUOUS_MAP;
                REAL_CONTINUOUS_ON_EXP]]);;

let RH_BOT_TOPOLOGY_HAUSDORFF = prove
 (`hausdorff_space rh_bot_topology`,
  REWRITE_TAC[rh_bot_topology; HAUSDORFF_SPACE_MTOPOLOGY]);;

let RH_BOT_TOPOLOGY_COMPACT_LE = prove
 (`!b. compact_in rh_bot_topology {x | rh_bot_le x (SOME b)}`,
  GEN_TAC THEN MP_TAC RH_BOT_TOPOLOGY_EXP_BOT THEN
  REWRITE_TAC[HOMEOMORPHIC_MAP_MAPS; homeomorphic_maps] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->real option` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RH_BOT_TOPOLOGY_TOPSPACE; IN_UNIV;
                              TOPSPACE_EUCLIDEANREAL_SUBTOPOLOGY;
                              IN_ELIM_THM]) THEN
  SUBGOAL_THEN `{x | rh_bot_le x (SOME b)} =
                IMAGE (h:real->real option) (real_interval[&0,exp b])`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; IN_REAL_INTERVAL; RH_EXP_BOT_LE_EXP_BOT;
     rh_exp_bot; RH_EXP_BOT_NONNEG];
    MATCH_MP_TAC IMAGE_COMPACT_IN THEN
    EXISTS_TAC `subtopology euclideanreal {x | &0 <= x}` THEN
    ASM_REWRITE_TAC[COMPACT_IN_SUBTOPOLOGY; COMPACT_IN_EUCLIDEANREAL_INTERVAL; SUBSET;
      IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC]);;

let RH_BOT_TOPOLOGY_CLOSED_LE = prove
 (`closed_in (prod_topology rh_bot_topology rh_bot_topology)
             {(x,y) | rh_bot_le x y}`,
  MP_TAC(ISPECL
   [`\p:real option#real option. rh_exp_bot (SND p) - rh_exp_bot (FST p)`;
    `prod_topology rh_bot_topology rh_bot_topology`; `euclideanreal`;
    `{z:real | z >= &0}`] CLOSED_IN_CONTINUOUS_MAP_PREIMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM REAL_CLOSED_IN; REAL_CLOSED_HALFSPACE_GE] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN ASM_SMT_TAC[o_DEF; CONTINUOUS_MAP_COMPOSE;
      CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND; RH_SOFT_CONTINUOUS_EXP_BOT_LEMMA];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM;
                TOPSPACE_PROD_TOPOLOGY; RH_BOT_TOPOLOGY_TOPSPACE; IN_CROSS;
                IN_UNIV; GSYM RH_EXP_BOT_LE_EXP_BOT] THEN
    REAL_ARITH_TAC]);;

let RH_BOT_CONTINUOUS_ON_UNBOT = prove
 (`!d. continuous_map (subtopology rh_bot_topology {x | ~(x = NONE)},
                       euclideanreal)
                      (rh_bot_unbot d)`,
  GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_EQ THEN
  EXISTS_TAC `log o rh_exp_bot` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TOPSPACE_SUBTOPOLOGY; RH_BOT_TOPOLOGY_TOPSPACE; INTER_UNIV; IN_ELIM_THM;
      FORALL_OPTION_THM; o_DEF; rh_exp_bot; LOG_EXP; rh_bot_unbot];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN
    EXISTS_TAC `subtopology euclideanreal {x | &0 < x}` THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[CONTINUOUS_MAP_IN_SUBTOPOLOGY; CONTINUOUS_MAP_FROM_SUBTOPOLOGY;
        RH_SOFT_CONTINUOUS_EXP_BOT_LEMMA; SUBSET; FORALL_IN_IMAGE; TOPSPACE_SUBTOPOLOGY;
        RH_BOT_TOPOLOGY_TOPSPACE; INTER_UNIV; IN_ELIM_THM; RH_EXP_BOT_POS];
      ASM_SMT_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_MAP; REAL_CONTINUOUS_ON_LOG]]]);;

let RH_CONTINUOUS_EXP_BOT = prove
 (`continuous_map (rh_bot_topology,euclideanreal) rh_exp_bot`,
  REWRITE_TAC[RH_SOFT_CONTINUOUS_EXP_BOT_LEMMA]);;

let RH_CONTINUOUS_LOG_BOT = prove
 (`continuous_map (euclideanreal,rh_bot_topology) rh_log_bot`,
  REWRITE_TAC[RH_SOFT_CONTINUOUS_INTO_BOT] THEN
  SUBGOAL_THEN `(\x. rh_exp_bot (rh_log_bot x)) = (\x. abs x)` SUBST1_TAC THENL
   [ASM_SMT_TAC[rh_log_bot; rh_exp_bot; EXP_LOG];
    ASM_SMT_TAC[CONTINUOUS_MAP_REAL_ABS; CONTINUOUS_MAP_ID]]);;

let RH_CONTINUOUS_SCALE_BOT = prove
 (`!a. &0 < a
       ==> continuous_map (rh_bot_topology,rh_bot_topology) (rh_scale_bot a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RH_SOFT_CONTINUOUS_INTO_BOT] THEN
  SUBGOAL_THEN `(\x. rh_exp_bot (rh_scale_bot a x)) =
                (\t. t rpow a) o rh_exp_bot`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_OPTION_THM; rh_scale_bot; rh_exp_bot;
                o_DEF] THEN
    ASM_SMT_TAC[rpow; REAL_EXP_POS_LT; LOG_EXP];
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `euclideanreal` THEN
    ASM_SMT_TAC[RH_CONTINUOUS_EXP_BOT; RH_SOFT_REAL_CONTINUOUS_MAP; REAL_CONTINUOUS_ON_RPOW]]);;

let RH_SOFT_CONTINUOUS_MAP_BOT_ADD = prove
 (`!top (f:A->real option) g.
        continuous_map (top,rh_bot_topology) f /\
        continuous_map (top,rh_bot_topology) g
        ==> continuous_map (top,rh_bot_topology) (\x. rh_bot_add (f x) (g x))`,
  ASM_SIMP_TAC[RH_SOFT_CONTINUOUS_INTO_BOT; RH_EXP_BOT_ADD; CONTINUOUS_MAP_REAL_MUL]);;

let RH_SOFT_EXP_BOT_MAX = prove
 (`!x y. rh_exp_bot (rh_bot_max x y) = max (rh_exp_bot x) (rh_exp_bot y)`,
  ASM_SMT_TAC[rh_bot_max; RH_EXP_BOT_LE_EXP_BOT]);;

let RH_SOFT_CONTINUOUS_MAP_BOT_MAX = prove
 (`!top (f:A->real option) g.
        continuous_map (top,rh_bot_topology) f /\
        continuous_map (top,rh_bot_topology) g
        ==> continuous_map (top,rh_bot_topology) (\x. rh_bot_max (f x) (g x))`,
  ASM_SIMP_TAC[RH_SOFT_CONTINUOUS_INTO_BOT; RH_SOFT_EXP_BOT_MAX; CONTINUOUS_MAP_REAL_MAX]);;

let RH_CONTINUOUS_BOT_ADD = prove
 (`continuous_map (prod_topology rh_bot_topology rh_bot_topology,
                   rh_bot_topology)
                  (\(x,y). rh_bot_add x y)`,
  SUBGOAL_THEN `(\(x,y). rh_bot_add x y) =
                (\p:real option#real option. rh_bot_add (FST p) (SND p))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  ASM_SMT_TAC[RH_SOFT_CONTINUOUS_MAP_BOT_ADD; CONTINUOUS_MAP_FST; CONTINUOUS_MAP_SND]);;

let RH_SOFT_CONTINUOUS_PROJECTION = prove
 (`!(J:B->bool) a.
        a IN J
        ==> continuous_map (product_topology J (\i. rh_bot_topology),
                            rh_bot_topology) (\c. c a)`,
  ASM_SMT_TAC[CONTINUOUS_MAP_PRODUCT_PROJECTION]);;

let RH_SOFT_CONTINUOUS_BOT_SUP = prove
 (`!(J:B->bool) s.
        FINITE s /\ s SUBSET J
        ==> continuous_map (product_topology J (\i. rh_bot_topology),
                            rh_bot_topology)
                           (\c. rh_bot_sup s c)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[RH_BOT_SUP_EMPTY; RH_BOT_SUP_INSERT; CONTINUOUS_MAP_CONST;
           RH_BOT_TOPOLOGY_TOPSPACE; IN_UNIV] THEN
  ASM_SMT_TAC[RH_SOFT_CONTINUOUS_MAP_BOT_MAX; RH_SOFT_CONTINUOUS_PROJECTION]);;

let RH_CONTINUOUS_SOFT = prove
 (`!(J:B->bool) w.
        FINITE J /\ &0 <= w
        ==> continuous_map (product_topology J (\i. rh_bot_topology),
                            rh_bot_topology)
                           (rh_soft J w)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
    (REAL_ARITH `&0 <= w ==> w = &0 \/ &0 < w`)) THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `rh_soft (J:B->bool) (&0) = (\c. rh_bot_sup J c)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; RH_SOFT_ZERO]; ALL_TAC] THEN
    ASM_SMT_TAC[RH_SOFT_CONTINUOUS_BOT_SUP];
    SUBGOAL_THEN
     `rh_soft (J:B->bool) w =
      rh_scale_bot w o rh_log_bot o
      (\c. sum J (\i. rh_exp_bot (rh_scale_bot (inv w) (c i))))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[FUN_EQ_THM; rh_soft; o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `rh_bot_topology` THEN
    ASM_SIMP_TAC[RH_CONTINUOUS_SCALE_BOT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_COMPOSE THEN EXISTS_TAC `euclideanreal` THEN
    REWRITE_TAC[RH_CONTINUOUS_LOG_BOT] THEN
    MATCH_MP_TAC CONTINUOUS_MAP_SUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\c:B->real option. rh_exp_bot (rh_scale_bot (inv w) (c i))) =
      rh_exp_bot o rh_scale_bot (inv w) o (\c. c i)`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    ASM_SMT_TAC[CONTINUOUS_MAP_COMPOSE; RH_CONTINUOUS_EXP_BOT; RH_CONTINUOUS_SCALE_BOT;
      REAL_LT_INV_EQ; RH_SOFT_CONTINUOUS_PROJECTION]]);;

let RH_LIMIT_SCALE_BOT = prove
 (`!a (f:A->real option) x net.
        &0 < a /\ limit rh_bot_topology f x net
        ==> limit rh_bot_topology (\n. rh_scale_bot a (f n))
                  (rh_scale_bot a x) net`,
  ASM_SMT_TAC[CONTINUOUS_MAP_LIMIT; RH_CONTINUOUS_SCALE_BOT; o_DEF]);;

let RH_LIMIT_BOT_ADD = prove
 (`!(f:A->real option) g x y net.
        limit rh_bot_topology f x net /\ limit rh_bot_topology g y net
        ==> limit rh_bot_topology (\n. rh_bot_add (f n) (g n))
                  (rh_bot_add x y) net`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`net:(A)net`;
                 `prod_topology rh_bot_topology rh_bot_topology`;
                 `rh_bot_topology`;
                 `\n. ((f:A->real option) n,(g:A->real option) n)`;
                 `\(x,y). rh_bot_add x y`; `(x:real option,y:real option)`]
         CONTINUOUS_MAP_LIMIT) THEN
  ASM_SIMP_TAC[RH_CONTINUOUS_BOT_ADD; LIMIT_PAIRWISE; o_DEF; ETA_AX]);;

let RH_SOFT_CONGR = prove
 (`!(J:B->bool) w c d.
        (!i. i IN J ==> c i = d i) ==> rh_soft J w c = rh_soft J w d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_soft; rh_bot_sup] THEN
  SUBGOAL_THEN `(!i:B. i IN J ==> (c:B->real option) i = NONE) <=>
                (!i. i IN J ==> (d:B->real option) i = NONE)`
  SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{a | ?i:B. i IN J /\ (c:B->real option) i = SOME a} =
                {a | ?i. i IN J /\ (d:B->real option) i = SOME a}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[SUM_EQ]);;

let RH_LIMIT_SOFT = prove
 (`!(J:B->bool) w (c:A->B->real option) c0 net.
        FINITE J /\ &0 <= w /\
        (!i. i IN J ==> limit rh_bot_topology (\n. c n i) (c0 i) net)
        ==> limit rh_bot_topology (\n. rh_soft J w (c n))
                  (rh_soft J w c0) net`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!d:B->real option. rh_soft J w (RESTRICTION J d) = rh_soft J w d`
  (fun th -> ONCE_REWRITE_TAC[GSYM th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC RH_SOFT_CONGR THEN SIMP_TAC[RESTRICTION];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`net:(A)net`; `product_topology J (\i:B. rh_bot_topology)`;
                 `rh_bot_topology`;
                 `\n. RESTRICTION J ((c:A->B->real option) n)`;
                 `rh_soft (J:B->bool) w`; `RESTRICTION J (c0:B->real option)`]
         CONTINUOUS_MAP_LIMIT) THEN
  ASM_SIMP_TAC[RH_CONTINUOUS_SOFT; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LIMIT_COMPONENTWISE; TOPSPACE_PRODUCT_TOPOLOGY; IN_CARTESIAN_PRODUCT; o_DEF;
    RH_BOT_TOPOLOGY_TOPSPACE; IN_UNIV; REWRITE_RULE[IN] RESTRICTION_IN_EXTENSIONAL;
    EVENTUALLY_TRUE; RESTRICTION]);;
