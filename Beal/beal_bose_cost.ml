(* ========================================================================= *)
(* The geometric wire cost beal_bose_cost d s = -d log(1 - exp(-s/d)) at     *)
(* distance d (or positive part of a displacement) and score s > 0: sign,    *)
(* monotonicity in d and s, homogeneity, limits, and the geometric sums that *)
(* it bounds.                                                                *)
(*                                                                           *)
(* Encoding: the logarithm is lib_rlog (Tensor/lib_real_log.ml: the          *)
(* logarithm of the absolute value, 0 at 0; equal to log on positive         *)
(* arguments, LIB_RLOG_POS), in the definition and in every statement, as in *)
(* Beal/beal_cone.ml (BEAL_CONE_COSTS_WIRE has the same geometric sum).      *)
(* Outside the range d, s > 0 the values of beal_bose_cost d s are: 0 for    *)
(* d <= 0, 0 for s = 0, and -d log|1 - exp(-s/d)| for s < 0; and             *)
(* BEAL_BOSE_GEOM_LE_BOSE_COST holds for n = 0 (empty sum,                   *)
(* lib_rlog(&0) = &0).                                                       *)
(*                                                                           *)
(* Lemmas of the proofs of the two limit theorems: BEAL_BOSE_COST_INVOL (for *)
(* d, t > 0 the cost is positive and beal_bose_cost d (beal_bose_cost d t)   *)
(* = t) and BEAL_BOSE_EVENTUALLY_POS (a function with a positive limit along *)
(* a net is eventually positive).                                            *)
(*                                                                           *)
(* Inputs: Tensor/lib_real_log.ml (lib_rlog) and the real analysis of the    *)
(* library through Beal/beal_prelude.ml. No other Beal file.                 *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 16 of the 17 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The definition.                                                           *)
(* ------------------------------------------------------------------------- *)

let beal_bose_cost = new_definition
 `beal_bose_cost (d:real) (s:real) =
    --(max d (&0)) * lib_rlog(&1 - exp(--s / max d (&0)))`;;

(* ------------------------------------------------------------------------- *)
(* The two cases of the definition.                                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_BOSE_COST_OF_NONNEG = prove
 (`!d s. &0 <= d
         ==> beal_bose_cost d s = --d * lib_rlog(&1 - exp(--s / d))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_bose_cost] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= d ==> max d (&0) = d`]);;

let BEAL_BOSE_COST_OF_NONPOS = prove
 (`!d s. d <= &0 ==> beal_bose_cost d s = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_bose_cost] THEN
  ASM_SIMP_TAC[REAL_ARITH `d <= &0 ==> max d (&0) = &0`] THEN
  REWRITE_TAC[REAL_NEG_0; REAL_MUL_LZERO]);;

let BEAL_BOSE_COST_ZERO_LEFT = prove
 (`!s. beal_bose_cost (&0) s = &0`,
  SIMP_TAC[BEAL_BOSE_COST_OF_NONPOS; REAL_LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Sign and monotonicity.                                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_BOSE_AUX = prove
 (`!d s. &0 < d /\ &0 < s ==> exp(--s / d) < &1`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
  REWRITE_TAC[REAL_EXP_MONO_LT] THEN
  REWRITE_TAC[real_div; REAL_MUL_LNEG; REAL_ARITH `--x < &0 <=> &0 < x`] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]);;

let BEAL_BOSE_CHARGE_NONNEG = prove
 (`!d s. &0 < d /\ &0 < s ==> &0 <= --(lib_rlog(&1 - exp(--s / d)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:real`; `s:real`] BEAL_BOSE_AUX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &1 - exp(--s / d)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS] THEN
  REWRITE_TAC[REAL_ARITH `&0 <= --x <=> x <= &0`] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM LOG_1] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `--s / d` REAL_EXP_POS_LT) THEN REAL_ARITH_TAC);;

let BEAL_BOSE_COST_NONNEG = prove
 (`!d s. &0 < s ==> &0 <= beal_bose_cost d s`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `d <= &0` THENL
   [ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONPOS; REAL_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONNEG; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[REAL_ARITH `--d * x = d * --x`] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; BEAL_BOSE_CHARGE_NONNEG]);;

let BEAL_BOSE_COST_ANTI_RIGHT = prove
 (`!d s s'. &0 < s /\ s <= s'
            ==> beal_bose_cost d s' <= beal_bose_cost d s`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `d <= &0` THENL
   [ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONPOS; REAL_LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONNEG; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[REAL_ARITH `--d * x = d * --x`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REWRITE_TAC[REAL_LE_NEG2] THEN
  MP_TAC(SPECL [`d:real`; `s:real`] BEAL_BOSE_AUX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MATCH_MP_TAC LIB_RLOG_MONO_LE THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&1 - a <= &1 - b <=> b <= a`; REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[real_div; REAL_MUL_LNEG; REAL_LE_NEG2] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* Homogeneity and limits.                                                   *)
(* ------------------------------------------------------------------------- *)

let BEAL_BOSE_COST_SCALE = prove
 (`!t d s. &0 <= t
           ==> beal_bose_cost (t * d) (t * s) = t * beal_bose_cost d s`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `t = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; BEAL_BOSE_COST_ZERO_LEFT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `d <= &0` THENL
   [SUBGOAL_THEN `t * d <= &0` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ARITH `t * d <= &0 <=> &0 <= t * --d`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONPOS; REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= t * d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONNEG; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `--(t * s) / (t * d) = --s / d` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < t` THEN UNDISCH_TAC `&0 < d` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* The cost is an involution in the score (used for the limit at infinity:   *)
(* exp(-cost/d) + exp(-s/d) = 1 is symmetric)                                *)
let BEAL_BOSE_COST_INVOL = prove
 (`!d t. &0 < d /\ &0 < t
         ==> &0 < beal_bose_cost d t /\
             beal_bose_cost d (beal_bose_cost d t) = t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`d:real`; `t:real`] BEAL_BOSE_AUX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN MP_TAC(SPEC `--t / d` REAL_EXP_POS_LT) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &1 - exp(--t / d)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `beal_bose_cost d t = --d * log(&1 - exp(--t / d))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONNEG; REAL_LT_IMP_LE; LIB_RLOG_POS];
    ALL_TAC] THEN
  ABBREV_TAC `u = &1 - exp(--t / d)` THEN
  SUBGOAL_THEN `log u < &0` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM LOG_1] THEN
    MATCH_MP_TAC LOG_MONO_LT_IMP THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `--d * x = d * --x`] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONNEG; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `--(--d * log u) / d = log u` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN EXPAND_TAC "u" THEN
  REWRITE_TAC[REAL_ARITH `&1 - (&1 - x) = x`; LIB_RLOG_EXP] THEN
  UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD);;

(* The cost tends to 0 as the score tends to infinity *)
let BEAL_BOSE_COST_TENDSTO_AT_TOP = prove
 (`!d. (beal_bose_cost d ---> &0) at_posinfinity`,
  GEN_TAC THEN ASM_CASES_TAC `d <= &0` THENL
   [SUBGOAL_THEN `beal_bose_cost d = (\s. &0)` SUBST1_TAC THENL
     [ASM_SIMP_TAC[FUN_EQ_THM; BEAL_BOSE_COST_OF_NONPOS];
      REWRITE_TAC[REALLIM_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:real`; `e / &2`] BEAL_BOSE_COST_INVOL) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN STRIP_TAC THEN
  EXISTS_TAC `beal_bose_cost d (e / &2)` THEN X_GEN_TAC `s:real` THEN
  REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`d:real`; `beal_bose_cost d (e / &2)`; `s:real`]
    BEAL_BOSE_COST_ANTI_RIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`d:real`; `s:real`] BEAL_BOSE_COST_NONNEG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* A function with a positive limit is eventually positive (a lemma of the   *)
(* next proof)                                                               *)
let BEAL_BOSE_EVENTUALLY_POS = prove
 (`!(l:(X)net) h c. (h ---> c) l /\ &0 < c ==> eventually (\x. &0 < h x) l`,
  REWRITE_TAC[tendsto_real] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Joint continuity at a point with d, s positive, along any net *)
let BEAL_BOSE_TENDSTO_BOSE_COST = prove
 (`!(l:(X)net) f g d s.
        (f ---> d) l /\ (g ---> s) l /\ &0 < d /\ &0 < s
        ==> ((\x. beal_bose_cost (f x) (g x)) ---> beal_bose_cost d s) l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:real`; `s:real`] BEAL_BOSE_AUX) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &1 - exp(--s / d)` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONNEG; REAL_LT_IMP_LE; LIB_RLOG_POS] THEN
  SUBGOAL_THEN
   `((\x:X. &1 - exp(--(g x) / f x)) ---> &1 - exp(--s / d)) l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THEN
    MP_TAC(ISPECL [`exp`; `l:(X)net`; `\x:X. --(g x) / f x`; `--s / d`]
      REALLIM_REAL_CONTINUOUS_FUNCTION) THEN
    REWRITE_TAC[REAL_CONTINUOUS_AT_EXP] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC REALLIM_DIV THEN
    ASM_SIMP_TAC[REALLIM_NEG; ETA_AX; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x:X. --(f x) * log(&1 - exp(--(g x) / f x))) --->
     --d * log(&1 - exp(--s / d))) l`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REALLIM_MUL THEN ASM_SIMP_TAC[REALLIM_NEG] THEN
    MP_TAC(ISPECL [`log`; `l:(X)net`; `\x:X. &1 - exp(--(g x) / f x)`;
                   `&1 - exp(--s / d)`] REALLIM_REAL_CONTINUOUS_FUNCTION) THEN
    ASM_SIMP_TAC[REAL_CONTINUOUS_AT_LOG];
    ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\x:X. --(f x) * log(&1 - exp(--(g x) / f x))` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:(X)net`; `f:X->real`; `d:real`] BEAL_BOSE_EVENTUALLY_POS) THEN
  MP_TAC(ISPECL [`l:(X)net`; `\x:X. &1 - exp(--(g x) / f x)`;
                 `&1 - exp(--s / d)`] BEAL_BOSE_EVENTUALLY_POS) THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `x:X` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONNEG; REAL_LT_IMP_LE; LIB_RLOG_POS]);;

(* ------------------------------------------------------------------------- *)
(* Geometric sums.                                                           *)
(* ------------------------------------------------------------------------- *)

let BEAL_BOSE_COST_SUB_NAT = prove
 (`!d s (n:num).
        &0 <= d /\ &0 < s /\ 0 < n
        ==> beal_bose_cost d s - beal_bose_cost d (&n * s) =
            d * lib_rlog(sum {i | i < n} (\i. exp(--(&i * s) / d)))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `d = &0` THENL
   [ASM_REWRITE_TAC[BEAL_BOSE_COST_ZERO_LEFT; REAL_MUL_LZERO; REAL_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_BOSE_COST_OF_NONNEG] THEN
  SUBGOAL_THEN `!i. exp(--(&i * s) / d) = exp(--s / d) pow i`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `r = exp(--s / d)` THEN
  SUBGOAL_THEN `&0 < r /\ r < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC BEAL_BOSE_AUX THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum {i | i < n} (\i. r pow i) = (&1 - r pow n) / (&1 - r)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[NUMSEG_LT; ARITH_RULE `0 < n ==> ~(n = 0)`] THEN
    REWRITE_TAC[SUM_GP; LT; CONJUNCT1 real_pow] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NE] THEN
    SUBGOAL_THEN `SUC(n - 1) = n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `r pow n < &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_1_LT THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH_RULE `0 < n ==> ~(n = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lib_rlog((&1 - r pow n) / (&1 - r)) =
    lib_rlog(&1 - r pow n) - lib_rlog(&1 - r)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC LIB_RLOG_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* The cost bounds the geometric sums (n = 0 included) *)
let BEAL_BOSE_GEOM_LE_BOSE_COST = prove
 (`!d s (n:num).
        &0 <= d /\ &0 < s
        ==> d * lib_rlog(sum {i | i < n} (\i. exp(--(&i * s) / d))) <=
            beal_bose_cost d s`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[LT; EMPTY_GSPEC; SUM_CLAUSES; LIB_RLOG_0;
                    REAL_MUL_RZERO] THEN
    ASM_SIMP_TAC[BEAL_BOSE_COST_NONNEG];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:real`; `s:real`; `n:num`] BEAL_BOSE_COST_SUB_NAT) THEN
  ASM_REWRITE_TAC[LT_NZ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[REAL_ARITH `a - b <= a <=> &0 <= b`] THEN
  MATCH_MP_TAC BEAL_BOSE_COST_NONNEG THEN MATCH_MP_TAC REAL_LT_MUL THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]);;

let BEAL_BOSE_COST_SUB_NAT_LE = prove
 (`!d s (n:num).
        &0 <= d /\ &0 < s /\ 0 < n
        ==> beal_bose_cost d s - beal_bose_cost d (&n * s) <=
            d * lib_rlog(&n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_BOSE_COST_SUB_NAT] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LIB_RLOG_MONO_LE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LT THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; REAL_EXP_POS_LE] THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum {i | i < n} (\i:num. &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN
      REWRITE_TAC[real_div; REAL_MUL_LNEG;
                  REAL_ARITH `--x <= &0 <=> &0 <= x`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POS; REAL_LT_IMP_LE];
      SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; REAL_MUL_RID;
               REAL_LE_REFL]]]);;

type_invention_error := false;;
