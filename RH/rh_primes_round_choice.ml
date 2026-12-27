(* ========================================================================= *)
(* The exponential-moment rounding step (Hoeffding plus union bound), with a *)
(* deterministic greedy proof: choose one option per cell, keeping the total *)
(* expected score (up to eps) on every test simultaneously.                  *)
(*                                                                           *)
(* Encoding:                                                                 *)
(*  - The cells are the numbers i < n, the options a finite nonempty set K   *)
(*    of any type, the tests a finite set Ts; the chosen function a is total *)
(*    with a i IN K for all i, and the hypotheses on p and score are stated  *)
(*    for all cells i.                                                       *)
(*  - The bound on the exponential is used in the form                       *)
(*    exp x <= 1 + x + x^2 for abs x <= 1 (RH_PRIMES_ROUND_EXP_QUADRATIC,    *)
(*    from the Taylor bound TAYLOR_CEXP).                                    *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Tensor/lib_prelude.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* exp x <= 1 + x + x^2 for abs x <= 1.                                      *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_EXP_QUADRATIC = prove
 (`!x. abs x <= &1 ==> exp x <= &1 + x + x pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`4`; `Cx x`] TAYLOR_CEXP) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  REWRITE_TAC[RE_CX; GSYM CX_EXP; GSYM CX_POW; GSYM CX_DIV; GSYM CX_ADD;
              GSYM CX_SUB; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `exp(abs x) <= &3` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `exp(&1)` THEN
    ASM_SMT_TAC[REAL_EXP_MONO_LE; E_APPROX_32];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs x pow 3 <= &1 /\ x pow 2 <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW2_ABS; REAL_POW_1_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `abs x pow 5 <= x pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs x pow 5 = x pow 2 * abs x pow 3` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH `abs x pow 5 = abs x pow 2 * abs x pow 3`;
                   REAL_POW2_ABS];
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `x pow 3 <= x pow 2` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `x pow 2 * abs x` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `x pow 3 = x pow 2 * x`] THEN
      ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_POW_2];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `x pow 4 <= x pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `x pow 4 = x pow 2 * x pow 2`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPECL [`exp(abs x)`; `&3`; `abs x pow 5`; `x pow 2`] REAL_LE_MUL2) THEN
  ASM_SMT_TAC[REAL_EXP_POS_LE; REAL_POW_LE]);;

(* ------------------------------------------------------------------------- *)
(* One step of the potential argument.                                       *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_POTENTIAL_STEP = prove
 (`!Ts (u:B->real) x M.
        FINITE Ts /\ M <= &1 /\ (!t. t IN Ts ==> abs(x t) <= M) /\
        sum Ts (\t. exp(u t) * x t) <= &0
        ==> sum Ts (\t. exp(x t + u t)) <= sum Ts (\t. exp(u t)) * exp(M pow 2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum Ts (\t. exp((u:B->real) t) * (exp(M pow 2) + x t))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:B` THEN
    DISCH_TAC THEN REWRITE_TAC[REAL_EXP_ADD] THEN
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:B`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `(x:B->real) t` RH_PRIMES_ROUND_EXP_QUADRATIC) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `M pow 2` REAL_EXP_LE_X) THEN
    SUBGOAL_THEN `(x:B->real) t pow 2 <= M pow 2` MP_TAC THENL
     [ASM_SMT_TAC[REAL_POW2_ABS; REAL_POW_LE2];
      REAL_ARITH_TAC];
    ASM_SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD; SUM_RMUL] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= &0 ==> a + y <= a`) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The potential argument: one option per cell keeps the exponential moment  *)
(* small.                                                                    *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_POTENTIAL = prove
 (`!Ts (K:A->bool) (loss:num->A->B->real) M.
        FINITE Ts /\ FINITE K /\ ~(K = {}) /\ M <= &1 /\
        (!i k t. k IN K /\ t IN Ts ==> abs(loss i k t) <= M) /\
        (!i w. (!t. &0 <= w t)
               ==> ?k. k IN K /\ sum Ts (\t. w t * loss i k t) <= &0)
        ==> !n. ?a. (!i. a i IN K) /\
                    sum Ts (\t. exp(sum {i | i < n} (\i. loss i (a i) t))) <=
                    &(CARD Ts) * exp(&n * M pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `k:A`) THEN EXISTS_TAC `\i:num. (k:A)` THEN
    ASM_SIMP_TAC[SUM_CLAUSES_NUMSEG_LT; SUM_CONST; REAL_MUL_LZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`n:num`; `\t:B. exp(sum {i | i < n} (\i. (loss:num->A->B->real) i (a i) t))`]) THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i:num. if i = n then (k:A) else (a:num->A) i` THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. sum {i | i < SUC n}
          (\i. (loss:num->A->B->real) i (if i = n then k else a i) t) =
        loss n k t + sum {i | i < n} (\i. loss i (a i) t)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SMT_TAC[SUM_CLAUSES_NUMSEG_LT; SUM_EQ];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `sum Ts (\t:B. exp(sum {i | i < n} (\i. (loss:num->A->B->real) i (a
    i) t))) * exp(M pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_PRIMES_ROUND_POTENTIAL_STEP THEN ASM_SMT_TAC[];
    ASM_SMT_TAC[REAL_OF_NUM_SUC; REAL_ADD_RDISTRIB; REAL_EXP_ADD; REAL_MUL_ASSOC;
      REAL_LE_RMUL; REAL_EXP_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* An average under a subprobability.                                        *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_AVERAGE_LE = prove
 (`!(K:A->bool) p f y.
        FINITE K /\ (!k. k IN K ==> &0 <= p k) /\ sum K p <= &1 /\ &0 <= y /\
        (!k. k IN K ==> f k <= y)
        ==> sum K (\k. p k * f k) <= y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum K (\k:A. p k * y)` THEN ASM_SMT_TAC[SUM_LE; SUM_RMUL;
    REAL_LE_RMUL]);;

let RH_PRIMES_ROUND_ARGMAX = prove
 (`!s:A->bool f. FINITE s /\ ~(s = {})
                 ==> ?z. z IN s /\ !w. w IN s ==> f w <= f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (f:A->real) s` SUP_FINITE) THEN
  ASM_SMT_TAC[FINITE_IMAGE; IMAGE_EQ_EMPTY; IN_IMAGE]);;

(* ------------------------------------------------------------------------- *)
(* Choosing one option per cell.                                             *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_ROUND_CHOOSE_OPTIONS = prove
 (`!Ts (K:A->bool) (score:num->A->B->real) p M theta eps n.
        FINITE Ts /\ FINITE K /\ ~(K = {}) /\
        (!i k. k IN K ==> &0 <= p i k) /\
        (!i. sum K (p i) <= &1) /\
        &0 <= M /\
        (!i k t. k IN K /\ t IN Ts ==> &0 <= score i k t /\ score i k t <= M) /\
        &0 < theta /\ theta * M <= &1 /\
        &(CARD Ts) <= exp(theta * eps - &n * (theta * M) pow 2)
        ==> ?a. (!i. a i IN K) /\
                !t. t IN Ts
                    ==> sum {i | i < n} (\i. sum K (\k. p i k * score i k t)) <=
                        sum {i | i < n} (\i. score i (a i) t) + eps`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `base = \i t. sum (K:A->bool) (\k. p i k * (score:num->A->B->real) i k t)` THEN
  SUBGOAL_THEN
   `!i t. t IN Ts ==> &0 <= (base:num->B->real) i t /\ base i t <= M`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "base" THEN ASM_SIMP_TAC[SUM_POS_LE;
      REAL_LE_MUL; RH_PRIMES_ROUND_AVERAGE_LE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`Ts:B->bool`; `K:A->bool`;
    `\i k t. theta * ((base:num->B->real) i t - (score:num->A->B->real) i k t)`;
    `theta * M`] RH_PRIMES_ROUND_POTENTIAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`K:A->bool`;
      `\k. sum Ts (\t:B. w t * (score:num->A->B->real) i k t)`]
      RH_PRIMES_ROUND_ARGMAX) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:A` THEN
    STRIP_TAC THEN ASM_SIMP_TAC[REAL_ARITH `w * t * (b - s) = t * (w * b - w * s)`; SUM_LMUL;
      SUM_SUB; REAL_ARITH `t * (x - y) <= &0 <=> &0 <= t * (y - x)`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_SUB_LE] THEN
    EXPAND_TAC "base" THEN
    SUBGOAL_THEN
     `sum Ts (\t. (w:B->real) t * sum (K:A->bool)
                    (\j. p i j * (score:num->A->B->real) i j t)) =
      sum K (\j. p i j * sum Ts (\t. w t * score i j t))`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM SUM_LMUL] THEN
      W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhand o snd) THEN
      ASM_SMT_TAC[SUM_EQ];
      ALL_TAC] THEN
    MATCH_MP_TAC RH_PRIMES_ROUND_AVERAGE_LE THEN ASM_SIMP_TAC[ETA_AX; SUM_POS_LE; REAL_LE_MUL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->A` STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  EXISTS_TAC `a:num->A` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `t:B` THEN DISCH_TAC THEN
  ABBREV_TAC
   `g = \t:B. exp(sum {i | i < n} (\i. theta * ((base:num->B->real) i t -
                                              (score:num->A->B->real) i (a i) t)))` THEN
  SUBGOAL_THEN
   `sum {i | i < n} (\i. theta * ((base:num->B->real) i t -
                                  (score:num->A->B->real) i (a i) t)) <=
    theta * eps`
  MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sum Ts (g:B->real)` THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`g:B->real`; `sum Ts (g:B->real)`; `Ts:B->bool`] SUM_POS_BOUND) THEN
      EXPAND_TAC "g" THEN ASM_SIMP_TAC[REAL_EXP_POS_LE; REAL_LE_REFL];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `&(CARD(Ts:B->bool)) * exp(&n * (theta * M) pow 2)` THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `exp(theta * eps - &n * (theta * M) pow 2) * exp(&n * (theta * M)
      pow 2)` THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; REAL_EXP_ADD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_LMUL; REAL_LE_LMUL_EQ; FINITE_NUMSEG_LT; SUM_SUB] THEN
  EXPAND_TAC "base" THEN REAL_ARITH_TAC);;
