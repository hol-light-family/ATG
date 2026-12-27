(* ========================================================================= *)
(* Comparing simplex lattice counts: a discrete version of the unit-cube     *)
(* volume argument for the equation of the decoder counts in the paper.      *)
(* If the weighted exponent vectors f x (x in X, f injective) have weight    *)
(* plus the total weight at most a C, then X has at most C^card(I) times as  *)
(* many elements as the set of exponent vectors of weight at most a          *)
(* (ABC_DECODER_COUNT_RATIO). Lemmas: ABC_DECODER_RATIO_SUBDIVIDE (the       *)
(* statement for a ratio m / n of natural numbers in place of C, without     *)
(* division) and ABC_DECODER_RATIO_POW_BOUND                                 *)
(* ((C + e)^k <= C^k + e k (C + 1)^k for 0 <= C and 0 <= e <= 1).            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index set and X are FINITE sets I:K->bool and X:B->bool. Exponent   *)
(*   vectors are functions t:K->num supported in I (monomial_vars t SUBSET   *)
(*   I); f:B->K->num with f x supported in I for x IN X and injective on X.  *)
(* - The weight is abc_witt_weight (ABC/abc_witt_weight.ml).                 *)
(* - That the set of the exponent vectors t (supported in I) with weight at  *)
(*   most a is FINITE is a hypothesis; the counts are CARD.                  *)
(* Priority: real (weights and counts).                                      *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_witt_weight.ml";;
needs "ABC/abc_witt_weights_support.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let ABC_DECODER_RATIO_SUBDIVIDE = prove
 (`!(kk:K->bool) (xx:B->bool) (w:K->real) (f:B->K->num) (a:real) m n.
        FINITE kk /\ FINITE xx /\
        FINITE {t:K->num | monomial_vars t SUBSET kk /\
                           abc_witt_weight w t <= a} /\
        (!i. i IN kk ==> &0 <= w i) /\
        (!x. x IN xx ==> monomial_vars (f x) SUBSET kk) /\
        (!x y. x IN xx /\ y IN xx /\ f x = f y ==> x = y) /\
        0 < m /\ 0 < n /\
        (!x. x IN xx
             ==> (abc_witt_weight w (f x) + sum kk w) * &n <= a * &m)
        ==> CARD xx * n EXP (CARD kk) <=
            CARD {t:K->num | monomial_vars t SUBSET kk /\
                             abc_witt_weight w t <= a} * m EXP (CARD kk)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(LABEL_TAC "cost") THEN
  SUBGOAL_THEN `!x i. x IN xx /\ ~(i IN kk) ==> (f:B->K->num) x i = 0`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `!x. x IN xx ==> monomial_vars ((f:B->K->num) x) SUBSET kk` THEN
    REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC
   `tt = {t:K->num | monomial_vars t SUBSET kk /\
                     abc_witt_weight w t <= a}` THEN
  ABBREV_TAC
   `box = \k. {r:K->num | (!i. i IN kk ==> r i IN {j | j < k}) /\
                          (!i. ~(i IN kk) ==> r i = 0)}` THEN
  SUBGOAL_THEN
   `!k. (box:num->(K->num)->bool) k HAS_SIZE (k EXP CARD (kk:K->bool))`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "box" THEN
    ASM_SIMP_TAC[HAS_SIZE_FUNSPACE; HAS_SIZE_NUMSEG_LT; HAS_SIZE];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HAS_SIZE]) THEN
  SUBGOAL_THEN
   `CARD ((xx:B->bool) CROSS (box:num->(K->num)->bool) n) =
    CARD xx * n EXP CARD (kk:K->bool) /\
    CARD ((tt:(K->num)->bool) CROSS box m) = CARD tt * m EXP CARD kk`
  (CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
   [ASM_SIMP_TAC[CARD_CROSS]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS
   `CARD(IMAGE (\(x:B,r:K->num).
             (\i. if i IN kk then ((f:B->K->num) x i * n + r i) DIV m
                  else 0),
             (\i. if i IN kk then (f x i * n + r i) MOD m else 0))
           (xx CROSS (box:num->(K->num)->bool) n))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_CROSS] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `r:K->num`; `y:B`; `s:K->num`] THEN
    EXPAND_TAC "box" THEN ASM_SMT_TAC[LE_1; DIVMOD_UNIQ; FUN_EQ_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_CROSS; SUBSET;
    FORALL_IN_IMAGE; FORALL_PAIR_THM; IN_CROSS] THEN
  MAP_EVERY X_GEN_TAC [`x:B`; `r:K->num`] THEN
  EXPAND_TAC "box" THEN EXPAND_TAC "tt" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC;
    ASM_SIMP_TAC[DIVISION; ARITH_RULE `0 < m ==> ~(m = 0)`];
    SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`w:K->real`;
    `\i. if i IN kk then ((f:B->K->num) x i * n + r i) DIV m else 0`;
    `kk:K->bool`] ABC_WITT_WEIGHT_SUPERSET) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[SUBSET; monomial_vars; IN_ELIM_THM] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `&m` THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LT] THEN
  USE_THEN "cost" (MP_TAC o SPEC `x:B`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> y <= z ==> x <= z`) THEN
  MP_TAC(ISPECL [`w:K->real`; `(f:B->K->num) x`; `kk:K->bool`]
    ABC_WITT_WEIGHT_SUPERSET) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_RMUL; GSYM SUM_ADD] THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:K` THEN DISCH_TAC THEN ASM_REWRITE_TAC[REAL_ARITH `y * w + w = (y
    + &1) * w:real`] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(x * w) * m:real = (x * m) * w`] THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_OF_NUM_MUL]);;

let ABC_DECODER_RATIO_POW_BOUND = prove
 (`!C e k. &0 <= C /\ &0 <= e /\ e <= &1
           ==> (C + e) pow k <= C pow k + e * &k * (C + &1) pow k`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= C pow k /\ C pow k <= (C + &1) pow k /\ &0 <= (C + &1) pow k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_LE2;
                 REAL_ARITH `&0 <= C ==> &0 <= C + &1`;
                 REAL_ARITH `C <= C + &1`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C * (C + &1) pow k /\ &0 <= e * &k * (C + &1) pow k`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(C + e) * (C + e) pow k <=
    (C + e) * (C pow k + e * &k * (C + &1) pow k)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `e * C pow k <= e * ((C + &1) * (C + &1) pow k)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(C + e) * (e * &k * (C + &1) pow k) <=
    (C + &1) * (e * &k * (C + &1) pow k)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[real_pow; GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC);;

let ABC_DECODER_COUNT_RATIO = prove
 (`!(I:K->bool) (X:B->bool) (w:K->real) (f:B->K->num) (a:real) (C:real).
        FINITE I /\ FINITE X /\
        FINITE {t:K->num | monomial_vars t SUBSET I /\
                           abc_witt_weight w t <= a} /\
        (!i. i IN I ==> &0 <= w i) /\
        (!x. x IN X ==> monomial_vars (f x) SUBSET I) /\
        (!x y. x IN X /\ y IN X /\ f x = f y ==> x = y) /\
        &0 <= a /\ &0 < C /\
        (!x. x IN X ==> abc_witt_weight w (f x) + sum I w <= a * C)
        ==> &(CARD X) <=
            C pow (CARD I) *
            &(CARD {t:K->num | monomial_vars t SUBSET I /\
                               abc_witt_weight w t <= a})`,
  MAP_EVERY X_GEN_TAC [`kk:K->bool`; `xx:B->bool`; `w:K->real`;
                       `f:B->K->num`; `a:real`; `C:real`] THEN
  STRIP_TAC THEN
  ABBREV_TAC
   `tt = {t:K->num | monomial_vars t SUBSET kk /\
                     abc_witt_weight w t <= a}` THEN
  ABBREV_TAC `k = CARD(kk:K->bool)` THEN
  SUBGOAL_THEN
   `!n. 0 < n
        ==> &(CARD(xx:B->bool)) <=
            &(CARD(tt:(K->num)->bool)) * (C + &1 / &n) pow k`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?m. C * &n <= &m /\ &m < C * &n + &1` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `\m. C * &n <= &m` num_WOP) THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL [MESON_TAC[REAL_ARCH_SIMPLE]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `m:num` THEN ASM_SMT_TAC[REAL_LE_MUL; REAL_OF_NUM_SUB; LE_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `0 < m` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LT_MUL];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL ABC_DECODER_RATIO_SUBDIVIDE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:B` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `(a * C) * &n` THEN ASM_SMT_TAC[REAL_MUL_ASSOC;
        REAL_LE_LMUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL;
      GSYM REAL_OF_NUM_POW] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `&n pow k` THEN
    ASM_SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT] THEN
    ASM_SMT_TAC[REAL_LE_TRANS; REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_POW_MUL;
      REAL_POW_LE2; REAL_DIV_RMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `~(y < x) ==> x <= y`) THEN DISCH_TAC THEN
  ABBREV_TAC
   `dl = &(CARD(xx:B->bool)) - &(CARD(tt:(K->num)->bool)) * C pow k` THEN
  ABBREV_TAC `qq = &(CARD(tt:(K->num)->bool)) * &k * (C + &1) pow k` THEN
  MP_TAC(SPEC `qq / dl` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  SUBGOAL_THEN `&1 / &(N + 1) * qq < dl` ASSUME_TAC THENL
   [SIMP_TAC[REAL_ARITH `&1 / x * q = q / x`; REAL_LT_LDIV_EQ; REAL_OF_NUM_LT;
      ARITH_RULE `0 < N + 1`] THEN
    ASM_SMT_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + 1`) THEN
  REWRITE_TAC[ARITH_RULE `0 < N + 1`] THEN
  MP_TAC(SPECL [`C:real`; `&1 / &(N + 1)`; `k:num`]
      ABC_DECODER_RATIO_POW_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_DIV; REAL_POS; REAL_LE_LDIV_EQ;
      REAL_OF_NUM_LT; ARITH_RULE `0 < N + 1`; REAL_MUL_LID; REAL_OF_NUM_LE] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `&(CARD(tt:(K->num)->bool))` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
  ASM_SMT_TAC[]);;
