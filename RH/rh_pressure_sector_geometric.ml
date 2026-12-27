(* ========================================================================= *)
(* Word partition sums. Stars and bars (RH_GRADED_WORD_CARD), the            *)
(* generating function of the word counts with geometric weights             *)
(* (RH_GRADED_WORD_HAS_SUM_CARD), and the sharp growth exponent of these     *)
(* weighted counts in the copy length (RH_GRADED_WORD_CARD_WEIGHT_LE,        *)
(* RH_GRADED_WORD_SHARP_CARD_WEIGHT; RH_GRADED_WORD_WIRE_LE_IFF is the form  *)
(* used to evaluate the single-wire pressure).                               *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_sector_word.ml).                                 *)
(*  - The words of n natural numbers with total d are the set                *)
(*    rh_graded_word (+) n d; their number is its CARD (the set is finite,   *)
(*    RH_GRADED_WORD_FINITE_NUM).                                            *)
(*  - The binomial coefficient of stars and bars is binom((n + d) - 1,d)     *)
(*    (truncated subtraction after the sum).                                 *)
(*  - The sums of the series (nonnegative terms) are stated as               *)
(*    (f real_sums s) (from 0).                                              *)
(*  - In RH_GRADED_WORD_CARD_POS the degree d is annotated (d:num): left to  *)
(*    overload resolution, d (and the word letters) would be real, an        *)
(*    unprovable statement.                                                  *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_sector_word.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_GRADED_NUMSEG_LT_SUC = prove
 (`!m. {i | i < SUC m} = m INSERT {i | i < m}`,
  REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN ARITH_TAC);;

let RH_GRADED_WORD_ZERO_LEN = prove
 (`!d. rh_graded_word (+) 0 d = if d = 0 then {\i. 0} else {}`,
  GEN_TAC THEN
  REWRITE_TAC[RH_GRADED_WORD_NUM; LT; EMPTY_GSPEC; NSUM_CLAUSES; LE_0] THEN
  ASM_SMT_TAC[]);;

let RH_GRADED_WORD_ZERO_DEG = prove
 (`!n. rh_graded_word (+) n 0 = {\i. 0}`,
  GEN_TAC THEN
  SIMP_TAC[RH_GRADED_WORD_NUM; EXTENSION; IN_ELIM_THM; IN_SING; NSUM_EQ_0_IFF;
    FINITE_NUMSEG_LT] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN MESON_TAC[NOT_LE]);;

let RH_GRADED_WORD_SPLIT_ZERO = prove
 (`!m e w. w IN rh_graded_word (+) (SUC m) e /\ w m = 0 <=>
           w IN rh_graded_word (+) m e`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[RH_GRADED_WORD_NUM; IN_ELIM_THM; RH_GRADED_NUMSEG_LT_SUC; NSUM_CLAUSES;
    FINITE_NUMSEG_LT; LT_REFL] THEN
  ASM_SMT_TAC[]);;

let RH_GRADED_WORD_SPLIT_POS = prove
 (`!m e w. w IN rh_graded_word (+) (SUC m) (SUC e) /\ ~(w m = 0) <=>
           ?v. v IN rh_graded_word (+) (SUC m) e /\
               w = (\i. if i = m then v i + 1 else v i)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[RH_GRADED_WORD_NUM; IN_ELIM_THM; RH_GRADED_NUMSEG_LT_SUC; NSUM_CLAUSES;
    FINITE_NUMSEG_LT; LT_REFL] THEN
  EQ_TAC THENL
   [STRIP_TAC THEN
    EXISTS_TAC `\i. if i = m then (w:num->num) i - 1 else w i` THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `nsum {i | i < m} (\i. if i = m then (w:num->num) i - 1
                                        else w i) =
                  nsum {i | i < m} w`
    (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[NSUM_EQ];
      ALL_TAC] THEN
    ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `v:num->num` (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (fun th -> SUBGOAL_THEN `(w:num->num) m = v m + 1 /\
                                (!i. ~(i = m) ==> w i = v i)`
                 STRIP_ASSUME_TAC THENL
                  [SIMP_TAC[th]; ALL_TAC]))) THEN
    ASM_SMT_TAC[NSUM_EQ]]);;

let RH_GRADED_WORD_CARD = prove
 (`!n d. CARD(rh_graded_word (+) n d) = binom((n + d) - 1,d)`,
  INDUCT_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_WORD_ZERO_LEN; CARD_SING; CARD_CLAUSES; binom; BINOM_LT];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[RH_GRADED_WORD_ZERO_DEG; CARD_SING; binom]; ALL_TAC] THEN
  ABBREV_TAC `psi = \v:num->num. \i. if i = n then v i + 1 else v i` THEN
  SUBGOAL_THEN
   `rh_graded_word (+) (SUC n) (SUC d) =
    rh_graded_word (+) n (SUC d) UNION
    IMAGE (psi:(num->num)->(num->num)) (rh_graded_word (+) (SUC n) d)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_IMAGE; RH_GRADED_WORD_SPLIT_POS;
     RH_GRADED_WORD_SPLIT_ZERO];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_UNION o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_GRADED_WORD_FINITE_NUM; FINITE_IMAGE; IN_IMAGE;
     RH_GRADED_WORD_SPLIT_ZERO];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[CARD_IMAGE_INJ; RH_GRADED_WORD_FINITE_NUM; binom; FUN_EQ_THM]);;

let RH_GRADED_WORD_CARD_POS = prove
 (`!n (d:num). 0 < n ==> 0 < CARD(rh_graded_word (+) n d)`,
  ASM_SMT_TAC[RH_GRADED_WORD_CARD; BINOM_EQ_0]);;

let RH_GRADED_HOCKEY = prove
 (`!m n. binom(SUC m + n,n) = nsum(0..n) (\j. binom(m + j,j))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[NSUM_SING_NUMSEG; binom]; ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_CLAUSES_NUMSEG; binom]);;

let RH_GRADED_BINOM_SUMS_STEP = prove
 (`!m q. &0 <= q /\ q < &1 /\
         ((\d. &(binom(m + d,d)) * q pow d) real_sums
          ((&1 / (&1 - q)) pow (SUC m))) (from 0)
         ==> ((\d. &(binom(SUC m + d,d)) * q pow d) real_sums
              ((&1 / (&1 - q)) pow (SUC(SUC m)))) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\i. (q:real) pow i`;
                 `\d. &(binom(m + d,d)) * (q:real) pow d`;
                 `&1 / (&1 - q)`; `(&1 / (&1 - q)) pow (SUC m)`]
    REAL_SERIES_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`0`; `q:real`] REAL_SUMS_GP) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[real_pow]];
      DISJ1_TAC THEN REWRITE_TAC[REAL_ABS_POW] THEN
      MATCH_MP_TAC REAL_SUMMABLE_GP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] REAL_SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `sum(0..n) (\i. &(binom(m + n - i,n - i)) * (q:real) pow n)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN ASM_SMT_TAC[REAL_POW_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUM; FINITE_NUMSEG; REAL_OF_NUM_EQ;
    RH_GRADED_HOCKEY] THEN
  ASM_SMT_TAC[NSUM_REFLECT]);;

let RH_GRADED_BINOM_SUMS = prove
 (`!m q. &0 <= q /\ q < &1
         ==> ((\d. &(binom(m + d,d)) * q pow d) real_sums
              ((&1 / (&1 - q)) pow (SUC m))) (from 0)`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; BINOM_REFL; REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_SUMS_GP];
    MATCH_MP_TAC RH_GRADED_BINOM_SUMS_STEP THEN ASM_SIMP_TAC[]]);;

let RH_GRADED_WORD_HAS_SUM_CARD = prove
 (`!n q. 0 < n /\ &0 <= q /\ q < &1
         ==> ((\d. &(CARD(rh_graded_word (+) n d)) * q pow d) real_sums
              ((&1 / (&1 - q)) pow n)) (from 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
    MATCH_MP (MESON[num_CASES; LT_REFL] `0 < n ==> ?m. n = SUC m`)) THEN
  ASM_SIMP_TAC[RH_GRADED_WORD_CARD; ARITH_RULE `(SUC m + d) - 1 = m + d`;
    RH_GRADED_BINOM_SUMS]);;

let RH_GRADED_WORD_CARD_WEIGHT_LE = prove
 (`!n q d. 0 < n /\ &0 <= q /\ q < &1
           ==> &(CARD(rh_graded_word (+) n d)) * q pow d <=
               (&1 / (&1 - q)) pow n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL RH_GRADED_WORD_HAS_SUM_CARD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP REAL_INFSUM_UNIQUE) THEN
  MP_TAC(ISPECL [`\d. &(CARD(rh_graded_word (+) n d)) * (q:real) pow d`;
                 `from 0`; `{d:num}`] REAL_PARTIAL_SUMS_LE_INFSUM_GEN) THEN
  REWRITE_TAC[SUM_SING; FINITE_SING; SING_SUBSET; IN_FROM; LE_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[REAL_LE_MUL; REAL_POW_LE;
    real_summable]);;

let RH_GRADED_WORD_SHARP_CARD_WEIGHT = prove
 (`!q b. &0 < q /\ q < &1 /\ &0 < b /\
         (!n d. 0 < n
                ==> &(CARD(rh_graded_word (+) n d)) * q pow d <= b pow n)
         ==> &1 / (&1 - q) <= b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 - &1 / b < q` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV2; REAL_INV_INV];
    ALL_TAC] THEN
  ABBREV_TAC `x = max (q / &2) ((q + (&1 - &1 / b)) / &2)` THEN
  SUBGOAL_THEN `&0 < x /\ x < q /\ &1 - &1 / b < x` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `b < &1 / (&1 - x)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV2; real_div; REAL_MUL_LID; REAL_INV_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. 0 < n ==> (&1 / (&1 - x)) pow n <= b pow n * (&1 / (&1 - x / q))`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_SERIES_LE THEN
    MAP_EVERY EXISTS_TAC
     [`\d. &(CARD(rh_graded_word (+) n d)) * (x:real) pow d`;
      `\d. (b:real) pow n * (x / q) pow d`; `from 0`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_GRADED_WORD_HAS_SUM_CARD];
      MATCH_MP_TAC REAL_SERIES_LMUL THEN
      MP_TAC(SPECL [`0`; `x / q:real`] REAL_SUMS_GP) THEN
      ASM_SMT_TAC[REAL_ABS_DIV; REAL_LT_LDIV_EQ];
      X_GEN_TAC `d:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(x:real) pow d = q pow d * (x / q) pow d` SUBST1_TAC THENL
       [REWRITE_TAC[GSYM REAL_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_DIV; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`(&1 / (&1 - x)) / b`; `&1 / (&1 - x / q)`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[LT_0; REAL_NOT_LE] THEN
  SUBGOAL_THEN `&1 <= ((&1 / (&1 - x)) / b) pow 1` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_1; REAL_LE_RDIV_EQ; REAL_MUL_LID; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&1 / (&1 - x / q) < ((&1 / (&1 - x)) / b) pow (SUC m)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN
    EXISTS_TAC `((&1 / (&1 - x)) / b) pow m` THEN ASM_REWRITE_TAC[real_pow] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_POW_LE];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_POW_DIV; REAL_LT_RDIV_EQ; REAL_POW_LT]);;

let RH_GRADED_WORD_WIRE_LE_IFF = prove
 (`!r b z. &0 <= r /\ b < &0
           ==> (r * log(&1 / (&1 - exp(b / r))) <= z <=>
                !n d. 0 < n
                      ==> (r * log(&(CARD(rh_graded_word (+) n d))) + b * &d) /
                          &n <= z)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `r = &0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_LID] THEN EQ_TAC THENL
     [REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `&0` THEN
      ASM_REWRITE_TAC[real_div] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `(b * d) * i <= &0 <=> &0 <= (--b * d) * i`] THEN
      ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_INV_EQ];
      DISCH_THEN(MP_TAC o SPECL [`1`; `0`]) THEN
      REWRITE_TAC[ARITH; REAL_MUL_RZERO; REAL_DIV_1]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Q = exp(b / r)` THEN
  SUBGOAL_THEN `&0 < Q /\ Q < &1` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_EXP_0; REAL_EXP_MONO_LT; REAL_LT_LDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `r * log(&1 / (&1 - Q)) <= z <=> &1 / (&1 - Q) <= exp(z / r)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_EXP_MONO_LE; EXP_LOG; REAL_LT_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n d. 0 < n
          ==> ((r * log(&(CARD(rh_graded_word (+) n d))) + b * &d) / &n <= z <=>
               &(CARD(rh_graded_word (+) n d)) * Q pow d <= exp(z / r) pow n)`
  (fun th -> SIMP_TAC[th]) THENL
   [REPEAT STRIP_TAC THEN
    ABBREV_TAC `c = CARD(rh_graded_word (+) n (d:num))` THEN
    SUBGOAL_THEN `&0 < &c` ASSUME_TAC THENL
     [EXPAND_TAC "c" THEN ASM_SIMP_TAC[REAL_OF_NUM_LT; RH_GRADED_WORD_CARD_POS];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT] THEN
    SUBGOAL_THEN `&c * Q pow d = exp(log(&c) + &d * (b / r))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[REAL_EXP_ADD; EXP_LOG; REAL_EXP_N];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `log(&c) + &d * (b / r) <= &n * (z / r) <=>
                  r * (log(&c) + &d * (b / r)) <= r * (&n * (z / r))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[REAL_LE_LMUL_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN `r * (log(&c) + &d * (b / r)) = r * log(&c) + b * &d /\
                  r * (&n * (z / r)) = z * &n`
    (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_TRANS; RH_GRADED_WORD_CARD_WEIGHT_LE; REAL_POW_LE2;
    RH_GRADED_WORD_SHARP_CARD_WEIGHT; REAL_EXP_POS_LT; REAL_LT_DIV]);;
