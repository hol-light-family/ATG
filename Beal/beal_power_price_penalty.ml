(* ========================================================================= *)
(* The penalty sequence of a power sensor (the weights of the marker         *)
(* variables), the inequality that lets the penalties absorb the powers of   *)
(* the signal, and the envelope G of the expected penalty over weak          *)
(* compositions.                                                             *)
(*                                                                           *)
(*   beal_pp_pen r b k            the penalty sequence                       *)
(*   BEAL_PP_PEN_ZERO, _PEN_MONO  it is 0 at k = 0 and, for &0 < b, monotone *)
(*                                in k                                       *)
(*   BEAL_PP_POW_LE               exp(--b * beal_pp_pen r b k) * z pow k <=  *)
(*                                exp(b * r / &2 * z pow 2)                  *)
(*   beal_pp_g r p                the envelope G                             *)
(*   BEAL_PP_G_CONTINUOUS_AT      G r is continuous at (&0,m), &0 < m        *)
(*   BEAL_PP_G_LIMIT              the value of G (m * exp(-- &2 * alpha)) at *)
(*                                (&0,m)                                     *)
(*   BEAL_PP_EXPECT_PEN_LE        the expectation of the penalty of a part   *)
(*                                over the weak compositions is at most      *)
(*                                G r (&1 / b,&d / &n / b)                   *)
(*   Lemmas: BEAL_PP_TANGENT, BEAL_PP_PEN_LE, and BEAL_PP_WC_EXPECT_AFFINE   *)
(*   (the expectation over the weak compositions commutes with affine        *)
(*   combinations).                                                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The logarithm of the two definitions is lib_rlog                        *)
(*   (Tensor/lib_real_log.ml: log(abs x), 0 at 0), which fixes their values  *)
(*   for all arguments; in particular beal_pp_pen r b 0 = &0 by the factor   *)
(*   k, and lib_rlog (&k) is 0 at k = 0. The statements keep lib_rlog where  *)
(*   the argument can be 0 (the number k, the x of BEAL_PP_TANGENT) and      *)
(*   write log for arguments that the hypotheses make positive.              *)
(* - Euler's constant is euler_mascheroni (Multivariate/gamma.ml).           *)
(* - G is beal_pp_g r (p:real#real); the continuity of G r at (&0,m) is      *)
(*   written out for the maximum metric of the product, in the form of the   *)
(*   hypothesis of the penalty bound BEAL_DEG_PENALTY_THEORY_BOUND           *)
(*   (Beal/beal_degree_penalty.ml), which Beal/beal_power_price_loss.ml      *)
(*   feeds with it.                                                          *)
(* - The expectation over the weak compositions of d into n parts is         *)
(*   beal_wc_expect n d of Beal/beal_lib_wc.ml; the part i of k is           *)
(*   beal_wc_val n k i, for i < n.                                           *)
(* Inputs: Beal/beal_lib_wc.ml (BEAL_WC_EXPECT_VAL,                          *)
(* BEAL_WC_EXPECT_MUL_LOG_LE: the two facts the last proof uses).            *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_lib_wc.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_pp_pen = new_definition
 `beal_pp_pen (r:real) (b:real) (k:num) =
    (&k * max (&0) (lib_rlog (&k) - lib_rlog (b * r) - &1)) / (&2 * b)`;;

let BEAL_PP_PEN_ZERO = prove
 (`!r b. beal_pp_pen r b 0 = &0`,
  REWRITE_TAC[beal_pp_pen; REAL_MUL_LZERO; real_div]);;

let BEAL_PP_PEN_MONO = prove
 (`!r b. &0 < b
         ==> !(k:num) (l:num).
                k <= l ==> beal_pp_pen r b k <= beal_pp_pen r b l`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_pp_pen; REAL_LE_DIV2_EQ;
    REAL_ARITH `&0 < b ==> &0 < &2 * b`] THEN
  ASM_CASES_TAC `k = 0` THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `a <= b ==> max (&0) (a - c - &1) <= max (&0) (b - c - &1)`) THEN
  ASM_SMT_TAC[LIB_RLOG_MONO_LE]);;

let BEAL_PP_TANGENT = prove
 (`!x y. &0 <= x /\ &0 < y ==> x * (log y - lib_rlog x + &1) <= y`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `x = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; GSYM LOG_DIV] THEN
  SUBGOAL_THEN `log(y / x) <= y / x - &1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X; LOG_MONO_LE_IMP; REAL_LT_DIV; LOG_EXP];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL; REAL_DIV_LMUL]);;

let BEAL_PP_POW_LE = prove
 (`!r b (k:num) z.
        &0 < r /\ &0 < b /\ &0 <= z
        ==> exp(--b * beal_pp_pen r b k) * z pow k <=
            exp(b * r / &2 * z pow 2)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k = 0` THENL
   [ASM_SMT_TAC[BEAL_PP_PEN_ZERO; REAL_EXP_0; real_pow;
     REAL_EXP_LE_X; REAL_LE_MUL; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_CASES_TAC `z = &0` THENL
   [ASM_REWRITE_TAC[REAL_POW_ZERO; REAL_MUL_RZERO; REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < z` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `z pow k = exp(&k * log z)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  MP_TAC(SPECL [`&k:real`; `(b * r) * z pow 2`] BEAL_PP_TANGENT) THEN
  ASM_SIMP_TAC[REAL_POS; REAL_LT_MUL; REAL_POW_LT; REAL_OF_NUM_LT; LT_NZ;
    LIB_RLOG_POS; LOG_MUL; LOG_POW] THEN
  SUBGOAL_THEN
   `&k * (log(&k) - log(b * r) - &1) <= beal_pp_pen r b k * (&2 * b)`
  MP_TAC THENL
   [ASM_SMT_TAC[beal_pp_pen; REAL_DIV_RMUL; LIB_RLOG_POS; REAL_LE_LMUL;
      REAL_LT_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL] THEN
  REAL_ARITH_TAC);;

(* The expectation envelope G *)
let beal_pp_g = new_definition
 `beal_pp_g (r:real) (p:real#real) =
    SND p / &2 * (lib_rlog (SND p + FST p) - lib_rlog r - euler_mascheroni) +
    r / &2`;;

let BEAL_PP_G_CONTINUOUS_AT = prove
 (`!r m. &0 < m
         ==> !e. &0 < e
                 ==> ?dl. &0 < dl /\
                          !x y. abs x < dl /\ abs(y - m) < dl
                                ==> abs(beal_pp_g r (x,y) -
                                        beal_pp_g r (&0,m)) < e`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_pp_g; REAL_ADD_RID;
    LIB_RLOG_POS] THEN
  MP_TAC(SPEC `m:real` REAL_CONTINUOUS_AT_LOG) THEN
  ASM_REWRITE_TAC[real_continuous_atreal] THEN
  DISCH_THEN(MP_TAC o SPEC `min (&1) (e / m)`) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_01; REAL_LT_DIV]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `bb = abs(log m - lib_rlog r - euler_mascheroni) + &1` THEN
  SUBGOAL_THEN `&0 < bb` ASSUME_TAC THENL
   [EXPAND_TAC "bb" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `min (d1 / &2) (min (m / &4) (e / bb))` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_DIV; REAL_HALF;
               REAL_ARITH `&0 < m ==> &0 < m / &4`] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y + x` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y + x:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_RDIV_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abs((y - m) * (log(y + x) - lib_rlog r - euler_mascheroni)) <= e`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_MUL2; REAL_DIV_RMUL];
    ALL_TAC] THEN
  UNDISCH_TAC `abs (log (y + x) - log m) * m < e` THEN
  SUBGOAL_THEN `abs (log (y + x) - log m) * m = abs((log(y + x) - log m) * m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let BEAL_PP_G_LIMIT = prove
 (`!m alpha.
        &0 < m
        ==> beal_pp_g (m * exp(-- &2 * alpha)) (&0,m) =
            m * (alpha - euler_mascheroni / &2 + exp(-- &2 * alpha) / &2)`,
  ASM_SMT_TAC[beal_pp_g; REAL_LT_MUL; REAL_EXP_POS_LT;
    LIB_RLOG_POS; LOG_MUL; LOG_EXP]);;

let BEAL_PP_PEN_LE = prove
 (`!r b (k:num).
        &0 < r /\ &0 < b
        ==> beal_pp_pen r b k <=
            (&k * lib_rlog (&k) - &k * (log (b * r) + &1) + b * r) /
            (&2 * b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_pp_pen; LIB_RLOG_POS;
    REAL_LE_DIV2_EQ; REAL_ARITH `&0 < b ==> &0 < &2 * b`; REAL_LT_MUL] THEN
  MP_TAC(SPECL [`&k:real`; `b * r:real`] BEAL_PP_TANGENT) THEN
  ASM_SMT_TAC[real_max; REAL_LT_MUL]);;

let BEAL_PP_WC_EXPECT_AFFINE = prove
 (`!(n:num) d a c e (ff:idx->real) gg.
        ~(n = 0)
        ==> beal_wc_expect n d (\k. (ff k - c * gg k + e) / a) =
            (beal_wc_expect n d ff - c * beal_wc_expect n d gg + e) / a`,
  REPEAT STRIP_TAC THEN SIMP_TAC[beal_wc_expect; real_div; SUM_RMUL; SUM_ADD;
    SUM_SUB; SUM_LMUL; SUM_CONST; BEAL_WC_FINITE] THEN
  SUBGOAL_THEN `~(&(CARD(beal_wc n d)) = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; CARD_EQ_0; BEAL_WC_FINITE; BEAL_WC_NONEMPTY];
    CONV_TAC REAL_FIELD]);;

let BEAL_PP_EXPECT_PEN_LE = prove
 (`!r b (n:num) (d:num) (i:num).
        &0 < r /\ &0 < b /\ i < n
        ==> beal_wc_expect n d (\k. beal_pp_pen r b (beal_wc_val n k i)) <=
            beal_pp_g r (&1 / b,&d / &n / b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `beal_wc_expect n d
     (\k. (&(beal_wc_val n k i) * log(&(beal_wc_val n k i)) -
           (log(b * r) + &1) * &(beal_wc_val n k i) + b * r) / (&2 * b))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WC_EXPECT_LE THEN ASM_SMT_TAC[BEAL_PP_PEN_LE;
     LIB_RLOG_NUM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PP_WC_EXPECT_AFFINE; BEAL_WC_EXPECT_VAL] THEN
  MP_TAC(SPEC_ALL BEAL_WC_EXPECT_MUL_LOG_LE) THEN
  ASM_REWRITE_TAC[beal_pp_g] THEN
  SUBGOAL_THEN `&0 <= &d / &n` ASSUME_TAC THENL
   [SIMP_TAC[REAL_LE_DIV; REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&d / &n / b + &1 / b = (&d / &n + &1) / b` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &d / &n + &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LIB_RLOG_POS; REAL_LT_DIV; LOG_DIV; LOG_MUL] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `&d / &n / b / &2 *
    ((log(&d / &n + &1) - log b) - log r - euler_mascheroni) + r / &2 =
    (&d / &n * (log(&d / &n + &1) + &1 - euler_mascheroni) -
     ((log b + log r) + &1) * &d / &n + b * r) / (&2 * b)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&0 < b ==> &0 < &2 * b`] THEN
  ASM_REAL_ARITH_TAC);;

type_invention_error := false;;
