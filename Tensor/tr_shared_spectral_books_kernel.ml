(* ========================================================================= *)
(* The two tails of the Wick kernel.  After setting the first variable to    *)
(* one and the second to the Laurent indeterminate, the contraction of two   *)
(* differentiated fields is a truncated expansion of a power of 1/(1 - T),   *)
(* at zero for the forward order and at infinity for the reversed order.     *)
(* Multiplying by (1 - T)^L takes L backward differences of the coefficient  *)
(* sequences; for a pole order at most L the two expansions then agree, and  *)
(* with one pole left their difference is the formal delta.  Hence, at a     *)
(* fixed coefficient and for a large mode cutoff, only the complete          *)
(* matchings survive.  Part of the shifted crossing proof.                   *)
(*                                                                           *)
(*   tr_shared_spectral_books_fermion_kernel_numerator i j                   *)
(*                     (-1)^i binom(i + j,i)                                 *)
(*   tr_shared_spectral_books_fermion_forward_kernel k s                     *)
(*                     the coefficient of T^s in (1 - T)^(-k) expanded at    *)
(*                     zero (zero for s < 0)                                 *)
(*   tr_shared_spectral_books_fermion_reverse_kernel k s                     *)
(*                     the expansion of the same function at infinity        *)
(*   tr_shared_spectral_books_fermion_kernel_difference f s                  *)
(*                     f s - f (s - 1)                                       *)
(*   tr_shared_spectral_books_fermion_pole_embed rev k p,                    *)
(*   tr_shared_spectral_books_fermion_pole_approx rev k c p                  *)
(*                     coefficientwise approximation of the pole of order k  *)
(*                     with numerator c, in the chart chosen by rev          *)
(*   tr_shared_spectral_books_fermion_word_weight mode l                     *)
(*                     the sum of 2 mode x + 1 over the word l               *)
(*   tr_shared_spectral_books_fermion_matching_pole_order mode l r m         *)
(*                     the total pole order of a matching                    *)
(*   tr_shared_spectral_books_laurent_invert p                               *)
(*                     p(1/T)                                                *)
(*                                                                           *)
(* Main results: the two expansions of the contraction                       *)
(* (TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_FORWARD,                    *)
(* _CONTRACTION_REVERSE); after L differences the two kernels agree for a    *)
(* pole order at most L and differ by 1 for the pole order L + 1             *)
(* (_KERNEL_PARTIAL_CANCELLATION, _KERNEL_FULL_DELTA); the clearing of a     *)
(* matching term (_MATCHING_EVENTUALLY_CLEAR_TERM); the coefficients of      *)
(* (1 - T)^l p (_CLEAR_POW_MULTIPLIER_APPLY).                                *)
(*                                                                           *)
(* Encoding.                                                                 *)
(*  - tr_shared_spectral_books_fermion_forward_kernel k s is defined by the  *)
(*    explicit binomial coefficient binom((s + k) - 1, s) for s >= 0 (zero   *)
(*    for s < 0), the coefficient of the power series (1 - X)^(-k); for      *)
(*    k = 0 this is the delta at 0.                                          *)
(*  - The polynomial witnesses of                                            *)
(*    tr_shared_spectral_books_fermion_pole_approx are Laurent polynomials   *)
(*    whose coefficients vanish at negative degrees.                         *)
(*  - Iterates of tr_shared_spectral_books_fermion_kernel_difference are     *)
(*    ITER L of it.                                                          *)
(*  - Auxiliary lemmas: the kernel difference identities                     *)
(*    (TR_SHARED_SPECTRAL_BOOKS_FERMION_DIFFERENCE_FORWARD_KERNEL,           *)
(*    _DIFFERENCE_REVERSE_KERNEL, _ITER_FORWARD_KERNEL,                      *)
(*    _ITER_REVERSE_KERNEL, _ITER_KERNEL_DIFFERENCE_SUM), _POLE_APPROX_MUL,  *)
(*    _POLE_APPROX_TRIM and _POLE_APPROX_COEFF, the pole order bookkeeping   *)
(*    (_POLE_ORDER_RESIDUAL, _POLE_ORDER_LE, _POLE_ORDER_EQ), the clearing   *)
(*    lemmas (_CLEAR_POW_MULTIPLIER_APPLY, _EVENTUALLY_CLEAR).               *)
(*                                                                           *)
(* Arithmetic: num and int. The file sets prioritize_int() in its preamble   *)
(* and annotates the types of its numeric variables anyway.                  *)
(* ========================================================================= *)
(* Pruned for this repository: 73 of the 75 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_shared_spectral_books_wick.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
prioritize_int();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Integral expansions of the contraction kernel.                            *)
(* ------------------------------------------------------------------------- *)

let tr_shared_spectral_books_fermion_kernel_numerator = new_definition
 `tr_shared_spectral_books_fermion_kernel_numerator (i:num) (j:num) =
        (--(&1):int) pow i * &(binom(i + j,i))`;;

let tr_shared_spectral_books_fermion_forward_kernel = new_definition
 `tr_shared_spectral_books_fermion_forward_kernel (k:num) (s:int) =
        if s < &0 then &0
        else &(binom((num_of_int s + k) - 1,num_of_int s)):int`;;

let tr_shared_spectral_books_fermion_reverse_kernel = new_definition
 `tr_shared_spectral_books_fermion_reverse_kernel (k:num) (s:int) =
        (--(&1):int) pow k *
        tr_shared_spectral_books_fermion_forward_kernel k (--s - &k)`;;

let tr_shared_spectral_books_fermion_kernel_difference = new_definition
 `tr_shared_spectral_books_fermion_kernel_difference (f:int->int) (s:int) =
        f s - f (s - &1)`;;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_SUCC_NAT = prove
 (`!(k:num) (n:num).
        tr_shared_spectral_books_fermion_forward_kernel (k + 1) (&n) =
        &(binom(k + n,k))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_forward_kernel; NUM_OF_INT_OF_NUM;
              INT_OF_NUM_LT; CONJUNCT1 LT; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[ARITH_RULE `(n + k + 1) - 1 = k + n`] THEN
  MP_TAC(SPECL [`k + n:num`; `k:num`] BINOM_SYM) THEN
  REWRITE_TAC[ARITH_RULE `(k + n) - k = n:num`; LE_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Coefficientwise approximation of poles.                                   *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_ZERO = prove
 (`!s:int. tr_shared_spectral_books_fermion_forward_kernel 0 s =
           if s = &0 then &1 else &0`,
  GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_forward_kernel] THEN
  ASM_CASES_TAC `s:int < &0` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?n. s:int = &n` (X_CHOOSE_THEN `n:num` SUBST1_TAC) THENL
   [EXISTS_TAC `num_of_int s` THEN ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[binom; BINOM_LT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NEG = prove
 (`!(k:num) (s:int). s < &0 ==> tr_shared_spectral_books_fermion_forward_kernel k s = &0`,
  SIMP_TAC[tr_shared_spectral_books_fermion_forward_kernel]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NUM = prove
 (`!(k:num) (n:num).
        tr_shared_spectral_books_fermion_forward_kernel k (&n) =
        &(binom((n + k) - 1,n))`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_forward_kernel; NUM_OF_INT_OF_NUM;
              INT_OF_NUM_LT; CONJUNCT1 LT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_INT_CASES_NONNEG = prove
 (`!s:int. ~(s < &0) ==> ?n. s = &n`,
  GEN_TAC THEN DISCH_TAC THEN EXISTS_TAC `num_of_int s` THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_DIFFERENCE_FORWARD_KERNEL = prove
 (`!k:num.
        tr_shared_spectral_books_fermion_kernel_difference
          (tr_shared_spectral_books_fermion_forward_kernel (k + 1)) =
        tr_shared_spectral_books_fermion_forward_kernel k`,
  GEN_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; tr_shared_spectral_books_fermion_kernel_difference] THEN
  X_GEN_TAC `s:int` THEN ASM_CASES_TAC `s:int < &0` THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NEG];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC o
    MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_INT_CASES_NONNEG) THEN
  STRUCT_CASES_TAC(SPEC `n:num` num_CASES) THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NEG;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NUM; binom];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `(x + &1) - &1:int = x`] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NUM; binom;
    INT_OF_NUM_ADD]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_DIFFERENCE_REVERSE_KERNEL = prove
 (`!k:num.
        tr_shared_spectral_books_fermion_kernel_difference
          (tr_shared_spectral_books_fermion_reverse_kernel (k + 1)) =
        tr_shared_spectral_books_fermion_reverse_kernel k`,
  GEN_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; tr_shared_spectral_books_fermion_kernel_difference;
              tr_shared_spectral_books_fermion_reverse_kernel] THEN
  X_GEN_TAC `s:int` THEN
  MP_TAC(AP_THM (SPEC `k:num` TR_SHARED_SPECTRAL_BOOKS_FERMION_DIFFERENCE_FORWARD_KERNEL)
    `--s - &k:int`) THEN
  ASM_SMT_TAC[tr_shared_spectral_books_fermion_kernel_difference; INT_POW_ADD]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_REVERSE_KERNEL_ZERO = prove
 (`tr_shared_spectral_books_fermion_forward_kernel 0 =
   tr_shared_spectral_books_fermion_reverse_kernel 0`,
  REWRITE_TAC[FUN_EQ_THM; tr_shared_spectral_books_fermion_reverse_kernel;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_ZERO] THEN
  REWRITE_TAC[INT_POW; INT_MUL_LID; INT_SUB_RZERO; INT_NEG_EQ_0]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ITER_FORWARD_KERNEL = prove
 (`!n k:num.
        ITER n tr_shared_spectral_books_fermion_kernel_difference
          (tr_shared_spectral_books_fermion_forward_kernel (k + n)) =
        tr_shared_spectral_books_fermion_forward_kernel k`,
  INDUCT_TAC THEN REWRITE_TAC[ITER; ADD_CLAUSES] THEN
  GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k + 1`) THEN
  REWRITE_TAC[ARITH_RULE `(k + 1) + n = SUC(k + n)`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_DIFFERENCE_FORWARD_KERNEL]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ITER_REVERSE_KERNEL = prove
 (`!n k:num.
        ITER n tr_shared_spectral_books_fermion_kernel_difference
          (tr_shared_spectral_books_fermion_reverse_kernel (k + n)) =
        tr_shared_spectral_books_fermion_reverse_kernel k`,
  INDUCT_TAC THEN REWRITE_TAC[ITER; ADD_CLAUSES] THEN
  GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k + 1`) THEN
  REWRITE_TAC[ARITH_RULE `(k + 1) + n = SUC(k + n)`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_DIFFERENCE_REVERSE_KERNEL]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_KERNEL_PARTIAL_CANCELLATION = prove
 (`!(L:num) (k:num).
        k <= L
        ==> ITER L tr_shared_spectral_books_fermion_kernel_difference
              (tr_shared_spectral_books_fermion_forward_kernel k) =
            ITER L tr_shared_spectral_books_fermion_kernel_difference
              (tr_shared_spectral_books_fermion_reverse_kernel k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LE_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` SUBST1_TAC) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[GSYM ITER_ADD] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ITER_FORWARD_KERNEL;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_ITER_REVERSE_KERNEL;
      TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_REVERSE_KERNEL_ZERO]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_KERNEL_FULL_DELTA = prove
 (`!(L:num) (s:int).
        ITER L tr_shared_spectral_books_fermion_kernel_difference
          (tr_shared_spectral_books_fermion_forward_kernel (L + 1)) s -
        ITER L tr_shared_spectral_books_fermion_kernel_difference
          (tr_shared_spectral_books_fermion_reverse_kernel (L + 1)) s = &1`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ITER_FORWARD_KERNEL;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_ITER_REVERSE_KERNEL] THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_reverse_kernel; INT_POW_1] THEN
  ASM_CASES_TAC `s:int < &0` THENL
   [ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NEG] THEN
    SUBGOAL_THEN `--s - &1:int = &(num_of_int(--s - &1))` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC;
      REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NUM] THEN
      REWRITE_TAC[ARITH_RULE `(n + 1) - 1 = n`; BINOM_REFL] THEN INT_ARITH_TAC];
    FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC o
      MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_INT_CASES_NONNEG) THEN
    SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NEG;
             INT_ARITH `--(&n) - &1:int < &0`] THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NUM] THEN
    REWRITE_TAC[ARITH_RULE `(n + 1) - 1 = n`; BINOM_REFL] THEN INT_ARITH_TAC]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_SPLIT_SUC = prove
 (`!(f:num->int) q. isum(0..SUC q) f = f 0 + isum(0..q) (\j. f(SUC j))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV
   [MATCH_MP ISUM_CLAUSES_LEFT (ARITH_RULE `0 <= SUC q`)] THEN
  REWRITE_TAC[ARITH_RULE `0 + 1 = (1:num)`] THEN AP_TERM_TAC THEN
  SUBST1_TAC(ARITH_RULE `(1:num) = 0 + 1`) THEN
  SUBST1_TAC(ARITH_RULE `SUC q = q + 1`) THEN
  REWRITE_TAC[ISUM_OFFSET; ADD1]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MULTIPLIER_0 = prove
 (`!l:num. tr_shared_spectral_books_fermion_multiplier l 0 = &1`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_multiplier; binom; INT_POW; INT_MUL_LID]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MULTIPLIER_SUC_SUC = prove
 (`!(l:num) (b:num).
        tr_shared_spectral_books_fermion_multiplier (SUC l) (SUC b) =
        tr_shared_spectral_books_fermion_multiplier l (SUC b) -
        tr_shared_spectral_books_fermion_multiplier l b`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_multiplier; binom; INT_POW;
              GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ITER_KERNEL_DIFFERENCE_SUM = prove
 (`!(f:int->int) (L:num) (s:int).
        ITER L tr_shared_spectral_books_fermion_kernel_difference f s =
        isum (0..L)
          (\a. tr_shared_spectral_books_fermion_multiplier L a * f (s - &a))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[ITER; NUMSEG_SING; ISUM_SING; TR_SHARED_SPECTRAL_BOOKS_FERMION_MULTIPLIER_0];
    ALL_TAC] THEN
  X_GEN_TAC `s:int` THEN
  ASM_REWRITE_TAC[ITER; tr_shared_spectral_books_fermion_kernel_difference] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_SPLIT_SUC;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_MULTIPLIER_SUC_SUC;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_MULTIPLIER_0] THEN
  SUBGOAL_THEN
   `isum (0..L) (\a. tr_shared_spectral_books_fermion_multiplier L a * f (s - &a)) =
    &1 * f (s - &0) +
    isum (0..L) (\b. tr_shared_spectral_books_fermion_multiplier L (SUC b) *
                     f (s - &(SUC b)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_SPLIT_SUC; ISUM_CLAUSES_NUMSEG;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_MULTIPLIER_EQ_0;
     TR_SHARED_SPECTRAL_BOOKS_FERMION_MULTIPLIER_0];
    ALL_TAC] THEN
  REWRITE_TAC[INT_SUB_RDISTRIB; ISUM_SUB_NUMSEG] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `s - (&b + &1):int = (s - &1) - &b`] THEN
  REWRITE_TAC[INT_ARITH `(a + b) - c:int = a + (b - c)`]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_STEP = prove
 (`!(l:num) (u:int).
        tr_shared_spectral_books_fermion_forward_kernel (l + 1) u =
        tr_shared_spectral_books_fermion_forward_kernel (l + 1) (u - &1) +
        tr_shared_spectral_books_fermion_forward_kernel l u`,
  REPEAT GEN_TAC THEN
  MP_TAC(AP_THM (SPEC `l:num` TR_SHARED_SPECTRAL_BOOKS_FERMION_DIFFERENCE_FORWARD_KERNEL)
    `u:int`) THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_kernel_difference] THEN INT_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_AT_0 = prove
 (`!k:num. tr_shared_spectral_books_fermion_forward_kernel k (&0) = &1`,
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NUM; binom]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_CONV = prove
 (`!(k:num) (l:num) (n:num).
        isum(0..n) (\t. tr_shared_spectral_books_fermion_forward_kernel k (&t) *
                        tr_shared_spectral_books_fermion_forward_kernel l (&n - &t)) =
        tr_shared_spectral_books_fermion_forward_kernel (k + l) (&n)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_ZERO; ADD_CLAUSES;
                INT_SUB_0; INT_OF_NUM_EQ] THEN
    TRANS_TAC EQ_TRANS
     `isum(0..n) (\t. if t = n then tr_shared_spectral_books_fermion_forward_kernel k (&n)
                      else &0)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ISUM_EQ];
      REWRITE_TAC[ISUM_DELTA; IN_NUMSEG; LE_0; LE_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[ADD1; ARITH_RULE `k + l + 1 = (k + l) + 1`] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[NUMSEG_SING; ISUM_SING; INT_SUB_REFL;
                TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_AT_0; INT_MUL_LID];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_STEP] THEN
  REWRITE_TAC[INT_ADD_LDISTRIB; ISUM_ADD_NUMSEG] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[SPEC `SUC n` (ASSUME
   `!n. isum(0..n) (\t. tr_shared_spectral_books_fermion_forward_kernel k (&t) *
                        tr_shared_spectral_books_fermion_forward_kernel l (&n - &t)) =
        tr_shared_spectral_books_fermion_forward_kernel (k + l) (&n)`)]) THEN
  REWRITE_TAC[INT_EQ_ADD_RCANCEL] THEN
  REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NEG;
           INT_ARITH `(&(SUC n) - &(SUC n)) - &1:int < &0`; INT_MUL_RZERO; INT_ADD_RID] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_SUC; INT_ARITH `((&n + &1) - &t) - &1:int = &n - &t`;
              INT_ARITH `(&n + &1) - &1:int = &n`] THEN
  FIRST_X_ASSUM ACCEPT_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_BINOM_PRODUCT = prove
 (`!i j t. binom(j + t + i,i) * binom(j + t,j) =
           binom(i + j,i) * binom(i + j + t,i + j)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`j + t:num`; `i:num`] BINOM_FACT) THEN
  MP_TAC(SPECL [`t:num`; `j:num`] BINOM_FACT) THEN
  MP_TAC(SPECL [`j:num`; `i:num`] BINOM_FACT) THEN
  MP_TAC(SPECL [`t:num`; `i + j:num`] BINOM_FACT) THEN
  SUBST1_TAC(ARITH_RULE `(j + t) + i = i + j + t:num`) THEN
  SUBST1_TAC(ARITH_RULE `t + i + j = i + j + t:num`) THEN
  SUBST1_TAC(ARITH_RULE `t + j = j + t:num`) THEN
  SUBST1_TAC(ARITH_RULE `j + i = i + j:num`) THEN
  SUBST1_TAC(ARITH_RULE `j + t + i = i + j + t:num`) THEN
  MP_TAC(SPEC `i:num` FACT_NZ) THEN MP_TAC(SPEC `j:num` FACT_NZ) THEN
  MP_TAC(SPEC `t:num` FACT_NZ) THEN
  CONV_TAC NUM_RING);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_DIFFERENTIATED_KERNEL = prove
 (`!(r:num) (i:num) (j:num).
        tr_shared_spectral_books_fermion_negative_choose r i * &(binom(r,j)) =
        tr_shared_spectral_books_fermion_kernel_numerator i j *
        tr_shared_spectral_books_fermion_forward_kernel (i + j + 1) (&r - &j)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `r:num < j` THENL
   [ASM_SMT_TAC[BINOM_LT; TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NEG];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_LT; LE_EXISTS]) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` SUBST1_TAC) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ARITH `(&j + &t) - &j:int = &t`] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_SUCC_NAT;
    tr_shared_spectral_books_fermion_negative_choose;
    tr_shared_spectral_books_fermion_kernel_numerator; INT_MUL_ASSOC;
    INT_OF_NUM_MUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_BINOM_PRODUCT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_KERNEL_NUMERATOR_SWAP = prove
 (`!(i:num) (j:num).
        --(tr_shared_spectral_books_fermion_kernel_numerator j i) =
        (--(&1):int) pow (i + j + 1) * tr_shared_spectral_books_fermion_kernel_numerator i j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_kernel_numerator] THEN
  SUBGOAL_THEN `binom(j + i,j) = binom(i + j,i)` SUBST1_TAC THENL
   [ASM_SMT_TAC[BINOM_SYM];
    ALL_TAC] THEN
  MP_TAC(SPEC `i:num` (INT_ARITH `!i:num. ((--(&1):int) * --(&1)) pow i = &1 pow i`)) THEN
  REWRITE_TAC[INT_POW_MUL; INT_POW_ONE; INT_POW_ADD; INT_POW_1] THEN
  CONV_TAC INT_RING);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MUL_LID = prove
 (`!p:int->int.
        p IN ring_carrier tr_shared_spectral_books_laurent_ring
        ==> ring_mul tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_laurent_mono (&1) (&0)) p = p`,
  SIMP_TAC[GSYM TR_SHARED_SPECTRAL_BOOKS_LAURENT_ONE; RING_MUL_LID]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL_APPLY = prove
 (`!(c:int) (d:int) (q:int->int).
        ring_mul tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_laurent_mono c d) q =
        \n. c * q (n - d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; FUN_EQ_THM] THEN
  X_GEN_TAC `n:int` THEN
  TRANS_TAC EQ_TRANS
   `isum {d:int} (\k. tr_shared_spectral_books_laurent_mono c d k * q (n - k))` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ISUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING; tr_shared_spectral_books_laurent_mono] THEN
    CONJ_TAC THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[INT_MUL_LZERO];
    REWRITE_TAC[ISUM_SING; tr_shared_spectral_books_laurent_mono]]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_SUB_APPLY = prove
 (`!(p:int->int) (q:int->int).
        ring_sub tr_shared_spectral_books_laurent_ring p q = \n. p n - q n`,
  REWRITE_TAC[ring_sub; TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; INT_SUB]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_CLEAR = prove
 (`!l:num. tr_shared_spectral_books_laurent_clear l IN
           ring_carrier tr_shared_spectral_books_laurent_ring`,
  SIMP_TAC[tr_shared_spectral_books_laurent_clear; RING_POW; RING_SUB; RING_1;
           TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_CLEAR_SUC_APPLY = prove
 (`!(l:num) (q:int->int).
        q IN ring_carrier tr_shared_spectral_books_laurent_ring
        ==> ring_mul tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_laurent_clear (SUC l)) q =
            \n. ring_mul tr_shared_spectral_books_laurent_ring
                  (tr_shared_spectral_books_laurent_clear l) q n -
                ring_mul tr_shared_spectral_books_laurent_ring
                  (tr_shared_spectral_books_laurent_clear l) q (n - &1)`,
  ASM_SMT_TAC[tr_shared_spectral_books_laurent_clear; ring_pow; RING_MUL_ASSOC;
    TR_SHARED_SPECTRAL_BOOKS_LAURENT_CLEAR; RING_1; TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO;
    RING_SUB_RDISTRIB; RING_MUL; RING_MUL_LID; TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL_APPLY;
    TR_SHARED_SPECTRAL_BOOKS_LAURENT_SUB_APPLY]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CLEAR_POW_MULTIPLIER_APPLY = prove
 (`!(p:int->int) (l:num) (s:int).
        p IN ring_carrier tr_shared_spectral_books_laurent_ring
        ==> ring_mul tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_laurent_clear l) p s =
            isum (0..l)
              (\a. tr_shared_spectral_books_fermion_multiplier l a * p (s - &a))`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!l. ring_mul tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_laurent_clear l) p =
        ITER l tr_shared_spectral_books_fermion_kernel_difference p`
   (fun th -> REWRITE_TAC[th; TR_SHARED_SPECTRAL_BOOKS_FERMION_ITER_KERNEL_DIFFERENCE_SUM]) THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[ITER; tr_shared_spectral_books_laurent_clear; ring_pow; RING_MUL_LID];
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_CLEAR_SUC_APPLY; ITER] THEN
    REWRITE_TAC[FUN_EQ_THM; tr_shared_spectral_books_fermion_kernel_difference]]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MUL_NEG = prove
 (`!(p:int->int) (q:int->int) (s:int).
        (!t. t < &0 ==> p t = &0) /\ (!t. t < &0 ==> q t = &0) /\ s < &0
        ==> ring_mul tr_shared_spectral_books_laurent_ring p q s = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `t:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `t:int < &0` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(q:int->int)(s - t) = &0` (fun th -> REWRITE_TAC[th; INT_MUL_RZERO]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_INT_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MUL_NUM = prove
 (`!(p:int->int) (q:int->int) (n:num).
        (!t. t < &0 ==> p t = &0) /\ (!t. t < &0 ==> q t = &0)
        ==> ring_mul tr_shared_spectral_books_laurent_ring p q (&n) =
            isum(0..n) (\t. p(&t) * q(&n - &t))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING] THEN
  MP_TAC(ISPECL [`p:int->int`; `q:int->int`; `&n:int`;
                 `{k:int | ~((p:int->int) k = &0)} UNION IMAGE (&) (0..n)`]
    TR_SHARED_SPECTRAL_BOOKS_LAURENT_CONV_SUPERSET) THEN
  REWRITE_TAC[SUBSET_UNION] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `isum (IMAGE (&) (0..n)) (\k:int. (p:int->int) k * q(&n - k))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_SUPERSET; TR_SHARED_SPECTRAL_BOOKS_FERMION_INT_CASES_NONNEG;
     IN_IMAGE; IN_NUMSEG];
    SIMP_TAC[ISUM_IMAGE; INT_OF_NUM_EQ; o_DEF]]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_SIGN = prove
 (`!n:num.
        ring_pow tr_shared_spectral_books_laurent_ring
          (ring_neg tr_shared_spectral_books_laurent_ring
             (ring_1 tr_shared_spectral_books_laurent_ring)) n =
        tr_shared_spectral_books_laurent_mono ((--(&1):int) pow n) (&0)`,
  SUBGOAL_THEN
   `ring_neg tr_shared_spectral_books_laurent_ring
      (ring_1 tr_shared_spectral_books_laurent_ring) =
    tr_shared_spectral_books_laurent_mono (--(&1)) (&0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; tr_shared_spectral_books_laurent_mono;
     FUN_EQ_THM];
    ALL_TAC] THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[ring_pow; INT_POW; TR_SHARED_SPECTRAL_BOOKS_LAURENT_ONE;
                  TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL; INT_ADD_LID]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_INTEGER_SIGN = prove
 (`!n:num.
        ring_pow integer_ring (ring_neg integer_ring (ring_1 integer_ring)) n =
        (--(&1):int) pow n`,
  REWRITE_TAC[INTEGER_RING_POW; INTEGER_RING]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_MUL_APPLY_RIGHT = prove
 (`!(p:int->int) (q:int->int) (u:int).
        p IN ring_carrier tr_shared_spectral_books_laurent_ring /\
        q IN ring_carrier tr_shared_spectral_books_laurent_ring
        ==> ring_mul tr_shared_spectral_books_laurent_ring p q u =
            isum {t:int | ~(q t = &0)} (\t. q t * p (u - t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_shared_spectral_books_laurent_ring`; `p:int->int`; `q:int->int`]
    RING_MUL_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_TERM_FORWARD = prove
 (`!(r:num) (i:num) (j:num).
        ring_mul tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_annihilation_coeff (F,i) r)
          (tr_shared_spectral_books_fermion_creation_coeff (T,j) r) =
        tr_shared_spectral_books_laurent_mono
          (tr_shared_spectral_books_fermion_kernel_numerator i j *
           tr_shared_spectral_books_fermion_forward_kernel (i + j + 1) (&r - &j))
          (&r - &j)`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_annihilation_coeff;
              tr_shared_spectral_books_fermion_creation_coeff;
              tr_shared_spectral_books_fermion_field_exponent;
                TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL; INT_ADD_LID;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_DIFFERENTIATED_KERNEL]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_TERM_REVERSE = prove
 (`!(r:num) (i:num) (j:num).
        ring_mul tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_annihilation_coeff (T,j) r)
          (tr_shared_spectral_books_fermion_creation_coeff (F,i) r) =
        tr_shared_spectral_books_laurent_mono
          (tr_shared_spectral_books_fermion_kernel_numerator j i *
           tr_shared_spectral_books_fermion_forward_kernel (j + i + 1) (&r - &i))
          (--(&r) - &1 - &j)`,
  REWRITE_TAC[tr_shared_spectral_books_fermion_annihilation_coeff;
              tr_shared_spectral_books_fermion_creation_coeff;
              tr_shared_spectral_books_fermion_field_exponent;
                TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL; INT_ADD_RID;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_DIFFERENTIATED_KERNEL]);;


let TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_CARRIER = prove
 (`!(l:(bool#num)list) (x:num->bool) (y:num->bool).
        tr_shared_spectral_books_fermion_mixed_normal l x y IN
        ring_carrier tr_shared_spectral_books_laurent_ring`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_mixed_normal] THEN
  REPEAT GEN_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[RING_0; RING_1];
    ASM_SIMP_TAC[RING_ADD; RING_SUM; RING_MUL; TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_LT_DELTA = prove
 (`!(nn:num) (a:num) (g:num->int).
        isum {r:num | r < nn} (\r. if r = a then g r else &0) =
        if a < nn then g a else &0`,
  REPEAT GEN_TAC THEN
  TRANS_TAC EQ_TRANS `isum {r:num | r < nn} (\r. if r = a then (g:num->int) a else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_LT_DELTA_SYM = prove
 (`!(nn:num) (a:num) (g:num->int).
        isum {r:num | r < nn} (\r. if a = r then g r else &0) =
        if a < nn then g a else &0`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ABS_CONV o RATOR_CONV o LAND_CONV) [EQ_SYM_EQ] THEN
  MATCH_ACCEPT_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_LT_DELTA);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_APPROX_CARRIER = prove
 (`!(k:num) (c:int) (n:num).
        ring_sum tr_shared_spectral_books_laurent_ring {t:num | t < n}
          (\t. tr_shared_spectral_books_laurent_mono
                 (c * tr_shared_spectral_books_fermion_forward_kernel k (&t)) (&t)) IN
        ring_carrier tr_shared_spectral_books_laurent_ring`,
  REWRITE_TAC[RING_SUM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_APPROX_APPLY = prove
 (`!(k:num) (c:int) (n:num) (u:int).
        ring_sum tr_shared_spectral_books_laurent_ring {t:num | t < n}
          (\t. tr_shared_spectral_books_laurent_mono
                 (c * tr_shared_spectral_books_fermion_forward_kernel k (&t)) (&t)) u =
        isum {t:num | t < n}
          (\t. if u = &t
               then c * tr_shared_spectral_books_fermion_forward_kernel k (&t)
               else &0)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING_SUM; FINITE_NUMSEG_LT;
           TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO] THEN
  REWRITE_TAC[tr_shared_spectral_books_laurent_mono]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_APPROX_NEG = prove
 (`!(k:num) (c:int) (n:num) (u:int).
        u < &0
        ==> ring_sum tr_shared_spectral_books_laurent_ring {t:num | t < n}
              (\t. tr_shared_spectral_books_laurent_mono
                     (c * tr_shared_spectral_books_fermion_forward_kernel k (&t)) (&t)) u =
            &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_APPROX_APPLY] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN X_GEN_TAC `t:num` THEN DISCH_TAC THEN BETA_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `u:int < &0` THEN ASM_REWRITE_TAC[INT_ARITH `~(&t:int < &0)`]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_APPROX_NUM = prove
 (`!(k:num) (c:int) (n:num) (m:num).
        ring_sum tr_shared_spectral_books_laurent_ring {t:num | t < n}
          (\t. tr_shared_spectral_books_laurent_mono
                 (c * tr_shared_spectral_books_fermion_forward_kernel k (&t)) (&t)) (&m) =
        if m < n then c * tr_shared_spectral_books_fermion_forward_kernel k (&m) else &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_APPROX_APPLY] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_LT_DELTA_SYM]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_FORWARD = prove
 (`!(nn:num) (i:num) (j:num).
        tr_shared_spectral_books_fermion_contraction_polynomial nn (F,i) (T,j) =
        ring_sum tr_shared_spectral_books_laurent_ring {t:num | t < nn - j}
          (\t. tr_shared_spectral_books_laurent_mono
                 (tr_shared_spectral_books_fermion_kernel_numerator i j *
                  tr_shared_spectral_books_fermion_forward_kernel (i + j + 1) (&t))
                 (&t))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_contraction_polynomial;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_TERM_FORWARD] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING_SUM; FINITE_NUMSEG_LT;
           TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `u:int` THEN
  REWRITE_TAC[tr_shared_spectral_books_laurent_mono] THEN
  ASM_CASES_TAC `u:int < &0` THENL
   [ASM_SMT_TAC[ISUM_EQ_0; TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NEG];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC o
    MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_INT_CASES_NONNEG) THEN
  REWRITE_TAC[INT_ARITH `&m:int = &r - &j <=> &m + &j = &r`; INT_OF_NUM_ADD;
              INT_OF_NUM_EQ] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_LT_DELTA_SYM] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; INT_ARITH `(&m + &j) - &j:int = &m`] THEN
  REWRITE_TAC[ARITH_RULE `m + j < nn <=> m < nn - j:num`]);;

let tr_shared_spectral_books_laurent_invert = new_definition
 `tr_shared_spectral_books_laurent_invert (p:int->int) = \n:int. p(--n)`;;

let tr_shared_spectral_books_fermion_pole_embed = new_definition
 `tr_shared_spectral_books_fermion_pole_embed (rev:bool) (k:num) (p:int->int) =
        if rev
        then ring_mul tr_shared_spectral_books_laurent_ring
               (tr_shared_spectral_books_laurent_mono ((--(&1):int) pow k) (&0))
               (ring_mul tr_shared_spectral_books_laurent_ring
                  (tr_shared_spectral_books_laurent_mono (&1) (--(&k)))
                  (tr_shared_spectral_books_laurent_invert p))
        else p`;;

let tr_shared_spectral_books_fermion_pole_approx = new_definition
 `tr_shared_spectral_books_fermion_pole_approx
     (rev:bool) (k:num) (c:int) (p:num->int->int) <=>
  ?pp:num->int->int.
     (!nn. pp nn IN ring_carrier tr_shared_spectral_books_laurent_ring /\
           !s. s < &0 ==> pp nn s = &0) /\
     (!nn. p nn = tr_shared_spectral_books_fermion_pole_embed rev k (pp nn)) /\
     (!n. ?n0. !nn. n0 <= nn
                    ==> pp nn (&n) =
                        c * tr_shared_spectral_books_fermion_forward_kernel k (&n))`;;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_INVERT_SUPPORT = prove
 (`!p:int->int.
        {n:int | ~(tr_shared_spectral_books_laurent_invert p n = &0)} =
        IMAGE (--) {n | ~(p n = &0)}`,
  GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_laurent_invert] THEN
  REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[INT_NEG_NEG]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_INVERT = prove
 (`!p:int->int.
        p IN ring_carrier tr_shared_spectral_books_laurent_ring
        ==> tr_shared_spectral_books_laurent_invert p IN
            ring_carrier tr_shared_spectral_books_laurent_ring`,
  GEN_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; IN_ELIM_THM] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_INVERT_SUPPORT] THEN
  SIMP_TAC[FINITE_IMAGE]);;

let TR_SHARED_SPECTRAL_BOOKS_LAURENT_INVERT_MUL = prove
 (`!(p:int->int) (q:int->int).
        tr_shared_spectral_books_laurent_invert
          (ring_mul tr_shared_spectral_books_laurent_ring p q) =
        ring_mul tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_laurent_invert p)
          (tr_shared_spectral_books_laurent_invert q)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; FUN_EQ_THM;
              TR_SHARED_SPECTRAL_BOOKS_LAURENT_INVERT_SUPPORT] THEN
  REWRITE_TAC[tr_shared_spectral_books_laurent_invert] THEN ASM_SMT_TAC[ISUM_IMAGE; o_DEF;
    ISUM_EQ]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_EMBED_MUL = prove
 (`!(rev:bool) (k:num) (l:num) (p:int->int) (q:int->int).
        p IN ring_carrier tr_shared_spectral_books_laurent_ring /\
        q IN ring_carrier tr_shared_spectral_books_laurent_ring
        ==> tr_shared_spectral_books_fermion_pole_embed rev (k + l)
              (ring_mul tr_shared_spectral_books_laurent_ring p q) =
            ring_mul tr_shared_spectral_books_laurent_ring
              (tr_shared_spectral_books_fermion_pole_embed rev k p)
              (tr_shared_spectral_books_fermion_pole_embed rev l q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_pole_embed] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_INVERT_MUL] THEN
  SUBGOAL_THEN
   `tr_shared_spectral_books_laurent_mono ((--(&1):int) pow (k + l)) (&0) =
    ring_mul tr_shared_spectral_books_laurent_ring
      (tr_shared_spectral_books_laurent_mono ((--(&1):int) pow k) (&0))
      (tr_shared_spectral_books_laurent_mono ((--(&1):int) pow l) (&0)) /\
    tr_shared_spectral_books_laurent_mono (&1) (--(&(k + l))) =
    ring_mul tr_shared_spectral_books_laurent_ring
      (tr_shared_spectral_books_laurent_mono (&1) (--(&k)))
      (tr_shared_spectral_books_laurent_mono (&1) (--(&l)))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL; INT_POW_ADD];
    ALL_TAC] THEN
  W(fun (asl,w) -> MATCH_MP_TAC(INST
    [`tr_shared_spectral_books_laurent_ring`,`rg:(int->int)ring`]
    (RING_RULE(subst [`rg:(int->int)ring`,`tr_shared_spectral_books_laurent_ring`] w)))) THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO; TR_SHARED_SPECTRAL_BOOKS_LAURENT_INVERT]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_CONSTANT = prove
 (`!(rev:bool) (c:int).
        tr_shared_spectral_books_fermion_pole_approx rev 0 c
          (\nn. tr_shared_spectral_books_laurent_mono c (&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_pole_approx] THEN
  EXISTS_TAC `\nn:num. tr_shared_spectral_books_laurent_mono c (&0)` THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_ZERO] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[tr_shared_spectral_books_laurent_mono];
    REWRITE_TAC[tr_shared_spectral_books_fermion_pole_embed] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `tr_shared_spectral_books_laurent_invert
        (tr_shared_spectral_books_laurent_mono c (&0)) =
      tr_shared_spectral_books_laurent_mono c (&0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[tr_shared_spectral_books_laurent_invert;
                  tr_shared_spectral_books_laurent_mono; INT_NEG_EQ_0];
      ALL_TAC] THEN
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_MUL_LID;
      TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO];
    GEN_TAC THEN EXISTS_TAC `0` THEN
    ASM_SMT_TAC[tr_shared_spectral_books_laurent_mono]]);;

(* ------------------------------------------------------------------------- *)
(* Pole orders of partial Wick contractions.                                 *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_MUL = prove
 (`!(rev:bool) (k:num) (l:num) (c:int) (d:int) (p:num->int->int) (q:num->int->int).
        tr_shared_spectral_books_fermion_pole_approx rev k c p /\
        tr_shared_spectral_books_fermion_pole_approx rev l d q
        ==> tr_shared_spectral_books_fermion_pole_approx rev (k + l) (c * d)
              (\nn. ring_mul tr_shared_spectral_books_laurent_ring (p nn) (q nn))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_pole_approx] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `pp:num->int->int` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `qq:num->int->int` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\nn:num. ring_mul tr_shared_spectral_books_laurent_ring (pp nn) (qq nn)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL; TR_SHARED_SPECTRAL_BOOKS_LAURENT_MUL_NEG];
    X_GEN_TAC `nn:num` THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_EMBED_MUL];
    X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL
     [`\(t:num) (nn:num).
         (pp:num->int->int) nn (&t) =
         c * tr_shared_spectral_books_fermion_forward_kernel k (&t) /\
         (qq:num->int->int) nn (&t) =
         d * tr_shared_spectral_books_fermion_forward_kernel l (&t)`;
      `0..n`] FINITE_EVENTUALLY_FORALL) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN ANTS_TAC THENL
     [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
      ASM_MESON_TAC[LE_CASES; LE_TRANS];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN EXISTS_TAC `n0:num` THEN
    X_GEN_TAC `nn:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `nn:num`) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_MUL_NUM] THEN
    TRANS_TAC EQ_TRANS
     `isum(0..n) (\t. (c * d) *
        (tr_shared_spectral_books_fermion_forward_kernel k (&t) *
         tr_shared_spectral_books_fermion_forward_kernel l (&n - &t)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[ISUM_EQ; IN_NUMSEG; INT_OF_NUM_SUB];
      REWRITE_TAC[ISUM_LMUL; TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_CONV]]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_COEFF = prove
 (`!(rev:bool) (k:num) (c:int) (p:num->int->int).
        tr_shared_spectral_books_fermion_pole_approx rev k c p
        ==> !s:int. ?n0:num. !nn. n0 <= nn
              ==> p nn s =
                  c * (if rev then tr_shared_spectral_books_fermion_reverse_kernel k s
                       else tr_shared_spectral_books_fermion_forward_kernel k s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_pole_approx] THEN
  DISCH_THEN(X_CHOOSE_THEN `pp:num->int->int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!u:int. ?n0:num. !nn. n0 <= nn
       ==> (pp:num->int->int) nn u =
           c * tr_shared_spectral_books_fermion_forward_kernel k u`
  ASSUME_TAC THENL
   [X_GEN_TAC `u:int` THEN ASM_CASES_TAC `u:int < &0` THENL
     [EXISTS_TAC `0` THEN
      ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NEG; INT_MUL_RZERO];
      ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_INT_CASES_NONNEG]];
    ALL_TAC] THEN
  X_GEN_TAC `s:int` THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_fermion_pole_embed] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `n0:num` o SPEC `--s - &k:int`) THEN
  EXISTS_TAC `n0:num` THEN X_GEN_TAC `nn:num` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL_APPLY;
              tr_shared_spectral_books_fermion_reverse_kernel;
              tr_shared_spectral_books_laurent_invert] THEN
  ASM_SMT_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_TRIM = prove
 (`!(rev:bool) (k:num) (c:int) (d:num).
        tr_shared_spectral_books_fermion_pole_approx rev k c
          (\nn. tr_shared_spectral_books_fermion_pole_embed rev k
                  (ring_sum tr_shared_spectral_books_laurent_ring {t:num | t < nn - d}
                     (\t. tr_shared_spectral_books_laurent_mono
                            (c * tr_shared_spectral_books_fermion_forward_kernel k (&t))
                            (&t))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_pole_approx] THEN
  EXISTS_TAC
   `\nn:num. ring_sum tr_shared_spectral_books_laurent_ring {t:num | t < nn - d}
               (\t. tr_shared_spectral_books_laurent_mono
                      (c * tr_shared_spectral_books_fermion_forward_kernel k (&t)) (&t))` THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_APPROX_CARRIER] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_APPROX_NEG] THEN
  X_GEN_TAC `n:num` THEN EXISTS_TAC `n + d + 1:num` THEN
  X_GEN_TAC `nn:num` THEN DISCH_TAC THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_APPROX_NUM] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_REVERSE = prove
 (`!(nn:num) (i:num) (j:num).
        ring_neg tr_shared_spectral_books_laurent_ring
          (tr_shared_spectral_books_fermion_contraction_polynomial nn (T,j) (F,i)) =
        tr_shared_spectral_books_fermion_pole_embed T (i + j + 1)
          (ring_sum tr_shared_spectral_books_laurent_ring {t:num | t < nn - i}
             (\t. tr_shared_spectral_books_laurent_mono
                    (tr_shared_spectral_books_fermion_kernel_numerator i j *
                     tr_shared_spectral_books_fermion_forward_kernel (i + j + 1) (&t))
                    (&t)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_contraction_polynomial;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_TERM_REVERSE;
              tr_shared_spectral_books_fermion_pole_embed] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO_MUL_APPLY;
              tr_shared_spectral_books_laurent_invert] THEN
  SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING_SUM; FINITE_NUMSEG_LT;
           TR_SHARED_SPECTRAL_BOOKS_LAURENT_MONO] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; FUN_EQ_THM] THEN
  X_GEN_TAC `u:int` THEN
  REWRITE_TAC[tr_shared_spectral_books_laurent_mono; INT_MUL_LID] THEN
  REWRITE_TAC[ARITH_RULE `j + i + 1 = i + j + 1:num`] THEN
  ASM_CASES_TAC `--((u - &0) - --(&(i + j + 1))):int < &0` THENL
   [ASM_SMT_TAC[ISUM_EQ_0; TR_SHARED_SPECTRAL_BOOKS_FERMION_FORWARD_KERNEL_NEG];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `m:num` o
    MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_INT_CASES_NONNEG) THEN
  SUBGOAL_THEN `u = --(&m) - (&i + &j + &1):int` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN
  REWRITE_TAC[INT_ARITH `--(&m) - (&i + &j + &1):int = --(&r) - &1 - &j <=> &m + &i = &r`;
              INT_ARITH `--((--(&m) - (&i + &j + &1) - &0) - --(&i + &j + &1)):int = &m`] THEN
  REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ISUM_LT_DELTA_SYM] THEN
  ASM_SMT_TAC[INT_NEG_LMUL;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_KERNEL_NUMERATOR_SWAP]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_MUL_ALT = prove
 (`!(rev:bool) (k:num) (l:num) (c:int) (d:int) (p:num->int->int) (q:num->int->int)
    (kk:num) (cc:int).
        tr_shared_spectral_books_fermion_pole_approx rev k c p /\
        tr_shared_spectral_books_fermion_pole_approx rev l d q /\
        kk = k + l /\ cc = c * d
        ==> tr_shared_spectral_books_fermion_pole_approx rev kk cc
              (\nn. ring_mul tr_shared_spectral_books_laurent_ring (p nn) (q nn))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_MUL THEN ASM_REWRITE_TAC[]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_ATOM_FORWARD = prove
 (`!(x:bool#num) (y:bool#num).
        ~(FST x) /\ FST y
        ==> tr_shared_spectral_books_fermion_pole_approx F
              (SND x + SND y + 1)
              (tr_shared_spectral_books_fermion_kernel_numerator (SND x) (SND y))
              (\nn. tr_shared_spectral_books_fermion_contraction_polynomial nn x y)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`a:bool`; `i:num`; `b:bool`; `j:num`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_FORWARD] THEN
  MP_TAC(SPECL [`F`; `i + j + 1:num`;
                `tr_shared_spectral_books_fermion_kernel_numerator i j`; `j:num`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_TRIM) THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_pole_embed]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_ATOM_REVERSE = prove
 (`!(x:bool#num) (y:bool#num).
        ~(FST x) /\ FST y
        ==> tr_shared_spectral_books_fermion_pole_approx T
              (SND x + SND y + 1)
              (tr_shared_spectral_books_fermion_kernel_numerator (SND x) (SND y))
              (\nn. ring_neg tr_shared_spectral_books_laurent_ring
                      (tr_shared_spectral_books_fermion_contraction_polynomial nn y x))`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
   [`a:bool`; `i:num`; `b:bool`; `j:num`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_REVERSE] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_TRIM]);;

let tr_shared_spectral_books_fermion_word_weight = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_word_weight (mode:B->num) [] = 0) /\
  (tr_shared_spectral_books_fermion_word_weight mode (CONS (x:B) l) =
     (2 * mode x + 1) + tr_shared_spectral_books_fermion_word_weight mode l)`;;

let tr_shared_spectral_books_fermion_matching_pole_order = new_recursive_definition list_RECURSION
 `(tr_shared_spectral_books_fermion_matching_pole_order
     (mode:B->num) ([]:B list) (r:B list) (m:(num option)list) = 0) /\
  (tr_shared_spectral_books_fermion_matching_pole_order mode (CONS (x:B) l) r m =
     if HD m = NONE
     then tr_shared_spectral_books_fermion_matching_pole_order mode l r (TL m)
     else let j = (@j. HD m = SOME j) in
          mode x + mode (EL j r) + 1 +
          tr_shared_spectral_books_fermion_matching_pole_order mode l
            (tr_shared_spectral_books_fermion_erase_idx j r) (TL m))`;;

(* ------------------------------------------------------------------------- *)
(* Clearing the kernels in a Laurent matrix entry; only the complete         *)
(* matchings survive.                                                        *)
(* ------------------------------------------------------------------------- *)

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_ERASE = prove
 (`!(mode:B->num) (r:B list) (j:num).
        j < LENGTH r
        ==> tr_shared_spectral_books_fermion_word_weight mode
              (tr_shared_spectral_books_fermion_erase_idx j r) +
            (2 * mode (EL j r) + 1) =
            tr_shared_spectral_books_fermion_word_weight mode r`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SMT_TAC[tr_shared_spectral_books_fermion_erase_idx; LENGTH; EL;
    tr_shared_spectral_books_fermion_word_weight; SUC_SUB1]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_PARITY = prove
 (`!(mode:B->num) (l:B list).
        ?s. tr_shared_spectral_books_fermion_word_weight mode l = 2 * s + LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[tr_shared_spectral_books_fermion_word_weight; LENGTH] THENL
   [EXISTS_TAC `0` THEN ARITH_TAC;
    FIRST_X_ASSUM(X_CHOOSE_THEN `s:num` SUBST1_TAC) THEN
    EXISTS_TAC `mode (h:B) + s:num` THEN ARITH_TAC]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_ORDER_RESIDUAL = prove
 (`!(mode:B->num) (l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r
        ==> 2 * tr_shared_spectral_books_fermion_matching_pole_order mode l r m +
            tr_shared_spectral_books_fermion_word_weight mode
              (tr_shared_spectral_books_fermion_matching_residual l r m) =
            tr_shared_spectral_books_fermion_word_weight mode l +
            tr_shared_spectral_books_fermion_word_weight mode r`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tr_shared_spectral_books_fermion_matching_pole_order;
                tr_shared_spectral_books_fermion_matching_residual;
                tr_shared_spectral_books_fermion_word_weight] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS;
    tr_shared_spectral_books_fermion_matching_pole_order;
    tr_shared_spectral_books_fermion_matching_residual;
      tr_shared_spectral_books_fermion_word_weight;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_ERASE]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_ORDER_LE = prove
 (`!(mode:B->num) (l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r /\
        LENGTH l = LENGTH r /\
        ~(tr_shared_spectral_books_fermion_matching_residual l r m = [])
        ==> tr_shared_spectral_books_fermion_matching_pole_order mode l r m <=
            tr_shared_spectral_books_fermion_order
              (tr_shared_spectral_books_fermion_word_weight mode l)
              (tr_shared_spectral_books_fermion_word_weight mode r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `mode:B->num` o MATCH_MP
    TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_ORDER_RESIDUAL) THEN
  MP_TAC(SPEC_ALL TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_PARITY) THEN
  MP_TAC(SPECL [`mode:B->num`; `r:B list`] TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_PARITY) THEN
  MP_TAC(SPECL [`mode:B->num`;
                `tr_shared_spectral_books_fermion_matching_residual (l:B list) r m`]
    TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_PARITY) THEN
  DISCH_THEN(X_CHOOSE_THEN `s3:num` SUBST1_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s2:num` SUBST1_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:num` SUBST1_TAC) THEN
  SUBGOAL_THEN `~(LENGTH(tr_shared_spectral_books_fermion_matching_residual
                    (l:B list) r m) = 0)` MP_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_fermion_order] THEN
  SPEC_TAC(`LENGTH(tr_shared_spectral_books_fermion_matching_residual
              (l:B list) r m)`, `q:num`) THEN
  SPEC_TAC(`tr_shared_spectral_books_fermion_matching_pole_order (mode:B->num) l r m`,
           `po:num`) THEN
  SPEC_TAC(`LENGTH(r:B list)`, `n:num`) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `(2 * s1 + n) + 2 * s2 + n = 2 * (s1 + s2 + n):num`] THEN
  REWRITE_TAC[ARITH_RULE `(2 * x) DIV 2 = x:num`] THEN ARITH_TAC);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_ORDER_EQ = prove
 (`!(mode:B->num) (l:B list) (r:B list) (m:(num option)list).
        m IN tr_shared_spectral_books_fermion_matching l r /\
        LENGTH l = LENGTH r /\ ~(l = []) /\
        tr_shared_spectral_books_fermion_matching_residual l r m = []
        ==> tr_shared_spectral_books_fermion_matching_pole_order mode l r m =
            tr_shared_spectral_books_fermion_order
              (tr_shared_spectral_books_fermion_word_weight mode l)
              (tr_shared_spectral_books_fermion_word_weight mode r) + 1`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_ORDER_RESIDUAL;
    tr_shared_spectral_books_fermion_word_weight;
    TR_SHARED_SPECTRAL_BOOKS_FERMION_WORD_WEIGHT_PARITY; LENGTH_EQ_NIL;
    tr_shared_spectral_books_fermion_order]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_POLE_APPROX = prove
 (`!(rev:bool) (kern:num->bool#num->bool#num->int->int)
    (l:(bool#num)list) (r:(bool#num)list) (m:(num option)list).
        (!x y. MEM x l /\ MEM y r
               ==> tr_shared_spectral_books_fermion_pole_approx rev
                     (SND x + SND y + 1)
                     (tr_shared_spectral_books_fermion_kernel_numerator (SND x) (SND y))
                     (\nn. kern nn x y)) /\
        m IN tr_shared_spectral_books_fermion_matching l r
        ==> tr_shared_spectral_books_fermion_pole_approx rev
              (tr_shared_spectral_books_fermion_matching_pole_order SND l r m)
              (tr_shared_spectral_books_fermion_matching_weight integer_ring
                 (\f g. tr_shared_spectral_books_fermion_kernel_numerator (SND f) (SND g))
                 l r m)
              (\nn. tr_shared_spectral_books_fermion_matching_weight
                      tr_shared_spectral_books_laurent_ring (kern nn) l r m)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tr_shared_spectral_books_fermion_matching_pole_order;
                tr_shared_spectral_books_fermion_matching_weight;
                TR_SHARED_SPECTRAL_BOOKS_LAURENT_ONE; INTEGER_RING] THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_CONSTANT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:(bool#num)list`; `m:(num option)list`] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_CONS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[tr_shared_spectral_books_fermion_matching_pole_order;
                  tr_shared_spectral_books_fermion_matching_weight; HD; TL;
                  option_DISTINCT; TR_SHARED_SPECTRAL_BOOKS_FERMION_SELECT_SOME;
                  LET_DEF; LET_END_DEF] THENL
   [ASM_SMT_TAC[MEM];
    ALL_TAC] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_SIGN;
              TR_SHARED_SPECTRAL_BOOKS_FERMION_INTEGER_SIGN; INTEGER_RING] THEN
  MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_MUL_ALT THEN
  MAP_EVERY EXISTS_TAC
   [`SND(h:bool#num) + SND(EL j (r:(bool#num)list)) + 1`;
    `tr_shared_spectral_books_fermion_matching_pole_order SND (t:(bool#num)list)
       (tr_shared_spectral_books_fermion_erase_idx j r) m'`;
    `(--(&1):int) pow LENGTH(t:(bool#num)list) *
     (--(&1) pow j * tr_shared_spectral_books_fermion_kernel_numerator
                       (SND(h:bool#num)) (SND(EL j (r:(bool#num)list))))`;
    `tr_shared_spectral_books_fermion_matching_weight integer_ring
       (\f g. tr_shared_spectral_books_fermion_kernel_numerator (SND f) (SND g))
       (t:(bool#num)list) (tr_shared_spectral_books_fermion_erase_idx j r) m'`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_MUL_ALT THEN
    MAP_EVERY EXISTS_TAC
     [`0`; `SND(h:bool#num) + SND(EL j (r:(bool#num)list)) + 1`;
      `(--(&1):int) pow LENGTH(t:(bool#num)list)`;
      `(--(&1):int) pow j * tr_shared_spectral_books_fermion_kernel_numerator
                       (SND(h:bool#num)) (SND(EL j (r:(bool#num)list)))`] THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_CONSTANT; ADD_CLAUSES] THEN
    MATCH_MP_TAC TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_MUL_ALT THEN
    MAP_EVERY EXISTS_TAC
     [`0`; `SND(h:bool#num) + SND(EL j (r:(bool#num)list)) + 1`;
      `(--(&1):int) pow j`;
      `tr_shared_spectral_books_fermion_kernel_numerator
                       (SND(h:bool#num)) (SND(EL j (r:(bool#num)list)))`] THEN
    ASM_SMT_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_CONSTANT; MEM; MEM_EL];
    ASM_SMT_TAC[MEM; TR_SHARED_SPECTRAL_BOOKS_FERMION_MEM_ERASE_IDX];
    ARITH_TAC]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_EVENTUALLY_CLEAR = prove
 (`!(f:num->int->int) (a:int) (L0:num) (P:int->int) (s:int) (g:int->int).
        P IN ring_carrier tr_shared_spectral_books_laurent_ring /\
        (!nn. f nn IN ring_carrier tr_shared_spectral_books_laurent_ring) /\
        (!t. ?n0. !nn. n0 <= nn ==> f nn t = a * g t)
        ==> ?n0. !nn. n0 <= nn
              ==> ring_mul tr_shared_spectral_books_laurent_ring
                    (tr_shared_spectral_books_laurent_clear L0)
                    (ring_mul tr_shared_spectral_books_laurent_ring (f nn) P) s =
                  a * isum {t:int | ~(P t = &0)}
                        (\t. P t *
                             ITER L0 tr_shared_spectral_books_fermion_kernel_difference
                               g (s - t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {t:int | ~(P t = &0)}` ASSUME_TAC THENL
   [UNDISCH_TAC `P IN ring_carrier tr_shared_spectral_books_laurent_ring` THEN
    REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(z:num#int) (nn:num).
       (f:num->int->int) nn ((s - &(FST z)) - SND z) = a * g ((s - &(FST z)) - SND z)`;
    `(0..L0) CROSS {t:int | ~(P t = &0)}`]
   FINITE_EVENTUALLY_FORALL) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS] THEN
  DISCH_THEN(X_CHOOSE_TAC `n0:num`) THEN EXISTS_TAC `n0:num` THEN
  X_GEN_TAC `nn:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nn:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_CLEAR_POW_MULTIPLIER_APPLY; RING_MUL] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_MUL_APPLY_RIGHT] THEN
  REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_ITER_KERNEL_DIFFERENCE_SUM] THEN
  TRANS_TAC EQ_TRANS
   `isum (0..L0) (\b. isum {t:int | ~(P t = &0)}
       (\t. tr_shared_spectral_books_fermion_multiplier L0 b *
            (P t * (a * g ((s - &b) - t)))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_EQ; ISUM_LMUL];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_SWAP o lhand o snd) THEN
  ASM_SMT_TAC[FINITE_NUMSEG; ISUM_LMUL; ISUM_EQ]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_NIL_SUM = prove
 (`!(x:num->bool) (y:num->bool).
        isum {t:int | ~(tr_shared_spectral_books_fermion_mixed_normal [] x y t = &0)}
             (\t. tr_shared_spectral_books_fermion_mixed_normal [] x y t) =
        if x = y then &1 else &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_shared_spectral_books_fermion_mixed_normal] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING] THENL
   [SUBGOAL_THEN `{t:int | ~((if t = &0 then &1 else &0) = &0)} = {&0}` SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[ISUM_SING]];
    REWRITE_TAC[EMPTY_GSPEC; ISUM_CLAUSES]]);;

let TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_EVENTUALLY_CLEAR_TERM = prove
 (`!(l:(bool#num)list) (r:(bool#num)list) (m:(num option)list)
    (x:num->bool) (y:num->bool) (s:int).
        m IN tr_shared_spectral_books_fermion_matching l r /\
        LENGTH l = LENGTH r /\ ~(l = []) /\
        (!f. MEM f l ==> ~(FST f)) /\ (!g. MEM g r ==> FST g) /\
        FINITE x /\ FINITE y
        ==> ?n0. !nn.
              n0 <= nn
              ==> ring_mul tr_shared_spectral_books_laurent_ring
                    (tr_shared_spectral_books_laurent_clear
                       (tr_shared_spectral_books_fermion_order
                          (tr_shared_spectral_books_fermion_word_weight SND l)
                          (tr_shared_spectral_books_fermion_word_weight SND r)))
                    (ring_mul tr_shared_spectral_books_laurent_ring
                       (tr_shared_spectral_books_fermion_matching_weight
                          tr_shared_spectral_books_laurent_ring
                          (tr_shared_spectral_books_fermion_contraction_polynomial nn)
                          l r m)
                       (tr_shared_spectral_books_fermion_mixed_normal
                          (tr_shared_spectral_books_fermion_matching_residual l r m)
                          x y)) s -
                  ring_mul tr_shared_spectral_books_laurent_ring
                    (tr_shared_spectral_books_laurent_clear
                       (tr_shared_spectral_books_fermion_order
                          (tr_shared_spectral_books_fermion_word_weight SND l)
                          (tr_shared_spectral_books_fermion_word_weight SND r)))
                    (ring_mul tr_shared_spectral_books_laurent_ring
                       (tr_shared_spectral_books_fermion_matching_weight
                          tr_shared_spectral_books_laurent_ring
                          (\f g. ring_neg tr_shared_spectral_books_laurent_ring
                                   (tr_shared_spectral_books_fermion_contraction_polynomial
                                      nn g f))
                          l r m)
                       (tr_shared_spectral_books_fermion_mixed_normal
                          (tr_shared_spectral_books_fermion_matching_residual l r m)
                          x y)) s =
                  (if tr_shared_spectral_books_fermion_matching_residual l r m = []
                   then tr_shared_spectral_books_fermion_matching_weight integer_ring
                          (\f g. tr_shared_spectral_books_fermion_kernel_numerator
                                   (SND f) (SND g))
                          l r m *
                        (if x = y then &1 else &0)
                   else &0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `L0 = tr_shared_spectral_books_fermion_order
                     (tr_shared_spectral_books_fermion_word_weight SND (l:(bool#num)list))
                     (tr_shared_spectral_books_fermion_word_weight SND (r:(bool#num)list))` THEN
  MAP_EVERY (fun (b,c,th) ->
     MP_TAC(ISPECL [b; c; `l:(bool#num)list`; `r:(bool#num)list`; `m:(num option)list`]
       TR_SHARED_SPECTRAL_BOOKS_FERMION_WEIGHT_POLE_APPROX) THEN
     ANTS_TAC THENL [ASM_SMT_TAC[th]; ALL_TAC] THEN
     DISCH_THEN(MP_TAC o MATCH_MP TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_COEFF) THEN
     REWRITE_TAC[] THEN
     DISCH_THEN(MP_TAC o SPECL
      [`L0:num`;
       `tr_shared_spectral_books_fermion_mixed_normal
          (tr_shared_spectral_books_fermion_matching_residual (l:(bool#num)list) r m) x y`;
       `s:int`] o MATCH_MP
      (ONCE_REWRITE_RULE[TAUT `p /\ q /\ r ==> s <=> r ==> p /\ q ==> s`]
        TR_SHARED_SPECTRAL_BOOKS_FERMION_EVENTUALLY_CLEAR)))
   [`F`,`\nn:num. tr_shared_spectral_books_fermion_contraction_polynomial nn`,
    TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_ATOM_FORWARD;
    `T`,`\nn:num f g. ring_neg tr_shared_spectral_books_laurent_ring
                       (tr_shared_spectral_books_fermion_contraction_polynomial nn g f)`,
    TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_APPROX_ATOM_REVERSE] THEN
  ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_MATCHING_WEIGHT_CARRIER; RING_NEG; ETA_AX;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_CONTRACTION_CARRIER;
               TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_CARRIER] THEN
  DISCH_THEN(X_CHOOSE_TAC `n2:num`) THEN DISCH_THEN(X_CHOOSE_TAC `n1:num`) THEN
  EXISTS_TAC `n1 + n2:num` THEN X_GEN_TAC `nn:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nn:num`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nn:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM INT_SUB_LDISTRIB] THEN
  SIMP_TAC[GSYM ISUM_SUB; REWRITE_RULE[TR_SHARED_SPECTRAL_BOOKS_LAURENT_RING; IN_ELIM_THM]
             TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_CARRIER] THEN
  REWRITE_TAC[GSYM INT_SUB_LDISTRIB] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_ORDER_EQ; INT_MUL_RID;
                 TR_SHARED_SPECTRAL_BOOKS_FERMION_KERNEL_FULL_DELTA;
                 TR_SHARED_SPECTRAL_BOOKS_FERMION_MIXED_NORMAL_NIL_SUM];
    MP_TAC(SPEC_ALL(ISPEC `SND:bool#num->num` TR_SHARED_SPECTRAL_BOOKS_FERMION_POLE_ORDER_LE)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[TR_SHARED_SPECTRAL_BOOKS_FERMION_KERNEL_PARTIAL_CANCELLATION; INT_SUB_REFL;
                 INT_MUL_RZERO; ISUM_0]]);;
