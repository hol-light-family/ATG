(* ========================================================================= *)
(* The sums of chi(n) Lambda(n) for a Dirichlet character chi, with the      *)
(* error terms of the generalized Riemann hypothesis.                        *)
(*                                                                           *)
(*   GRH_PSI_CHARACTER                                                       *)
(*     |- ?C. !q c x.                                                        *)
(*            dirichlet_character q c /\ ~(c = chi_0 q) /\ &2 <= x           *)
(*            ==> norm(vsum {n | 1 <= n /\ &n <= x}                          *)
(*                          (\n. c n * Cx(mangoldt n)))                      *)
(*                <= C * sqrt x * log(&q * x) pow 2                          *)
(*   GRH_CESARO_CHARACTER                                                    *)
(*     |- ?C. !q c x.                                                        *)
(*            dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 <= x           *)
(*            ==> norm(vsum {n | 1 <= n /\ &n <= x}                          *)
(*                          (\n. c n * Cx(mangoldt n) * Cx(&1 - &n / x)))    *)
(*                <= C * sqrt x * log(&q)                                    *)
(*                                                                           *)
(* In the usual notation, for a non-principal character chi modulo q, with   *)
(* Lambda von Mangoldt's function:                                           *)
(*                                                                           *)
(*   psi(x, chi) = sum of chi(n) Lambda(n) over n <= x                       *)
(*               = O(sqrt(x) log(q x)^2)                       for x >= 2,   *)
(*   sum of chi(n) Lambda(n) (1 - n/x) over n <= x                           *)
(*               = O(sqrt(x) log q)                            for x >= 1,   *)
(*                                                                           *)
(* and the constants do not depend on q, on chi or on x. These are the       *)
(* estimates that the generalized Riemann hypothesis gives for the           *)
(* L-function of chi: for the first see H. Davenport, Multiplicative number  *)
(* theory, chapters 19 and 20, and H. L. Montgomery and R. C. Vaughan,       *)
(* Multiplicative number theory I, chapter 13. The hypothesis is a theorem   *)
(* of this repository for every Dirichlet character                          *)
(* (ERH_GRH_DIRICHLET_L_CRITICAL_LINE of RH/grh_main.ml,                     *)
(* ERH_GRH_DIRICHLET_L_ZEROS of RH/grh_lfun.ml), so the statements have no   *)
(* hypothesis. From the first, Extras/primes_in_progressions.ml derives the  *)
(* distribution of the primes in an arithmetic progression. The second has   *)
(* one logarithm, of q alone, in its error term: from it                     *)
(* Extras/least_nonresidue.ml bounds the least quadratic non-residue and     *)
(* Extras/least_prime_in_progression.ml the least prime in a progression. In *)
(* the statements:                                                           *)
(*                                                                           *)
(* - x is a real number and & embeds the natural numbers in the reals; Cx    *)
(*   embeds the reals in the complex numbers, and vsum is the sum of a       *)
(*   finite family of complex numbers.                                       *)
(*                                                                           *)
(* - dirichlet_character q c (100/dirichlet.ml of HOL Light) says that       *)
(*   c:num->complex is a Dirichlet character modulo q: c(n + q) = c(n),      *)
(*   c(m n) = c(m) c(n), and c(n) = 0 exactly if n is not prime to q. chi_0  *)
(*   q is the principal character, 1 at the numbers prime to q; a character  *)
(*   other than chi_0 q exists only for q >= 3, so that log(&q) > 1 in the   *)
(*   second statement.                                                       *)
(*                                                                           *)
(* - mangoldt n (Examples/mangoldt.ml) is log p if n is a power p^k, k >= 1, *)
(*   of a prime p, and 0 otherwise.                                          *)
(*                                                                           *)
(* For the principal character, and every modulus q >= 1, the file has the   *)
(* same two sums with their main terms:                                      *)
(*                                                                           *)
(*   PSI_NONCOPRIME                                                          *)
(*     |- !q x. 1 <= q /\ &1 <= x                                            *)
(*              ==> sum {n | 1 <= n /\ &n <= x /\ ~coprime(n,q)} mangoldt    *)
(*                  <= log(&q) / log(&2) * log x                             *)
(*   GCS_PSI_PRINCIPAL                                                       *)
(*     |- ?C. !q x. 1 <= q /\ &2 <= x                                        *)
(*                  ==> norm(vsum {n | 1 <= n /\ &n <= x}                    *)
(*                                (\n. chi_0 q n * Cx(mangoldt n)) - Cx x)   *)
(*                      <= C * sqrt x * log(&q * x) pow 2                    *)
(*   GCS_CESARO_PRINCIPAL                                                    *)
(*     |- ?C. !q x. 1 <= q /\ &1 <= x                                        *)
(*                  ==> norm(vsum {n | 1 <= n /\ &n <= x}                    *)
(*                                (\n. chi_0 q n * Cx(mangoldt n) *          *)
(*                                     Cx(&1 - &n / x)) - Cx(x / &2))        *)
(*                      <= C * sqrt x * log(&2 * &q)                         *)
(*                                                                           *)
(* The two estimates with the weight 1 - n/x are put together for a finite   *)
(* set X of characters modulo q that contains the principal one, each        *)
(* character c with a coefficient k(c) of absolute value at most 1:          *)
(*                                                                           *)
(*   GCS_CESARO_CHARACTERS                                                   *)
(*     |- ?C. !q X k x.                                                      *)
(*            1 <= q /\ FINITE X /\ chi_0 q IN X /\                          *)
(*            (!c. c IN X ==> dirichlet_character q c /\                     *)
(*                            norm(k c) <= &1) /\ &1 <= x                    *)
(*            ==> norm(vsum X                                                *)
(*                      (\c. k c * vsum {n | 1 <= n /\ &n <= x}              *)
(*                                      (\n. c n * Cx(mangoldt n) *          *)
(*                                           Cx(&1 - &n / x))) -             *)
(*                     k(chi_0 q) * Cx(x / &2))                              *)
(*                <= &(CARD X) * C * sqrt x * log(&2 * &q)                   *)
(*                                                                           *)
(* The principal character gives the main term, and every character of X at  *)
(* most C sqrt(x) log(2 q) to the remainder. With all the characters modulo  *)
(* q and the coefficients cnj(chi(a)) this is used in                        *)
(* Extras/least_prime_in_progression.ml, and with the characters that are 1  *)
(* on the d-th power residues modulo a prime, and the coefficients 1, in     *)
(* Extras/power_residue_sums.ml.                                             *)
(*                                                                           *)
(* The route. Von Koch's theorem is proved in Extras/von_koch_contour.ml for *)
(* an entire function f in the place of (s - 1) zeta(s), and                 *)
(* Extras/von_koch_cesaro.ml does the same with the weight 1 - n/x. Both ask *)
(* of f, with a number m and a real number K >= 1:                           *)
(*                                                                           *)
(*   (1) |f(s)| <= K (|s| + 1)^m in the half-plane Re s >= 1/10;             *)
(*   (2) |f(2 + i t)| >= 1/4 for all real t;                                 *)
(*   (3) every zero of f in the half-plane Re s > 0 has the real part 1/2;   *)
(*   (4) for Re s > 1, e / (s - 1) - f'(s) / f(s) is the Dirichlet series of *)
(*       a sequence a(n) with |a(n)| <= Lambda(n), where |e| <= 1.           *)
(*                                                                           *)
(* Then, with a constant C that depends on nothing,                          *)
(*                                                                           *)
(*   | sum of a(n) over n <= x  -  e x |                                     *)
(*       <= C sqrt(x) ((m + 1) log(K x))^2            (VON_KOCH_GENERAL),    *)
(*   | sum of a(n) (1 - n/x) over n <= x  -  e x / 2 |                       *)
(*       <= C sqrt(x) (m + 1) log(2 K)         (VON_KOCH_GENERAL_CESARO).    *)
(*                                                                           *)
(* For a non-principal character chi modulo q the function f is the          *)
(* L-function of chi, continued to the whole plane: dirichlet_lfunction q c  *)
(* of Multivariate/zeta.ml. It is entire                                     *)
(* (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL), and in the half-plane  *)
(* Re s > 0 it is the sum dseries c s of the series of chi(n) / n^s          *)
(* (DIRICHLET_LFUNCTION_DSERIES; both of Sieve/lfun_continuation.ml). The    *)
(* sequence is a(n) = chi(n) Lambda(n), and e = 0, m = 2, K = 11 q:          *)
(*                                                                           *)
(* - (1) The sums of chi(n) over n <= N are at most q in absolute value      *)
(*   (NONPRINCIPAL_PARTIAL_SUM_BOUND of Sieve/lfun.ml). By partial           *)
(*   summation, in the form DSERIES_TAIL of Sieve/dseries.ml with one term,  *)
(*   |L(s, chi) - 1| <= q (2 + |s| / Re s) for Re s > 0; and                 *)
(*   |s| / Re s <= 10 |s| for Re s >= 1/10, so that                          *)
(*   |L(s, chi)| <= 1 + q (2 + 10 |s|) <= 11 q (|s| + 1)^2 there             *)
(*   (GCS_LFUN_GROWTH). The modulus q enters the two theorems here and       *)
(*   nowhere else: they are uniform in q because the general theorems are    *)
(*   uniform in K.                                                           *)
(*                                                                           *)
(* - (2) In the half-plane Re s >= 2 the series of chi(n) / n^s converges    *)
(*   absolutely, and its coefficients are at most 1 in absolute value, the   *)
(*   first of them being 1: so |L(s, chi) - 1| is at most the sum of 1 / n^2 *)
(*   over n >= 2, which is at most 1/4 + 1/2 (GCS_DSERIES_RIGHT;             *)
(*   SUM_INV_SQUARE_TAIL of Sieve/nt.ml). So 1/4 <= |L(s, chi)| <= 7/4       *)
(*   there, for every character (GCS_LFUN_RIGHT; the two bounds in the       *)
(*   whole half-plane are what Extras/lindelof_lfunctions.ml asks for), and  *)
(*   (2) is the lower bound on the line Re s = 2 (GCS_LFUN_LOWER).           *)
(*                                                                           *)
(* - (3) is the generalized Riemann hypothesis (GRH_LFUNCTION_ZERO_HALF): by *)
(*   ERH_GRH_DIRICHLET_L_ZEROS a zero of dirichlet_lfunction q c has the     *)
(*   real part 1/2 or the real part 0, or it is one of the points            *)
(*   0, -1, -2, .. . Whether chi is primitive makes no difference in the     *)
(*   half-plane Re s > 0.                                                    *)
(*                                                                           *)
(* - (4) For Re s > 1, -L'(s, chi) / L(s, chi) is the Dirichlet series of    *)
(*   chi(n) Lambda(n) (GRH_LFUNCTION_LOGDERIV, from DSERIES_NEG_LOG_DERIV of *)
(*   Sieve/dseries.ml), and |chi(n)| <= 1.                                   *)
(*                                                                           *)
(* - The two theorems follow with log(11 q x) <= 5 log(q x), as 11 <= 2^4    *)
(*   and q x >= 2, and log(22 q) <= 6 log q, as 22 <= 2^5 and q >= 2         *)
(*   (GCS_LOG_SCALE).                                                        *)
(*                                                                           *)
(* The principal character is treated without its L-function, which has a    *)
(* pole at 1. The sum of chi_0(n) Lambda(n) over n <= x is psi(x) without    *)
(* the terms of the n that are not prime to q (GCS_CHI_0_SUM). Such an n     *)
(* with Lambda(n) not 0 is a power of a prime p that divides q. For one      *)
(* prime p the powers of p up to x divide the largest of them, m, and the    *)
(* sum of Lambda over the divisors of m is log m <= log x                    *)
(* (GCS_PRIME_POWERS_LOG, from LOG_MANGOLDT_SUM of Examples/mangoldt.ml);    *)
(* and q has at most log q / log 2 prime divisors (OMEGA_LE_LOG of           *)
(* Sieve/nt.ml). This is PSI_NONCOPRIME; with 2 for 1 / log 2 the bound      *)
(* holds for the sum of Lambda(n) (1 - n/x) over these n as well             *)
(* (GCS_NONCOPRIME_BOUND). With VON_KOCH_PSI of Extras/von_koch_contour.ml   *)
(* and RH_PSI_CESARO of Extras/von_koch_cesaro.ml, the estimates for psi(x)  *)
(* and for the sum of Lambda(n) (x - n), it gives GCS_PSI_PRINCIPAL and      *)
(* GCS_CESARO_PRINCIPAL: 2 log q log x is at most log(q x)^2, and at most    *)
(* 4 sqrt(x) log q as log x <= 2 sqrt(x) (LOG_POW_LE_SQRT of Sieve/nt.ml).   *)
(*                                                                           *)
(* GCS_CESARO_CHARACTERS is the triangle inequality over X                   *)
(* (VSUM_NORM_BOUND): the term of the principal character is bounded by      *)
(* GCS_CESARO_PRINCIPAL and each of the others by GRH_CESARO_CHARACTER,      *)
(* where log q <= log(2 q).                                                  *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*                                                                           *)
(*   GCS_LFUN_GROWTH            |L(s, chi)| <= 11 q (|s| + 1)^2 for          *)
(*                              Re s >= 1/10                                 *)
(*   GCS_DSERIES_RIGHT          |D(s) - a(1)| <= 3/4 for Re s >= 2, for the  *)
(*                              Dirichlet series D of a with |a(n)| <= 1     *)
(*   GCS_LFUN_RIGHT             1/4 <= |L(s, chi)| <= 7/4 for Re s >= 2      *)
(*   GCS_LFUN_LOWER             |L(2 + i t, chi)| >= 1/4                     *)
(*   GRH_LFUNCTION_ADMISSIBLE   dirichlet_lfunction q c is admissible with   *)
(*                              the exponent 2 and the constant 11 q         *)
(*   GRH_LFUNCTION_ZERO_HALF    its zeros in Re s > 0 have the real part 1/2 *)
(*   GRH_LFUNCTION_LOGDERIV     its logarithmic derivative as a Dirichlet    *)
(*                              series                                       *)
(*   GCS_LFUNCTION_HYPOTHESES   the hypotheses (1) to (4) together           *)
(*   GCS_LOG_SCALE              log(a y) <= (k + 1) log y for 1 <= a <= 2^k  *)
(*                              and y >= 2                                   *)
(*   GCS_PRIME_POWERS_LOG       the sum of Lambda over the powers of one     *)
(*                              prime up to x is at most log x               *)
(*   PSI_NONCOPRIME             the sum of Lambda over the n <= x that are   *)
(*                              not prime to q                               *)
(*   GCS_CHI_0_SUM              a sum against chi_0 as a difference of two   *)
(*                              real sums                                    *)
(*   GCS_NONCOPRIME_BOUND       PSI_NONCOPRIME for a sequence between 0 and  *)
(*                              Lambda                                       *)
(*   GCS_PSI_PRINCIPAL          psi(x, chi_0) = x + O(sqrt(x) log(q x)^2)    *)
(*   GCS_CESARO_PRINCIPAL       the same with the weight 1 - n/x             *)
(*   GCS_CESARO_CHARACTERS      the sums with the weight 1 - n/x over a      *)
(*                              finite set of characters                     *)
(*                                                                           *)
(* Needs: RH/grh_lfun.ml (ERH_GRH_DIRICHLET_L_ZEROS), which loads            *)
(* Sieve/lfun_continuation.ml of this repository; Extras/von_koch_cesaro.ml  *)
(* (VON_KOCH_GENERAL_CESARO, RH_PSI_CESARO), which loads                     *)
(* Extras/von_koch_contour.ml (VON_KOCH_GENERAL, VON_KOCH_PSI, VK_LOG_LE)    *)
(* and Extras/von_koch_zeta.ml (vk_admissible). Of HOL Light:                *)
(* 100/dirichlet.ml and Sieve/characters.ml (characters), Library/prime.ml,  *)
(* Examples/mangoldt.ml, ANT/algmisc.ml (REAL_LE_LMUL_ABS), Sieve/nt.ml,     *)
(* Sieve/dseries.ml and Sieve/lfun.ml, which these load.                     *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/grh_lfun.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "ANT/algmisc.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/dseries.ml";;
needs "Sieve/lfun.ml";;
needs "Sieve/characters.ml";;
needs "Sieve/lfun_continuation.ml";;
type_invention_error := false;;
needs "Extras/von_koch_cesaro.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The series of a non-principal character in the half-plane Re s > 0.       *)
(*                                                                           *)
(* GCS_LFUN_GROWTH: the partial sums of c are at most q in absolute value    *)
(* (NONPRINCIPAL_PARTIAL_SUM_BOUND), so DSERIES_TAIL with one term gives     *)
(* |L(s) - 1| <= q (2 + |s| / Re s), and |s| / Re s <= 10 |s| for            *)
(* Re s >= 1/10.                                                             *)
(* GCS_DSERIES_RIGHT: for a sequence a with |a(n)| <= 1 and Re s >= 2 the    *)
(* series converges absolutely (DSERIES_SUMS_ABS), and without its first     *)
(* term it is at most the sum of 1 / n^2 over n >= 2, at most 1/4 + 1/2      *)
(* (SUM_INV_SQUARE_TAIL). This is DSERIES_NEAR_ONE of Sieve/dseries.ml with  *)
(* the constant 3/4 where that has 2^(2 - Re s), which is 1 on the line      *)
(* Re s = 2.                                                                 *)
(* GCS_LFUN_RIGHT: so 1/4 <= |L(s)| <= 7/4 for Re s >= 2, for every          *)
(* character, as c(1) = 1.                                                   *)
(* GCS_LFUN_LOWER: the lower bound on the line Re s = 2.                     *)
(* ------------------------------------------------------------------------- *)

let GCS_LFUN_GROWTH = prove
 (`!q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 / &10 <= Re s
           ==> norm(dseries c s) <= &11 * &q * (norm s + &1) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN
    MP_TAC(SPECL [`q:num`; `c:num->complex`]
      DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:num->complex`; `s:complex`; `&q`; `1`] DSERIES_TAIL) THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN CONJ_TAC THENL
     [ASM_MESON_TAC[NONPRINCIPAL_PARTIAL_SUM_BOUND]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_SING_NUMSEG; CPOW_1; COMPLEX_DIV_1; RPOW_ONE;
              REAL_MUL_RID] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP DIRICHLET_CHARACTER_EQ_1) THEN
  SUBGOAL_THEN `norm(s:complex) / Re s <= &10 * norm s` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 / &10 <= x ==> &0 < x`] THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= n * (&10 * r - &1) ==> n <= (&10 * n) * r`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&q * (&2 + norm(s:complex) / Re s) <= &q * (&2 + &10 * norm s) /\
    &0 <= &q * norm(s:complex) /\ &0 <= &q * norm(s:complex) pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (NORM_ARITH
   `norm(a - b:complex) <= e ==> norm a <= norm b + e`)) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_NUM] THEN
  ASM_REAL_ARITH_TAC);;

let GCS_DSERIES_RIGHT = prove
 (`!a s. (!n. 1 <= n ==> norm(a n) <= &1) /\ &2 <= Re s
         ==> norm(dseries a s - a 1) <= &3 / &4`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->complex`; `&1`; `0`; `s:complex`]
    DSERIES_SUMS_ABS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[sums; FROM_INTER_NUMSEG] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
  EXISTS_TAC `\N. vsum(1..N) (\n. a n / Cx(&n) cpow s) - a 1` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[LIM_CONST]; ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
  X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES_LEFT; ARITH_RULE `2 <= N ==> 1 <= N`] THEN
  REWRITE_TAC[CPOW_1; COMPLEX_DIV_1; ARITH] THEN
  REWRITE_TAC[VECTOR_ARITH `(x + y) - x:real^N = y`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(2..N) (\k. inv(&k pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NORM_DIV_CPOW_NUM; ARITH_RULE `2 <= n ==> 1 <= n`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &n rpow --Re s` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS; ARITH_RULE `2 <= n ==> 1 <= n`];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LID; GSYM RPOW_POW; GSYM RPOW_NEG] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CLAUSES_LEFT] THEN
  MP_TAC(SPECL [`2`; `N:num`] SUM_INV_SQUARE_TAIL) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REAL_ARITH_TAC);;

let GCS_LFUN_RIGHT = prove
 (`!q c s. dirichlet_character q c /\ &2 <= Re s
           ==> &1 / &4 <= norm(dseries c s) /\ norm(dseries c s) <= &7 / &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:num->complex`; `s:complex`] GCS_DSERIES_RIGHT) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP DIRICHLET_CHARACTER_EQ_1) THEN
  MP_TAC(ISPECL [`dseries c s`; `Cx(&1)`] NORM_TRIANGLE_SUB) THEN
  MP_TAC(ISPECL [`Cx(&1)`; `dseries c s`] NORM_TRIANGLE_SUB) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; NORM_SUB] THEN REAL_ARITH_TAC);;

let GCS_LFUN_LOWER = prove
 (`!q c t. dirichlet_character q c
           ==> &1 / &4 <= norm(dseries c (Cx(&2) + ii * Cx t))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `Cx(&2) + ii * Cx t`]
    GCS_LFUN_RIGHT) THEN
  ASM_SIMP_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The entire function dirichlet_lfunction q c of a non-principal character  *)
(* is dseries c in the half-plane Re s > 0 (DIRICHLET_LFUNCTION_DSERIES).    *)
(*                                                                           *)
(* GRH_LFUNCTION_ADMISSIBLE: it is admissible with the exponent 2 and the    *)
(* growth constant 11 q, by the two bounds above.                            *)
(* GRH_LFUNCTION_ZERO_HALF: its zeros in Re s > 0 have the real part 1/2.    *)
(* This is the generalized Riemann hypothesis in the form in which it is     *)
(* used, from ERH_GRH_DIRICHLET_L_ZEROS: the other zeros that are named      *)
(* there have the real part 0 or are the points -n.                          *)
(* GRH_LFUNCTION_LOGDERIV: for Re s > 1 the logarithmic derivative is the    *)
(* Dirichlet series of -c(n) mangoldt(n) (DSERIES_NEG_LOG_DERIV; the         *)
(* derivatives of the two functions agree as the functions agree on an open  *)
(* set). It is written with the term 0 / (s - 1) in front, the form in       *)
(* which the general theorems take it: an L-function has no pole at 1.       *)
(* ------------------------------------------------------------------------- *)

let GRH_LFUNCTION_ADMISSIBLE = prove
 (`!q c. dirichlet_character q c /\ ~(c = chi_0 q)
         ==> vk_admissible 2 (&11 * &q) (dirichlet_lfunction q c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[vk_admissible] THEN
  SUBGOAL_THEN `&1 <= &q` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN
    MP_TAC(SPECL [`q:num`; `c:num->complex`]
      DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL];
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `dirichlet_lfunction q c s = dseries c s` SUBST1_TAC THENL
     [MATCH_MP_TAC DIRICHLET_LFUNCTION_DSERIES THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC GCS_LFUN_GROWTH THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `t:real` THEN
    SUBGOAL_THEN
     `dirichlet_lfunction q c (Cx(&2) + ii * Cx t) =
      dseries c (Cx(&2) + ii * Cx t)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC DIRICHLET_LFUNCTION_DSERIES THEN
      ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
      ASM_MESON_TAC[GCS_LFUN_LOWER]]]);;

let GRH_LFUNCTION_ZERO_HALF = prove
 (`!q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\
           dirichlet_lfunction q c s = Cx(&0) /\ &0 < Re s
           ==> Re s = &1 / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `s:complex`]
    ERH_GRH_DIRICHLET_L_ZEROS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [REWRITE_TAC[];
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THEN
    UNDISCH_TAC `&0 < Re(--Cx(&n))` THEN REWRITE_TAC[RE_NEG; RE_CX] THEN
    MP_TAC(SPEC `n:num` REAL_POS) THEN REAL_ARITH_TAC]);;

let GRH_LFUNCTION_LOGDERIV = prove
 (`!q c s. dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 < Re s
           ==> Cx(&0) / (s - Cx(&1)) -
               complex_derivative (dirichlet_lfunction q c) s /
               dirichlet_lfunction q c s =
               dseries (\n. c n * Cx(mangoldt n)) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `complex_derivative (dirichlet_lfunction q c) s =
    complex_derivative (dseries c) s /\
    dirichlet_lfunction q c s = dseries c s`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      EXISTS_TAC `{s | Re s > &0}` THEN
      REWRITE_TAC[OPEN_HALFSPACE_RE_GT; IN_ELIM_THM; real_gt] THEN
      REPEAT CONJ_TAC THENL
       [ASM_MESON_TAC[HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_NONPRINCIPAL];
        REWRITE_TAC[GSYM real_gt] THEN ASM_MESON_TAC[HOLOMORPHIC_LFUN];
        ASM_REAL_ARITH_TAC;
        ASM_MESON_TAC[DIRICHLET_LFUNCTION_DSERIES]];
      MATCH_MP_TAC DIRICHLET_LFUNCTION_DSERIES THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:num->complex`; `s:complex`] DSERIES_NEG_LOG_DERIV) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[DIRICHLET_CHARACTER_DSERIES_HYPS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `dseries (\n. c n * Cx(mangoldt n)) s =
    dseries (\n. Cx(mangoldt n) * c n) s`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DSERIES_EQ THEN REWRITE_TAC[COMPLEX_MUL_SYM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LZERO; COMPLEX_SUB_LZERO;
              COMPLEX_MUL_LNEG]);;

(* ------------------------------------------------------------------------- *)
(* The sums of c(n) mangoldt(n) for a non-principal character c modulo q.    *)
(*                                                                           *)
(* GCS_LFUNCTION_HYPOTHESES: the hypotheses of the two general theorems for  *)
(* f = dirichlet_lfunction q c, the exponent 2, K = 11 q, e = 0 and the      *)
(* sequence c(n) mangoldt(n).                                                *)
(* ------------------------------------------------------------------------- *)

let GCS_LFUNCTION_HYPOTHESES = prove
 (`!q c. dirichlet_character q c /\ ~(c = chi_0 q)
         ==> dirichlet_lfunction q c holomorphic_on (:complex) /\
             &1 <= &11 * &q /\
             (!s. &1 / &10 <= Re s
                  ==> norm(dirichlet_lfunction q c s)
                      <= (&11 * &q) * (norm s + &1) pow 2) /\
             (!t. &1 / &4 <= norm(dirichlet_lfunction q c
                                    (Cx(&2) + ii * Cx t))) /\
             (!s. dirichlet_lfunction q c s = Cx(&0) /\ &0 < Re s
                  ==> Re s = &1 / &2) /\
             abs(&0) <= &1 /\
             (!n. 1 <= n ==> norm(c n * Cx(mangoldt n)) <= mangoldt n) /\
             (!s. &1 < Re s
                  ==> Cx(&0) / (s - Cx(&1)) -
                      complex_derivative (dirichlet_lfunction q c) s /
                      dirichlet_lfunction q c s =
                      dseries (\n. c n * Cx(mangoldt n)) s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GRH_LFUNCTION_ADMISSIBLE) THEN
  REWRITE_TAC[vk_admissible] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_POS] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GRH_LFUNCTION_ZERO_HALF];
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    MP_TAC(SPEC `n:num` MANGOLDT_POS_LE) THEN
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `n:num`]
      DIRICHLET_CHARACTER_NORM_LE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= m ==> abs m = m`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[GRH_LFUNCTION_LOGDERIV]]);;

(* ------------------------------------------------------------------------- *)
(* GCS_LOG_SCALE: log(a y) <= (k + 1) log y for 1 <= a <= 2^k and y >= 2,    *)
(* by VK_LOG_LE, as a y <= 2^k y <= y^(k + 1).                               *)
(* ------------------------------------------------------------------------- *)

let GCS_LOG_SCALE = prove
 (`!k a y. &1 <= a /\ a <= &2 pow k /\ &2 <= y
           ==> &0 <= log(a * y) /\ log(a * y) <= &(k + 1) * log y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= a * y /\ a * y <= y pow (k + 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `&2 pow k` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_POS] THEN MATCH_MP_TAC VK_LOG_LE THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* GRH_PSI_CHARACTER: the sum of c(n) mangoldt(n) over n <= x is at most     *)
(* C sqrt(x) log(q x)^2, by VON_KOCH_GENERAL; log(11 q x) <= 5 log(q x), as  *)
(* 11 <= 2^4 and q x >= 2.                                                   *)
(* GRH_CESARO_CHARACTER: with the weights 1 - n/x it is at most              *)
(* C sqrt(x) log q, by VON_KOCH_GENERAL_CESARO; log(22 q) <= 6 log q, as     *)
(* 22 <= 2^5 and q >= 2.                                                     *)
(* (The constant of a general theorem may be negative: c x <= abs(c) y for   *)
(* 0 <= x <= y, REAL_LE_LMUL_ABS.)                                           *)
(* ------------------------------------------------------------------------- *)

let GRH_PSI_CHARACTER = prove
 (`?C. !q c x. dirichlet_character q c /\ ~(c = chi_0 q) /\ &2 <= x
               ==> norm(vsum {n | 1 <= n /\ &n <= x}
                             (\n. c n * Cx(mangoldt n)))
                   <= C * sqrt x * log(&q * x) pow 2`,
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL THEN
  EXISTS_TAC `&225 * abs C` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`dirichlet_lfunction q c`; `\n. (c:num->complex) n * Cx(mangoldt n)`;
    `&0`; `2`; `&11 * &q`]) THEN
  ASM_SIMP_TAC[GCS_LFUNCTION_HYPOTHESES] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_SUB_RZERO; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MP_TAC(SPECL [`4`; `&11`; `&q * x`] GCS_LOG_SCALE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`q:num`; `c:num->complex`]
      DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&1 * x <= q * x /\ &2 <= x ==> &2 <= q * x`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
    STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH
   `&225 * c * s * l pow 2 = c * s * (&15 * l) pow 2`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

let GRH_CESARO_CHARACTER = prove
 (`?C. !q c x. dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 <= x
               ==> norm(vsum {n | 1 <= n /\ &n <= x}
                             (\n. c n * Cx(mangoldt n) * Cx(&1 - &n / x)))
                   <= C * sqrt x * log(&q)`,
  X_CHOOSE_TAC `C:real` VON_KOCH_GENERAL_CESARO THEN
  EXISTS_TAC `&18 * abs C` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`dirichlet_lfunction q c`; `\n. (c:num->complex) n * Cx(mangoldt n)`;
    `&0`; `2`; `&11 * &q`]) THEN
  ASM_SIMP_TAC[GCS_LFUNCTION_HYPOTHESES] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 * x / &2 = &0`; COMPLEX_SUB_RZERO;
                  GSYM COMPLEX_MUL_ASSOC;
                  REAL_ARITH `&2 * &11 * y = &22 * y`] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MP_TAC(SPECL [`5`; `&22`; `&q`] GCS_LOG_SCALE) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`q:num`; `c:num->complex`]
      DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(&18 * c) * s * l = c * s * &3 * &6 * l`] THEN
  MATCH_MP_TAC REAL_LE_LMUL_ABS THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The principal character: the numbers that are not prime to q.             *)
(*                                                                           *)
(* GCS_PRIME_POWERS_LOG: for a prime p the sum of mangoldt over the powers   *)
(* of p up to x is at most log x. The largest of these powers is some m, the *)
(* others divide it, and the sum of mangoldt over the divisors of m is log m *)
(* (LOG_MANGOLDT_SUM).                                                       *)
(* PSI_NONCOPRIME: the sum of mangoldt over the n <= x that are not prime to *)
(* q is at most (log q / log 2) log x. Such an n with mangoldt(n) not 0 is a *)
(* power of a prime p that divides q; so the sum is at most the sum over     *)
(* these primes p of the sums of GCS_PRIME_POWERS_LOG, and q has at most     *)
(* log q / log 2 prime divisors (OMEGA_LE_LOG).                              *)
(* ------------------------------------------------------------------------- *)

let GCS_PRIME_POWERS_LOG = prove
 (`!p x. prime p /\ &1 <= x
         ==> sum {n | 1 <= n /\ &n <= x /\ ?k. n = p EXP k} mangoldt <= log x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `\n. 1 <= n /\ &n <= x /\ ?k. n = p EXP k` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[LE_REFL] THEN EXISTS_TAC `0` THEN
      REWRITE_TAC[EXP];
      X_CHOOSE_TAC `M:num` (SPEC `x:real` REAL_ARCH_SIMPLE) THEN
      EXISTS_TAC `M:num` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
      ASM_MESON_TAC[REAL_LE_TRANS]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num`
   (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) THEN
  TRANS_TAC REAL_LE_TRANS `sum {d | d divides m} mangoldt` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[MANGOLDT_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_DIVISORS THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `j:num` SUBST1_TAC o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[LE_EXP] THEN
    ASM_MESON_TAC[PRIME_0; PRIME_1; DIVIDES_EXP_LE_IMP];
    MP_TAC(SPEC `m:num` LOG_MANGOLDT_SUM) THEN REWRITE_TAC[ETA_AX] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC]);;

let PSI_NONCOPRIME = prove
 (`!q x. 1 <= q /\ &1 <= x
         ==> sum {n | 1 <= n /\ &n <= x /\ ~coprime(n,q)} mangoldt
             <= log(&q) / log(&2) * log x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {n | 1 <= n /\ &n <= x /\ ~coprime(n,q)}` THEN
  ABBREV_TAC `t = {p | prime p /\ p divides q}` THEN
  SUBGOAL_THEN `FINITE(s:num->bool) /\ FINITE(t:num->bool)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{n | 1 <= n /\ &n <= x}` THEN
      REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN SET_TAC[];
      MATCH_MP_TAC FINITE_SPECIAL_DIVISORS THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&(CARD(t:num->bool)) * log x` THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[LOG_POS] THEN
    EXPAND_TAC "t" THEN MATCH_MP_TAC OMEGA_LE_LOG THEN ASM_REWRITE_TAC[]] THEN
  ASM_SIMP_TAC[GSYM SUM_CONST] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum s (\n. sum t (\p. if ?k. n = p EXP k then mangoldt n else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN
    DISCH_TAC THEN ASM_CASES_TAC `mangoldt n = &0` THENL
     [ASM_REWRITE_TAC[COND_ID; SUM_0; REAL_LE_REFL]; ALL_TAC] THEN
    UNDISCH_TAC `~(mangoldt n = &0)` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [mangoldt] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `(p:num) IN t` ASSUME_TAC THENL
     [UNDISCH_TAC `(n:num) IN s` THEN MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; COPRIME_LEXP] THEN
      ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN MESON_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `sum {p} (\p. if ?k. n = p EXP k then mangoldt n else &0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUM_SING] THEN COND_CASES_TAC THENL
       [REAL_ARITH_TAC; ASM_MESON_TAC[]];
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[SING_SUBSET] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
      REWRITE_TAC[MANGOLDT_POS_LE; REAL_LE_REFL]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) SUM_SWAP o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN
  EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {n | 1 <= n /\ &n <= x /\ ?k. n = p EXP k} mangoldt` THEN
  ASM_SIMP_TAC[GCS_PRIME_POWERS_LOG] THEN
  MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[MANGOLDT_POS_LE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{n | 1 <= n /\ &n <= x}` THEN
    REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN SET_TAC[];
    EXPAND_TAC "s" THEN SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* GCS_CHI_0_SUM: a sum against the principal character is the sum over all  *)
(* n <= x without the sum over the n that are not prime to q.                *)
(* ------------------------------------------------------------------------- *)

let GCS_CHI_0_SUM = prove
 (`!q x f. vsum {n | 1 <= n /\ &n <= x} (\n. chi_0 q n * Cx(f n)) =
           Cx(sum {n | 1 <= n /\ &n <= x} f -
              sum {n | 1 <= n /\ &n <= x /\ ~coprime(n,q)} f)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{n | 1 <= n /\ &n <= x /\ ~coprime(n,q)} =
    {n | n IN {n | 1 <= n /\ &n <= x} /\ ~coprime(n,q)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
  REWRITE_TAC[SUM_RESTRICT_SET] THEN
  SIMP_TAC[GSYM SUM_SUB; FINITE_NUM_RANGE_LE; GSYM VSUM_CX] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[chi_0] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; REAL_SUB_RZERO;
                  REAL_SUB_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The sums of chi_0(n) mangoldt(n), for every modulus q >= 1.               *)
(*                                                                           *)
(* GCS_NONCOPRIME_BOUND: PSI_NONCOPRIME for a sequence f between 0 and       *)
(* mangoldt, with 2 for 1 / log 2: the sum of f over the n <= x that are not *)
(* prime to q lies between 0 and 2 log q log x.                              *)
(* GCS_PSI_PRINCIPAL: the sum over n <= x is x + O(sqrt(x) log(q x)^2), by   *)
(* VON_KOCH_PSI and GCS_NONCOPRIME_BOUND: log(q x) = log q + log x, and      *)
(* 2 log q log x <= (log q + log x)^2.                                       *)
(* GCS_CESARO_PRINCIPAL: with the weights 1 - n/x it is                      *)
(* x/2 + O(sqrt(x) log(2 q)), by RH_PSI_CESARO divided by x and              *)
(* GCS_NONCOPRIME_BOUND: the weights are between 0 and 1, and                *)
(* log x <= 2 sqrt(x) (LOG_POW_LE_SQRT), log(2 q) = log 2 + log q >= 1/2.    *)
(* ------------------------------------------------------------------------- *)

let GCS_NONCOPRIME_BOUND = prove
 (`!q x f. 1 <= q /\ &1 <= x /\
           (!n. 1 <= n /\ &n <= x ==> &0 <= f n /\ f n <= mangoldt n)
           ==> &0 <= sum {n | 1 <= n /\ &n <= x /\ ~coprime(n,q)} f /\
               sum {n | 1 <= n /\ &n <= x /\ ~coprime(n,q)} f
               <= &2 * log(&q) * log x`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {n | 1 <= n /\ &n <= x /\ ~coprime(n,q)} mangoldt` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{n | 1 <= n /\ &n <= x}` THEN
    REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN SET_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `log(&q) / log(&2) * log x` THEN
  ASM_SIMP_TAC[PSI_NONCOPRIME; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[LOG_POS] THEN
  MP_TAC LOG_2_BOUNDS THEN
  SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 / &2 <= l ==> &0 < l`] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `&0 <= b * (&2 * l - &1) ==> b <= (&2 * b) * l`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC);;

let GCS_PSI_PRINCIPAL = prove
 (`?C. !q x. 1 <= q /\ &2 <= x
             ==> norm(vsum {n | 1 <= n /\ &n <= x}
                           (\n. chi_0 q n * Cx(mangoldt n)) - Cx x)
                 <= C * sqrt x * log(&q * x) pow 2`,
  X_CHOOSE_TAC `C:real` VON_KOCH_PSI THEN EXISTS_TAC `abs C + &2` THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GCS_CHI_0_SUM; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`q:num`; `x:real`; `mangoldt`] GCS_NONCOPRIME_BOUND) THEN
  ASM_SIMP_TAC[MANGOLDT_POS_LE; REAL_LE_REFL;
               REAL_ARITH `&2 <= x ==> &1 <= x`] THEN
  SUBGOAL_THEN
   `log(&q * x) = log(&q) + log x /\
    &0 <= log(&q) /\ &0 <= log x /\ &1 <= sqrt x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; REAL_OF_NUM_LE;
                 REAL_ARITH `&2 <= x ==> &1 <= x`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL
   [`C:real`; `sqrt x * log x pow 2`;
    `sqrt x * (log(&q) + log x) pow 2`] REAL_LE_LMUL_ABS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ALL_TAC; MATCH_MP_TAC REAL_POW_LE2]] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(&q) * log x /\
    &0 <= (sqrt x - &1) * (log(&q) + log x) pow 2`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `log(&q)` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `log x` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let GCS_CESARO_PRINCIPAL = prove
 (`?C. !q x. 1 <= q /\ &1 <= x
             ==> norm(vsum {n | 1 <= n /\ &n <= x}
                           (\n. chi_0 q n * Cx(mangoldt n) *
                                Cx(&1 - &n / x)) - Cx(x / &2))
                 <= C * sqrt x * log(&2 * &q)`,
  X_CHOOSE_TAC `C:real` RH_PSI_CESARO THEN EXISTS_TAC `&2 * abs C + &8` THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM CX_MUL; GCS_CHI_0_SUM; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `&0 < x /\ &1 <= &q` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `x:real`; `\n. mangoldt n * (&1 - &n / x)`]
    GCS_NONCOPRIME_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    MP_TAC(SPEC `n:num` MANGOLDT_POS_LE) THEN
    SUBGOAL_THEN `&0 <= &n / x /\ &n / x <= &1` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ;
                   REAL_MUL_LID];
      ALL_TAC] THEN
    SPEC_TAC(`&n / x`,`y:real`) THEN GEN_TAC THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(sum {n | 1 <= n /\ &n <= x} (\n. mangoldt n * (&1 - &n / x)) -
        x / &2) <= abs C * sqrt x`
  MP_TAC THENL
   [SUBGOAL_THEN
     `sum {n | 1 <= n /\ &n <= x} (\n. mangoldt n * (&1 - &n / x)) - x / &2 =
      inv x * (sum {n | 1 <= n /\ &n <= x} (\n. mangoldt n * (x - &n)) -
               x pow 2 / &2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_SUB_LDISTRIB; GSYM SUM_LMUL] THEN BINOP_TAC THENL
       [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC[] THEN REPEAT STRIP_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_MUL; REAL_ABS_INV;
                 REAL_ARITH `&0 < x ==> abs x = x`] THEN
    TRANS_TAC REAL_LE_TRANS `inv x * C * x * sqrt x` THEN
    ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    ASM_SIMP_TAC[REAL_FIELD `&0 < x ==> inv x * C * x * s = C * s`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `log(&2 * &q) = log(&2) + log(&q) /\ &0 <= log(&q) /\ &0 <= sqrt x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS; SQRT_POS_LE; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`1`; `x:real`] LOG_POW_LE_SQRT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_POW_1; REAL_MUL_RID] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `log(&q) * log x <= log(&q) * &2 * sqrt x /\
    &0 <= (abs C * sqrt x) * (&2 * (log(&2) + log(&q)) - &1) /\
    &0 <= sqrt x * log(&2) /\ &0 <= sqrt x * log(&q)`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MP_TAC LOG_2_BOUNDS THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_ABS_POS;
               REAL_ARITH `&1 / &2 <= l ==> &0 <= l`] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* GCS_CESARO_CHARACTERS: for a finite set X of characters modulo q that     *)
(* contains chi_0 q, and coefficients k(c) with |k(c)| <= 1, the sum over    *)
(* the c in X of k(c) times the sum of c(n) Lambda(n) (1 - n/x) over the     *)
(* n <= x differs from k(chi_0 q) x/2 by at most |X| C sqrt(x) log(2 q). Let *)
(* C1 and C2 be the constants of GCS_CESARO_PRINCIPAL and                    *)
(* GRH_CESARO_CHARACTER; the constant is |C1| + |C2|. The term               *)
(* k(chi_0 q) x/2 is written as a sum over X with one term (VSUM_DELTA), and *)
(* the norm of the sum of the differences is at most |X| times a bound for   *)
(* each of them (VSUM_NORM_BOUND). The difference at chi_0 q is k(chi_0 q)   *)
(* times a number of absolute value at most C1 sqrt(x) log(2 q)              *)
(* (GCS_CESARO_PRINCIPAL), and at every other c it is k(c) times a sum of    *)
(* absolute value at most C2 sqrt(x) log q (GRH_CESARO_CHARACTER), where     *)
(* 0 <= log q <= log(2 q).                                                   *)
(* ------------------------------------------------------------------------- *)

let GCS_CESARO_CHARACTERS = prove
 (`?C. !q X k x.
        1 <= q /\ FINITE X /\ chi_0 q IN X /\
        (!c. c IN X ==> dirichlet_character q c /\ norm(k c) <= &1) /\
        &1 <= x
        ==> norm(vsum X (\c. k c * vsum {n | 1 <= n /\ &n <= x}
                                     (\n. c n * Cx(mangoldt n) *
                                          Cx(&1 - &n / x))) -
                 k(chi_0 q) * Cx(x / &2))
            <= &(CARD X) * C * sqrt x * log(&2 * &q)`,
  X_CHOOSE_THEN `C1:real` (LABEL_TAC "prin") GCS_CESARO_PRINCIPAL THEN
  X_CHOOSE_THEN `C2:real` (LABEL_TAC "nonp") GRH_CESARO_CHARACTER THEN
  EXISTS_TAC `abs C1 + abs C2` THEN
  MAP_EVERY X_GEN_TAC
   [`q:num`; `X:(num->complex)->bool`; `k:(num->complex)->complex`;
    `x:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= sqrt x /\ &0 <= log(&q) /\ log(&q) <= log(&2 * &q)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `k(chi_0 q) * Cx(x / &2) =
    vsum X (\c:num->complex.
              if c = chi_0 q then k(chi_0 q) * Cx(x / &2) else vec 0)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[VSUM_DELTA]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_SUB] THEN
  MATCH_MP_TAC VSUM_NORM_BOUND THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:num->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm((k:(num->complex)->complex) c) <= &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_SUB_LDISTRIB; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a * n <= &1 * n /\ n <= b ==> a * n <= b`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    REMOVE_THEN "prin" (MP_TAC o SPECL [`q:num`; `x:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_SUB_RZERO; COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH
     `a * n <= &1 * n /\ n <= b ==> a * n <= b`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      ALL_TAC] THEN
    REMOVE_THEN "nonp" (MP_TAC o SPECL
     [`q:num`; `c:num->complex`; `x:real`]) THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs C2 * sqrt x * log(&q)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL] THEN REAL_ARITH_TAC]]);;

prioritize_real();;
prioritize_num();;
