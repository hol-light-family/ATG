(* ========================================================================= *)
(* Two sums over the pairs of the zeros of the Riemann zeta function, with   *)
(* the square of 1 + |g - h| in the denominator: the pairs of the zeros up   *)
(* to a height Z, and the pairs of the zeros above it with the weights       *)
(* 1 / |rho|.                                                                *)
(*                                                                           *)
(*   ZLH_LOW_PAIRS                                                           *)
(*     |- ?C. !Z S.                                                          *)
(*            &0 <= Z /\                                                     *)
(*            S SUBSET {g | abs g <= Z /\                                    *)
(*                          riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}  *)
(*            ==> sum S                                                      *)
(*                 (\g. sum S                                                *)
(*                       (\h. &(minimal k.                                   *)
(*                                ~(higher_complex_derivative k              *)
(*                                    riemann_zeta                           *)
(*                                    (Cx(&1 / &2) + ii * Cx g) =            *)
(*                                  Cx(&0))) *                               *)
(*                            &(minimal k.                                   *)
(*                                ~(higher_complex_derivative k              *)
(*                                    riemann_zeta                           *)
(*                                    (Cx(&1 / &2) + ii * Cx h) =            *)
(*                                  Cx(&0))) /                               *)
(*                            (&1 + abs(g - h)) pow 2))                      *)
(*                <= C * (Z + &1) * log(Z + &2) pow 2                        *)
(*   ZLH_HIGH_PAIRS                                                          *)
(*     |- ?C. !Z T S.                                                        *)
(*            &0 <= Z /\                                                     *)
(*            S SUBSET {g | Z < abs g /\ abs g <= T /\                       *)
(*                          riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}  *)
(*            ==> sum S                                                      *)
(*                 (\g. sum S                                                *)
(*                       (\h. &(minimal k.                                   *)
(*                                ~(higher_complex_derivative k              *)
(*                                    riemann_zeta                           *)
(*                                    (Cx(&1 / &2) + ii * Cx g) =            *)
(*                                  Cx(&0))) *                               *)
(*                            &(minimal k.                                   *)
(*                                ~(higher_complex_derivative k              *)
(*                                    riemann_zeta                           *)
(*                                    (Cx(&1 / &2) + ii * Cx h) =            *)
(*                                  Cx(&0))) /                               *)
(*                            (norm(Cx(&1 / &2) + ii * Cx g) *               *)
(*                             norm(Cx(&1 / &2) + ii * Cx h) *               *)
(*                             (&1 + abs(g - h)) pow 2)))                    *)
(*                <= C * log(Z + &2) pow 2 / (Z + &1)                        *)
(*                                                                           *)
(* In the usual notation. The real numbers g with zeta(1/2 + i g) = 0 are    *)
(* called ordinates, as in Extras/zero_ordinates.ml; rho = 1/2 + i g is the  *)
(* zero, and m(g) is its order, the least k such that the k-th derivative of *)
(* zeta at rho is not 0. There is a constant C such that for every Z >= 0    *)
(* and every set S of ordinates g with |g| <= Z the sum over the pairs g, h  *)
(* in S of                                                                   *)
(*   m(g) m(h) / (1 + |g - h|)^2                                             *)
(* is at most C (Z + 1) log^2(Z + 2). And there is a constant C such that    *)
(* for all Z >= 0 and T and every set S of ordinates g with Z < |g| <= T the *)
(* sum over the pairs g, h in S of                                           *)
(*   m(g) m(h) / (|rho| |rho'| (1 + |g - h|)^2),   rho' = 1/2 + i h,         *)
(* is at most C log^2(Z + 2) / (Z + 1). The second bound does not depend on  *)
(* T: the double series over the pairs of the zeros above the height Z       *)
(* converges, and its sum is at most of that size.                           *)
(*                                                                           *)
(* These are the two sums over the pairs of the zeros in the proof of the    *)
(* mean square estimate for the primes in short intervals, which bounds the  *)
(* integral of (psi(x + h) - psi(x) - h)^2 over [X,2X] (A. Selberg (1943);   *)
(* Extras/selberg_mean_square.ml has the statement and its range). There the *)
(* ordinates are split at the height Z = X / h, and the mean value lemma     *)
(* CM_MEAN_SQUARE of Extras/zero_pair_sums.ml, which has the square of       *)
(* 1 + |g - h|, is used for the sum of m(g) y^rho over the ordinates up to   *)
(* Z, where it gives the first sum, and for the sum of m(g) y^rho / rho over *)
(* the ordinates above Z, where it gives the second. See H. L. Montgomery    *)
(* and R. C. Vaughan, Multiplicative number theory I, chapter 13, and, for   *)
(* the mean square of the primes in short intervals, B. Saffari and          *)
(* R. C. Vaughan, "On the fractional parts of x/n and related sequences.     *)
(* II", Annales de l'Institut Fourier 27 (1977), no. 2, 1-30. Both           *)
(* statements say only that a constant exists.                               *)
(*                                                                           *)
(* The statements have no hypothesis. They are about the zeros on the        *)
(* critical line; in the books they are statements about all the zeros in    *)
(* the critical strip that need no hypothesis, consequences of the count of  *)
(* the zeros in intervals of length one. The proofs here take that count     *)
(* from Extras/von_koch_contour.ml (VK_LD_ZERO_RING), for the zeros of the   *)
(* function (s - 1) zeta(s) in the half-plane Re s > 0, which lie on the     *)
(* line Re s = 1/2 by the Riemann hypothesis (VK_XI_ZERO_HALF of             *)
(* Extras/von_koch_zeta.ml, from RH_MAIN_RIEMANN_HYPOTHESIS of               *)
(* RH/riemann_hypothesis.ml, a theorem of this repository). In the           *)
(* statements:                                                               *)
(*                                                                           *)
(* - Cx embeds the real numbers in the complex numbers and ii is the         *)
(*   imaginary unit; riemann_zeta is the zeta function of HOL Light          *)
(*   (Multivariate/zeta.ml); minimal k. P k is the least natural number k    *)
(*   with P k, and higher_complex_derivative k f z is the k-th derivative of *)
(*   f at z.                                                                 *)
(* - S is any set of ordinates in the range. It is finite, as the ordinates  *)
(*   g with |g| <= T are finitely many (CM_ORDINATES_FINITE of               *)
(*   Extras/zero_pair_sums.ml), so that the sums are sums over S.            *)
(* - Z >= 0 is needed: for -2 < Z < -1 the right sides would be negative.    *)
(*                                                                           *)
(* The proofs, in the order of the file.                                     *)
(*                                                                           *)
(* The rings. The zeros are counted in the rings k <= |Im z| < k + 1,        *)
(* k = 0, 1, 2, ..., as in Extras/zero_pair_sums.ml. Let f be an admissible  *)
(* function (vk_admissible m K f of Extras/von_koch_zeta.ml; the function    *)
(* (s - 1) zeta(s) is admissible with m = 2 and K = 12) whose zeros in the   *)
(* half-plane Re s > 0 lie on the line Re s = 1/2, with the orders           *)
(* m(z) = vk_order f z, and let                                              *)
(* b(n) = C0 (log K + (m + 1) log(n + 2)), so that                           *)
(* 0 <= b(n) <= 2 C0 (log K + m + 1) log(n + 2), as log(n + 2) >= 1/2        *)
(* (ZLH_RING_LOG). The sum of m(z) over the zeros z in the ring k is at most *)
(* b(k + 1), and the sum of m(z) / |z| is at most b(k + 1) / (k + 1)         *)
(* (VK_LD_ZERO_RING). If the sum of a weight q(z) >= 0 over the ring k is at *)
(* most a(k + 1), where a(n) >= 0, then the sum over the pairs z, w of the   *)
(* zeros with M <= |Im z|, |Im w| < N of q(z) q(w) / (1 + |Im z - Im w|)^2   *)
(* is at most                                                                *)
(*   the sum over n, j = M + 1, ..., N of 4 a(n) a(j) / (1 + |n - j|)^2      *)
(* (CM_RING_PAIRS of Extras/zero_pair_sums.ml), and this is at most 24 times *)
(* the sum of a(n)^2 over n = M + 1, ..., N (ZLH_PAIR_SQUARE_SERIES): for    *)
(* a(n) a(j) is at most (a(n)^2 + a(j)^2) / 2, the two halves give the same  *)
(* sum, and the sum over j of 1 / (1 + |n - j|)^2 is at most 6               *)
(* (ZLH_SQUARE_SHIFT, from CM_PAIR_SHIFT of Extras/zero_pair_sums.ml).       *)
(*                                                                           *)
(* The low pairs. Here q(z) = m(z), a = b and M = 0. For n = 1, ..., N the   *)
(* number b(n)^2 is at most 4 C0^2 (log K + m + 1)^2 log^2(N + 2). So the    *)
(* sum over the pairs z, w with |Im z|, |Im w| < N of                        *)
(* m(z) m(w) / (1 + |Im z - Im w|)^2 is at most                              *)
(* C (log K + m + 1)^2 N log^2(N + 2) (ZLH_LOW_PAIRS_ADMISSIBLE).            *)
(*                                                                           *)
(* The high pairs. Here q(z) = m(z) / |z| and a(n) = b(n) / n, so that       *)
(* a(n)^2 is at most 4 C0^2 (log K + m + 1)^2 log^2(n + 2) / n^2. For a real *)
(* number u >= 1,                                                            *)
(*   log^2(u + 2) / u^2 <= 2 (F(u) - F(u + 1)),                              *)
(*   F(u) = (log^2(u + 2) + 2 log(u + 2) + 2) / u                            *)
(* (ZLH_LOG_SQUARE_STEP), so that the sum of log^2(n + 2) / n^2 over         *)
(* n = M + 1, ..., N telescopes to at most                                   *)
(* 2 F(M + 1) <= 40 log^2(M + 2) / (M + 1) (ZLH_LOG_SQUARE_TAIL). So the sum *)
(* over the pairs z, w with M <= |Im z|, |Im w| < N of                       *)
(* m(z) m(w) / (|z| |w| (1 + |Im z - Im w|)^2) is at most                    *)
(* C (log K + m + 1)^2 log^2(M + 2) / (M + 1), whatever N is                 *)
(* (ZLH_HIGH_PAIRS_ADMISSIBLE).                                              *)
(*                                                                           *)
(* The ordinates. The function (s - 1) zeta(s), rh_zeta_continuation of      *)
(* RH/rh_rational.ml, is admissible, and its zeros in the half-plane         *)
(* Re s > 0 lie on the line (VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF of            *)
(* Extras/von_koch_zeta.ml). For every condition on the height, a sum over   *)
(* the pairs of a set of ordinates with that condition is at most the sum    *)
(* over the pairs of the zeros of this function with it                      *)
(* (CM_ZERO_PAIRS_ORDINATES of Extras/zero_pair_sums.ml). For the first      *)
(* statement the condition is |y| < M + 1, where M is the natural number     *)
(* with M <= Z < M + 1 (FLOOR_POS and FLOOR of HOL Light): then              *)
(* M + 1 <= Z + 1 and log(M + 3) <= 2 log(Z + 2). For the second it is       *)
(* M <= |y| < N with the same M and a natural number N > T: then             *)
(* log(M + 2) <= log(Z + 2) and 1 / (M + 1) <= 2 / (Z + 1).                  *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   ZLH_SQUARE_SHIFT           the sum over j of 1 / (1 + |n - j|)^2 is at  *)
(*                              most 6                                       *)
(*   ZLH_PAIR_SQUARE_SERIES     the double sum of                            *)
(*                              4 a(n) a(j) / (1 + |n - j|)^2 is at most 24  *)
(*                              times the sum of a(n)^2                      *)
(*   ZLH_RING_LOG               log K + (m + 1) log(n + 2) is at least 0 and *)
(*                              at most 2 (log K + m + 1) log(n + 2)         *)
(*   ZLH_LOW_PAIRS_ADMISSIBLE   the pairs of the zeros with |Im z| < N of an *)
(*                              admissible function whose zeros lie on the   *)
(*                              line                                         *)
(*   ZLH_LOG_SQUARE_STEP        log^2(u + 2) / u^2 <= 2 (F(u) - F(u + 1))    *)
(*   ZLH_LOG_SQUARE_TAIL        the sum of log^2(n + 2) / n^2 over n > M is  *)
(*                              at most 40 log^2(M + 2) / (M + 1)            *)
(*   ZLH_HIGH_PAIRS_ADMISSIBLE  the pairs of the zeros with                  *)
(*                              M <= |Im z| < N of such a function, with the *)
(*                              weights 1 / |z|                              *)
(*                                                                           *)
(* Needs: Extras/zero_pair_sums.ml (CM_RING_PAIRS, CM_PAIR_SHIFT,            *)
(* CM_ZERO_PAIRS_ORDINATES) and, in its load, Extras/von_koch_contour.ml     *)
(* (VK_LD_ZERO_RING, VK_ZEROS_FINITE), Extras/von_koch_zeta.ml               *)
(* (vk_admissible, vk_order, VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF,              *)
(* VK_XI_ORDER), RH/rh_primes_zeta.ml (rh_primes_zeta_order) and             *)
(* RH/rh_rational.ml (rh_zeta_continuation). Of HOL Light, all in that load: *)
(* Examples/mangoldt.ml (LOG_2_BOUNDS), ANT/algmisc.ml (REAL_LE_LMUL_ABS),   *)
(* Library/floor.ml (FLOOR, FLOOR_POS), Multivariate/transcendentals.ml      *)
(* (LOG_LE, LOG_DIV, LOG_POW, LOG_MONO_LE_IMP, LOG_POS; RPOW_MONO_LE and     *)
(* RPOW_POW) and the core (SUM_DIFFS, SUM_BOUND, SUM_SWAP_NUMSEG,            *)
(* SUM_SUBSET_SIMPLE, REAL_POW_LE2, REAL_LE_MUL2).                           *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/zero_pair_sums.ml";;
type_invention_error := false;;
needs "Extras/von_koch_contour.ml";;
type_invention_error := false;;
needs "Extras/von_koch_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_primes_zeta.ml";;
type_invention_error := false;;
needs "RH/rh_rational.ml";;
type_invention_error := false;;
needs "Examples/mangoldt.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sum of 1 / (1 + |n - j|)^2 over the natural numbers j = M + 1, ..., N *)
(* is at most 6, for all n, M and N: each term is at most                    *)
(* (1 + |n - j|)^(-3/2), and the sum of these numbers over j = 1, ..., N is  *)
(* at most 6 (CM_PAIR_SHIFT of Extras/zero_pair_sums.ml).                    *)
(* ------------------------------------------------------------------------- *)

let ZLH_SQUARE_SHIFT = prove
 (`!n M N. sum(M + 1..N) (\j. inv(&1 + abs(&n - &j)) pow 2) <= &6`,
  REPEAT GEN_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..N) (\j. inv((&1 + abs(&n - &j)) rpow (&3 / &2)))` THEN
  REWRITE_TAC[CM_PAIR_SHIFT] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(M + 1..N) (\j. inv((&1 + abs(&n - &j)) rpow (&3 / &2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    REWRITE_TAC[REAL_POW_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    SUBGOAL_THEN `&1 <= &1 + abs(&n - &j)` ASSUME_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`&3 / &2`; `&2`; `&1 + abs(&n - &j)`] RPOW_MONO_LE) THEN
      ASM_REWRITE_TAC[RPOW_POW] THEN DISCH_THEN MATCH_MP_TAC THEN
      CONV_TAC REAL_RAT_REDUCE_CONV];
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[FINITE_NUMSEG; SUBSET_NUMSEG] THEN CONJ_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The double sum. For every sequence a of real numbers the sum over         *)
(* n, j = M + 1, ..., N of a(n) a(j) 2^2 / (1 + |n - j|)^2 is at most 24     *)
(* times the sum of a(n)^2 over n = M + 1, ..., N. For a(n) a(j) is at most  *)
(* (a(n)^2 + a(j)^2) / 2, the two halves give the same sum, by the symmetry  *)
(* of the other factor, and the sum of 4 / (1 + |n - j|)^2 over j is at most *)
(* 24 (ZLH_SQUARE_SHIFT).                                                    *)
(* ------------------------------------------------------------------------- *)

let ZLH_PAIR_SQUARE_SERIES = prove
 (`!a M N.
        sum(M + 1..N)
         (\n. a n * sum(M + 1..N)
                (\j. a j * &2 pow 2 * inv(&1 + abs(&n - &j)) pow 2))
        <= &24 * sum(M + 1..N) (\n. a n pow 2)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REAL_ARITH `&2 pow 2 = &4`; GSYM SUM_LMUL] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(M + 1..N) (\n. sum(M + 1..N) (\j.
        a n pow 2 * &4 * inv(&1 + abs(&n - &j)) pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `!s'. &2 * x <= s + s' /\ s' = s ==> x <= s`) THEN
    EXISTS_TAC
     `sum(M + 1..N) (\n. sum(M + 1..N) (\j.
          a j pow 2 * &4 * inv(&1 + abs(&n - &j)) pow 2))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM SUM_ADD_NUMSEG; GSYM SUM_LMUL] THEN
      MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH
       `&0 <= k * (x - y) pow 2
        ==> &2 * x * y * &4 * k <= x pow 2 * &4 * k + y pow 2 * &4 * k`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2];
      GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
      REWRITE_TAC[] THEN
      SUBST1_TAC(SPECL [`&j`; `&n`] REAL_ABS_SUB) THEN REFL_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  REWRITE_TAC[SUM_LMUL; REAL_ARITH
   `q * &4 * s <= &24 * q <=> q * s <= q * &6`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  REWRITE_TAC[REAL_LE_POW_2; ZLH_SQUARE_SHIFT]);;

(* ------------------------------------------------------------------------- *)
(* The logarithms of the count. For K >= 1 and natural numbers m and n the   *)
(* number log K + (m + 1) log(n + 2) is at least 0 and at most               *)
(* 2 (log K + m + 1) log(n + 2): log K >= 0, and log(n + 2) >= log 2 >= 1/2  *)
(* (LOG_2_BOUNDS).                                                           *)
(* ------------------------------------------------------------------------- *)

let ZLH_RING_LOG = prove
 (`!m K n. &1 <= K
           ==> &0 <= log K + (&m + &1) * log(&n + &2) /\
               log K + (&m + &1) * log(&n + &2)
               <= &2 * (log K + &m + &1) * log(&n + &2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 / &2 <= log(&n + &2)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&2)` THEN CONJ_TAC THENL
     [MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`log K`; `&2 * log(&n + &2) - &1`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&m + &1`; `log(&n + &2)`] REAL_LE_MUL) THEN
  MP_TAC(SPEC `K:real` LOG_POS) THEN MP_TAC(SPEC `m:num` REAL_POS) THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The low pairs for an admissible function f (vk_admissible of              *)
(* Extras/von_koch_zeta.ml) whose zeros in the half-plane Re s > 0 lie on    *)
(* the line Re s = 1/2: the sum over the pairs z, w of such zeros with       *)
(* |Im z|, |Im w| < N of m(z) m(w) / (1 + |Im z - Im w|)^2, with the orders  *)
(* m = vk_order f, is at most C (log K + m + 1)^2 N log^2(N + 2). For the    *)
(* sum of m(z) over the zeros z with k <= |Im z| < k + 1 is at most          *)
(* a(k + 1), a(n) = C0 (log K + (m + 1) log(n + 2)) (VK_LD_ZERO_RING of      *)
(* Extras/von_koch_contour.ml). So the rings add up (CM_RING_PAIRS of        *)
(* Extras/zero_pair_sums.ml with the weight m(z), e = 2 and M = 0) to the    *)
(* double sum of ZLH_PAIR_SQUARE_SERIES, which is at most 24 times the sum   *)
(* of a(n)^2 over n = 1, ..., N; and for these n                             *)
(* 0 <= a(n) <= 2 C0 (log K + m + 1) log(N + 2), by ZLH_RING_LOG.            *)
(* ------------------------------------------------------------------------- *)

let ZLH_LOW_PAIRS_ADMISSIBLE = prove
 (`?C. !m K f.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
        ==> !N. sum {z | f z = Cx(&0) /\ &0 < Re z /\ abs(Im z) < &N}
                    (\z. sum {w | f w = Cx(&0) /\ &0 < Re w /\
                                  abs(Im w) < &N}
                             (\w. &(vk_order f z) * &(vk_order f w) /
                                  (&1 + abs(Im z - Im w)) pow 2))
                <= C * (log K + &m + &1) pow 2 * &N * log(&N + &2) pow 2`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_ZERO_RING THEN
  EXISTS_TAC `&96 * C pow 2` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `N:num` THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ring") THEN
  ABBREV_TAC `a = \n:num. C * (log K + (&m + &1) * log(&n + &2))` THEN
  SUBGOAL_THEN
   `!n. &0 <= (a:num->real) n /\
        a n <= C * &2 * (log K + &m + &1) * log(&n + &2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "a" THEN
    MP_TAC(SPECL [`m:num`; `K:real`; `n:num`] ZLH_RING_LOG) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_LMUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `\z:complex. &(vk_order f z)`; `a:num->real`;
    `2`; `0`; `N:num`] CM_RING_PAIRS) THEN
  ASM_REWRITE_TAC[REAL_POS; LE_0; ADD_CLAUSES; REAL_ABS_POS] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REMOVE_THEN "ring" (MP_TAC o SPEC `k:num`) THEN EXPAND_TAC "a" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD;
                REAL_ARITH `(k + &1) + &2 = k + &3`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x = x' /\ y <= z ==> x' <= y ==> x <= z`) THEN
  CONJ_TAC THENL [REWRITE_TAC[real_div; REAL_POW_INV]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&24 * sum(1..N) (\n. (a:num->real) n pow 2)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`a:num->real`; `0`; `N:num`] ZLH_PAIR_SQUARE_SERIES) THEN
    REWRITE_TAC[ADD_CLAUSES];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`1..N`; `\n. (a:num->real) n pow 2`;
    `(C * &2 * (log K + &m + &1) * log(&N + &2)) pow 2`] SUM_BOUND) THEN
  REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; IN_NUMSEG] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `C * &2 * (log K + &m + &1) * log(&n + &2)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_POS] THEN
      MP_TAC(SPEC `K:real` LOG_POS) THEN MP_TAC(SPEC `m:num` REAL_POS) THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o
        GEN_REWRITE_RULE I [GSYM REAL_OF_NUM_LE])) THEN
      REAL_ARITH_TAC];
    REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A step for the tail. For a real number u >= 1,                            *)
(*   log^2(u + 2) / u^2 <= 2 (F(u) - F(u + 1)),                              *)
(*   F(u) = (log^2(u + 2) + 2 log(u + 2) + 2) / u.                           *)
(* For put L = log(u + 2) and d = log(u + 3) - L. Then 0 <= d <= 1 / (u + 2) *)
(* (LOG_LE), and the difference of the two sides, multiplied by u^2 (u + 1), *)
(* is                                                                        *)
(*   L^2 (u - 1) + 4 u L (1 - u d) + 2 u (2 (1 - u d) - u d^2),              *)
(* in which no term is negative, as u d + 2 d <= 1.                          *)
(* ------------------------------------------------------------------------- *)

let ZLH_LOG_SQUARE_STEP = prove
 (`!u. &1 <= u
       ==> log(u + &2) pow 2 / u pow 2
           <= &2 * ((log(u + &2) pow 2 + &2 * log(u + &2) + &2) / u -
                    (log((u + &1) + &2) pow 2 + &2 * log((u + &1) + &2) +
                     &2) /
                    (u + &1))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `L = log(u + &2)` THEN
  ABBREV_TAC `d = log((u + &1) + &2) - L` THEN
  SUBGOAL_THEN `log((u + &1) + &2) = L + d` SUBST1_TAC THENL
   [EXPAND_TAC "d" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= L /\ &0 <= d /\ u * d + &2 * d <= &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "L" THEN MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "d" THEN EXPAND_TAC "L" THEN REWRITE_TAC[REAL_SUB_LE] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `d <= inv(u + &2)` ASSUME_TAC THENL
       [EXPAND_TAC "d" THEN EXPAND_TAC "L" THEN
        MP_TAC(SPEC `inv(u + &2)` LOG_LE) THEN
        ANTS_TAC THENL
         [REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `&1 + inv(u + &2) = ((u + &1) + &2) / (u + &2)`
        SUBST1_TAC THENL
         [UNDISCH_TAC `&1 <= u` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
        ASM_SIMP_TAC[LOG_DIV; REAL_ARITH `&1 <= u ==> &0 < (u + &1) + &2`;
                     REAL_ARITH `&1 <= u ==> &0 < u + &2`];
        MP_TAC(SPECL [`d:real`; `inv(u + &2)`; `u + &2`] REAL_LE_RMUL) THEN
        ASM_SIMP_TAC[REAL_MUL_LINV;
                     REAL_ARITH `&1 <= u ==> ~(u + &2 = &0)`] THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y - x ==> x <= y`) THEN
  SUBGOAL_THEN
   `&2 * ((L pow 2 + &2 * L + &2) / u -
          ((L + d) pow 2 + &2 * (L + d) + &2) / (u + &1)) -
    L pow 2 / u pow 2 =
    (L pow 2 * (u - &1) + &4 * (u * L) * (&1 - u * d) +
     &2 * u * (&2 * (&1 - u * d) - (u * d) * d)) /
    (u pow 2 * (u + &1))`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&1 <= u` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MP_TAC(SPECL [`&1 - u * d`; `d:real`] REAL_LE_MUL) THEN
        ASM_REAL_ARITH_TAC]];
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The tail of the series of log^2(n + 2) / n^2. For natural numbers M and N *)
(* the sum over n = M + 1, ..., N is at most 40 log^2(M + 2) / (M + 1): by   *)
(* ZLH_LOG_SQUARE_STEP the sum telescopes (SUM_DIFFS) to at most             *)
(* 2 F(M + 1), and F(M + 1) <= 20 log^2(M + 2) / (M + 1), as                 *)
(* log(M + 3) <= 2 log(M + 2) and log(M + 2) >= 1/2.                         *)
(* ------------------------------------------------------------------------- *)

let ZLH_LOG_SQUARE_TAIL = prove
 (`!M N. sum(M + 1..N) (\n. log(&n + &2) pow 2 / &n pow 2)
         <= &40 * log(&M + &2) pow 2 / (&M + &1)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC
   `ph = \n. (log(&n + &2) pow 2 + &2 * log(&n + &2) + &2) / &n` THEN
  SUBGOAL_THEN `!n. &0 <= (ph:num->real) n` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "ph" THEN MATCH_MP_TAC REAL_LE_DIV THEN
    REWRITE_TAC[REAL_POS] THEN
    MP_TAC(SPEC `log(&n + &2)` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `&n + &2` LOG_POS) THEN MP_TAC(SPEC `n:num` REAL_POS) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `L = log(&M + &2)` THEN
  SUBGOAL_THEN `&1 / &2 <= L` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN TRANS_TAC REAL_LE_TRANS `log(&2)` THEN CONJ_TAC THENL
     [MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN MP_TAC(SPEC `M:num` REAL_POS) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ph:num->real)(M + 1) <= &20 * L pow 2 / (&M + &1)`
  ASSUME_TAC THENL
   [EXPAND_TAC "ph" THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[REAL_ARITH `&20 * x / y = (&20 * x) / y`] THEN
    REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (y - x) * z ==> x * z <= y * z`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [ALL_TAC;
      REWRITE_TAC[REAL_LE_INV_EQ] THEN MP_TAC(SPEC `M:num` REAL_POS) THEN
      REAL_ARITH_TAC] THEN
    SUBGOAL_THEN
     `&0 <= log((&M + &1) + &2) /\ log((&M + &1) + &2) <= &2 * L`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN MP_TAC(SPEC `M:num` REAL_POS) THEN
        REAL_ARITH_TAC;
        EXPAND_TAC "L" THEN
        TRANS_TAC REAL_LE_TRANS `log((&M + &2) pow 2)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
          MP_TAC(SPEC `M:num` REAL_POS) THEN
          MP_TAC(SPEC `&M` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
          SIMP_TAC[LOG_POW; REAL_ARITH `&0 <= m ==> &0 < m + &2`; REAL_POS;
                   REAL_LE_REFL]]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`2`; `log((&M + &1) + &2)`; `&2 * L`] REAL_POW_LE2) THEN
    ASM_REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MP_TAC(SPECL [`L:real`; `&2 * L - &1`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(M + 1..N) (\n. &2 * ((ph:num->real) n - ph(n + 1)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN EXPAND_TAC "ph" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    MATCH_MP_TAC ZLH_LOG_SQUARE_STEP THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL; SUM_DIFFS] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `N + 1`) THEN
  SUBGOAL_THEN `&0 <= &20 * L pow 2 / (&M + &1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPEC `M:num` REAL_POS) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The high pairs for an admissible function f whose zeros in the half-plane *)
(* Re s > 0 lie on the line Re s = 1/2: the sum over the pairs z, w of such  *)
(* zeros with M <= |Im z|, |Im w| < N of                                     *)
(* m(z) m(w) / (|z| |w| (1 + |Im z - Im w|)^2) is at most                    *)
(* C (log K + m + 1)^2 log^2(M + 2) / (M + 1), whatever N is. For the sum of *)
(* m(z) / |z| over the zeros z with k <= |Im z| < k + 1 is at most           *)
(* a(k + 1), where now a(n) = C0 (log K + (m + 1) log(n + 2)) / n            *)
(* (VK_LD_ZERO_RING). So the rings add up (CM_RING_PAIRS with the weight     *)
(* m(z) / |z| and e = 2) to the double sum of ZLH_PAIR_SQUARE_SERIES, which  *)
(* is at most 24 times the sum of a(n)^2 over n = M + 1, ..., N; and         *)
(* 0 <= a(n) <= 2 C0 (log K + m + 1) log(n + 2) / n by ZLH_RING_LOG, where   *)
(* the sum of log^2(n + 2) / n^2 over these n is bounded by                  *)
(* ZLH_LOG_SQUARE_TAIL.                                                      *)
(* ------------------------------------------------------------------------- *)

let ZLH_HIGH_PAIRS_ADMISSIBLE = prove
 (`?C. !m K f.
        vk_admissible m K f /\
        (!s. f s = Cx(&0) /\ &0 < Re s ==> Re s = &1 / &2)
        ==> !M N. sum {z | f z = Cx(&0) /\ &0 < Re z /\
                           &M <= abs(Im z) /\ abs(Im z) < &N}
                      (\z. sum {w | f w = Cx(&0) /\ &0 < Re w /\
                                    &M <= abs(Im w) /\ abs(Im w) < &N}
                               (\w. &(vk_order f z) * &(vk_order f w) /
                                    (norm z * norm w *
                                     (&1 + abs(Im z - Im w)) pow 2)))
                  <= C * (log K + &m + &1) pow 2 *
                     log(&M + &2) pow 2 / (&M + &1)`,
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC VK_LD_ZERO_RING THEN
  EXISTS_TAC `&3840 * C pow 2` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`M:num`; `N:num`] THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [vk_admissible]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `K:real`; `f:complex->complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "ring") THEN
  ABBREV_TAC `G = log K + &m + &1` THEN
  ABBREV_TAC
   `a = \n:num. C * (log K + (&m + &1) * log(&n + &2)) / &n` THEN
  SUBGOAL_THEN
   `!n. &0 <= (a:num->real) n /\
        a n <= (&2 * C * G) * (log(&n + &2) / &n)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "a" THEN
    MP_TAC(SPECL [`m:num`; `K:real`; `n:num`] ZLH_RING_LOG) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[real_div; REAL_ARITH
     `(&2 * C * G) * l * i = C * (&2 * G * l) * i`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`; `\z:complex. &(vk_order f z) / norm z`;
    `a:num->real`; `2`; `M:num`; `N:num`] CM_RING_PAIRS) THEN
  ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; NORM_POS_LE] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REMOVE_THEN "ring" (MP_TAC o SPEC `k:num`) THEN EXPAND_TAC "a" THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD;
                REAL_ARITH `(k + &1) + &2 = k + &3`] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x = x' /\ y <= z ==> x' <= y ==> x <= z`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_POW_INV; REAL_MUL_AC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&24 * sum(M + 1..N) (\n. (a:num->real) n pow 2)` THEN
  REWRITE_TAC[ZLH_PAIR_SQUARE_SERIES] THEN
  TRANS_TAC REAL_LE_TRANS
   `&24 * sum(M + 1..N)
       (\n. (&4 * C pow 2 * G pow 2) *
            (log(&n + &2) pow 2 / &n pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN STRIP_TAC THEN
    MP_TAC(SPECL [`2`; `(a:num->real) n`;
                  `(&2 * C * G) * (log(&n + &2) / &n)`] REAL_POW_LE2) THEN
    ASM_REWRITE_TAC[REAL_POW_MUL; REAL_POW_DIV] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_LMUL] THEN
  MP_TAC(SPECL [`M:num`; `N:num`] ZLH_LOG_SQUARE_TAIL) THEN
  DISCH_THEN(MP_TAC o SPEC `&4 * C pow 2 * G pow 2` o MATCH_MP
   (REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
  ANTS_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The low pairs of the zeros of the Riemann zeta function, for every set S  *)
(* of ordinates g with |g| <= Z: ZLH_LOW_PAIRS_ADMISSIBLE for the function   *)
(* (s - 1) zeta(s), which is admissible and whose zeros in the half-plane    *)
(* Re s > 0 lie on the line (VK_XI_ADMISSIBLE, VK_XI_ZERO_HALF), with the    *)
(* orders of that function (VK_XI_ORDER), and CM_ZERO_PAIRS_ORDINATES of     *)
(* Extras/zero_pair_sums.ml for the condition |y| < M + 1, where M is the    *)
(* natural number with M <= Z < M + 1 (FLOOR_POS, FLOOR), and the function   *)
(* 1 / (1 + |Im z - Im w|)^2 of z and w. The bound for N = M + 1 is at most  *)
(* 4 (Z + 1) log^2(Z + 2) times the constant, as M + 1 <= Z + 1 and          *)
(* M + 3 <= (Z + 2)^2.                                                       *)
(* ------------------------------------------------------------------------- *)

let ZLH_LOW_PAIRS = prove
 (`?C. !Z S.
        &0 <= Z /\
        S SUBSET {g | abs g <= Z /\
                      riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
        ==> sum S
             (\g. sum S
                   (\h. &(minimal k. ~(higher_complex_derivative k
                                         riemann_zeta
                                         (Cx(&1 / &2) + ii * Cx g) =
                                       Cx(&0))) *
                        &(minimal k. ~(higher_complex_derivative k
                                         riemann_zeta
                                         (Cx(&1 / &2) + ii * Cx h) =
                                       Cx(&0))) /
                        (&1 + abs(g - h)) pow 2))
            <= C * (Z + &1) * log(Z + &2) pow 2`,
  X_CHOOSE_THEN `C:real`
   (MP_TAC o SPECL [`2`; `&12`; `rh_zeta_continuation`])
   ZLH_LOW_PAIRS_ADMISSIBLE THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; GSYM VK_XI_ORDER] THEN
  DISCH_THEN(LABEL_TAC "adm") THEN
  EXISTS_TAC `&4 * abs(C * (log(&12) + &2 + &1) pow 2)` THEN
  MAP_EVERY X_GEN_TAC [`Z:real`; `S:real->bool`] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `M:num` o MATCH_MP FLOOR_POS) THEN
  MP_TAC(SPEC `Z:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "adm" (MP_TAC o SPEC `M + 1`) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y /\ z <= u ==> y <= z ==> x <= u`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\y:real. abs y < &M + &1`;
      `\z w. inv((&1 + abs(Im z - Im w)) pow 2)`;
      `S:real->bool`] CM_ZERO_PAIRS_ORDINATES) THEN
    REWRITE_TAC[VK_ZEROS_FINITE; GSYM real_div; REAL_LE_INV_EQ;
                REAL_LE_POW_2; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                REAL_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS)) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log((&M + &1) + &2) /\
    log((&M + &1) + &2) <= &2 * log(Z + &2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN MP_TAC(SPEC `M:num` REAL_POS) THEN
      REAL_ARITH_TAC;
      TRANS_TAC REAL_LE_TRANS `log((Z + &2) pow 2)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        MP_TAC(SPEC `M:num` REAL_POS) THEN
        MP_TAC(SPEC `Z:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[LOG_POW; REAL_ARITH `&0 <= Z ==> &0 < Z + &2`;
                     REAL_LE_REFL]]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `log((&M + &1) + &2)`; `&2 * log(Z + &2)`]
    REAL_POW_LE2) THEN
  ASM_REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&M + &1`; `Z + &1`; `log((&M + &1) + &2) pow 2`;
    `&4 * log(Z + &2) pow 2`] REAL_LE_MUL2) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ANTS_TAC THENL
   [MP_TAC(SPEC `M:num` REAL_POS) THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`C * (log(&12) + &2 + &1) pow 2`;
    `(&M + &1) * log((&M + &1) + &2) pow 2`;
    `(Z + &1) * &4 * log(Z + &2) pow 2`] REAL_LE_LMUL_ABS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPEC `M:num` REAL_POS) THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The high pairs of the zeros of the Riemann zeta function, for every set S *)
(* of ordinates g with Z < |g| <= T: ZLH_HIGH_PAIRS_ADMISSIBLE for the       *)
(* function (s - 1) zeta(s), with the orders of that function, and           *)
(* CM_ZERO_PAIRS_ORDINATES for the condition M <= |y| < N, where M is the    *)
(* natural number with M <= Z < M + 1 and N is a natural number above T, and *)
(* the function 1 / (|z| |w| (1 + |Im z - Im w|)^2) of z and w; the zeros    *)
(* with that condition are finitely many (VK_ZEROS_FINITE). The bound is at  *)
(* most 2 log^2(Z + 2) / (Z + 1) times the constant, as M + 2 <= Z + 2 and   *)
(* Z + 1 <= 2 (M + 1). It does not depend on T.                              *)
(* ------------------------------------------------------------------------- *)

let ZLH_HIGH_PAIRS = prove
 (`?C. !Z T S.
        &0 <= Z /\
        S SUBSET {g | Z < abs g /\ abs g <= T /\
                      riemann_zeta(Cx(&1 / &2) + ii * Cx g) = Cx(&0)}
        ==> sum S
             (\g. sum S
                   (\h. &(minimal k. ~(higher_complex_derivative k
                                         riemann_zeta
                                         (Cx(&1 / &2) + ii * Cx g) =
                                       Cx(&0))) *
                        &(minimal k. ~(higher_complex_derivative k
                                         riemann_zeta
                                         (Cx(&1 / &2) + ii * Cx h) =
                                       Cx(&0))) /
                        (norm(Cx(&1 / &2) + ii * Cx g) *
                         norm(Cx(&1 / &2) + ii * Cx h) *
                         (&1 + abs(g - h)) pow 2)))
            <= C * log(Z + &2) pow 2 / (Z + &1)`,
  X_CHOOSE_THEN `C:real`
   (MP_TAC o SPECL [`2`; `&12`; `rh_zeta_continuation`])
   ZLH_HIGH_PAIRS_ADMISSIBLE THEN
  REWRITE_TAC[VK_XI_ADMISSIBLE; VK_XI_ZERO_HALF; GSYM VK_XI_ORDER] THEN
  DISCH_THEN(LABEL_TAC "adm") THEN
  EXISTS_TAC `&2 * abs(C * (log(&12) + &2 + &1) pow 2)` THEN
  MAP_EVERY X_GEN_TAC [`Z:real`; `t:real`; `S:real->bool`] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `M:num` o MATCH_MP FLOOR_POS) THEN
  MP_TAC(SPEC `Z:real` FLOOR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_CHOOSE_TAC `N:num` (SPEC `t:real` REAL_ARCH_LT) THEN
  REMOVE_THEN "adm" (MP_TAC o SPECL [`M:num`; `N:num`]) THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y /\ z <= u ==> y <= z ==> x <= u`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\y:real. &M <= abs y /\ abs y < &N`;
      `\z w. inv(norm z * norm w * (&1 + abs(Im z - Im w)) pow 2)`;
      `S:real->bool`] CM_ZERO_PAIRS_ORDINATES) THEN
    REWRITE_TAC[GSYM real_div; REAL_LE_INV_EQ; IM_ADD; IM_CX; IM_MUL_II;
                RE_CX; REAL_ADD_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       `{z | rh_zeta_continuation z = Cx(&0) /\ &0 < Re z /\
             abs(Im z) < &N}` THEN
      REWRITE_TAC[VK_ZEROS_FINITE] THEN SET_TAC[];
      REPEAT GEN_TAC THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      REWRITE_TAC[NORM_POS_LE; REAL_LE_POW_2];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
       (REWRITE_RULE[IMP_CONJ] SUBSET_TRANS)) THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= log(&M + &2) /\ log(&M + &2) <= log(Z + &2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN MP_TAC(SPEC `M:num` REAL_POS) THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN MP_TAC(SPEC `M:num` REAL_POS) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv(&M + &1) /\ inv(&M + &1) <= &2 * inv(Z + &1)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LE_INV_EQ] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `M:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `inv((Z + &1) / &2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN MP_TAC(SPEC `M:num` REAL_POS) THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_INV_DIV; real_div; REAL_LE_REFL]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`2`; `log(&M + &2)`; `log(Z + &2)`] REAL_POW_LE2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`log(&M + &2) pow 2`; `log(Z + &2) pow 2`; `inv(&M + &1)`;
    `&2 * inv(Z + &1)`] REAL_LE_MUL2) THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`C * (log(&12) + &2 + &1) pow 2`;
    `log(&M + &2) pow 2 * inv(&M + &1)`;
    `log(Z + &2) pow 2 * &2 * inv(Z + &1)`] REAL_LE_LMUL_ABS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
