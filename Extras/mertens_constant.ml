(* ========================================================================= *)
(* Mertens's third theorem with Euler's constant, and Mertens's constant:    *)
(* the constants of Mertens's theorems named, with the error term of the     *)
(* Riemann hypothesis.                                                       *)
(*                                                                           *)
(*   RH_MERTENS_THIRD                                                        *)
(*     |- ?C. !x. &2 <= x                                                    *)
(*                ==> abs(product {p | prime p /\ &p <= x}                   *)
(*                                (\p. &1 - inv(&p)) * log x -               *)
(*                        exp(--euler_mascheroni))                           *)
(*                    <= C * log x / sqrt x                                  *)
(*   RH_MERTENS_SECOND                                                       *)
(*     |- ?B C. ((\n. sum {p | prime p /\ p <= n}                            *)
(*                        (\p. log(&1 - inv(&p)) + inv(&p))) ---> B)         *)
(*              sequentially /\                                              *)
(*              !x. &2 <= x                                                  *)
(*                  ==> abs(sum {p | prime p /\ &p <= x} (\p. inv(&p)) -     *)
(*                          log(log x) - (euler_mascheroni + B))             *)
(*                      <= C * log x / sqrt x                                *)
(*                                                                           *)
(* In the usual notation, with gamma for Euler's constant and with p running *)
(* over the primes:                                                          *)
(*   the product of 1 - 1/p over p <= x                                      *)
(*                          = exp(-gamma) / log x + O(1 / sqrt(x)),          *)
(*   the sum of 1/p over p <= x                                              *)
(*                          = log log x + gamma + B + O(log(x) / sqrt(x)),   *)
(*   where B is the sum of log(1 - 1/p) + 1/p over all primes p,             *)
(* for real x >= 2. The first statement is the third theorem of F. Mertens   *)
(* ("Ein Beitrag zur analytischen Zahlentheorie", Journal fuer die reine und *)
(* angewandte Mathematik 78 (1874)), the product being asymptotic to         *)
(* exp(-gamma) / log x, with the error term of the Riemann hypothesis; and   *)
(* gamma + B is Mertens's constant, the M of his second theorem, the sum of  *)
(* 1/p being log log x + M + o(1) (G. H. Hardy and E. M. Wright, An          *)
(* introduction to the theory of numbers, chapter XXII). The third theorem   *)
(* without a hypothesis,                                                     *)
(*   (the product of 1 - 1/p over p <= n) log n -> exp(-gamma),              *)
(* is MERTENS_THIRD of Extras/mertens_third.ml, a file that needs HOL        *)
(* Light's library alone. The two statements here are RH_MERTENS_PRODUCT and *)
(* RH_MERTENS_RECIP of Extras/mertens_theorems.ml (with the sources there:   *)
(* the error terms are those of L. Schoenfeld, 1976) with their constants    *)
(* named: there the statements say that there are numbers c > 0 and M, and   *)
(* here c = exp(-gamma) and M = gamma + B. The Riemann hypothesis is a       *)
(* theorem of this repository (RH_MAIN_RIEMANN_HYPOTHESIS,                   *)
(* RH/riemann_hypothesis.ml), so the statements have no hypothesis; it       *)
(* enters through these two theorems of Extras/mertens_theorems.ml and       *)
(* nowhere else in this file. Each of the two error terms is in fact         *)
(* equivalent to the Riemann hypothesis: by partial summation it gives back  *)
(* von Koch's bound for the sum of log p over the primes p <= x, which       *)
(* implies the hypothesis. That direction is not proved here. In the         *)
(* statements:                                                               *)
(*                                                                           *)
(* - x is a real number and & embeds the natural numbers in the real         *)
(*   numbers. The sums and the product are over the primes p <= x, or over   *)
(*   the primes p <= n for a natural number n; these sets are finite.        *)
(* - euler_mascheroni is Euler's constant gamma = 0.5772..., defined in      *)
(*   Multivariate/gamma.ml of HOL Light as the limit of                      *)
(*   1 + 1/2 + ... + 1/n - log n (EULER_MASCHERONI), and                     *)
(*   exp(--euler_mascheroni) is exp(-gamma) = 0.5614...                      *)
(* - (f ---> l) sequentially says that the sequence f of real numbers tends  *)
(*   to l.                                                                   *)
(* - In RH_MERTENS_SECOND the number B is the sum of log(1 - 1/p) + 1/p over *)
(*   all primes p, a convergent series of terms between -2/p^2 and 0. The    *)
(*   statement names it as the limit of the sums over the primes p <= n:     *)
(*   there is one such limit only, B = -0.3157..., and Mertens's constant is *)
(*   gamma + B = 0.2614...                                                   *)
(* - log is the natural logarithm; for x >= 2 the number log x is positive,  *)
(*   so log(log x) is the logarithm of a positive number.                    *)
(* - The constants C are bound by quantifiers and depend on nothing.         *)
(*                                                                           *)
(* The route. Write U(x), S(x) and T(x) for the sums of -log(1 - 1/p), of    *)
(* 1/p and of -log(1 - 1/p) - 1/p over the primes p <= x, so that            *)
(* S = U - T. The number c of RH_MERTENS_PRODUCT is the limit of the product *)
(* of 1 - 1/p over the primes p <= n, times log n, as log(n) / sqrt(n) tends *)
(* to 0 (MERTENS_LOG_OVER_SQRT); so c = exp(-gamma) by MERTENS_THIRD. In the *)
(* same way the number M of RH_MERTENS_RECIP is the limit of                 *)
(* S(n) - log log n. Now U(n) - log log n tends to gamma (MERTENS_THIRD_LOG  *)
(* of Extras/mertens_third.ml), and T(n) tends to a limit G (RMT_LOG_SERIES  *)
(* there). So M = gamma - G, and B = -G is the limit of the sums of          *)
(* log(1 - 1/p) + 1/p. No proof of Extras/mertens_theorems.ml or of          *)
(* Extras/mertens_third.ml is repeated: their theorems are used as they      *)
(* stand, and the constants are identified through the uniqueness of a       *)
(* limit.                                                                    *)
(*                                                                           *)
(* Lemma:                                                                    *)
(*   MERTENS_LOG_OVER_SQRT      log(n) / sqrt(n) -> 0                        *)
(*                                                                           *)
(* Needs: Extras/mertens_theorems.ml (RH_MERTENS_PRODUCT, RH_MERTENS_RECIP)  *)
(* and Extras/mertens_third.ml (MERTENS_THIRD, MERTENS_THIRD_LOG,            *)
(* RMT_LOG_SERIES). Of HOL Light: Sieve/primes.ml (FINITE_PRIMES_LE_REAL),   *)
(* Multivariate/gamma.ml (euler_mascheroni), Multivariate/realanalysis.ml    *)
(* (the limits of real sequences, REALLIM_UNIQUE, REALLIM_NULL_COMPARISON,   *)
(* REALLIM_1_OVER_N) and Multivariate/transcendentals.ml (log, exp,          *)
(* LIM_LOG_OVER_POWER_N, RPOW_SQRT). The load of Extras/mertens_theorems.ml  *)
(* reads all of these files.                                                 *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/mertens_theorems.ml";;
type_invention_error := false;;
needs "Extras/mertens_third.ml";;
type_invention_error := false;;
needs "Multivariate/transcendentals.ml";;
needs "Multivariate/realanalysis.ml";;
needs "Multivariate/gamma.ml";;
needs "Sieve/primes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The error terms of the Riemann hypothesis: the constants of               *)
(* RH_MERTENS_PRODUCT and RH_MERTENS_RECIP of Extras/mertens_theorems.ml are *)
(* named, as limits along the natural numbers. Write U(x), S(x) and T(x) for *)
(* the sums of -log(1 - 1/p), of 1/p and of -log(1 - 1/p) - 1/p over the     *)
(* primes p <= x, so that S = U - T. MERTENS_THIRD, MERTENS_THIRD_LOG and    *)
(* RMT_LOG_SERIES are theorems of Extras/mertens_third.ml.                   *)
(*                                                                           *)
(* MERTENS_LOG_OVER_SQRT: log(n) / sqrt(n) tends to 0. It is                 *)
(* LIM_LOG_OVER_POWER_N of Multivariate/transcendentals.ml (log(n) / n^s     *)
(* tends to 0 for Re s > 0) at s = 1/2.                                      *)
(*                                                                           *)
(* RH_MERTENS_THIRD: RH_MERTENS_PRODUCT gives numbers c and C such that the  *)
(* product of 1 - 1/p over the primes p <= x, times log x, differs from c by *)
(* at most C log(x) / sqrt(x), for x >= 2. At x = n the bound tends to 0     *)
(* (MERTENS_LOG_OVER_SQRT), so the product times log n tends to c. It tends  *)
(* to exp(-gamma) by MERTENS_THIRD, and a sequence has one limit only        *)
(* (REALLIM_UNIQUE): c = exp(-gamma).                                        *)
(*                                                                           *)
(* RH_MERTENS_SECOND: RMT_LOG_SERIES gives G and D with                      *)
(* abs(T(x) - G) <= D / x for x >= 2, so T(n) tends to G. RH_MERTENS_RECIP   *)
(* gives M and C with abs(S(x) - log log x - M) <= C log(x) / sqrt(x) for    *)
(* x >= 2, so S(n) - log log n tends to M. It also tends to gamma - G, being *)
(* (U(n) - log log n) - T(n) (MERTENS_THIRD_LOG). So M = gamma - G. The sums *)
(* of log(1 - 1/p) + 1/p over the primes p <= n are the numbers -T(n), which *)
(* tend to B = -G, and gamma + B = M.                                        *)
(* ------------------------------------------------------------------------- *)

let MERTENS_LOG_OVER_SQRT = prove
 (`((\n. log(&n) / sqrt(&n)) ---> &0) sequentially`,
  REWRITE_TAC[REALLIM_COMPLEX; o_DEF] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\n. clog(Cx(&n)) / Cx(&n) cpow Cx(&1 / &2)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `1` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[GSYM CX_LOG; GSYM CX_RPOW; GSYM CX_DIV; RPOW_SQRT;
                 REAL_LT_IMP_LE];
    MATCH_MP_TAC LIM_LOG_OVER_POWER_N THEN REWRITE_TAC[RE_CX] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

let RH_MERTENS_THIRD = prove
 (`?C. !x. &2 <= x
           ==> abs(product {p | prime p /\ &p <= x} (\p. &1 - inv(&p)) *
                   log x - exp(--euler_mascheroni))
               <= C * log x / sqrt x`,
  X_CHOOSE_THEN `c:real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC)
    RH_MERTENS_PRODUCT THEN
  SUBGOAL_THEN `c = exp(--euler_mascheroni)` SUBST_ALL_TAC THENL
   [ALL_TAC; EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC
   `\n. product {p | prime p /\ p <= n} (\p. &1 - inv(&p)) * log(&n)` THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; MERTENS_THIRD] THEN
  ONCE_REWRITE_TAC[REALLIM_NULL] THEN
  MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
  EXISTS_TAC `\n. C * log(&n) / sqrt(&n)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[MERTENS_LOG_OVER_SQRT]]);;

let RH_MERTENS_SECOND = prove
 (`?B C. ((\n. sum {p | prime p /\ p <= n} (\p. log(&1 - inv(&p)) + inv(&p)))
          ---> B) sequentially /\
         !x. &2 <= x
             ==> abs(sum {p | prime p /\ &p <= x} (\p. inv(&p)) -
                     log(log x) - (euler_mascheroni + B))
                 <= C * log x / sqrt x`,
  X_CHOOSE_THEN `G:real` (X_CHOOSE_TAC `D:real`) RMT_LOG_SERIES THEN
  X_CHOOSE_THEN `M:real` (X_CHOOSE_TAC `C:real`) RH_MERTENS_RECIP THEN
  SUBGOAL_THEN
   `((\n. sum {p | prime p /\ &p <= &n} (\p. --log(&1 - inv(&p)) - inv(&p)))
     ---> G) sequentially`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[REALLIM_NULL] THEN
    MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
    EXISTS_TAC `\n. D * inv(&n)` THEN CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM real_div] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (free_in `D:real` o concl)) THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N]];
    ALL_TAC] THEN
  SUBGOAL_THEN `M = euler_mascheroni - G` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
    EXISTS_TAC
     `\n. sum {p | prime p /\ &p <= &n} (\p. inv(&p)) - log(log(&n))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[REALLIM_NULL] THEN
      MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
      EXISTS_TAC `\n. C * log(&n) / sqrt(&n)` THEN CONJ_TAC THENL
       [REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `2` THEN
        X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (free_in `C:real` o concl)) THEN
        ASM_REWRITE_TAC[REAL_OF_NUM_LE];
        MATCH_MP_TAC REALLIM_NULL_LMUL THEN
        REWRITE_TAC[MERTENS_LOG_OVER_SQRT]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(\n. sum {p | prime p /\ &p <= &n} (\p. inv(&p)) - log(log(&n))) =
      (\n. (sum {p | prime p /\ &p <= &n} (\p. --log(&1 - inv(&p))) -
            log(log(&n))) -
           sum {p | prime p /\ &p <= &n}
               (\p. --log(&1 - inv(&p)) - inv(&p)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
      REWRITE_TAC[REAL_ARITH `s - l = (u - l) - d <=> u - d = s`] THEN
      SIMP_TAC[GSYM SUM_SUB; FINITE_PRIMES_LE_REAL;
               REAL_ARITH `a - (a - b) = b:real`];
      MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC[MERTENS_THIRD_LOG]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`--G:real`; `C:real`] THEN
  ASM_REWRITE_TAC[REAL_ARITH `g + --G = g - G`] THEN
  SUBGOAL_THEN
   `(\n. sum {p | prime p /\ p <= n} (\p. log(&1 - inv(&p)) + inv(&p))) =
    (\n. --(sum {p | prime p /\ &p <= &n}
                (\p. --log(&1 - inv(&p)) - inv(&p))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; REAL_OF_NUM_LE; GSYM SUM_NEG;
                REAL_ARITH `--(--l - i) = l + i:real`];
    MATCH_MP_TAC REALLIM_NEG THEN ASM_REWRITE_TAC[]]);;

prioritize_real();;
prioritize_num();;
