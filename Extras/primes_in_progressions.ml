(* ========================================================================= *)
(* Primes in arithmetic progressions, with the error term of the generalized *)
(* Riemann hypothesis.                                                       *)
(*                                                                           *)
(*   GRH_PSI_PROGRESSION                                                     *)
(*     |- ?C. !q a x.                                                        *)
(*            1 <= q /\ coprime(a,q) /\ &2 <= x                              *)
(*            ==> abs(sum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)}        *)
(*                        mangoldt - x / &(phi q))                           *)
(*                <= C * sqrt x * log(&q * x) pow 2                          *)
(*   GRH_THETA_PROGRESSION                                                   *)
(*     |- ?C. !q a x.                                                        *)
(*            1 <= q /\ coprime(a,q) /\ &2 <= x                              *)
(*            ==> abs(sum {p | prime p /\ &p <= x /\ (p == a) (mod q)}       *)
(*                        (\p. log(&p)) - x / &(phi q))                      *)
(*                <= C * sqrt x * log(&q * x) pow 2                          *)
(*   GRH_PI_PROGRESSION                                                      *)
(*     |- ?C. !q a x.                                                        *)
(*            1 <= q /\ coprime(a,q) /\ &2 <= x                              *)
(*            ==> abs(&(CARD {p | prime p /\ &p <= x /\ (p == a) (mod q)}) - *)
(*                    real_integral (real_interval[&2,x])                    *)
(*                                  (\t. inv(log t)) / &(phi q))             *)
(*                <= C * sqrt x * log(&q * x) pow 2 / log x                  *)
(*                                                                           *)
(* In the usual notation, for a modulus q >= 1, a residue a prime to q and   *)
(* real x >= 2:                                                              *)
(*                                                                           *)
(*   psi(x; q, a)   = x / phi(q) + O(sqrt(x) log(q x)^2),                    *)
(*   theta(x; q, a) = x / phi(q) + O(sqrt(x) log(q x)^2),                    *)
(*   pi(x; q, a)    = Li(x) / phi(q) + O(sqrt(x) log(q x)^2 / log x),        *)
(*                                                                           *)
(* where psi(x; q, a) and theta(x; q, a) are the sums of von Mangoldt's      *)
(* function over the n <= x, and of log p over the primes p <= x, that are   *)
(* congruent to a modulo q, pi(x; q, a) is the number of these primes, and   *)
(* phi is Euler's function. These are the estimates that the generalized     *)
(* Riemann hypothesis gives for the primes in an arithmetic progression: see *)
(* H. Davenport, Multiplicative number theory, chapter 20, and               *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* section 13.1. The hypothesis is a theorem of this repository              *)
(* (ERH_GRH_DIRICHLET_L_CRITICAL_LINE of RH/grh_main.ml), so the statements  *)
(* have no hypothesis. (HOL Light has the prime number theorem for a         *)
(* progression with the error term x / log(x)^A for every A and a constant   *)
(* that depends on q, PRIMES_AP_ERROR of Sieve/pnt_ap.ml, from the theorem   *)
(* of Siegel and Walfisz, SIEGEL_WALFISZ of Sieve/sw.ml.) In the statements: *)
(*                                                                           *)
(* - Each constant C serves all moduli q, all residues a and all x at once,  *)
(*   and there is no condition between q and x. For q <= x the logarithm of  *)
(*   q x is at most 2 log x, and the error terms are the classical           *)
(*   sqrt(x) log(x)^2 and sqrt(x) log x. For q larger than x the statements  *)
(*   hold and say little. At q = 1 they are VON_KOCH_PSI, VON_KOCH_THETA and *)
(*   VON_KOCH_PI of Extras/von_koch_contour.ml and Extras/von_koch.ml.       *)
(*                                                                           *)
(* - x is a real number and & embeds the natural numbers in the reals;       *)
(*   (n == a) (mod q) is the congruence of natural numbers, coprime(a,q)     *)
(*   says that a and q have no common divisor but 1, and phi q               *)
(*   (Library/pocklington.ml of HOL Light) is the number of the residues     *)
(*   modulo q that are prime to q.                                           *)
(*                                                                           *)
(* - mangoldt n (Examples/mangoldt.ml) is log p if n is a power p^k, k >= 1, *)
(*   of a prime p, and 0 otherwise.                                          *)
(*                                                                           *)
(* - Li(x) is the integral of 1 / log t from 2 to x, written out with the    *)
(*   integral of Multivariate/realanalysis.ml, as in VON_KOCH_PI.            *)
(*                                                                           *)
(* The route.                                                                *)
(*                                                                           *)
(* - Orthogonality. For a prime to q, the sum over all characters chi modulo *)
(*   q of the conjugate of chi(a) times chi(n) is phi(q) if n is congruent   *)
(*   to a modulo q, and 0 if not (DIRICHLET_CHARACTER_SUM_CNJ_MUL of         *)
(*   Sieve/characters.ml). So for every sequence w                           *)
(*                                                                           *)
(*       sum over chi of cnj(chi(a)) (sum of chi(n) w(n) over n <= x)        *)
(*         = phi(q) (sum of w(n) over the n <= x congruent to a modulo q)    *)
(*   (CHARACTER_SUM_PROGRESSION: two finite sums are exchanged).             *)
(*                                                                           *)
(* - psi. With w = Lambda the left side is the sum over chi of               *)
(*   cnj(chi(a)) psi(x, chi). The principal character gives                  *)
(*   psi(x, chi_0) = x + O(sqrt(x) log(q x)^2) (GCS_PSI_PRINCIPAL of         *)
(*   Extras/grh_character_sums.ml: von Koch's theorem and the primes that    *)
(*   divide q). Each of the other characters gives O(sqrt(x) log(q x)^2)     *)
(*   with one constant for all of them (GRH_PSI_CHARACTER of the same file), *)
(*   and there are phi(q) - 1 of them (CARD_DIRICHLET_CHARACTERS of          *)
(*   Sieve/bilinear.ml). Dividing by phi(q) gives GRH_PSI_PROGRESSION.       *)
(*                                                                           *)
(* - theta. psi(x; q, a) - theta(x; q, a) is the sum of Lambda over the      *)
(*   proper prime powers up to x in the progression: it lies between 0 and   *)
(*   sqrt(x) log(x)^2 (VK_PSI_THETA of Extras/von_koch.ml, for the set of    *)
(*   the numbers that are congruent to a modulo q).                          *)
(*                                                                           *)
(* - pi, by partial summation: VK_PI_OF_THETA of Extras/von_koch.ml turns a  *)
(*   bound C sqrt(t) (L + log t)^2 for theta_S(t) - c t on 2 <= t <= x, for  *)
(*   the primes in a set S and a density c, into a bound of the size of      *)
(*   (C + 1) sqrt(x) (L + log x)^2 / log x for pi_S(x) - c Li(x). Here S is  *)
(*   the progression, c = 1 / phi(q) and L = log q, so that L + log t is     *)
(*   log(q t).                                                               *)
(*                                                                           *)
(* The file ends with a lemma on the prime powers for                        *)
(* Extras/least_prime_in_progression.ml:                                     *)
(*                                                                           *)
(*   PRIME_POWER_SUM_SQRT                                                    *)
(*     |- !x. &1 <= x                                                        *)
(*            ==> sum {n | 1 <= n /\ &n <= x}                                *)
(*                    (\n. mangoldt n - (if prime n then log(&n) else &0))   *)
(*                <= sqrt x * log x                                          *)
(*                                                                           *)
(* that is, psi(x) - theta(x) <= sqrt(x) log x, with one logarithm less than *)
(* PRIME_POWER_SUM_BOUND of Sieve/vaughan.ml.                                *)
(*                                                                           *)
(* Lemma:                                                                    *)
(*                                                                           *)
(*   CHARACTER_SUM_PROGRESSION   a sum over a progression as a sum over the  *)
(*                               characters                                  *)
(*                                                                           *)
(* Needs: Extras/grh_character_sums.ml (GRH_PSI_CHARACTER,                   *)
(* GCS_PSI_PRINCIPAL) and Extras/von_koch.ml (VK_PSI_THETA, VK_PI_OF_THETA). *)
(* Of HOL Light: Sieve/bilinear.ml (CARD_DIRICHLET_CHARACTERS), which the    *)
(* proofs of the Riemann hypotheses and of von Koch's theorem do not load,   *)
(* with Sieve/sw.ml, Sieve/siegel.ml and Sieve/largesieve.ml under it; and   *)
(* Library/pocklington.ml (phi, PHI_LOWERBOUND_1_STRONG),                    *)
(* Examples/mangoldt.ml, 100/dirichlet.ml, Sieve/characters.ml               *)
(* (DIRICHLET_CHARACTER_SUM_CNJ_MUL), Sieve/nt.ml and Sieve/vaughan.ml       *)
(* (CARD_REAL_INTERVAL), which they load.                                    *)
(* Priority: complex.                                                        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/grh_character_sums.ml";;
type_invention_error := false;;
needs "Extras/von_koch.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/characters.ml";;
needs "Sieve/vaughan.ml";;
needs "Sieve/bilinear.ml";;
prioritize_num();;
prioritize_complex();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Orthogonality of the characters.                                          *)
(*                                                                           *)
(* CHARACTER_SUM_PROGRESSION: for a prime to q, the sum over the characters  *)
(* c modulo q of cnj(c(a)) times the sum of c(n) w(n) over n <= x is phi(q)  *)
(* times the sum of w(n) over the n <= x that are congruent to a modulo q.   *)
(* The two finite sums are exchanged, and the inner sum over the characters  *)
(* is DIRICHLET_CHARACTER_SUM_CNJ_MUL.                                       *)
(* ------------------------------------------------------------------------- *)

let CHARACTER_SUM_PROGRESSION = prove
 (`!q a w x.
        1 <= q /\ coprime(a,q)
        ==> vsum {c | dirichlet_character q c}
                 (\c. cnj(c a) *
                      vsum {n | 1 <= n /\ &n <= x} (\n. c n * w n)) =
            Cx(&(phi q)) *
            vsum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)} w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{n | 1 <= n /\ &n <= x /\ (n == a) (mod q)} =
    {n | n IN {n | 1 <= n /\ &n <= x} /\ (n == a) (mod q)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; CONJ_ASSOC]; ALL_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUM_RANGE_LE; FINITE_RESTRICT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUM_RANGE_LE; FINITE_DIRICHLET_CHARACTERS] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VSUM_RESTRICT_SET] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[VSUM_COMPLEX_RMUL; FINITE_DIRICHLET_CHARACTERS] THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_SUM_CNJ_MUL] THEN
  SUBGOAL_THEN `(a:num == n) (mod q) <=> (n == a) (mod q)` SUBST1_TAC THENL
   [MESON_TAC[CONG_SYM]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]);;

(* ------------------------------------------------------------------------- *)
(* GRH_PSI_PROGRESSION: psi(x; q, a) = x / phi(q) + O(sqrt(x) log(q x)^2).   *)
(* By CHARACTER_SUM_PROGRESSION, phi(q) psi(x; q, a) is the sum over the     *)
(* characters c of cnj(c(a)) times the sum of c(n) mangoldt(n). The          *)
(* principal character gives x + O(sqrt(x) log(q x)^2) (GCS_PSI_PRINCIPAL),  *)
(* each of the phi(q) - 1 others O(sqrt(x) log(q x)^2) (GRH_PSI_CHARACTER;   *)
(* CARD_DIRICHLET_CHARACTERS).                                               *)
(* ------------------------------------------------------------------------- *)

let GRH_PSI_PROGRESSION = prove
 (`?C. !q a x.
        1 <= q /\ coprime(a,q) /\ &2 <= x
        ==> abs(sum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)} mangoldt -
                x / &(phi q))
            <= C * sqrt x * log(&q * x) pow 2`,
  X_CHOOSE_TAC `C1:real` GRH_PSI_CHARACTER THEN
  X_CHOOSE_TAC `C0:real` GCS_PSI_PRINCIPAL THEN
  EXISTS_TAC `abs C0 + abs C1` THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `P = sum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)} mangoldt` THEN
  ABBREV_TAC `B = sqrt x * log(&q * x) pow 2` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC SQRT_POS_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &(phi q)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LE; PHI_LOWERBOUND_1_STRONG]; ALL_TAC] THEN
  ABBREV_TAC
   `G = \c:num->complex.
          cnj(c a) *
          vsum {n | 1 <= n /\ &n <= x} (\n. c n * Cx(mangoldt n))` THEN
  SUBGOAL_THEN
   `norm(Cx(&(phi q) * P) -
         vsum {n | 1 <= n /\ &n <= x} (\n. chi_0 q n * Cx(mangoldt n)))
    <= (&(phi q) - &1) * abs C1 * B`
  MP_TAC THENL
   [MP_TAC(ISPECL [`q:num`; `a:num`; `\n:num. Cx(mangoldt n)`; `x:real`]
      CHARACTER_SUM_PROGRESSION) THEN
    ASM_REWRITE_TAC[VSUM_CX; GSYM CX_MUL] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`G:(num->complex)->complex`; `{c | dirichlet_character q c}`;
      `chi_0 q`] VSUM_DELETE) THEN
    ASM_REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM;
                    DIRICHLET_CHARACTER_CHI_0] THEN
    SUBGOAL_THEN
     `(G:(num->complex)->complex) (chi_0 q) =
      vsum {n | 1 <= n /\ &n <= x} (\n. chi_0 q n * Cx(mangoldt n))`
    SUBST1_TAC THENL
     [EXPAND_TAC "G" THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `chi_0 q a = Cx(&1)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[chi_0]; REWRITE_TAC[CNJ_CX; COMPLEX_MUL_LID]];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MP_TAC(ISPECL
     [`{c | dirichlet_character q c} DELETE chi_0 q`;
      `G:(num->complex)->complex`; `abs C1 * B`] VSUM_NORM_BOUND) THEN
    ASM_SIMP_TAC[FINITE_DELETE; CARD_DELETE; FINITE_DIRICHLET_CHARACTERS;
                 IN_DELETE; IN_ELIM_THM; DIRICHLET_CHARACTER_CHI_0;
                 CARD_DIRICHLET_CHARACTERS; GSYM REAL_OF_NUM_SUB;
                 PHI_LOWERBOUND_1_STRONG] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `c:num->complex` THEN STRIP_TAC THEN EXPAND_TAC "G" THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN
    TRANS_TAC REAL_LE_TRANS `&1 * C1 * B` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE]; ALL_TAC] THEN
      EXPAND_TAC "B" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_ABS_LE]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun th' ->
    MP_TAC(MATCH_MP (NORM_ARITH
     `norm(u - z:complex) <= e /\ norm(z - w) <= d
      ==> norm(u - w) <= e + d`) (CONJ th' th)))) THEN
  REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN
   `(&(phi q) - &1) * abs C1 * B + C0 * B
    <= &(phi q) * (abs C0 + abs C1) * B`
  MP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `c0 * B <= a0 * B /\ &0 <= a1 * B /\ &0 <= (f - &1) * (a0 * B)
      ==> (f - &1) * a1 * B + c0 * B <= f * (a0 + a1) * B`) THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; REAL_ABS_LE; REAL_LE_MUL; REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `P - x / &(phi q) = (&(phi q) * P - x) / &(phi q)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&1 <= &(phi q)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LE_LDIV_EQ;
               REAL_ARITH `&1 <= f ==> abs f = f /\ &0 < f`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* GRH_THETA_PROGRESSION: the same for theta(x; q, a), which differs from    *)
(* psi(x; q, a) by at most sqrt(x) log(x)^2 (VK_PSI_THETA for the set of the *)
(* numbers that are congruent to a modulo q).                                *)
(* ------------------------------------------------------------------------- *)

let GRH_THETA_PROGRESSION = prove
 (`?C. !q a x.
        1 <= q /\ coprime(a,q) /\ &2 <= x
        ==> abs(sum {p | prime p /\ &p <= x /\ (p == a) (mod q)}
                    (\p. log(&p)) - x / &(phi q))
            <= C * sqrt x * log(&q * x) pow 2`,
  X_CHOOSE_TAC `C:real` GRH_PSI_PROGRESSION THEN
  EXISTS_TAC `C + &1` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `a:num`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`{n:num | (n == a) (mod q)}`; `x:real`] VK_PSI_THETA) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `sqrt x * log x pow 2 <= sqrt x * log(&q * x) pow 2`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC LOG_MONO_LE_IMP THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* GRH_PI_PROGRESSION: pi(x; q, a) = Li(x) / phi(q) +                        *)
(* O(sqrt(x) log(q x)^2 / log x), by VK_PI_OF_THETA for the set of the       *)
(* numbers that are congruent to a modulo q, the density 1 / phi(q) and      *)
(* L = log q: log(q t) = log q + log t.                                      *)
(* ------------------------------------------------------------------------- *)

let GRH_PI_PROGRESSION = prove
 (`?C. !q a x.
        1 <= q /\ coprime(a,q) /\ &2 <= x
        ==> abs(&(CARD {p | prime p /\ &p <= x /\ (p == a) (mod q)}) -
                real_integral (real_interval[&2,x]) (\t. inv(log t)) /
                &(phi q))
            <= C * sqrt x * log(&q * x) pow 2 / log x`,
  X_CHOOSE_TAC `C:real` GRH_THETA_PROGRESSION THEN
  X_CHOOSE_TAC `A:real` VK_PI_OF_THETA THEN
  EXISTS_TAC `A * (abs C + &1)` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &q /\ &1 <= &(phi q)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_LE; PHI_LOWERBOUND_1_STRONG]; ALL_TAC] THEN
  SUBGOAL_THEN `!t. &2 <= t ==> log(&q * t) = log(&q) + log t`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y / &(phi q) = inv(&(phi q)) * y`
   (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
   [REWRITE_TAC[real_div; REAL_MUL_SYM]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o ISPECL
   [`{n:num | (n == a) (mod q)}`; `inv(&(phi q))`; `abs C`; `log(&q)`;
    `x:real`]) THEN
  ASM_SIMP_TAC[IN_ELIM_THM; REAL_ABS_POS; LOG_POS; REAL_ABS_INV;
               REAL_INV_LE_1; REAL_ARITH `&1 <= f ==> abs f = f`] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `a:num`; `t:real`]) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
  MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PRIME_POWER_SUM_SQRT: the proper prime powers up to x contribute at most  *)
(* sqrt(x) log(x) to the sum of mangoldt, that is,                           *)
(*     psi(x) - theta(x) <= sqrt(x) log(x)                                   *)
(* (PRIME_POWER_SUM_BOUND of Sieve/vaughan.ml has the square of the          *)
(* logarithm). A number n <= x with mangoldt n > 0 that is no prime is p^k   *)
(* with p prime and k >= 2, so 1 < p <= sqrt(x) and 1 < k <= log x / log p,  *)
(* and its term is log p. So the sum is at most the sum, over the numbers p  *)
(* with 1 < p <= sqrt(x), of log p times the number of the k with            *)
(* 1 < k <= log x / log p. That number is at most log x / log p              *)
(* (CARD_REAL_INTERVAL of Sieve/vaughan.ml): each p contributes at most      *)
(* log x, and there are at most sqrt(x) of them.                             *)
(* ------------------------------------------------------------------------- *)

let PRIME_POWER_SUM_SQRT = prove
 (`!x. &1 <= x
       ==> sum {n | 1 <= n /\ &n <= x}
               (\n. mangoldt n - (if prime n then log(&n) else &0))
           <= sqrt x * log x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `A = {p | &1 < &p /\ &p <= sqrt x}` THEN
  ABBREV_TAC `B = \p. {k | &1 < &k /\ &k <= log x / log(&p)}` THEN
  ABBREV_TAC `Q = {(p,k) | prime p /\ 2 <= k /\ &(p EXP k) <= x}` THEN
  SUBGOAL_THEN `&0 <= log x /\ &1 <= sqrt x /\ sqrt x <= x`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LOG_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LSQRT THEN REWRITE_TAC[REAL_POW_2] THEN
      ASM_SMT_TAC[REAL_LE_MUL2; REAL_POS; REAL_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE(A:num->bool) /\ !p. FINITE((B:num->num->bool) p)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[FINITE_NUM_INTERVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(Q:num#num->bool) SUBSET {(p,k) | p IN A /\ k IN (B:num->num->bool) p}`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "A"; "B"] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_PAIR_THM; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`p:num`; `k:num`] THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_GE_2) THEN
    SUBGOAL_THEN `&1 < &p /\ &1 < &k` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; LOG_POS_LT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RSQRT THEN
      TRANS_TAC REAL_LE_TRANS `&p pow k` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ASM_REWRITE_TAC[REAL_OF_NUM_POW]];
      ASM_SIMP_TAC[GSYM LOG_POW; REAL_ARITH `&1 < p ==> &0 < p`] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_SIMP_TAC[REAL_POW_LT; REAL_ARITH `&1 < p ==> &0 < p`] THEN
      ASM_REWRITE_TAC[REAL_OF_NUM_POW]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE {(p,k) | p IN A /\ k IN (B:num->num->bool) p} /\
    FINITE(Q:num#num->bool)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_PRODUCT_DEPENDENT];
      ASM_MESON_TAC[FINITE_SUBSET]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. &0 <= mangoldt m - (if prime m then log(&m) else &0)`
  ASSUME_TAC THENL
   [SMT_TAC[MANGOLDT_PRIMEPOW; EXP_1; MANGOLDT_POS_LE; LE_REFL]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (IMAGE (\z. FST z EXP SND z) (Q:num#num->bool))
        (\n. mangoldt n - (if prime n then log(&n) else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET THEN
    ASM_SIMP_TAC[FINITE_NUM_RANGE_LE; FINITE_IMAGE] THEN
    X_GEN_TAC `m:num` THEN
    REWRITE_TAC[IN_DIFF; IN_ELIM_THM; IN_IMAGE; NOT_EXISTS_THM] THEN
    STRIP_TAC THEN COND_CASES_TAC THENL
     [MP_TAC(SPECL [`m:num`; `1`] MANGOLDT_PRIMEPOW) THEN
      ASM_REWRITE_TAC[EXP_1; LE_REFL] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[mangoldt; REAL_SUB_RZERO] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_LE_REFL] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `p:num` (X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC) o check (is_exists o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(p:num,k:num)`) THEN
    EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 <= k /\ &(p EXP k) <= x` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `~prime m` THEN ASM_REWRITE_TAC[PRIME_EXP] THEN
    ASM_MESON_TAC[ARITH_RULE `1 <= k /\ ~(k = 1) ==> 2 <= k`];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum (Q:num#num->bool) (\(p,k). log(&p))` THEN
  CONJ_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE_LE o lhand o snd) THEN
    ASM_REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC SUM_EQ THEN EXPAND_TAC "Q" THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM; o_THM] THEN
    SIMP_TAC[MANGOLDT_PRIMEPOW; PRIME_EXP;
             ARITH_RULE `2 <= k ==> 1 <= k /\ ~(k = 1)`; REAL_SUB_RZERO];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {(p,k) | p IN A /\ k IN (B:num->num->bool) p}
        (\(p,k). log(&p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_DIFF; IN_ELIM_PAIR_THM] THEN
    EXPAND_TAC "A" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    SMT_TAC[LOG_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_SUM_PRODUCT; SUM_CONST] THEN
  TRANS_TAC REAL_LE_TRANS `sum (A:num->bool) (\p. log x)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`&1`; `log x / log(&p)`] CARD_REAL_INTERVAL) THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; LOG_POS_LT; REAL_MUL_LID;
                 REAL_ARITH `y - &1 + &1 = y`] THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[SUM_CONST] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "A" THEN
    MP_TAC(SPECL [`&1`; `sqrt x`] CARD_REAL_INTERVAL) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

prioritize_real();;
prioritize_num();;
