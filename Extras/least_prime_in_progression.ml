(* ========================================================================= *)
(* The least prime in an arithmetic progression: by the generalized Riemann  *)
(* hypothesis it is at most C (phi(q) log q)^2.                              *)
(*                                                                           *)
(*   GRH_LEAST_PRIME_PROGRESSION                                             *)
(*     |- ?C. !q a. 2 <= q /\ coprime(a,q)                                   *)
(*                  ==> ?p. prime p /\ (p == a) (mod q) /\                   *)
(*                          &p <= C * (&(phi q) * log(&q)) pow 2             *)
(*                                                                           *)
(* In the usual notation: there is a constant C such that for every modulus  *)
(* q >= 2 and every a prime to q some prime p = a (mod q) has                *)
(*                                                                           *)
(*   p <= C (phi(q) log q)^2,                                                *)
(*                                                                           *)
(* where phi is Euler's function. Dirichlet's theorem says that such primes  *)
(* exist (DIRICHLET of 100/dirichlet.ml in HOL Light), and Linnik's theorem  *)
(* of 1944 bounds the least of them by a power of q without any hypothesis.  *)
(* The bound above is what the generalized Riemann hypothesis gives; E. Bach *)
(* and J. Sorenson prove it with explicit constants ("Explicit bounds for    *)
(* primes in residue classes", Math. Comp. 65 (1996), 1717-1735). The        *)
(* hypothesis is a theorem of this repository                                *)
(* (ERH_GRH_DIRICHLET_L_CRITICAL_LINE of RH/grh_main.ml), so the statement   *)
(* has no hypothesis. In it:                                                 *)
(*                                                                           *)
(* - q is the modulus and a any natural number prime to q: coprime(a,q) says *)
(*   that a and q have no common divisor but 1, and (p == a) (mod q) is the  *)
(*   congruence of natural numbers. The moduli start at 2, as log 1 = 0; at  *)
(*   q = 2 the statement says that there is an odd prime below C log(2)^2.   *)
(* - phi q (Library/pocklington.ml of HOL Light) is the number of the        *)
(*   residues modulo q that are prime to q, & embeds the natural numbers in  *)
(*   the real numbers, and log is the natural logarithm.                     *)
(* - C is one constant for all moduli q and all residues a.                  *)
(*                                                                           *)
(* The estimate for the primes of a progression up to x, GRH_PSI_PROGRESSION *)
(* of Extras/primes_in_progressions.ml, has the error sqrt(x) log(q x)^2 and *)
(* would give C phi(q)^2 log(q)^4 here. The theorem comes from the sums with *)
(* the Cesaro weight 1 - n/x, whose error has one logarithm:                 *)
(*                                                                           *)
(*   GRH_CESARO_PROGRESSION                                                  *)
(*     |- ?C. !q a x.                                                        *)
(*            1 <= q /\ coprime(a,q) /\ &1 <= x                              *)
(*            ==> abs(sum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)}        *)
(*                        (\n. mangoldt n * (&1 - &n / x)) -                 *)
(*                    x / (&2 * &(phi q)))                                   *)
(*                <= C * sqrt x * log(&2 * &q)                               *)
(*                                                                           *)
(* In the usual notation, with psi_1(x; q, a) the sum of Lambda(n) (x - n)   *)
(* over the n <= x that are congruent to a modulo q,                         *)
(*                                                                           *)
(*   psi_1(x; q, a) = x^2 / (2 phi(q)) + O(x^(3/2) log(2 q)),                *)
(*                                                                           *)
(* with one constant for all q >= 1, all a prime to q and all x >= 1. Here   *)
(* mangoldt (Examples/mangoldt.ml) is von Mangoldt's function Lambda:        *)
(* mangoldt n is log p if n is a power p^k, k >= 1, of a prime p, and 0      *)
(* otherwise.                                                                *)
(*                                                                           *)
(* The route.                                                                *)
(* - The Cesaro sums over a progression (GRH_CESARO_PROGRESSION). By the     *)
(*   orthogonality of the characters modulo q (CHARACTER_SUM_PROGRESSION of  *)
(*   Extras/primes_in_progressions.ml), phi(q) times the sum over the        *)
(*   n = a (mod q) is the sum over the characters chi modulo q of            *)
(*   cnj(chi(a)) times the sum of chi(n) Lambda(n) (1 - n/x) over all the    *)
(*   n <= x. For the principal character that sum is x/2 with an error of at *)
(*   most C sqrt(x) log(2 q) (GCS_CESARO_PRINCIPAL of                        *)
(*   Extras/grh_character_sums.ml: the Riemann hypothesis, and the primes    *)
(*   that divide q). For each of the other characters it is at most          *)
(*   C sqrt(x) log q (GRH_CESARO_CHARACTER of the same file: the generalized *)
(*   Riemann hypothesis). There are phi(q) characters                        *)
(*   (CARD_DIRICHLET_CHARACTERS of Sieve/bilinear.ml).                       *)
(* - The prime powers (LPP_PRIME_POWERS). If no prime p <= x is congruent to *)
(*   a modulo q, the sum over the progression has only proper prime powers   *)
(*   and is at most sqrt(x) log x (PRIME_POWER_SUM_SQRT of                   *)
(*   Extras/primes_in_progressions.ml).                                      *)
(* - The theorem. In that case x / (2 phi(q)) <= sqrt(x) (C log(2 q) +       *)
(*   log x). For x = y^2 and y = B phi(q) log q this reads                   *)
(*   B log q / 2 <= C log(2 q) + 2 log y, and log y is at most               *)
(*   log B + 2 log q: for a large constant B it is false (LPP_CONSTANT, with *)
(*   B = r^2 and r = 4 C + 24). So some prime p <= B^2 (phi(q) log q)^2 is   *)
(*   congruent to a modulo q.                                                *)
(*                                                                           *)
(* For the sums over characters under the generalized Riemann hypothesis see *)
(* H. Davenport, Multiplicative number theory, chapters 19 and 20, and       *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* chapter 13; the estimates used here are proved in                         *)
(* Extras/von_koch_cesaro.ml and Extras/grh_character_sums.ml.               *)
(*                                                                           *)
(* Needs: Extras/primes_in_progressions.ml (CHARACTER_SUM_PROGRESSION,       *)
(* PRIME_POWER_SUM_SQRT), which is needed first and whose load reads all the *)
(* others, and Extras/grh_character_sums.ml (GRH_CESARO_CHARACTER,           *)
(* GCS_CESARO_PRINCIPAL); of HOL Light Sieve/bilinear.ml                     *)
(* (CARD_DIRICHLET_CHARACTERS), Sieve/characters.ml                          *)
(* (DIRICHLET_CHARACTER_NORM_LE), 100/dirichlet.ml (dirichlet_character,     *)
(* chi_0, DIRICHLET_CHARACTER_CHI_0, FINITE_DIRICHLET_CHARACTERS),           *)
(* Library/pocklington.ml (phi, PHI_LIMIT, PHI_LOWERBOUND_1_STRONG),         *)
(* Examples/mangoldt.ml (mangoldt, MANGOLDT_POS_LE, MANGOLDT_PRIMEPOW,       *)
(* LOG_2_BOUNDS), Sieve/nt.ml (FINITE_NUM_RANGE_LE), ANT/algmisc.ml          *)
(* (REAL_LE_LMUL_ABS) and Multivariate/transcendentals.ml (LOG_MUL, LOG_POW, *)
(* LOG_LT_X, LOG_MONO_LE_IMP) with the files below them.                     *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/primes_in_progressions.ml";;
type_invention_error := false;;
needs "Extras/grh_character_sums.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "ANT/algmisc.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/characters.ml";;
needs "Sieve/bilinear.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The Cesaro sums of the von Mangoldt function over a progression.          *)
(* By the orthogonality of the characters (CHARACTER_SUM_PROGRESSION, with   *)
(* the weights Lambda(n) (1 - n/x)), phi(q) times the sum over the           *)
(* n = a (mod q) is the sum over all characters chi modulo q of              *)
(* cnj(chi(a)) times the sum of chi(n) Lambda(n) (1 - n/x) over the n <= x.  *)
(* The principal character has chi_0(a) = 1 and gives x/2 with an error of   *)
(* at most C sqrt(x) log(2 q) (GCS_CESARO_PRINCIPAL). Each of the others     *)
(* gives at most C sqrt(x) log q (GRH_CESARO_CHARACTER), and there are fewer *)
(* than phi(q) of them (CARD_DIRICHLET_CHARACTERS). The estimate follows on  *)
(* dividing by phi(q).                                                       *)
(* ------------------------------------------------------------------------- *)

let GRH_CESARO_PROGRESSION = prove
 (`?C. !q a x.
        1 <= q /\ coprime(a,q) /\ &1 <= x
        ==> abs(sum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)}
                    (\n. mangoldt n * (&1 - &n / x)) -
                x / (&2 * &(phi q)))
            <= C * sqrt x * log(&2 * &q)`,
  X_CHOOSE_TAC `C1:real` GRH_CESARO_CHARACTER THEN
  X_CHOOSE_TAC `C2:real` GCS_CESARO_PRINCIPAL THEN
  EXISTS_TAC `abs C1 + abs C2` THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `x:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SPEC `q:num`) THEN
  SUBGOAL_THEN
   `&0 <= sqrt x /\ &0 <= log(&q) /\ log(&q) <= log(&2 * &q) /\
    &1 <= &(phi q) /\ ~(&(phi q) = &0)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_EQ] THEN
    ASM_SIMP_TAC[PHI_LOWERBOUND_1_STRONG;
                 ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      RULE_ASSUM_TAC(REWRITE_RULE[GSYM REAL_OF_NUM_LE]) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`q:num`; `a:num`; `\n:num. Cx(mangoldt n) * Cx(&1 - &n / x)`; `x:real`]
   CHARACTER_SUM_PROGRESSION) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)}
         (\n. Cx(mangoldt n) * Cx(&1 - &n / x)) =
    Cx(sum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)}
           (\n. mangoldt n * (&1 - &n / x)))`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM CX_MUL; VSUM_CX]; ALL_TAC] THEN
  ABBREV_TAC
   `S = sum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)}
            (\n. mangoldt n * (&1 - &n / x))` THEN
  ABBREV_TAC
   `W = \c:num->complex.
          cnj(c a) *
          vsum {n | 1 <= n /\ &n <= x}
               (\n. c n * Cx(mangoldt n) * Cx(&1 - &n / x))` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`W:(num->complex)->complex`; `{c | dirichlet_character q c}`;
    `chi_0 q`] VSUM_DELETE) THEN
  ASM_REWRITE_TAC[FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM;
                  DIRICHLET_CHARACTER_CHI_0] THEN
  SUBGOAL_THEN
   `W(chi_0 q) =
    vsum {n | 1 <= n /\ &n <= x}
         (\n. chi_0 q n * Cx(mangoldt n) * Cx(&1 - &n / x))`
  SUBST1_TAC THENL
   [EXPAND_TAC "W" THEN
    ASM_REWRITE_TAC[chi_0; CNJ_CX; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`{c | dirichlet_character q c} DELETE chi_0 q`;
    `W:(num->complex)->complex`; `abs C1 * sqrt x * log(&q)`]
   VSUM_NORM_BOUND) THEN
  REWRITE_TAC[FINITE_DELETE; FINITE_DIRICHLET_CHARACTERS; IN_DELETE;
              IN_ELIM_THM] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `c:num->complex` THEN STRIP_TAC THEN EXPAND_TAC "W" THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 * C1 * sqrt x * log(&q)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE] THEN
      ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE];
      REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC[REAL_LE_MUL] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(CARD({c | dirichlet_character q c} DELETE chi_0 q)) <= &(phi q)`
  MP_TAC THENL
   [ASM_SIMP_TAC[CARD_DELETE; FINITE_DIRICHLET_CHARACTERS; IN_ELIM_THM;
                 DIRICHLET_CHARACTER_CHI_0; CARD_DIRICHLET_CHARACTERS] THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `N = &(CARD({c | dirichlet_character q c} DELETE chi_0 q))` THEN
  ABBREV_TAC
   `T0 = vsum {n | 1 <= n /\ &n <= x}
              (\n. chi_0 q n * Cx(mangoldt n) * Cx(&1 - &n / x))` THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN
   `abs(&(phi q) * S - x / &2)
    <= &(phi q) * (abs C1 + abs C2) * sqrt x * log(&2 * &q)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `abs(&(phi q) * S - x / &2) =
      norm(Cx(&(phi q)) * Cx S - Cx(x / &2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; COMPLEX_NORM_CX]; ALL_TAC] THEN
    MATCH_MP_TAC(NORM_ARITH
     `!t:complex a b.
        norm(u - t) <= a /\ norm(t - v) <= b /\ a + b <= c
        ==> norm(u - v) <= c`) THEN
    MAP_EVERY EXISTS_TAC
     [`T0:complex`; `N * abs C1 * sqrt x * log(&q)`;
      `C2 * sqrt x * log(&2 * &q)`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH
     `p * (c1 + c2) * r * l = p * c1 * r * l + p * c2 * r * l`] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "N" THEN REWRITE_TAC[REAL_POS] THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_REWRITE_TAC[REAL_ABS_POS];
        REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
          [ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC]) THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `&1 * abs C2 * sqrt x * log(&2 * &q)` THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `S - x / (&2 * &(phi q)) = (&(phi q) * S - x / &2) / &(phi q)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(&(phi q) = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LE_LDIV_EQ;
               REAL_ARITH `&1 <= p ==> abs p = p /\ &0 < p`] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* If no prime p <= x is congruent to a modulo q, the Cesaro sum over the    *)
(* progression has only the proper prime powers: each term is at most        *)
(* Lambda(n), with n not a prime, and the sum of these over all n <= x is at *)
(* most sqrt(x) log x (PRIME_POWER_SUM_SQRT).                                *)
(* ------------------------------------------------------------------------- *)

let LPP_PRIME_POWERS = prove
 (`!q a x. &1 <= x /\ (!p. prime p /\ (p == a) (mod q) ==> x < &p)
           ==> sum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)}
                   (\n. mangoldt n * (&1 - &n / x))
               <= sqrt x * log x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum {n | 1 <= n /\ &n <= x}
        (\n. mangoldt n - (if prime n then log(&n) else &0))` THEN
  ASM_SIMP_TAC[PRIME_POWER_SUM_SQRT] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum {n | 1 <= n /\ &n <= x /\ (n == a) (mod q)}
        (\n. mangoldt n - (if prime n then log(&n) else &0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE THEN CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{n | 1 <= n /\ &n <= x}` THEN
      REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN SET_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[REAL_NOT_LT]; ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_RZERO] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[MANGOLDT_POS_LE] THEN
    REWRITE_TAC[REAL_ARITH `&1 - y <= &1 <=> &0 <= y`] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_POS] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC[FINITE_NUM_RANGE_LE] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `n:num` THEN DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_SUB_RZERO; MANGOLDT_POS_LE] THEN
    MP_TAC(SPECL [`n:num`; `1`] MANGOLDT_PRIMEPOW) THEN
    ASM_REWRITE_TAC[EXP_1; LE_REFL] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The least prime in a progression. Let A be the constant of                *)
(* GRH_CESARO_PROGRESSION, r = 4 A + 24, y = r^2 phi(q) log q and x = y^2,   *)
(* and suppose that no prime p <= x is congruent to a modulo q. Then the     *)
(* Cesaro sum is at most y log x = 2 y log y (LPP_PRIME_POWERS) and at       *)
(* least x / (2 phi(q)) - A y log(2 q), where x / (2 phi(q)) is              *)
(* y r^2 log q / 2. As log(2 q) <= 2 log q and                               *)
(* log y = 2 log r + log phi(q) + log log q <= 2 r + 2 log q, this gives     *)
(*     r^2 log q / 2 <= 4 r + 4 log q + 2 A log q,                           *)
(* which is false for log q >= 1/2 (LPP_CONSTANT).                           *)
(* ------------------------------------------------------------------------- *)

let LPP_CONSTANT = prove
 (`!A L. &0 <= A /\ &1 / &2 <= L
         ==> &4 * (&4 * A + &24) + &4 * L + &2 * A * L
             < (&4 * A + &24) pow 2 * L / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L - &1 / &2`;
                 `(&4 * A + &24) pow 2 / &2 - &2 * A - &4`] REAL_LE_MUL) THEN
  MP_TAC(ISPECL [`&4 * A + &23`; `A + &2`] REAL_LT_MUL) THEN
  MP_TAC(SPEC `A:real` REAL_LE_POW_2) THEN
  ASM_REAL_ARITH_TAC);;

let GRH_LEAST_PRIME_PROGRESSION = prove
 (`?C. !q a. 2 <= q /\ coprime(a,q)
             ==> ?p. prime p /\ (p == a) (mod q) /\
                     &p <= C * (&(phi q) * log(&q)) pow 2`,
  X_CHOOSE_TAC `C0:real` GRH_CESARO_PROGRESSION THEN
  EXISTS_TAC `((&4 * abs C0 + &24) pow 2) pow 2` THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  ABBREV_TAC `A = abs C0` THEN
  ABBREV_TAC `r = &4 * A + &24` THEN
  ABBREV_TAC `P = &(phi q)` THEN
  ABBREV_TAC `L = log(&q)` THEN
  ABBREV_TAC `y = r pow 2 * P * L` THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ c) <=> a /\ b ==> ~c`;
    REAL_NOT_LE]) THEN
  SUBGOAL_THEN `&0 <= A /\ &24 <= r` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["r"; "A"] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 <= &q /\ &1 <= P /\ P <= &q` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[REAL_OF_NUM_LE; PHI_LIMIT] THEN
    ASM_SIMP_TAC[PHI_LOWERBOUND_1_STRONG; ARITH_RULE `2 <= q ==> 1 <= q`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 <= L /\ log(&2 * &q) <= &2 * L`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `log(&2) <= L` MP_TAC THENL
     [EXPAND_TAC "L" THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_MUL; REAL_ARITH `&0 < &2`;
                 REAL_ARITH `&2 <= x ==> &0 < x`] THEN
    MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&576 <= r pow 2 /\ &1 / &2 <= P * L` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`2`; `&24`; `r:real`] REAL_POW_LE2) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC[];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= y` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&576 * &1 / &2` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `log y <= &2 * r + &2 * L` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `&0 < r /\ &0 < r pow 2 /\ &0 < P /\ &0 < L /\ &0 < P * L`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`r pow 2`; `P * L`] LOG_MUL) THEN
    MP_TAC(SPECL [`P:real`; `L:real`] LOG_MUL) THEN
    MP_TAC(SPECL [`2`; `r:real`] LOG_POW) THEN
    MP_TAC(SPEC `r:real` LOG_LT_X) THEN MP_TAC(SPEC `L:real` LOG_LT_X) THEN
    MP_TAC(SPECL [`P:real`; `&q`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `a:num`; `y pow 2`]) THEN
  MP_TAC(SPECL [`q:num`; `a:num`; `y pow 2`] LPP_PRIME_POWERS) THEN
  ASM_SIMP_TAC[REAL_POW_LE_1; ARITH_RULE `2 <= q ==> 1 <= q`; POW_2_SQRT;
               LOG_POW; REAL_ARITH `&1 <= y ==> &0 <= y /\ &0 < y`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC
   `S = sum {n | 1 <= n /\ &n <= y pow 2 /\ (n == a) (mod q)}
            (\n. mangoldt n * (&1 - &n / y pow 2))` THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `y pow 2 / (&2 * P) <= y * (&4 * r + &4 * L + &2 * A * L)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `y * &2 * log y + A * y * &2 * L` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `C0 * y * log(&2 * &q) <= A * y * &2 * L` MP_TAC THENL
       [EXPAND_TAC "A" THEN MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN
          CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          MATCH_MP_TAC LOG_POS THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
        ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_ARITH
       `y * &2 * l + A * y * &2 * L <=
        y * (&4 * r + &4 * L + &2 * A * L) <=>
        y * &2 * l <= y * (&4 * r + &4 * L)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `y pow 2 / (&2 * P) = y * r pow 2 * L / &2` SUBST1_TAC THENL
   [EXPAND_TAC "y" THEN
    SUBGOAL_THEN `~(P = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LMUL_EQ; REAL_ARITH `&1 <= y ==> &0 < y`] THEN
  REWRITE_TAC[REAL_NOT_LE] THEN EXPAND_TAC "r" THEN
  MATCH_MP_TAC LPP_CONSTANT THEN ASM_REWRITE_TAC[]);;

prioritize_real();;
prioritize_num();;
