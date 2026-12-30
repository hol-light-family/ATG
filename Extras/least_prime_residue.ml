(* ========================================================================= *)
(* The least prime at which a real Dirichlet character is 1, and the least   *)
(* prime at which a Dirichlet character is not 0 and not 1: by the           *)
(* generalized Riemann hypothesis both are at most C log(q)^2. In            *)
(* particular the least prime that is a quadratic residue modulo an odd      *)
(* prime p, and the least prime that is a quadratic non-residue, are at      *)
(* most C log(p)^2.                                                          *)
(*                                                                           *)
(*   GRH_LEAST_PRIME_CHARACTER_ONE                                           *)
(*     |- ?C. !q c. dirichlet_character q c /\ ~(c = chi_0 q) /\             *)
(*                  (!n. real(c n))                                          *)
(*                  ==> ?p. prime p /\ &p <= C * log(&q) pow 2 /\            *)
(*                          c p = Cx(&1)                                     *)
(*   GRH_LEAST_PRIME_CHARACTER_NONRESIDUE                                    *)
(*     |- ?C. !q c. dirichlet_character q c /\ ~(c = chi_0 q)                *)
(*                  ==> ?p. prime p /\ p < q /\ &p <= C * log(&q) pow 2 /\   *)
(*                          ~(c p = Cx(&0)) /\ ~(c p = Cx(&1))               *)
(*   LEAST_PRIME_QUADRATIC_RESIDUE                                           *)
(*     |- ?C. !p. prime p /\ ~(p = 2)                                        *)
(*                ==> ?r. prime r /\ ~(r = p) /\ &r <= C * log(&p) pow 2 /\  *)
(*                        ?x. (x EXP 2 == r) (mod p)                         *)
(*   LEAST_PRIME_QUADRATIC_NONRESIDUE                                        *)
(*     |- ?C. !p. prime p /\ ~(p = 2)                                        *)
(*                ==> ?r. prime r /\ r < p /\ &r <= C * log(&p) pow 2 /\     *)
(*                        ~(?x. (x EXP 2 == r) (mod p))                      *)
(*                                                                           *)
(* In the usual notation: there is a constant C such that for every real     *)
(* Dirichlet character chi modulo q that is not principal some prime         *)
(* p <= C log(q)^2 has chi(p) = 1; such that for every Dirichlet character   *)
(* chi modulo q that is not principal, real or not, some prime p < q with    *)
(* p <= C log(q)^2 has a value chi(p) other than 0 and 1; and such that for  *)
(* every odd prime p some prime r <= C log(p)^2 other than p is a square     *)
(* modulo p, and some prime r < p with r <= C log(p)^2 is not a square       *)
(* modulo p. The second statement and the fourth are                         *)
(* GRH_LEAST_CHARACTER_NONRESIDUE and Ankeny's theorem                       *)
(* ANKENY_LEAST_NONRESIDUE of Extras/least_nonresidue.ml with a prime        *)
(* (N. C. Ankeny, "The least quadratic non residue", Annals of Mathematics   *)
(* 55 (1952), 65-72): a number at which a character is not 0 and not 1 has   *)
(* a prime divisor of this kind. The first and the third are their           *)
(* companions for the value 1. For a quadratic character chi the primes p    *)
(* with chi(p) = 1 are those that split in the quadratic field of chi, and   *)
(* the primes with chi(p) = -1 those that stay prime there; the first two    *)
(* statements bound the least prime of either kind. (Compare                 *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* chapter 13. For the least prime with a given Artin symbol in an           *)
(* extension of number fields under the generalized Riemann hypothesis see   *)
(* J. C. Lagarias and A. M. Odlyzko, "Effective versions of the Chebotarev   *)
(* density theorem", 1977, and, with explicit constants, E. Bach and         *)
(* J. Sorenson, "Explicit bounds for primes in residue classes",             *)
(* Mathematics of Computation 65 (1996), 1717-1735.) The generalized         *)
(* Riemann hypothesis for Dirichlet L-functions is a theorem of this         *)
(* repository (ERH_GRH_DIRICHLET_L_CRITICAL_LINE, RH/grh_main.ml), so the    *)
(* statements have no hypothesis. In the statements:                         *)
(*                                                                           *)
(* - dirichlet_character q c (100/dirichlet.ml of HOL Light) says that c, a  *)
(*   function from the natural numbers to the complex numbers, is a          *)
(*   Dirichlet character modulo q: c(n + q) = c(n), c(n) = 0 exactly if n is *)
(*   not prime to q, and c(m n) = c(m) c(n). chi_0 q is the principal        *)
(*   character modulo q, which is 1 at the numbers prime to q. real(c n)     *)
(*   says that the complex number c n is real; a character with real values  *)
(*   has the values -1, 0 and 1 only (DIRICHLET_CHARACTER_REAL_CASES). A     *)
(*   character that is not principal has a modulus q >= 3. The characters    *)
(*   need not be primitive.                                                  *)
(* - In the first statement p need not be below q: for q = 3 the character   *)
(*   that is not principal is 1 at the n = 1 (mod 3), and the least such     *)
(*   prime is 7. A prime that divides q has c p = 0 and is none of the       *)
(*   primes of the first two statements. (Every character modulo q is 1 at   *)
(*   the primes p = 1 (mod q); the least of them is bounded by               *)
(*   C (phi(q) log(q))^2 in GRH_LEAST_PRIME_PROGRESSION of                   *)
(*   Extras/least_prime_in_progression.ml.)                                  *)
(* - (x EXP 2 == r) (mod p) is the congruence of x^2 and r modulo p, in the  *)
(*   words of EULER_CRITERION of Library/primitive.ml. In the third          *)
(*   statement r is not p, as 0 is a square.                                 *)
(* - & embeds the natural numbers in the real numbers and Cx the real        *)
(*   numbers in the complex numbers; log is the natural logarithm. Each C    *)
(*   is one constant for all moduli and all characters. No value is given    *)
(*   for it here.                                                            *)
(*                                                                           *)
(* The route.                                                                *)
(* - The value 1 (GRH_LEAST_PRIME_CHARACTER_ONE). Let chi be a real          *)
(*   character modulo q that is not principal, chi_0 the principal one, and  *)
(*   x >= 1. Extras/grh_character_sums.ml has the sums with the weights      *)
(*   Lambda(n) (1 - n/x) over the n <= x (Lambda is von Mangoldt's function, *)
(*   mangoldt of Examples/mangoldt.ml): the sum of chi(n) is at most         *)
(*   C1 sqrt(x) log(q) in absolute value (GRH_CESARO_CHARACTER: the          *)
(*   generalized Riemann hypothesis, in the explicit formula for the weight  *)
(*   1 - n/x), and the sum of chi_0(n) differs from x/2 by at most           *)
(*   C2 sqrt(x) log(2 q) (GCS_CESARO_PRINCIPAL: the same for the zeta        *)
(*   function, and a bound for the powers of the primes that divide q). So   *)
(*   the sum T of (chi_0(n) + chi(n)) Lambda(n) (1 - n/x) over the n <= x    *)
(*   has                                                                     *)
(*       |T - x/2| <= a sqrt(x) log(q)   with a = |C1| + 2 |C2|              *)
(*   (LPQ_CESARO_SUM; log(2 q) <= 2 log(q)). Now chi_0(n) + chi(n) is 2      *)
(*   where chi(n) = 1 and 0 elsewhere (LPQ_CHARACTER_NOT_ONE), so T is twice *)
(*   the sum over the n with chi(n) = 1. If no prime p <= x has chi(p) = 1,  *)
(*   the term of T at every prime is 0, the term at every other n is at most *)
(*   2 Lambda(n), and                                                        *)
(*       |T| <= 2 sqrt(x) log(x)                                             *)
(*   (LPQ_PRIME_POWERS), as the powers p^k with k >= 2 up to x contribute at *)
(*   most sqrt(x) log(x) to the sum of Lambda (PRIME_POWER_SUM_SQRT of       *)
(*   Extras/primes_in_progressions.ml). Together                             *)
(*       x/2 <= sqrt(x) (2 log(x) + a log(q)).                               *)
(*   For x = s^2 with s = (4 a + 128) log(q) this says                       *)
(*   s <= 8 log(s) + 2 a log(q), which is false (LPQ_CONSTANT:               *)
(*   log(s) < 4 + s/16, and s >= 64 + 4 a log(q) as log(q) >= 1/2). So some  *)
(*   prime p <= (4 a + 128)^2 log(q)^2 has chi(p) = 1. The weight 1 - n/x is *)
(*   what gives log(q)^2: the sums without it have the error                 *)
(*   sqrt(x) log(q x)^2 and would give log(q)^4.                             *)
(* - A value other than 0 and 1 (GRH_LEAST_PRIME_CHARACTER_NONRESIDUE). A    *)
(*   character is multiplicative, so if it is 0 or 1 at every prime divisor  *)
(*   of a number n > 0, it is 0 or 1 at n (LPQ_CHARACTER_PRIME_DIVISOR). The *)
(*   n of GRH_LEAST_CHARACTER_NONRESIDUE, at which chi is not 0 and not 1,   *)
(*   has therefore a prime divisor p at which chi is not 0 and not 1; and    *)
(*   p <= n, where n < q and n <= C log(q)^2.                                *)
(* - The squares modulo an odd prime p. The Legendre symbol (n/p), as a      *)
(*   function of n, is a real character modulo p that is not principal: it   *)
(*   is jacobi_character p of Sieve/jacobi_character.ml                      *)
(*   (DIRICHLET_CHARACTER_JACOBI, REAL_JACOBI_CHARACTER,                     *)
(*   JACOBI_CHARACTER_NONPRINCIPAL_PRIME). Its value at n is 0 if p divides  *)
(*   n, 1 if p does not divide n and n is a square modulo p, and -1          *)
(*   otherwise (LPQ_JACOBI_CHARACTER_PRIME, from JACOBI_PRIME of             *)
(*   Library/jacobi.ml). So a prime r at which it is 1 is not p and is a     *)
(*   square modulo p (LEAST_PRIME_QUADRATIC_RESIDUE), and a prime r at which *)
(*   it is not 0 and not 1 is not a square modulo p                          *)
(*   (LEAST_PRIME_QUADRATIC_NONRESIDUE).                                     *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   LPQ_CHARACTER_NOT_ONE         chi_0(n) + chi(n) = 0 where a real        *)
(*                                 character chi is not 1                    *)
(*   LPQ_CESARO_SUM                the sum of (chi_0(n) + chi(n)) Lambda(n)  *)
(*                                 (1 - n/x) over the n <= x is              *)
(*                                 x/2 + O(sqrt(x) log(q))                   *)
(*   LPQ_PRIME_POWERS              that sum is at most 2 sqrt(x) log(x) if   *)
(*                                 no prime p <= x has chi(p) = 1            *)
(*   LPQ_CONSTANT                  s >= 1 and 8 log(s) + 2 a l < s for       *)
(*                                 s = (4 a + 128) l, a >= 0 and l >= 1/2    *)
(*   LPQ_CHARACTER_PRIME_DIVISOR   a character that is 0 or 1 at the prime   *)
(*                                 divisors of n > 0 is 0 or 1 at n          *)
(*   LPQ_JACOBI_CHARACTER_PRIME    where jacobi_character p is 0 and where   *)
(*                                 it is 1, for a prime p                    *)
(*                                                                           *)
(* Needs: Extras/grh_character_sums.ml (GRH_CESARO_CHARACTER,                *)
(* GCS_CESARO_PRINCIPAL), Extras/least_nonresidue.ml                         *)
(* (GRH_LEAST_CHARACTER_NONRESIDUE) and Extras/primes_in_progressions.ml     *)
(* (PRIME_POWER_SUM_SQRT). Of HOL Light, all of them loaded by these three   *)
(* files: 100/dirichlet.ml (dirichlet_character, chi_0,                      *)
(* DIRICHLET_CHARACTER_CHI_0, DIRICHLET_CHARACTER_EQ_0,                      *)
(* DIRICHLET_CHARACTER_EQ_1, DIRICHLET_CHARACTER_MUL,                        *)
(* DIRICHLET_CHARACTER_REAL_CASES,                                           *)
(* DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL), Sieve/characters.ml         *)
(* (DIRICHLET_CHARACTER_NORM_LE), Sieve/jacobi_character.ml                  *)
(* (jacobi_character, DIRICHLET_CHARACTER_JACOBI, REAL_JACOBI_CHARACTER,     *)
(* JACOBI_CHARACTER_NONPRINCIPAL_PRIME), Library/jacobi.ml (jacobi,          *)
(* JACOBI_PRIME), Library/prime.ml (PRIME_FACTOR_INDUCT, DIVIDES_REFL),      *)
(* Examples/mangoldt.ml (mangoldt, MANGOLDT_POS_LE, MANGOLDT_PRIMEPOW,       *)
(* LOG_2_BOUNDS), Sieve/nt.ml (FINITE_NUM_RANGE_LE), ANT/algmisc.ml          *)
(* (REAL_LE_LMUL_ABS) and Multivariate/transcendentals.ml (log, LOG_MUL,     *)
(* LOG_POW, LOG_LT_X, LOG_MONO_LE_IMP) with the files below it (complex      *)
(* numbers, vsum, NORM_ARITH).                                               *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/grh_character_sums.ml";;
type_invention_error := false;;
needs "Extras/least_nonresidue.ml";;
type_invention_error := false;;
needs "Extras/primes_in_progressions.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/jacobi.ml";;
needs "Examples/mangoldt.ml";;
needs "100/dirichlet.ml";;
needs "ANT/algmisc.ml";;
needs "Multivariate/transcendentals.ml";;
needs "Sieve/nt.ml";;
needs "Sieve/characters.ml";;
needs "Sieve/jacobi_character.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* LPQ_CHARACTER_NOT_ONE: where a real character c modulo q is not 1, it     *)
(* cancels the principal character. Its values are -1, 0 and 1               *)
(* (DIRICHLET_CHARACTER_REAL_CASES). Where it is 0, n is not prime to q      *)
(* (DIRICHLET_CHARACTER_EQ_0) and chi_0 q n = 0; where it is -1, n is prime  *)
(* to q and chi_0 q n = 1.                                                   *)
(* ------------------------------------------------------------------------- *)

let LPQ_CHARACTER_NOT_ONE = prove
 (`!q c n. dirichlet_character q c /\ (!n. real(c n)) /\ ~(c n = Cx(&1))
           ==> chi_0 q n + c n = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`] DIRICHLET_CHARACTER_REAL_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP DIRICHLET_CHARACTER_EQ_0) THEN
  REWRITE_TAC[chi_0] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* LPQ_CESARO_SUM: for a character c modulo q that is not principal, the sum *)
(* of (chi_0 q n + c n) * mangoldt n * (1 - n/x) over the n <= x is          *)
(* x/2 + O(sqrt(x) log(q)), with one constant A >= 0 for all q, c and        *)
(* x >= 1. It is the sum for chi_0 q, which differs from x/2 by at most      *)
(* C2 sqrt(x) log(2 q) (GCS_CESARO_PRINCIPAL), and the sum for c, which is   *)
(* at most C1 sqrt(x) log(q) in absolute value (GRH_CESARO_CHARACTER). As    *)
(* q >= 2 (DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL),                     *)
(* 0 <= log(2 q) <= 2 log(q), and A = |C1| + 2 |C2| serves                   *)
(* (REAL_LE_LMUL_ABS).                                                       *)
(* ------------------------------------------------------------------------- *)

let LPQ_CESARO_SUM = prove
 (`?A. &0 <= A /\
       !q c x. dirichlet_character q c /\ ~(c = chi_0 q) /\ &1 <= x
               ==> norm(vsum {n | 1 <= n /\ &n <= x}
                             (\n. (chi_0 q n + c n) * Cx(mangoldt n) *
                                  Cx(&1 - &n / x)) - Cx(x / &2))
                   <= A * sqrt x * log(&q)`,
  X_CHOOSE_TAC `C1:real` GRH_CESARO_CHARACTER THEN
  X_CHOOSE_TAC `C2:real` GCS_CESARO_PRINCIPAL THEN
  EXISTS_TAC `abs C1 + &2 * abs C2` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; REPEAT STRIP_TAC] THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `x:real`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`; `x:real`]) THEN
  ASM_SIMP_TAC[ARITH_RULE `2 <= q ==> 1 <= q`; COMPLEX_ADD_RDISTRIB;
               VSUM_ADD; FINITE_NUM_RANGE_LE] THEN
  MATCH_MP_TAC(NORM_ARITH
   `a + b <= e
    ==> norm(v:complex) <= a ==> norm(u - z) <= b
        ==> norm((u + v) - z) <= e`) THEN
  SUBGOAL_THEN
   `&0 <= sqrt x /\ &0 <= log(&q) /\ log(&2 * &q) <= &2 * log(&q) /\
    &0 <= log(&2 * &q)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&2 <= &q` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    SMT_TAC[LOG_MONO_LE_IMP; LOG_MUL; LOG_2_BOUNDS];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C1:real`; `sqrt x * log(&q)`; `sqrt x * log(&q)`]
    REAL_LE_LMUL_ABS) THEN
  MP_TAC(SPECL [`C2:real`; `sqrt x * log(&2 * &q)`; `sqrt x * &2 * log(&q)`]
    REAL_LE_LMUL_ABS) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; REAL_LE_MUL; REAL_LE_LMUL] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* LPQ_PRIME_POWERS: if a real character c modulo q is not 1 at any prime    *)
(* p <= x, the sum of LPQ_CESARO_SUM is at most 2 sqrt(x) log(x) in absolute *)
(* value. Term by term it is at most the sum of                              *)
(* 2 (mangoldt n - (if prime n then log n else 0)), which is at most         *)
(* 2 sqrt(x) log(x) (PRIME_POWER_SUM_SQRT). At a prime n the character is    *)
(* not 1, so the term is 0 (LPQ_CHARACTER_NOT_ONE), and mangoldt n = log n   *)
(* (MANGOLDT_PRIMEPOW). At every other n the term is at most 2 mangoldt n in *)
(* absolute value: chi_0 q n and c n are at most 1 in absolute value         *)
(* (DIRICHLET_CHARACTER_NORM_LE), and 0 <= 1 - n/x <= 1.                     *)
(* ------------------------------------------------------------------------- *)

let LPQ_PRIME_POWERS = prove
 (`!q c x. dirichlet_character q c /\ (!n. real(c n)) /\ &1 <= x /\
           (!p. prime p /\ &p <= x ==> ~(c p = Cx(&1)))
           ==> norm(vsum {n | 1 <= n /\ &n <= x}
                         (\n. (chi_0 q n + c n) * Cx(mangoldt n) *
                              Cx(&1 - &n / x)))
               <= &2 * sqrt x * log x`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum {n | 1 <= n /\ &n <= x}
        (\n. &2 * (mangoldt n - (if prime n then log(&n) else &0)))` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[PRIME_POWER_SUM_SQRT] THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN
  REWRITE_TAC[FINITE_NUM_RANGE_LE; IN_ELIM_THM] THEN
  X_GEN_TAC `n:num` THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `chi_0 q n + (c:num->complex) n = Cx(&0)` SUBST1_TAC THENL
     [MATCH_MP_TAC LPQ_CHARACTER_NOT_ONE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `1`] MANGOLDT_PRIMEPOW) THEN
    ASM_REWRITE_TAC[EXP_1; LE_REFL; COMPLEX_MUL_LZERO; COMPLEX_NORM_0] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_SUB_RZERO] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(NORM_ARITH
     `norm(a:complex) <= &1 /\ norm(b:complex) <= &1
      ==> norm(a + b) <= &2`) THEN
    ASM_MESON_TAC[DIRICHLET_CHARACTER_NORM_LE; DIRICHLET_CHARACTER_CHI_0];
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MP_TAC(SPEC `n:num` MANGOLDT_POS_LE) THEN
    SUBGOAL_THEN `&0 <= &n / x /\ &n / x <= &1` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; REAL_POS; REAL_LE_LDIV_EQ; REAL_MUL_LID;
                   REAL_ARITH `&1 <= x ==> &0 <= x /\ &0 < x`];
      REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* LPQ_CONSTANT: the constant of the theorem. For a >= 0 and l >= 1/2 the    *)
(* number s = (4 a + 128) l is at least 64 + 4 a l, and                      *)
(* log(s) = log(16) + log(s/16) < 4 + s/16 (LOG_MUL, LOG_POW and             *)
(* LOG_2_BOUNDS for log(16) = 4 log(2) <= 4; LOG_LT_X), so that              *)
(* 8 log(s) + 2 a l < s/2 + 32 + 2 a l <= s.                                 *)
(* ------------------------------------------------------------------------- *)

let LPQ_CONSTANT = prove
 (`!a l. &0 <= a /\ &1 / &2 <= l
         ==> &1 <= (&4 * a + &128) * l /\
             &8 * log((&4 * a + &128) * l) + &2 * a * l
             < (&4 * a + &128) * l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `s = (&4 * a + &128) * l` THEN
  SUBGOAL_THEN `&0 <= a * l /\ &64 + &4 * a * l <= s` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL; EXPAND_TAC "s"] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `s / &16` LOG_LT_X) THEN
  MP_TAC(SPECL [`&16`; `s / &16`] LOG_MUL) THEN
  MP_TAC(SPECL [`4`; `&2`] LOG_POW) THEN MP_TAC LOG_2_BOUNDS THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `&16 * s / &16 = s`] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* GRH_LEAST_PRIME_CHARACTER_ONE: a real character c modulo q that is not    *)
(* principal is 1 at some prime p <= C log(q)^2.                             *)
(*                                                                           *)
(* Let a be the constant of LPQ_CESARO_SUM, C = (4 a + 128)^2 and            *)
(* s = (4 a + 128) log(q). As q >= 2, log(q) >= log(2) >= 1/2, so s >= 1 and *)
(* 8 log(s) + 2 a log(q) < s (LPQ_CONSTANT). Suppose that c is not 1 at any  *)
(* prime p <= s^2, and let T be the sum of LPQ_CESARO_SUM for x = s^2. Then  *)
(* |T - s^2/2| <= a s log(q), as sqrt(s^2) = s, and                          *)
(* |T| <= 2 s log(s^2) = 4 s log(s) (LPQ_PRIME_POWERS). So                   *)
(* s^2/2 <= a s log(q) + 4 s log(s), that is, s <= 8 log(s) + 2 a log(q).    *)
(* ------------------------------------------------------------------------- *)

let GRH_LEAST_PRIME_CHARACTER_ONE = prove
 (`?C. !q c. dirichlet_character q c /\ ~(c = chi_0 q) /\ (!n. real(c n))
             ==> ?p. prime p /\ &p <= C * log(&q) pow 2 /\ c p = Cx(&1)`,
  X_CHOOSE_THEN `a:real` STRIP_ASSUME_TAC LPQ_CESARO_SUM THEN
  EXISTS_TAC `(&4 * a + &128) pow 2` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  MP_TAC(SPECL [`a:real`; `log(&q)`] LPQ_CONSTANT) THEN
  ABBREV_TAC `s = (&4 * a + &128) * log(&q)` THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [SUBGOAL_THEN `&2 <= &q` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ASM_SMT_TAC[DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL];
      SMT_TAC[LOG_MONO_LE_IMP; LOG_2_BOUNDS]];
    STRIP_TAC] THEN
  REFUTE_THEN(ASSUME_TAC o REWRITE_RULE
   [NOT_EXISTS_THM; TAUT `~(a /\ b /\ c) <=> a /\ b ==> ~c`]) THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`; `s pow 2`] LPQ_PRIME_POWERS) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`; `s pow 2`]) THEN
  ASM_SIMP_TAC[REAL_POW_LE_1; POW_2_SQRT; LOG_POW;
               REAL_ARITH `&1 <= s ==> &0 <= s /\ &0 < s`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `b + d < norm(z:complex)
    ==> norm(t - z) <= b ==> ~(norm t <= d)`) THEN
  REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_DIV; REAL_ABS_NUM; REAL_ABS_POW;
              REAL_POW2_ABS] THEN
  SUBGOAL_THEN `s * (&8 * log s + &2 * a * log(&q)) < s * s` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* LPQ_CHARACTER_PRIME_DIVISOR: a character c modulo q that is 0 or 1 at     *)
(* every prime divisor of a number n > 0 is 0 or 1 at n. By induction over   *)
(* the prime factors (PRIME_FACTOR_INDUCT): c 1 = 1                          *)
(* (DIRICHLET_CHARACTER_EQ_1), and c(p * n) = c p * c n                      *)
(* (DIRICHLET_CHARACTER_MUL) is a product of two numbers that are 0 or 1,    *)
(* as p and the prime divisors of n divide p * n.                            *)
(* ------------------------------------------------------------------------- *)

let LPQ_CHARACTER_PRIME_DIVISOR = prove
 (`!q c. dirichlet_character q c
         ==> !n. ~(n = 0) /\
                 (!p. prime p /\ p divides n
                      ==> c p = Cx(&0) \/ c p = Cx(&1))
                 ==> c n = Cx(&0) \/ c n = Cx(&1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC PRIME_FACTOR_INDUCT THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP DIRICHLET_CHARACTER_EQ_1 th;
                                    MATCH_MP DIRICHLET_CHARACTER_MUL th]) THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `n:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN
   `((c:num->complex) p = Cx(&0) \/ c p = Cx(&1)) /\
    (c n = Cx(&0) \/ c n = Cx(&1))`
  MP_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
  ASM_MESON_TAC[NUMBER_RULE
   `!p n:num. p divides p * n /\ !r. r divides n ==> r divides p * n`]);;

(* ------------------------------------------------------------------------- *)
(* GRH_LEAST_PRIME_CHARACTER_NONRESIDUE: a character c modulo q that is not  *)
(* principal is not 0 and not 1 at some prime p < q with p <= C log(q)^2.    *)
(* C is the constant of GRH_LEAST_CHARACTER_NONRESIDUE, and the n of that    *)
(* theorem has 1 < n < q, n <= C log(q)^2 and c n not 0 and not 1. So c is   *)
(* not 0 and not 1 at some prime divisor p of n                              *)
(* (LPQ_CHARACTER_PRIME_DIVISOR), and p <= n (DIVIDES_LE).                   *)
(* ------------------------------------------------------------------------- *)

let GRH_LEAST_PRIME_CHARACTER_NONRESIDUE = prove
 (`?C. !q c. dirichlet_character q c /\ ~(c = chi_0 q)
             ==> ?p. prime p /\ p < q /\ &p <= C * log(&q) pow 2 /\
                     ~(c p = Cx(&0)) /\ ~(c p = Cx(&1))`,
  X_CHOOSE_TAC `C:real` GRH_LEAST_CHARACTER_NONRESIDUE THEN
  EXISTS_TAC `C:real` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP
    LPQ_CHARACTER_PRIME_DIVISOR) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 < n ==> ~(n = 0)`; NOT_FORALL_THM; NOT_IMP;
               DE_MORGAN_THM] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(p:num) <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[DIVIDES_LE; ARITH_RULE `1 < n ==> ~(n = 0)`]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LET_TRANS]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `&n` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE]);;

(* ------------------------------------------------------------------------- *)
(* LPQ_JACOBI_CHARACTER_PRIME: for a prime p the character                   *)
(* jacobi_character p is 0 at the multiples of p, and it is 1 at the numbers *)
(* not divisible by p that are squares modulo p. Its value at n is the       *)
(* Jacobi symbol jacobi(n,p) as a complex number (jacobi_character), and for *)
(* a prime p that is 0 if p divides n, 1 if n is a square modulo p, and -1   *)
(* otherwise (JACOBI_PRIME).                                                 *)
(* ------------------------------------------------------------------------- *)

let LPQ_JACOBI_CHARACTER_PRIME = prove
 (`!p n. prime p
         ==> (jacobi_character p n = Cx(&0) <=> p divides n) /\
             (jacobi_character p n = Cx(&1) <=>
              ~(p divides n) /\ ?x. (x EXP 2 == n) (mod p))`,
  SIMP_TAC[jacobi_character; JACOBI_PRIME] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th; CX_INJ] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* LEAST_PRIME_QUADRATIC_RESIDUE, LEAST_PRIME_QUADRATIC_NONRESIDUE: the      *)
(* theorems GRH_LEAST_PRIME_CHARACTER_ONE and                                *)
(* GRH_LEAST_PRIME_CHARACTER_NONRESIDUE for the character jacobi_character p *)
(* of an odd prime p, which is real and not principal                        *)
(* (DIRICHLET_CHARACTER_JACOBI, REAL_JACOBI_CHARACTER,                       *)
(* JACOBI_CHARACTER_NONPRINCIPAL_PRIME), with the same constants. A prime r  *)
(* at which it is 1 is not divisible by p, so it is not p, and it is a       *)
(* square modulo p; a prime r at which it is not 0 and not 1 is not a square *)
(* modulo p (LPQ_JACOBI_CHARACTER_PRIME).                                    *)
(* ------------------------------------------------------------------------- *)

let LEAST_PRIME_QUADRATIC_RESIDUE = prove
 (`?C. !p. prime p /\ ~(p = 2)
           ==> ?r. prime r /\ ~(r = p) /\ &r <= C * log(&p) pow 2 /\
                   ?x. (x EXP 2 == r) (mod p)`,
  X_CHOOSE_TAC `C:real` GRH_LEAST_PRIME_CHARACTER_ONE THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `jacobi_character p`]) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_JACOBI; REAL_JACOBI_CHARACTER;
               JACOBI_CHARACTER_NONPRINCIPAL_PRIME;
               LPQ_JACOBI_CHARACTER_PRIME] THEN
  MESON_TAC[DIVIDES_REFL]);;

let LEAST_PRIME_QUADRATIC_NONRESIDUE = prove
 (`?C. !p. prime p /\ ~(p = 2)
           ==> ?r. prime r /\ r < p /\ &r <= C * log(&p) pow 2 /\
                   ~(?x. (x EXP 2 == r) (mod p))`,
  X_CHOOSE_TAC `C:real` GRH_LEAST_PRIME_CHARACTER_NONRESIDUE THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `jacobi_character p`]) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_JACOBI;
               JACOBI_CHARACTER_NONPRINCIPAL_PRIME;
               LPQ_JACOBI_CHARACTER_PRIME] THEN
  MESON_TAC[]);;

prioritize_real();;
prioritize_num();;
