(* ========================================================================= *)
(* The order of an integer modulo a prime p and its divisibility by a prime  *)
(* q: the elementary part of Hasse's theorems on the density of the primes   *)
(* p for which q divides the order of a given integer modulo p, and of the   *)
(* primes that divide a number 2^n + 1.                                      *)
(*                                                                           *)
(*   HASSE_ORDER_POWER_RESIDUE                                               *)
(*     |- !p q j a.                                                          *)
(*          prime p /\ prime q /\                                            *)
(*          q EXP j divides p - 1 /\ ~(q EXP (j + 1) divides p - 1)          *)
(*          ==> ((!n. (a pow n == &1) (mod &p) ==> q divides n) <=>          *)
(*               ~((a pow ((p - 1) DIV (q EXP j)) == &1) (mod &p)))          *)
(*   HASSE_EVEN_ORDER                                                        *)
(*     |- !p. prime p                                                        *)
(*            ==> ((?n. p divides 2 EXP n + 1) <=> EVEN(order p 2))          *)
(*   HASSE_TWO_POWER_PLUS_ONE_ORDER                                          *)
(*     |- !p. prime p                                                        *)
(*            ==> ((?n. p divides 2 EXP n + 1) <=>                           *)
(*                 p = 2 \/                                                  *)
(*                 ~(&p divides &2) /\                                       *)
(*                 (!n. (&2 pow n == &1) (mod &p) ==> 2 divides n))          *)
(*   HASSE_ORDER_DECOMPOSITION                                               *)
(*     |- !q a x J.                                                          *)
(*          prime q /\ x < &(q EXP (J + 1))                                  *)
(*          ==> CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\           *)
(*                        !n. (a pow n == &1) (mod &p) ==> q divides n} +    *)
(*              nsum (1..J)                                                  *)
(*                   (\j. CARD {p | prime p /\ &p <= x /\                    *)
(*                                  (p == 1) (mod (q EXP j)) /\              *)
(*                                  (a pow ((p - 1) DIV (q EXP j)) == &1)    *)
(*                                  (mod &p)}) =                             *)
(*              nsum (0..J)                                                  *)
(*                   (\j. CARD {p | prime p /\ &p <= x /\                    *)
(*                                  (p == 1) (mod (q EXP (j + 1))) /\        *)
(*                                  (a pow ((p - 1) DIV (q EXP j)) == &1)    *)
(*                                  (mod &p)})                               *)
(*   HASSE_ORDER_DECOMPOSITION_CUT                                           *)
(*     |- !q a x J.                                                          *)
(*          prime q                                                          *)
(*          ==> CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\           *)
(*                        !n. (a pow n == &1) (mod &p) ==> q divides n} +    *)
(*              nsum (1..J)                                                  *)
(*                   (\j. CARD {p | prime p /\ &p <= x /\                    *)
(*                                  (p == 1) (mod (q EXP j)) /\              *)
(*                                  (a pow ((p - 1) DIV (q EXP j)) == &1)    *)
(*                                  (mod &p)}) +                             *)
(*              CARD {p | prime p /\ &p <= x /\                              *)
(*                        (p == 1) (mod (q EXP (J + 1))) /\                  *)
(*                        (a pow ((p - 1) DIV (q EXP J)) == &1) (mod &p) /\  *)
(*                        ~(!n. (a pow n == &1) (mod &p) ==> q divides n)} = *)
(*              nsum (0..J)                                                  *)
(*                   (\j. CARD {p | prime p /\ &p <= x /\                    *)
(*                                  (p == 1) (mod (q EXP (j + 1))) /\        *)
(*                                  (a pow ((p - 1) DIV (q EXP j)) == &1)    *)
(*                                  (mod &p)})                               *)
(*                                                                           *)
(* In the usual notation. Let p be a prime and a an integer that p does not  *)
(* divide. The order ord_p(a) of a modulo p is the least n >= 1 with         *)
(* a^n == 1 (mod p); the n >= 0 with a^n == 1 (mod p) are its multiples, and *)
(* p - 1 is one of them (Fermat). So a prime q divides ord_p(a) if and only  *)
(* if every n with a^n == 1 (mod p) is divisible by q, and this is how the   *)
(* statements say it.                                                        *)
(* - Let q be a prime and q^j the exact power of q that divides p - 1. Then  *)
(*   q divides ord_p(a) if and only if a^((p - 1)/q^j) is not == 1 (mod p)   *)
(*   (HASSE_ORDER_POWER_RESIDUE). By Euler's criterion the congruence        *)
(*   a^((p - 1)/q^j) == 1 (mod p) says that a is a q^j-th power modulo p:    *)
(*   q does not divide the order of a if and only if a is a q^j-th power     *)
(*   residue modulo p.                                                       *)
(* - A prime p divides a number 2^n + 1, n >= 0, if and only if p = 2 or the *)
(*   order of 2 modulo p is even (HASSE_EVEN_ORDER with the order of the     *)
(*   library, HASSE_TWO_POWER_PLUS_ONE_ORDER with the order as above).       *)
(* - Let q be a prime, a an integer and x a real number, and for j >= 0 let  *)
(*     S_j be the set of the primes p <= x with p == 1 (mod q^j) and         *)
(*         a^((p - 1)/q^j) == 1 (mod p),                                     *)
(*     T_j the set of the primes p <= x with p == 1 (mod q^(j+1)) and        *)
(*         a^((p - 1)/q^j) == 1 (mod p), a subset of S_j, and                *)
(*     E the set of the primes p <= x that do not divide a and for which q   *)
(*         divides ord_p(a).                                                 *)
(*   Then |E| + |S_1| + ... + |S_J| = |T_0| + |T_1| + ... + |T_J| for every  *)
(*   J with q^(J+1) > x (HASSE_ORDER_DECOMPOSITION); and for every J >= 0    *)
(*   the same holds with one term more on the left, the number of the p in   *)
(*   T_J for which q does not divide ord_p(a)                                *)
(*   (HASSE_ORDER_DECOMPOSITION_CUT).                                        *)
(* The last two are the decomposition of the primes by the exact power of q  *)
(* in p - 1 that gives the density of the set E among the primes: the        *)
(* difference of S_j and T_j is the set of the p <= x, not dividing a, for   *)
(* which q^j is the exact power of q in p - 1 and q does not divide          *)
(* ord_p(a), and S_0 is the set of the p <= x that do not divide a. For a    *)
(* not 0 and apart from the primes that divide q a, the primes of S_j and    *)
(* of T_j are the p <= x that split completely in the number fields          *)
(* Q(zeta_(q^j), a^(1/q^j)) and Q(zeta_(q^(j+1)), a^(1/q^j)). The primes     *)
(* that split completely in such a field have a density, the reciprocal of   *)
(* its degree, and the density of E is the sum of those for the T_j less     *)
(* the sum of those for the S_j with j >= 1. It is q / (q^2 - 1) for an odd  *)
(* prime q and an integer a that is not a q-th power (H. Hasse,              *)
(* Mathematische Annalen 162 (1965), 74-76), and 17/24 for q = 2 and a = 2,  *)
(* which by the second statement above is the density of the primes that     *)
(* divide a number 2^n + 1 (H. Hasse, Mathematische Annalen 166 (1966),      *)
(* 19-23). The densities are not proved in this file, which has the          *)
(* elementary statements only. No hypothesis is used, and the file needs     *)
(* Extras/hooley_sieve.ml and HOL Light's library alone: its load reads no   *)
(* other file of this repository. Extras/hasse_density.ml takes the two      *)
(* densities from HASSE_TWO_POWER_PLUS_ONE_ORDER and                         *)
(* HASSE_ORDER_DECOMPOSITION; Hasse's theorems have no hypothesis, and what  *)
(* the extended Riemann hypothesis for Dedekind zeta functions, a theorem    *)
(* of this repository, adds there is the error term. In the statements:      *)
(*                                                                           *)
(* - p, q, j, n and J are natural numbers, a is an integer and x is a real   *)
(*   number. & embeds the natural numbers in the integers (&p divides a,     *)
(*   &1, &2 and mod &p in the congruences of powers of a and of &2) and in   *)
(*   the real numbers (&p <= x and x < &(q EXP (J + 1))). q EXP j is the     *)
(*   power of natural numbers and a pow n that of an integer with a natural  *)
(*   exponent; p - 1 and DIV are the subtraction and the division of         *)
(*   natural numbers.                                                        *)
(* - (u == v) (mod k) is the congruence, of natural numbers in               *)
(*   (p == 1) (mod (q EXP j)) and of integers in the others; divides is      *)
(*   divisibility, of natural numbers or of integers.                        *)
(* - "q divides the order of a modulo p" is written                          *)
(*   !n. (a pow n == &1) (mod &p) ==> q divides n, in the sets together with *)
(*   ~(&p divides a): if p divides a, then a^n == 1 (mod p) only for n = 0   *)
(*   and the condition holds for every q. In HASSE_ORDER_POWER_RESIDUE       *)
(*   both sides hold in that case. There j = 0 is allowed: q does not        *)
(*   divide p - 1 then, and both sides fail if p does not divide a.          *)
(* - order p 2 (Library/pocklington.ml of HOL Light) is the order of 2       *)
(*   modulo p for an odd p, and 0 for an even p. So HASSE_EVEN_ORDER holds   *)
(*   for p = 2 too: 2 divides 2^0 + 1, and order 2 2 = 0 is even.            *)
(* - CARD s is the number of the elements of the set s; the sets here are    *)
(*   finite. nsum (1..J) f is the sum of the natural numbers f 1, ..., f J,  *)
(*   which is 0 for J = 0.                                                   *)
(* - In HASSE_ORDER_DECOMPOSITION every real x is allowed: for x < 2 all     *)
(*   the sets are empty. For a = 0 they are empty too, and for q = 2 the     *)
(*   prime 2 is in no S_j with j >= 1 and in no T_j.                         *)
(*                                                                           *)
(* The route. Let p be a prime and a an integer.                             *)
(* (a) The order. Let d be the order of the remainder of a modulo p,         *)
(*     order p (num_of_int(a rem &p)), as in Extras/hooley_sieve.ml; it is   *)
(*     ord_p(a) if p does not divide a, and 0 if it does. Then               *)
(*     a^n == 1 (mod p) if and only if d divides n (ARTIN_ORDER_INT there),  *)
(*     so every n with a^n == 1 (mod p) is divisible by q if and only if q   *)
(*     divides d (HASSE_ORDER_DIVIDES). And a^(p - 1) == 1 (mod p) if and    *)
(*     only if p does not divide a (ARTIN_INDEX there, at k = 1).            *)
(* (b) HASSE_ORDER_POWER_RESIDUE. Let p - 1 = q^j m with q not dividing m;   *)
(*     the statement is that q divides d if and only if d does not divide    *)
(*     m. For d = 0 both hold, as m is not 0. Otherwise d divides            *)
(*     p - 1 = q^j m (ORDER_DIVIDES_PHI). If q divides d and d divides m,    *)
(*     then q divides m, which is not so. If q does not divide d, then d is  *)
(*     prime to q^j and so divides m.                                        *)
(* (c) HASSE_EVEN_ORDER. For p = 2 both sides hold. Let p be odd and d the   *)
(*     order of 2 modulo p, so that 2^n == 1 (mod p) if and only if d        *)
(*     divides n (ORDER_DIVIDES), and d is not 0. If p divides 2^n + 1, then *)
(*     2^(2n) == 1, so d divides 2n; an odd d would divide n, and p would    *)
(*     divide both 2^n - 1 and 2^n + 1, so 2. If d = 2k, then p divides      *)
(*     (2^k)^2 - 1 = (2^k - 1)(2^k + 1) and not 2^k - 1, as d does not       *)
(*     divide k; so p divides 2^k + 1. HASSE_TWO_POWER_PLUS_ONE_ORDER is the *)
(*     same statement: d is even if and only if every n with 2^n == 1 is.    *)
(* (d) The decomposition. Among the p in T_j let R_j be the set of those     *)
(*     for which q divides ord_p(a) and U_j the set of the others, so that   *)
(*     |T_j| = |R_j| + |U_j|. Then E = R_0: a prime p of E has               *)
(*     a^(p - 1) == 1 and so p == 1 (mod q) (HASSE_ORDER_BASE). And S_(j+1)  *)
(*     is the union of U_j and R_(j+1), which have no common element         *)
(*     (HASSE_ORDER_STEP): for p - 1 = q^(j+1) m the prime p is in S_(j+1)   *)
(*     exactly if d divides m, in U_j exactly if d divides q m and q does    *)
(*     not divide d, and in R_(j+1) exactly if q divides m, d divides m and  *)
(*     q divides d. So                                                       *)
(*     |S_(j+1)| = |U_j| + |R_(j+1)|, and by induction on J                  *)
(*       |E| + |S_1| + ... + |S_J| + |U_J| = |T_0| + ... + |T_J|             *)
(*     (HASSE_ORDER_DECOMPOSITION_CUT). If q^(J+1) > x, then T_J is empty,   *)
(*     as a prime p == 1 (mod q^(J+1)) is greater than q^(J+1)               *)
(*     (HASSE_ORDER_DECOMPOSITION).                                          *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   HASSE_ORDER_DIVIDES        every n with a^n == 1 (mod p) is divisible   *)
(*                              by q if and only if q divides the order of   *)
(*                              the remainder of a                           *)
(*   HASSE_ORDER_BASE           E is R_0, for each prime p                   *)
(*   HASSE_ORDER_STEP           S_(j+1) is the union of U_j and R_(j+1),     *)
(*                              for each p                                   *)
(*   HASSE_PRIMES_SPLIT         the number of the primes p <= x with one of  *)
(*                              two properties that exclude each other       *)
(*                                                                           *)
(* Needs Extras/hooley_sieve.ml (ARTIN_ORDER_INT, ARTIN_INDEX) and, of HOL   *)
(* Light: Library/prime.ml (COPRIME_LEXP, COPRIME_REFL, DIVIDES_0,           *)
(* DIVIDES_1, DIVIDES_2, DIVIDES_PRIME_PRIME, DIVIDES_REFL, DIVIDES_RMUL,    *)
(* DIVIDES_SUB_1, DIVIDES_TRANS, DIVIDES_ZERO, PRIME_1, PRIME_2,             *)
(* PRIME_COPRIME_EQ, PRIME_DIVPROD_EQ, PRIME_GE_2, PRIME_IMP_NZ),            *)
(* Library/pocklington.ml (order, CONG_1_DIVIDES, CONG_MOD_1, CONG_TO_1,     *)
(* ORDER, ORDER_DIVIDES, ORDER_DIVIDES_PHI, ORDER_EQ_0, PHI_PRIME) and       *)
(* Sieve/primes.ml (FINITE_PRIMES_LE_REAL).                                  *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

(* This file reads Extras/hooley_sieve.ml and no other file of the           *)
(* repository. A file that needs it beside other files of the repository     *)
(* names those first: they read the proof of a Riemann hypothesis and with   *)
(* it Multivariate/make_complex.ml of HOL Light, which must be read before   *)
(* the files that need parts of it.                                          *)

type_invention_error := false;;
needs "Extras/hooley_sieve.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Sieve/primes.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* HASSE_ORDER_DIVIDES: let p >= 1 and d = order p (num_of_int(a rem &p)),   *)
(* the order of the remainder of the integer a modulo p. Every n with        *)
(* a^n == 1 (mod p) is divisible by q if and only if q divides d. For        *)
(* a^n == 1 (mod p) if and only if d divides n (ARTIN_ORDER_INT of           *)
(* Extras/hooley_sieve.ml).                                                  *)
(*                                                                           *)
(* HASSE_ORDER_POWER_RESIDUE: let p and q be primes, q^j the exact power of  *)
(* q that divides p - 1, and a an integer. Then every n with                 *)
(* a^n == 1 (mod p) is divisible by q if and only if a^((p - 1)/q^j) is not  *)
(* == 1 (mod p).                                                             *)
(*                                                                           *)
(* Let p - 1 = q^j m, so that q does not divide m and m is not 0. The        *)
(* statement says that q divides d if and only if d does not divide m. If    *)
(* d = 0, both hold. If not, the remainder of a is prime to p (ORDER_EQ_0)   *)
(* and d divides phi(p) = p - 1 = q^j m (ORDER_DIVIDES_PHI, PHI_PRIME). If q *)
(* divides d and d divides m, then q divides m. If q does not divide d,      *)
(* then d is prime to q^j and so divides m.                                  *)
(* ------------------------------------------------------------------------- *)

let HASSE_ORDER_DIVIDES = prove
 (`!p q (a:int).
        ~(p = 0)
        ==> ((!n. (a pow n == &1) (mod &p) ==> q divides n) <=>
             q divides order p (num_of_int(a rem &p)))`,
  SIMP_TAC[ARTIN_ORDER_INT] THEN MESON_TAC[DIVIDES_REFL; DIVIDES_TRANS]);;

let HASSE_ORDER_POWER_RESIDUE = prove
 (`!p q j (a:int).
        prime p /\ prime q /\
        q EXP j divides p - 1 /\ ~(q EXP (j + 1) divides p - 1)
        ==> ((!n. (a pow n == &1) (mod &p) ==> q divides n) <=>
             ~((a pow ((p - 1) DIV (q EXP j)) == &1) (mod &p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; EXP_1] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `m:num` o GEN_REWRITE_RULE I [divides]) THEN
  SUBGOAL_THEN `(p - 1) DIV (q EXP j) = m /\ ~(q divides m) /\ ~(m = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIV_MULT; EXP_EQ_0; PRIME_IMP_NZ] THEN CONJ_TAC THENL
     [UNDISCH_TAC `~(q EXP j * q divides p - 1)` THEN
      ASM_REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC NUMBER_RULE;
      DISCH_THEN SUBST_ALL_TAC THEN MP_TAC(SPEC `p:num` PRIME_GE_2) THEN
      UNDISCH_TAC `p - 1 = q EXP j * 0` THEN
      ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HASSE_ORDER_DIVIDES; ARTIN_ORDER_INT; PRIME_IMP_NZ] THEN
  MP_TAC(SPECL [`num_of_int(a rem &p)`; `p:num`] ORDER_DIVIDES_PHI) THEN
  ASM_SIMP_TAC[PHI_PRIME;
               MESON[ORDER_EQ_0] `coprime(n,b) <=> ~(order n b = 0)`] THEN
  SPEC_TAC(`order p (num_of_int(a rem &p))`,`d:num`) THEN GEN_TAC THEN
  ASM_CASES_TAC `d = 0` THEN ASM_REWRITE_TAC[DIVIDES_0; DIVIDES_ZERO] THEN
  DISCH_TAC THEN EQ_TAC THENL [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(NUMBER_RULE
   `!c. d divides c * m /\ coprime(c,d) ==> d divides m`) THEN
  EXISTS_TAC `q EXP j` THEN ASM_SIMP_TAC[COPRIME_LEXP; PRIME_COPRIME_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The primes that divide a number 2^n + 1.                                  *)
(*                                                                           *)
(* HASSE_EVEN_ORDER: a prime p divides 2^n + 1 for some n if and only if     *)
(* order p 2 is even. For p = 2 both hold: 2 divides 2^0 + 1, and            *)
(* order 2 2 = 0 (ORDER_EQ_0). Let p be odd and d = order p 2, which is not  *)
(* 0, so that 2^n == 1 (mod p) if and only if d divides n (ORDER_DIVIDES).   *)
(* If p divides 2^n + 1, then 2^(2n) == 1 and d divides 2n; if d were odd,   *)
(* d would divide n, and p would divide 2 with 2^n == 1 and 2^n + 1. If      *)
(* d = 2k, then (2^k)^2 == 1 and 2^k is not == 1, as 2k does not divide k;   *)
(* with 2^k = z + 1 the prime p divides z (z + 2) and not z, so it divides   *)
(* z + 2 = 2^k + 1.                                                          *)
(*                                                                           *)
(* HASSE_TWO_POWER_PLUS_ONE_ORDER: the same with the order written out: a    *)
(* prime p divides 2^n + 1 for some n if and only if p = 2, or p is odd      *)
(* and every n with 2^n == 1 (mod p) is even. For the n with                 *)
(* 2^n == 1 (mod p) are the multiples of order p 2.                          *)
(* ------------------------------------------------------------------------- *)

let HASSE_EVEN_ORDER = prove
 (`!p. prime p ==> ((?n. p divides 2 EXP n + 1) <=> EVEN(order p 2))`,
  GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `p = 2` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `order 2 2 = 0` SUBST1_TAC THENL
     [REWRITE_TAC[ORDER_EQ_0; COPRIME_REFL; ARITH_EQ]; ALL_TAC] THEN
    REWRITE_TAC[EVEN] THEN EXISTS_TAC `0` THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[DIVIDES_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `coprime(p,2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PRIME_COPRIME_EQ; DIVIDES_PRIME_PRIME; PRIME_2];
    ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_TAC `n:num`) THEN
    GEN_REWRITE_TAC I [TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `order p 2 divides n` MP_TAC THENL
     [SUBGOAL_THEN `order p 2 divides 2 * n` MP_TAC THENL
       [REWRITE_TAC[GSYM ORDER_DIVIDES] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
        REWRITE_TAC[EXP_MULT] THEN UNDISCH_TAC `p divides 2 EXP n + 1` THEN
        SPEC_TAC(`2 EXP n`,`y:num`) THEN CONV_TAC NUMBER_RULE;
        MATCH_MP_TAC(NUMBER_RULE
         `coprime(t:num,d) ==> d divides t * n ==> d divides n`) THEN
        ASM_SIMP_TAC[PRIME_COPRIME_EQ; PRIME_2; DIVIDES_2]];
      REWRITE_TAC[GSYM ORDER_DIVIDES] THEN DISCH_TAC THEN
      SUBGOAL_THEN `p divides 2` MP_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`(2 EXP n == 1) (mod p)`; `p divides 2 EXP n + 1`] THEN
        SPEC_TAC(`2 EXP n`,`y:num`) THEN CONV_TAC NUMBER_RULE;
        ASM_MESON_TAC[DIVIDES_PRIME_PRIME; PRIME_2]]];
    REWRITE_TAC[EVEN_EXISTS] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
    EXISTS_TAC `k:num` THEN MP_TAC(SPECL [`p:num`; `2`] ORDER) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
    REWRITE_TAC[EXP_MULT] THEN
    SUBGOAL_THEN `~((2 EXP k == 1) (mod p))` MP_TAC THENL
     [ASM_REWRITE_TAC[ORDER_DIVIDES] THEN
      DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
      MP_TAC(SPECL [`p:num`; `2`] ORDER_EQ_0) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `2 EXP k` num_CASES) THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num` SUBST1_TAC) THEN REWRITE_TAC[ADD1] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `p divides z * (z + 2)` MP_TAC THENL
     [POP_ASSUM MP_TAC THEN CONV_TAC NUMBER_RULE; ALL_TAC] THEN
    ASM_SIMP_TAC[PRIME_DIVPROD_EQ; ARITH_RULE `(z + 1) + 1 = z + 2`] THEN
    ASM_MESON_TAC[NUMBER_RULE `p divides z ==> (z + 1 == 1) (mod p)`]]);;

let HASSE_TWO_POWER_PLUS_ONE_ORDER = prove
 (`!p. prime p
       ==> ((?n. p divides 2 EXP n + 1) <=>
            p = 2 \/
            ~(&p divides (&2:int)) /\
            (!n. ((&2:int) pow n == &1) (mod &p) ==> 2 divides n))`,
  GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `p = 2` THEN
  ASM_REWRITE_TAC[] THENL
   [EXISTS_TAC `0` THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[DIVIDES_REFL];
    ASM_SIMP_TAC[HASSE_EVEN_ORDER] THEN
    REWRITE_TAC[INT_OF_NUM_POW; GSYM num_congruent; GSYM num_divides] THEN
    ASM_SIMP_TAC[DIVIDES_PRIME_PRIME; PRIME_2; ORDER_DIVIDES] THEN
    REWRITE_TAC[GSYM DIVIDES_2] THEN
    MESON_TAC[DIVIDES_REFL; DIVIDES_TRANS]]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition, for each prime p. Let q be a prime and a an integer,   *)
(* and say that p is of the first kind if every n with a^n == 1 (mod p) is   *)
(* divisible by q, and of the second kind if not.                            *)
(*                                                                           *)
(* HASSE_ORDER_BASE: a prime p does not divide a and is of the first kind if *)
(* and only if p == 1 (mod q), a^(p - 1) == 1 (mod p) and p is of the first  *)
(* kind. For a^(p - 1) == 1 (mod p) if and only if p does not divide a       *)
(* (ARTIN_INDEX of Extras/hooley_sieve.ml at k = 1), and then q divides      *)
(* p - 1 for a p of the first kind.                                          *)
(*                                                                           *)
(* HASSE_ORDER_STEP: the conditions p == 1 (mod q^(j+1)) and                 *)
(* a^((p - 1)/q^(j+1)) == 1 (mod p) hold if and only if either               *)
(* p == 1 (mod q^(j+1)), a^((p - 1)/q^j) == 1 and p is of the second kind,   *)
(* or p == 1 (mod q^(j+2)), a^((p - 1)/q^(j+1)) == 1 and p is of the first   *)
(* kind. Let r = q^j. If p is not == 1 (mod r q), neither side holds. Let    *)
(* p = 1 + m r q, so that the two exponents are m and m q, and let d be the  *)
(* order of the remainder of a modulo p. By ARTIN_ORDER_INT and              *)
(* HASSE_ORDER_DIVIDES the statement is: d divides m if and only if either   *)
(* d divides m q and q does not divide d, or p == 1 (mod r q^2), d divides   *)
(* m and q divides d. If d divides m and q divides d, then q divides m and   *)
(* so p == 1 (mod r q^2). If d divides m q and q does not divide d, then d   *)
(* is prime to q and divides m.                                              *)
(* ------------------------------------------------------------------------- *)

let HASSE_ORDER_BASE = prove
 (`!p q (a:int).
        prime p
        ==> (~(&p divides a) /\
             (!n. (a pow n == &1) (mod &p) ==> q divides n) <=>
             (p == 1) (mod q) /\ (a pow (p - 1) == &1) (mod &p) /\
             (!n. (a pow n == &1) (mod &p) ==> q divides n))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`a:int`; `p:num`; `1`] ARTIN_INDEX) THEN
  ASM_REWRITE_TAC[DIV_1; DIVIDES_1; CONG_MOD_1] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(TAUT `(a /\ b ==> c) ==> (a /\ b <=> c /\ a /\ b)`) THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `p - 1`) THEN
  ASM_REWRITE_TAC[DIVIDES_SUB_1] THEN ASM_SIMP_TAC[PRIME_IMP_NZ]);;

let HASSE_ORDER_STEP = prove
 (`!p q j (a:int).
        prime q
        ==> ((p == 1) (mod (q EXP (j + 1))) /\
             (a pow ((p - 1) DIV (q EXP (j + 1))) == &1) (mod &p) <=>
             (p == 1) (mod (q EXP (j + 1))) /\
             (a pow ((p - 1) DIV (q EXP j)) == &1) (mod &p) /\
             ~(!n. (a pow n == &1) (mod &p) ==> q divides n) \/
             (p == 1) (mod (q EXP ((j + 1) + 1))) /\
             (a pow ((p - 1) DIV (q EXP (j + 1))) == &1) (mod &p) /\
             (!n. (a pow n == &1) (mod &p) ==> q divides n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[EXP_ADD; EXP_1] THEN
  SUBGOAL_THEN `~(q EXP j = 0)` MP_TAC THENL
   [ASM_SIMP_TAC[EXP_EQ_0; PRIME_IMP_NZ]; ALL_TAC] THEN
  SPEC_TAC(`q EXP j`,`r:num`) THEN GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `(p == 1) (mod (r * q))` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[NUMBER_RULE
     `(p == 1) (mod (k * q)) ==> (p == 1) (mod k)`]] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONG_TO_1]) THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (fun th -> ASM_MESON_TAC[th; MULT_EQ_1; PRIME_1])
   (X_CHOOSE_THEN `m:num` (ASSUME_TAC o SYM))) THEN
  SUBGOAL_THEN `p - 1 = m * r * q /\ ~(p = 0)`
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(m * r * q) DIV (r * q) = m /\ (m * r * q) DIV r = m * q`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[ADD_CLAUSES; LT_NZ; MULT_EQ_0; PRIME_IMP_NZ] THEN
    REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[HASSE_ORDER_DIVIDES; ARTIN_ORDER_INT] THEN
  SPEC_TAC(`order p (num_of_int(a rem &p))`,`d:num`) THEN GEN_TAC THEN
  EQ_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `q divides d` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `q divides m` MP_TAC THENL
       [ASM_MESON_TAC[DIVIDES_TRANS]; ALL_TAC] THEN
      UNDISCH_TAC `1 + m * r * q = p` THEN CONV_TAC NUMBER_RULE;
      ASM_MESON_TAC[DIVIDES_RMUL]];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!q. d divides m * q /\ coprime(q,d) ==> d divides m`) THEN
    EXISTS_TAC `q:num` THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* The decomposition, for the numbers of primes up to x.                     *)
(*                                                                           *)
(* HASSE_PRIMES_SPLIT: if for the primes p <= x the property P holds exactly *)
(* when Q or R holds, and Q and R exclude each other, then the number of     *)
(* the primes p <= x with P is the sum of the numbers of those with Q and    *)
(* of those with R (CARD_UNION_EQ; the set of the primes p <= x is finite:   *)
(* FINITE_PRIMES_LE_REAL of Sieve/primes.ml).                                *)
(*                                                                           *)
(* HASSE_ORDER_DECOMPOSITION_CUT, with the sets S_j, T_j, E of the head      *)
(* and R_j, U_j the sets of the p in T_j of the first and of the second      *)
(* kind: |E| + |S_1| + ... + |S_J| + |U_J| = |T_0| + ... + |T_J| for every   *)
(* J, by induction. For J = 0: E = R_0 (HASSE_ORDER_BASE), and               *)
(* |R_0| + |U_0| = |T_0|. From J to J + 1: the right side grows by           *)
(* |T_(J+1)| = |R_(J+1)| + |U_(J+1)| and the left side by                    *)
(* |S_(J+1)| + |U_(J+1)| - |U_J|, where |S_(J+1)| = |U_J| + |R_(J+1)|        *)
(* (HASSE_ORDER_STEP).                                                       *)
(*                                                                           *)
(* HASSE_ORDER_DECOMPOSITION: if x < q^(J+1), then T_J is empty and so is    *)
(* U_J: a prime p <= x with p == 1 (mod q^(J+1)) would have                  *)
(* q^(J+1) <= p - 1.                                                         *)
(* ------------------------------------------------------------------------- *)

let HASSE_PRIMES_SPLIT = prove
 (`!x P Q R.
        (!p. prime p /\ &p <= x ==> (P p <=> Q p \/ R p) /\ ~(Q p /\ R p))
        ==> CARD {p | prime p /\ &p <= x /\ Q p} +
            CARD {p | prime p /\ &p <= x /\ R p} =
            CARD {p | prime p /\ &p <= x /\ P p}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CARD_UNION_EQ THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{p | prime p /\ &p <= x}` THEN
    REWRITE_TAC[FINITE_PRIMES_LE_REAL; SUBSET; IN_ELIM_THM] THEN
    SIMP_TAC[];
    REWRITE_TAC[EXTENSION; IN_INTER; IN_UNION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[]]);;

let HASSE_ORDER_DECOMPOSITION_CUT = prove
 (`!q (a:int) x J.
        prime q
        ==> CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\
                      !n. (a pow n == &1) (mod &p) ==> q divides n} +
            nsum (1..J)
                 (\j. CARD {p | prime p /\ &p <= x /\
                                (p == 1) (mod (q EXP j)) /\
                                (a pow ((p - 1) DIV (q EXP j)) == &1)
                                (mod &p)}) +
            CARD {p | prime p /\ &p <= x /\
                      (p == 1) (mod (q EXP (J + 1))) /\
                      (a pow ((p - 1) DIV (q EXP J)) == &1) (mod &p) /\
                      ~(!n. (a pow n == &1) (mod &p) ==> q divides n)} =
            nsum (0..J)
                 (\j. CARD {p | prime p /\ &p <= x /\
                                (p == 1) (mod (q EXP (j + 1))) /\
                                (a pow ((p - 1) DIV (q EXP j)) == &1)
                                (mod &p)})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`J:num`,`J:num`) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[NSUM_CLAUSES_NUMSEG; ARITH_EQ; ADD_CLAUSES; EXP; EXP_1;
                DIV_1] THEN
    MATCH_MP_TAC HASSE_PRIMES_SPLIT THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[HASSE_ORDER_BASE] THEN
    ASM_CASES_TAC `!n. ((a:int) pow n == &1) (mod &p) ==> q divides n` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[NSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC J`; LE_0] THEN
    REWRITE_TAC[ADD1] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC(ARITH_RULE
     `!r. u + r = s1 /\ r + u1 = t1
          ==> e + (s + s1) + u1 = (e + s + u) + t1:num`) THEN
    EXISTS_TAC
     `CARD {p | prime p /\ &p <= x /\
                (p == 1) (mod (q EXP ((J + 1) + 1))) /\
                ((a:int) pow ((p - 1) DIV (q EXP (J + 1))) == &1) (mod &p) /\
                (!n. (a pow n == &1) (mod &p) ==> q divides n)}` THEN
    CONJ_TAC THEN MATCH_MP_TAC HASSE_PRIMES_SPLIT THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`p:num`; `q:num`; `J:num`; `a:int`] HASSE_ORDER_STEP) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `!n. ((a:int) pow n == &1) (mod &p) ==> q divides n` THEN
    ASM_REWRITE_TAC[]]);;

let HASSE_ORDER_DECOMPOSITION = prove
 (`!q (a:int) x J.
        prime q /\ x < &(q EXP (J + 1))
        ==> CARD {p | prime p /\ &p <= x /\ ~(&p divides a) /\
                      !n. (a pow n == &1) (mod &p) ==> q divides n} +
            nsum (1..J)
                 (\j. CARD {p | prime p /\ &p <= x /\
                                (p == 1) (mod (q EXP j)) /\
                                (a pow ((p - 1) DIV (q EXP j)) == &1)
                                (mod &p)}) =
            nsum (0..J)
                 (\j. CARD {p | prime p /\ &p <= x /\
                                (p == 1) (mod (q EXP (j + 1))) /\
                                (a pow ((p - 1) DIV (q EXP j)) == &1)
                                (mod &p)})`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`q:num`; `a:int`; `x:real`; `J:num`]
        HASSE_ORDER_DECOMPOSITION_CUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC(ARITH_RULE `u = 0 ==> e + s = e + s + u:num`) THEN
  MATCH_MP_TAC(MESON[CARD_CLAUSES] `(s:num->bool) = {} ==> CARD s = 0`) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CONG_1_DIVIDES) THEN
  DISCH_THEN(MP_TAC o MATCH_MP DIVIDES_LE) THEN
  SUBGOAL_THEN `p < q EXP (J + 1)` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PRIME_GE_2) THEN
  SPEC_TAC(`q EXP (J + 1)`,`k:num`) THEN ARITH_TAC);;

prioritize_real();;
prioritize_num();;
