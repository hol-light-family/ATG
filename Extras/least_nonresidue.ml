(* ========================================================================= *)
(* The least quadratic non-residue, Ankeny's theorem: by the generalized     *)
(* Riemann hypothesis an odd prime p has a quadratic non-residue that is at  *)
(* most C log(p)^2.                                                          *)
(*                                                                           *)
(*   ANKENY_LEAST_NONRESIDUE                                                 *)
(*     |- ?C. !p. prime p /\ ~(p = 2)                                        *)
(*                ==> ?n. 1 < n /\ n < p /\ &n <= C * log(&p) pow 2 /\       *)
(*                        ~(?x. (x EXP 2 == n) (mod p))                      *)
(*   GRH_LEAST_CHARACTER_NONRESIDUE                                          *)
(*     |- ?C. !q c. dirichlet_character q c /\ ~(c = chi_0 q)                *)
(*                  ==> ?n. 1 < n /\ n < q /\ &n <= C * log(&q) pow 2 /\     *)
(*                          ~(c n = Cx(&0)) /\ ~(c n = Cx(&1))               *)
(*                                                                           *)
(* In the usual notation: there is a constant C such that for every odd      *)
(* prime p some n with 1 < n < p and n <= C log(p)^2 is not a square modulo  *)
(* p; and such that for every Dirichlet character chi modulo q that is not   *)
(* principal some n with 1 < n < q and n <= C log(q)^2 has a value chi(n)    *)
(* other than 0 and 1. N. C. Ankeny proved under the generalized Riemann     *)
(* hypothesis that the least quadratic non-residue modulo p is O(log(p)^2)   *)
(* ("The least quadratic non residue", Annals of Mathematics 55 (1952),      *)
(* 65-72). The statement for a character is what the proof gives (compare    *)
(* H. L. Montgomery and R. C. Vaughan, Multiplicative number theory I,       *)
(* chapter 13), and the statement for a prime is its case of the Legendre    *)
(* symbol. The generalized Riemann hypothesis for Dirichlet L-functions is a *)
(* theorem of this repository (ERH_GRH_DIRICHLET_L_CRITICAL_LINE,            *)
(* RH/grh_main.ml), so the statements have no hypothesis. (HOL Light has     *)
(* Linnik's theorem that for every e > 0 the number of the primes p <= N     *)
(* without a quadratic non-residue up to N^e is bounded: LINNIK_NONRESIDUE   *)
(* of Sieve/linnik.ml.) In the statements:                                   *)
(*                                                                           *)
(* - dirichlet_character q c (100/dirichlet.ml of HOL Light) says that c, a  *)
(*   function from the natural numbers to the complex numbers, is a          *)
(*   Dirichlet character modulo q: c(n + q) = c(n), c(n) = 0 exactly if n is *)
(*   not prime to q, and c(m n) = c(m) c(n). chi_0 q is the principal        *)
(*   character modulo q, which is 1 at the numbers prime to q. A character   *)
(*   that is not principal has a modulus q >= 3.                             *)
(* - (x EXP 2 == n) (mod p) is the congruence of x^2 and n modulo p, so the  *)
(*   last part of the first statement says that n is not a square modulo p,  *)
(*   in the words of EULER_CRITERION of Library/primitive.ml.                *)
(* - & embeds the natural numbers in the real numbers and Cx the real        *)
(*   numbers in the complex numbers; log is the natural logarithm. The       *)
(*   constant C is the same for all moduli and all characters. No value is   *)
(*   given for it here; for explicit constants see E. Bach, "Explicit bounds *)
(*   for primality testing and related problems", Mathematics of Computation *)
(*   55 (1990), 355-380.                                                     *)
(*                                                                           *)
(* The route. Let chi be a character modulo q that is not principal, x >= 1, *)
(* and suppose that chi(n) is 0 or 1 for every n from 1 to x. As chi(n) = 0  *)
(* exactly if n is not prime to q, chi(n) is then the value of the principal *)
(* character chi_0 at these n, and the two sums                              *)
(*     sum of chi(n) Lambda(n) (1 - n/x) over the n <= x,                    *)
(*     sum of chi_0(n) Lambda(n) (1 - n/x) over the n <= x                   *)
(* are equal (LNR_CHARACTER_SUM_PRINCIPAL; Lambda is von Mangoldt's          *)
(* function, mangoldt of Examples/mangoldt.ml). Extras/grh_character_sums.ml *)
(* has a bound for each. The first sum is at most C1 sqrt(x) log(q) in       *)
(* absolute value (GRH_CESARO_CHARACTER): this is where the generalized      *)
(* Riemann hypothesis is used, in the explicit formula for the weight        *)
(* 1 - n/x. The second differs from x/2 by at most C2 sqrt(x) log(2 q)       *)
(* (GCS_CESARO_PRINCIPAL): this is the same estimate for the zeta function,  *)
(* and a bound for the powers of the primes that divide q. As                *)
(* log(2 q) <= 2 log(q), they give                                           *)
(*     x/2 <= a sqrt(x) log(q)   with a = |C1| + 2 |C2|.                     *)
(* For x = s^2 and s = (2 a + 2) log(q) this says                            *)
(* (a + 1) s log(q) <= a s log(q), which is false, as s log(q) > 0. (Here    *)
(* s >= 1, as log(q) >= log 2 >= 1/2.) So some n <= s^2 has chi(n) not 0 and *)
(* not 1. The least such n is not 0, as chi(0) = 0 for q > 1, and not 1, as  *)
(* chi(1) = 1; and it is below q: otherwise n - q would be a smaller one,    *)
(* since chi has the period q. This is GRH_LEAST_CHARACTER_NONRESIDUE with   *)
(* C = (2 a + 2)^2.                                                          *)
(*                                                                           *)
(* For an odd prime p the Legendre symbol (n/p), as a function of n, is a    *)
(* character modulo p that is not principal: it is jacobi_character p of     *)
(* Sieve/jacobi_character.ml (DIRICHLET_CHARACTER_JACOBI,                    *)
(* JACOBI_CHARACTER_NONPRINCIPAL_PRIME), and its value at n is 0 if p        *)
(* divides n, 1 if n is a square modulo p, and -1 otherwise (JACOBI_PRIME of *)
(* Library/jacobi.ml). So an n at which it is not 0 and not 1 is not a       *)
(* square modulo p: ANKENY_LEAST_NONRESIDUE, with the same constant.         *)
(*                                                                           *)
(* Lemma:                                                                    *)
(*   LNR_CHARACTER_SUM_PRINCIPAL   a character that is 0 or 1 at every n up  *)
(*                                 to x has the sum of the principal         *)
(*                                 character there                           *)
(*                                                                           *)
(* Needs: Extras/grh_character_sums.ml (GRH_CESARO_CHARACTER,                *)
(* GCS_CESARO_PRINCIPAL). Of HOL Light: Library/jacobi.ml (jacobi,           *)
(* JACOBI_PRIME) and Sieve/jacobi_character.ml (jacobi_character,            *)
(* DIRICHLET_CHARACTER_JACOBI, JACOBI_CHARACTER_NONPRINCIPAL_PRIME), which   *)
(* the proofs of the Riemann hypotheses do not load; and 100/dirichlet.ml    *)
(* (dirichlet_character, chi_0, DIRICHLET_CHARACTER_EQ_0,                    *)
(* DIRICHLET_CHARACTER_EQ_1, DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL),   *)
(* Examples/mangoldt.ml (mangoldt, LOG_2_BOUNDS), ANT/algmisc.ml             *)
(* (REAL_LE_LMUL_ABS), Library/prime.ml (COPRIME_0) and                      *)
(* Multivariate/transcendentals.ml (log, LOG_MUL, LOG_MONO_LE_IMP) with the  *)
(* files below it (complex numbers, vsum, NORM_ARITH), which they load.      *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/grh_character_sums.ml";;
type_invention_error := false;;
needs "ANT/algmisc.ml";;
type_invention_error := false;;
needs "Library/jacobi.ml";;
type_invention_error := false;;
needs "Sieve/jacobi_character.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* LNR_CHARACTER_SUM_PRINCIPAL: if a character c modulo q is 0 or 1 at every *)
(* n from 1 to x, its sum with the weights mangoldt n * (1 - n/x) over these *)
(* n is the sum of the principal character. Term by term: c n = 0 exactly if *)
(* n is not prime to q (DIRICHLET_CHARACTER_EQ_0), and chi_0 q n is 0 at     *)
(* these n and 1 at the others.                                              *)
(* ------------------------------------------------------------------------- *)

let LNR_CHARACTER_SUM_PRINCIPAL = prove
 (`!q c x. dirichlet_character q c /\
           (!n. 1 <= n /\ &n <= x ==> c n = Cx(&0) \/ c n = Cx(&1))
           ==> vsum {n | 1 <= n /\ &n <= x}
                    (\n. c n * Cx(mangoldt n) * Cx(&1 - &n / x)) =
               vsum {n | 1 <= n /\ &n <= x}
                    (\n. chi_0 q n * Cx(mangoldt n) * Cx(&1 - &n / x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  REWRITE_TAC[IN_ELIM_THM; chi_0] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP DIRICHLET_CHARACTER_EQ_0) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ------------------------------------------------------------------------- *)
(* GRH_LEAST_CHARACTER_NONRESIDUE: the least n at which a character c modulo *)
(* q that is not principal is not 0 and not 1 is at most C log(q)^2, and     *)
(* 1 < n < q.                                                                *)
(*                                                                           *)
(* Let C1 and C2 be the constants of GRH_CESARO_CHARACTER and                *)
(* GCS_CESARO_PRINCIPAL, a = |C1| + 2 |C2|, and C = (2 a + 2)^2. Then q >= 2 *)
(* (DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL), so log(q) >= 1/2,          *)
(* 0 <= log(2 q) <= 2 log(q), and s = (2 a + 2) log(q) is at least 1.        *)
(* - Some n with n <= s^2 has c n not 0 and not 1. If not, the sum of        *)
(*   c n * mangoldt n * (1 - n/x) over the n <= x = s^2 is the sum V of the  *)
(*   principal character (LNR_CHARACTER_SUM_PRINCIPAL), and the two bounds   *)
(*   say |V| <= C1 s log(q) and |V - s^2/2| <= C2 s log(2 q), since          *)
(*   sqrt(s^2) = s. So s^2/2 <= C1 s log(q) + C2 s log(2 q), which is at     *)
(*   most |C1| s log(q) + 2 |C2| s log(q) = a s log(q) (REAL_LE_LMUL_ABS).   *)
(*   But s^2/2 = (a + 1) s log(q) and s log(q) > 0.                          *)
(* - Let n be the least such number (num_WOP). It is not 0 (c 0 = 0, as 0 is *)
(*   not prime to q) and not 1 (c 1 = 1). If q <= n, then c(n - q) = c n,    *)
(*   and n - q is a smaller number of this kind.                             *)
(* ------------------------------------------------------------------------- *)

let GRH_LEAST_CHARACTER_NONRESIDUE = prove
 (`?C. !q c. dirichlet_character q c /\ ~(c = chi_0 q)
             ==> ?n. 1 < n /\ n < q /\ &n <= C * log(&q) pow 2 /\
                     ~(c n = Cx(&0)) /\ ~(c n = Cx(&1))`,
  X_CHOOSE_TAC `C1:real` GRH_CESARO_CHARACTER THEN
  X_CHOOSE_TAC `C2:real` GCS_CESARO_PRINCIPAL THEN
  ABBREV_TAC `a = abs C1 + &2 * abs C2` THEN
  EXISTS_TAC `(&2 * a + &2) pow 2` THEN
  MAP_EVERY X_GEN_TAC [`q:num`; `c:num->complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= q` ASSUME_TAC THENL
   [ASM_SMT_TAC[DIRICHLET_CHARACTER_NONPRINCIPAL_NONTRIVIAL]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  ABBREV_TAC `s = (&2 * a + &2) * log(&q)` THEN
  SUBGOAL_THEN
   `&1 / &2 <= log(&q) /\ log(&2 * &q) <= &2 * log(&q) /\
    &0 <= log(&2 * &q)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 <= &q` MP_TAC THENL
     [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
    SMT_TAC[LOG_MONO_LE_IMP; LOG_MUL; LOG_2_BOUNDS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2`; `&2 * a + &2`; `&1 / &2`; `log(&q)`]
      REAL_LE_MUL2) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?n. &n <= s pow 2 /\ ~(c n = Cx(&0)) /\ ~(c n = Cx(&1))`
  MP_TAC THENL
   [REFUTE_THEN(ASSUME_TAC o REWRITE_RULE
     [NOT_EXISTS_THM; TAUT `~(b /\ ~c /\ ~d) <=> b ==> c \/ d`]) THEN
    MP_TAC(SPECL [`q:num`; `c:num->complex`; `s pow 2`]
      LNR_CHARACTER_SUM_PRINCIPAL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `s pow 2`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`; `s pow 2`]) THEN
    ASM_SIMP_TAC[REAL_POW_LE_1; POW_2_SQRT; REAL_ARITH `&1 <= s ==> &0 <= s`;
                 ARITH_RULE `2 <= q ==> 1 <= q`] THEN
    MATCH_MP_TAC(NORM_ARITH
     `~(norm(z:complex) <= a + b)
      ==> norm(v:complex) <= a ==> ~(norm(v - z) <= b)`) THEN
    REWRITE_TAC[COMPLEX_NORM_CX; REAL_ABS_DIV; REAL_ABS_NUM; REAL_ABS_POW;
                REAL_POW2_ABS] THEN
    SUBGOAL_THEN
     `&0 < s * log(&q) /\
      C1 * s * log(&q) <= abs C1 * s * log(&q) /\
      C2 * s * log(&2 * &q) <= abs C2 * s * &2 * log(&q)`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LT_MUL];
        MATCH_MP_TAC REAL_LE_LMUL_ABS THEN ASM_SMT_TAC[REAL_LE_MUL];
        MATCH_MP_TAC REAL_LE_LMUL_ABS THEN
        ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_LMUL]];
      ALL_TAC] THEN
    SUBGOAL_THEN `s pow 2 = s * (&2 * a + &2) * log(&q)` SUBST1_TAC THENL
     [EXPAND_TAC "s" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "a" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [num_WOP]) THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[DIRICHLET_CHARACTER_EQ_0; DIRICHLET_CHARACTER_EQ_1;
                COPRIME_0];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - q:num`) THEN
  SUBGOAL_THEN `(c:num->complex) (n - q) = c n` SUBST1_TAC THENL
   [ASM_MESON_TAC[dirichlet_character; SUB_ADD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [ASM_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `&n` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* ANKENY_LEAST_NONRESIDUE: the theorem for the character jacobi_character p *)
(* of an odd prime p. Its value at n is the Jacobi symbol jacobi(n,p) as a   *)
(* complex number (jacobi_character), and for a prime p that is 0 if p       *)
(* divides n, 1 if n is a square modulo p, and -1 otherwise (JACOBI_PRIME).  *)
(* ------------------------------------------------------------------------- *)

let ANKENY_LEAST_NONRESIDUE = prove
 (`?C. !p. prime p /\ ~(p = 2)
           ==> ?n. 1 < n /\ n < p /\ &n <= C * log(&p) pow 2 /\
                   ~(?x. (x EXP 2 == n) (mod p))`,
  X_CHOOSE_TAC `C:real` GRH_LEAST_CHARACTER_NONRESIDUE THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:num`; `jacobi_character p`]) THEN
  ASM_SIMP_TAC[DIRICHLET_CHARACTER_JACOBI;
               JACOBI_CHARACTER_NONPRINCIPAL_PRIME] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  ASM_SIMP_TAC[jacobi_character; JACOBI_PRIME] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[int_of_num_th]);;

prioritize_real();;
prioritize_num();;
