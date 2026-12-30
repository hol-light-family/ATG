(* ========================================================================= *)
(* The least split prime and the least inert prime of a quadratic field: by  *)
(* the generalized Riemann hypothesis an integer d that is not a square is a *)
(* square modulo some odd prime p <= C log(4 |d|)^2 that does not divide d,  *)
(* and is not a square modulo some odd prime p <= C log(4 |d|)^2.            *)
(*                                                                           *)
(*   QUADRATIC_FIELD_LEAST_SPLIT_PRIME                                       *)
(*     |- ?C. !d:int.                                                        *)
(*            ~(?m. d = m pow 2)                                             *)
(*            ==> ?p. prime p /\ ~(p = 2) /\ ~(&p divides d) /\              *)
(*                    &p <= C * log(&4 * abs(real_of_int d)) pow 2 /\        *)
(*                    ?x. (x pow 2 == d) (mod &p)                            *)
(*   QUADRATIC_FIELD_LEAST_INERT_PRIME                                       *)
(*     |- ?C. !d:int.                                                        *)
(*            ~(?m. d = m pow 2)                                             *)
(*            ==> ?p. prime p /\ ~(p = 2) /\                                 *)
(*                    &p <= C * log(&4 * abs(real_of_int d)) pow 2 /\        *)
(*                    ~(?x. (x pow 2 == d) (mod &p))                         *)
(*                                                                           *)
(* and for a quadratic field as ANT/quadratic_split.ml of HOL Light has it,  *)
(* with the prime ideals of its ring of integers:                            *)
(*                                                                           *)
(*   QUADRATIC_FIELD_LEAST_SPLIT_PRIME_IDEAL                                 *)
(*     |- ?C. !k:A ring x d.                                                 *)
(*            number_field k /\                                              *)
(*            extension_degree (subfield_generated k {},k) I = 2 /\          *)
(*            x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k d /\     *)
(*            squarefree(num_of_int(abs d)) /\ ~(d = &1)                     *)
(*            ==> ?p. prime p /\ ~(p = 2) /\                                 *)
(*                    &p <= C * log(&4 * abs(real_of_int d)) pow 2 /\        *)
(*                    ?P Q. prime_ideal (ring_of_integers k) P /\            *)
(*                          prime_ideal (ring_of_integers k) Q /\            *)
(*                          ~(P = Q) /\                                      *)
(*                          ideal_generated (ring_of_integers k)             *)
(*                                          {ring_of_num k p} =              *)
(*                          ideal_prod (ring_of_integers k) P Q              *)
(*   QUADRATIC_FIELD_LEAST_INERT_PRIME_IDEAL                                 *)
(*     |- ?C. !k:A ring x d.                                                 *)
(*            number_field k /\                                              *)
(*            extension_degree (subfield_generated k {},k) I = 2 /\          *)
(*            x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k d /\     *)
(*            squarefree(num_of_int(abs d)) /\ ~(d = &1)                     *)
(*            ==> ?p. prime p /\ ~(p = 2) /\                                 *)
(*                    &p <= C * log(&4 * abs(real_of_int d)) pow 2 /\        *)
(*                    prime_ideal (ring_of_integers k)                       *)
(*                                (ideal_generated (ring_of_integers k)      *)
(*                                                 {ring_of_num k p})        *)
(*                                                                           *)
(* In the usual notation: there is a constant C such that in every quadratic *)
(* field Q(sqrt d) some odd prime p <= C log(4 |d|)^2 splits and some odd    *)
(* prime p <= C log(4 |d|)^2 is inert. For an odd prime p that does not      *)
(* divide d, "d is a square modulo p" says that p splits in Q(sqrt d) and "d *)
(* is not a square modulo p" that p is inert; the second pair of theorems    *)
(* says this with the prime ideals of the ring of integers, by the           *)
(* decomposition law QUADRATIC_FIELD_ODD_PRIME of HOL Light. The first pair  *)
(* is for every integer d that is not a square (-1, 2, -4, 12 among them),   *)
(* not only for a squarefree one. For squarefree d the number 4 |d| is the   *)
(* absolute value of the discriminant of the field or four times it, so the  *)
(* bound is C log^2 of the discriminant with another constant. These are     *)
(* cases of the bounds for the least prime ideal with a given Frobenius      *)
(* class under the generalized Riemann hypothesis, which go back to J. C.    *)
(* Lagarias and A. M. Odlyzko, "Effective versions of the Chebotarev density *)
(* theorem" (1977); for bounds C log^2 of the discriminant with explicit     *)
(* constants see E. Bach and J. Sorenson, "Explicit bounds for primes in     *)
(* residue classes" (1996). For a quadratic field they need Dirichlet        *)
(* characters only, and the method is that of N. C. Ankeny's theorem on the  *)
(* least quadratic non-residue (Extras/least_nonresidue.ml,                  *)
(* Extras/least_prime_residue.ml). The generalized Riemann hypothesis for    *)
(* Dirichlet L-functions is a theorem of this repository                     *)
(* (ERH_GRH_DIRICHLET_L_CRITICAL_LINE, RH/grh_main.ml), so the statements    *)
(* have no hypothesis. In the statements:                                    *)
(*                                                                           *)
(* - d is an integer (type int) and real_of_int d the same number as a real  *)
(*   number; & embeds the natural numbers in the integers and in the real    *)
(*   numbers. &p divides d and (x pow 2 == d) (mod &p) are divisibility and  *)
(*   congruence of integers, and x runs over the integers. An integer that   *)
(*   is not a square is not 0, so 4 |d| >= 4 and the logarithm is positive.  *)
(* - k is a field whose elements have any type A. number_field k and         *)
(*   extension_degree (subfield_generated k {},k) I = 2 say that it is a     *)
(*   number field of degree 2 over its prime field (ANT/numfield.ml,         *)
(*   Library/fieldtheory.ml), x is an element of k whose square is the       *)
(*   image ring_of_int k d of the integer d, and d is squarefree and not 1:  *)
(*   so k is the field Q(sqrt d), as in QUADRATIC_FIELD_ODD_PRIME.           *)
(*   ring_of_integers k is its ring of integers,                             *)
(*   ideal_generated (ring_of_integers k) {ring_of_num k p} the ideal of     *)
(*   that ring generated by p, ideal_prod the product of two ideals, and     *)
(*   prime_ideal says that an ideal is prime.                                *)
(* - log is the natural logarithm. The constant C is the same for all d and  *)
(*   all fields; no value is given for it here.                              *)
(*                                                                           *)
(* The route. For an integer d other than 0 let c(n) = 0 for even n and      *)
(* c(n) = (d/n) for odd n, where (d/n) is the Jacobi symbol with an integer  *)
(* above, int_jacobi(d,&n) of Library/jacobi.ml. (As a function of n this is *)
(* Kronecker's symbol of 4 d and n.) Then c is a Dirichlet character modulo  *)
(* 4 |d| (QFP_CHARACTER):                                                    *)
(*                                                                           *)
(* - It is multiplicative (INT_JACOBI_RMUL) and is 0 exactly at the n that   *)
(*   are not prime to 4 d (INT_JACOBI_EQ_0).                                 *)
(* - It has the period 4 |d|. This is the law of quadratic reciprocity. For  *)
(*   a natural number a other than 0, (a/n) has the period 4 a as a function *)
(*   of the odd number n (QFP_JACOBI_PERIODIC), by induction on a: for even  *)
(*   a = 2 b, (a/n) = (2/n) (b/n), and (2/n) depends on n modulo 8 only      *)
(*   (JACOBI_OF_2_CASES); for odd a, (a/n) is (n/a) if a or n is 1 modulo 4  *)
(*   and -(n/a) otherwise (QFP_JACOBI_RECIPROCITY_CASES, from                *)
(*   JACOBI_RECIPROCITY), and (n/a) depends on n modulo a only. For d < 0,   *)
(*   (d/n) is (|d|/n) if n is 1 modulo 4 and -(|d|/n) otherwise              *)
(*   (QFP_INT_JACOBI_NUM, from INT_JACOBI_LNEG).                             *)
(*                                                                           *)
(* (HOL Light has this character for the integers -d with d = 1 or 2 modulo  *)
(* 4 as kchar4 d of Baker/cn_defs.ml, a Dirichlet character modulo 4 d by    *)
(* KCHAR4_DIRICHLET of Baker/cn_gauss_even.ml. Those files are not loaded    *)
(* here: the theorems need the character of every integer that is not a      *)
(* square.)                                                                  *)
(*                                                                           *)
(* If d is not a square, c is not principal: (d/n) = -1 for some odd n       *)
(* (QFP_INT_JACOBI_NONRESIDUE). Write |d| = 2^e m with m odd. If m is not a  *)
(* square, the character t |-> (t/m) is not principal                        *)
(* (JACOBI_CHARACTER_NONPRINCIPAL of Sieve/jacobi_character.ml), so          *)
(* (t/m) = -1 for some t; an n with n = t modulo m and n = 1 modulo 8 has    *)
(* (d/n) = (m/n) = (n/m) = (t/m) (QFP_JACOBI_NONRESIDUE). If m = k^2, an n   *)
(* with n = 1 modulo m has (m/n) = 1, and it can be taken 5 modulo 8 if e is *)
(* odd, when (d/n) = (2/n) = -1, and 3 modulo 8 if e is even, when d < 0 (d  *)
(* is not a square) and (d/n) = (-1/n) = -1.                                 *)
(*                                                                           *)
(* At a prime p the symbol (d/p) is the Legendre symbol: 0 if p divides d, 1 *)
(* if d is a square modulo p, and -1 otherwise (QFP_INT_JACOBI_PRIME, from   *)
(* JACOBI_PRIME). So an integer d that is not a square has a real character  *)
(* c modulo q = 4 |d| that is not principal, with c(2) = 0, with c(p) = 1    *)
(* exactly at the odd primes p that do not divide d and have d as a square   *)
(* modulo p, and with c(p) = -1 exactly at the odd primes p that do not have *)
(* d as a square modulo p (QFP_KRONECKER_CHARACTER). By                      *)
(* Extras/least_prime_residue.ml some prime p <= C log(q)^2 has c(p) = 1     *)
(* (GRH_LEAST_PRIME_CHARACTER_ONE), and some prime p <= C log(q)^2 has c(p)  *)
(* not 0 and not 1 (GRH_LEAST_PRIME_CHARACTER_NONRESIDUE), hence c(p) = -1,  *)
(* as c is real. Neither prime is 2. These are the first two theorems. For   *)
(* the other two, a squarefree d other than 1 is not a square                *)
(* (QFP_SQUAREFREE_NOT_SQUARE), the inert prime does not divide d (0 is a    *)
(* square), and QUADRATIC_FIELD_ODD_PRIME says what "d is a square modulo p" *)
(* means for the ideal of p.                                                 *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   QFP_JACOBI_RECIPROCITY_CASES    quadratic reciprocity for odd m and n,  *)
(*                                   by cases modulo 4                       *)
(*   QFP_CONG_FACTORS                a congruence modulo a b, modulo a and   *)
(*                                   modulo b                                *)
(*   QFP_JACOBI_PERIODIC             (a/n) has the period 4 a in odd n       *)
(*   QFP_INT_SIGN                    an integer d other than 0 is |d| or     *)
(*                                   -|d|                                    *)
(*   QFP_INT_JACOBI_NUM              (d/n) by (|d|/n), for odd n             *)
(*   QFP_INT_JACOBI_PERIODIC         (d/n) has the period 4 |d| in odd n     *)
(*   QFP_CHARACTER                   c is a Dirichlet character modulo 4 |d| *)
(*   QFP_MOD_8                       n modulo 2 and 4, and (2/n), for n that *)
(*                                   is 1, 3 or 5 modulo 8                   *)
(*   QFP_JACOBI_NONRESIDUE           an odd m that is not a square has       *)
(*                                   (m/n) = -1 for some n = 1 modulo 8      *)
(*   QFP_INT_JACOBI_NONRESIDUE       a d that is not a square has (d/n) = -1 *)
(*                                   for some odd n                          *)
(*   QFP_INT_JACOBI_PRIME            (d/p) is the Legendre symbol            *)
(*   QFP_KRONECKER_CHARACTER         for a d that is not a square: c is not  *)
(*                                   principal and real, c(2) = 0, and c(p)  *)
(*                                   is the Legendre symbol of d at the odd  *)
(*                                   primes p                                *)
(*   QFP_SQUAREFREE_NOT_SQUARE       a squarefree d other than 1 is not a    *)
(*                                   square                                  *)
(*                                                                           *)
(* Needs: Extras/least_prime_residue.ml (GRH_LEAST_PRIME_CHARACTER_ONE,      *)
(* GRH_LEAST_PRIME_CHARACTER_NONRESIDUE). Of HOL Light:                      *)
(* ANT/quadratic_split.ml (QUADRATIC_FIELD_ODD_PRIME, with the number fields *)
(* of ANT/numfield.ml and the ideals of Library/ringtheory.ml and            *)
(* ANT/ideal_arith.ml), which the proofs of the Riemann hypotheses do not    *)
(* load; Library/jacobi.ml (jacobi, int_jacobi, JACOBI_RECIPROCITY,          *)
(* JACOBI_OF_2_CASES, JACOBI_MINUS1, JACOBI_MINUS1_CASES, JACOBI_PRIME,      *)
(* JACOBI_LMUL, JACOBI_LEXP, JACOBI_SQUARED, JACOBI_CONG, JACOBI_EQ_0,       *)
(* JACOBI_CASES, INT_JACOBI_NUMS, INT_JACOBI_LNEG, INT_JACOBI_RMUL,          *)
(* INT_JACOBI_EQ_0); Sieve/jacobi_character.ml (jacobi_character,            *)
(* JACOBI_CHARACTER_NONPRINCIPAL); 100/dirichlet.ml (dirichlet_character,    *)
(* chi_0, DIRICHLET_CHARACTER_REAL_CASES); Library/pocklington.ml            *)
(* (CHINESE_REMAINDER_USUAL, squarefree, INT_SQUAREFREE_MUL_SQUARE);         *)
(* Library/primitive.ml (INT_OF_NUM_POWER_RESIDUE); Library/prime.ml         *)
(* (COPRIME_RMUL, COPRIME_2, DIVIDES_2, PRIME_ODD, PRIME_IMP_NZ);            *)
(* Library/integer.ml (INT_COPRIME_RABS, INT_COPRIME_SYM,                    *)
(* INT_OF_NUM_OF_INT_REM); and Multivariate/transcendentals.ml (log) with    *)
(* the complex numbers below it (Cx, real). Priority: real.                  *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Extras/least_prime_residue.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
needs "Library/pocklington.ml";;
needs "Library/primitive.ml";;
needs "Library/integer.ml";;
needs "Library/jacobi.ml";;
needs "100/dirichlet.ml";;
needs "Sieve/jacobi_character.ml";;
needs "Multivariate/transcendentals.ml";;
type_invention_error := false;;
needs "ANT/quadratic_split.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* QFP_JACOBI_RECIPROCITY_CASES: the law of quadratic reciprocity for the    *)
(* Jacobi symbols of two odd numbers m and n, by cases: (m/n) = (n/m) if m   *)
(* or n is 1 modulo 4, and (m/n) = -(n/m) otherwise. JACOBI_RECIPROCITY has  *)
(* the sign as the power (-1)^(((m - 1) / 2) ((n - 1) / 2)), and for odd n   *)
(* the power (-1)^((n - 1) / 2) is 1 exactly if n is 1 modulo 4              *)
(* (JACOBI_MINUS1 with JACOBI_MINUS1_CASES). If m and n are not coprime,     *)
(* both symbols are 0 (JACOBI_EQ_0).                                         *)
(* ------------------------------------------------------------------------- *)

let QFP_JACOBI_RECIPROCITY_CASES = prove
 (`!m n. ODD m /\ ODD n
         ==> jacobi(m,n) =
             if (m == 1) (mod 4) \/ (n == 1) (mod 4) then jacobi(n,m)
             else --jacobi(n,m)`,
  let lemma = prove
   (`!n. ODD n
         ==> (--(&1:int)) pow ((n - 1) DIV 2) =
             if (n == 1) (mod 4) then &1 else -- &1`,
    MESON_TAC[JACOBI_MINUS1; JACOBI_MINUS1_CASES]) in
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `m:num`] JACOBI_RECIPROCITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM INT_POW_POW; lemma] THEN
  ASM_CASES_TAC `coprime(n:num,m)` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `(n == 1) (mod 4)` THEN
    ASM_SIMP_TAC[INT_POW_ONE; INT_MUL_LID; lemma] THEN
    COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_LNEG; INT_MUL_LID];
    SUBGOAL_THEN `jacobi(n,m) = &0` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[JACOBI_EQ_0]; REWRITE_TAC[INT_NEG_0; COND_ID]]]);;

(* ------------------------------------------------------------------------- *)
(* QFP_CONG_FACTORS: two numbers that are congruent modulo a b lie in the    *)
(* same residue classes modulo a, and are congruent modulo b. (In this form  *)
(* the moduli 4 and 8 below are instances of a variable.)                    *)
(* ------------------------------------------------------------------------- *)

let QFP_CONG_FACTORS = prove
 (`!a b n m:num.
     (n == m) (mod (a * b))
     ==> (!u. (n == u) (mod a) <=> (m == u) (mod a)) /\ (n == m) (mod b)`,
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* QFP_JACOBI_PERIODIC: for a natural number a other than 0 the Jacobi       *)
(* symbol (a/n), as a function of the odd number n, has the period 4 a. By   *)
(* induction on a (num_WF). If a = 2 b, then (a/n) = (2/n) (b/n)             *)
(* (JACOBI_LMUL); (2/n) depends on n modulo 8 only (JACOBI_OF_2_CASES), 8    *)
(* divides 4 a, and (b/n) has the period 4 b, which divides 4 a. If a is     *)
(* odd, then (a/n) is (n/a) or -(n/a), according as a or n is 1 modulo 4 or  *)
(* not (QFP_JACOBI_RECIPROCITY_CASES); (n/a) depends on n modulo a only      *)
(* (JACOBI_CONG), and the case on n modulo 4 only.                           *)
(* ------------------------------------------------------------------------- *)

let QFP_JACOBI_PERIODIC = prove
 (`!a n n'. ~(a = 0) /\ ODD n /\ ODD n' /\ (n == n') (mod (4 * a))
            ==> jacobi(a,n) = jacobi(a,n')`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `n':num`] THEN STRIP_TAC THEN
  DISJ_CASES_TAC(SPEC `a:num` EVEN_OR_ODD) THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC o
      GEN_REWRITE_RULE I [EVEN_EXISTS]) THEN
    REWRITE_TAC[JACOBI_LMUL] THEN BINOP_TAC THENL
     [ASM_REWRITE_TAC[JACOBI_OF_2_CASES; GSYM NOT_ODD] THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP QFP_CONG_FACTORS o
        REWRITE_RULE[ARITH_RULE `4 * 2 * b = 8 * b`]) THEN
      SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `b:num`) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN MATCH_MP_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_ARITH_TAC;
        FIRST_X_ASSUM(ACCEPT_TAC o CONJUNCT2 o MATCH_MP QFP_CONG_FACTORS o
          REWRITE_RULE[ARITH_RULE `4 * 2 * b = 2 * 4 * b`])]];
    MP_TAC(SPECL [`a:num`; `n':num`] QFP_JACOBI_RECIPROCITY_CASES) THEN
    MP_TAC(SPECL [`a:num`; `n:num`] QFP_JACOBI_RECIPROCITY_CASES) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP QFP_CONG_FACTORS) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th])
     (SUBST1_TAC o MATCH_MP JACOBI_CONG)) THEN
    REFL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* QFP_INT_SIGN: an integer d other than 0 is a or -a for the natural number *)
(* a = num_of_int(abs d), and a is not 0.                                    *)
(* ------------------------------------------------------------------------- *)

let QFP_INT_SIGN = prove
 (`!d. ~(d = &0)
       ==> ~(num_of_int(abs d) = 0) /\
           (d = &(num_of_int(abs d)) \/ d = -- &(num_of_int(abs d)))`,
  SIMP_TAC[GSYM INT_OF_NUM_EQ; INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* QFP_INT_JACOBI_NUM: the symbol (d/n) of an integer d other than 0 and an  *)
(* odd natural number n, int_jacobi(d,&n), through the symbol of the natural *)
(* number |d|: it is (|d|/n) if d > 0 or n is 1 modulo 4, and -(|d|/n)       *)
(* otherwise (INT_JACOBI_NUMS, and INT_JACOBI_LNEG for the sign).            *)
(* ------------------------------------------------------------------------- *)

let QFP_INT_JACOBI_NUM = prove
 (`!d n. ~(d = &0) /\ ODD n
         ==> int_jacobi(d,&n) =
             if &0 < d \/ (n == 1) (mod 4) then jacobi(num_of_int(abs d),n)
             else --jacobi(num_of_int(abs d),n)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP QFP_INT_SIGN) THEN
  ABBREV_TAC `a = num_of_int(abs d)` THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_MESON_TAC[ODD]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN SUBST1_TAC)) THEN
  ASM_SIMP_TAC[INT_JACOBI_LNEG; GSYM num_divides; DIVIDES_2; NOT_EVEN] THEN
  ASM_REWRITE_TAC[INT_JACOBI_NUMS; INT_ABS_NUM; GSYM num_congruent;
                  INT_NEG_GT0; INT_OF_NUM_LT; LT; LT_NZ]);;

(* ------------------------------------------------------------------------- *)
(* QFP_INT_JACOBI_PERIODIC: for an integer d other than 0 the symbol (d/n),  *)
(* as a function of the odd natural number n, has the period 4 |d|: by       *)
(* QFP_INT_JACOBI_NUM it is (|d|/n) with a sign that depends on n modulo 4   *)
(* only, and (|d|/n) has the period 4 |d| (QFP_JACOBI_PERIODIC).             *)
(* ------------------------------------------------------------------------- *)

let QFP_INT_JACOBI_PERIODIC = prove
 (`!d n n'. ~(d = &0) /\ ODD n /\ ODD n' /\
            (n == n') (mod (4 * num_of_int(abs d)))
            ==> int_jacobi(d,&n) = int_jacobi(d,&n')`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[QFP_INT_JACOBI_NUM] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[CONJUNCT1(MATCH_MP QFP_CONG_FACTORS th)]) THEN
  SUBGOAL_THEN
   `jacobi(num_of_int(abs d),n) = jacobi(num_of_int(abs d),n')`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC QFP_JACOBI_PERIODIC THEN ASM_SIMP_TAC[QFP_INT_SIGN]);;

(* ------------------------------------------------------------------------- *)
(* QFP_CHARACTER: for an integer d other than 0 the function that is 0 at    *)
(* the even numbers and (d/n) at the odd numbers n is a Dirichlet character  *)
(* modulo 4 |d|. It has the period 4 |d| (QFP_INT_JACOBI_PERIODIC; n and     *)
(* n + 4 |d| are even together). It is 0 exactly at the numbers that are not *)
(* prime to 4 |d|: an even number is not, and an odd number n is prime to    *)
(* 4 |d| exactly if it is prime to d, that is, exactly if (d/n) is not 0     *)
(* (INT_JACOBI_EQ_0). It is multiplicative (INT_JACOBI_RMUL; a product is    *)
(* even exactly if a factor is).                                             *)
(* ------------------------------------------------------------------------- *)

let QFP_CHARACTER = prove
 (`!d. ~(d = &0)
       ==> dirichlet_character (4 * num_of_int(abs d))
            (\n. if EVEN n then Cx(&0)
                 else Cx(real_of_int(int_jacobi(d,&n))))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[dirichlet_character] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN REWRITE_TAC[EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC QFP_INT_JACOBI_PERIODIC THEN
    ASM_REWRITE_TAC[GSYM NOT_EVEN; EVEN_ADD; EVEN_MULT; ARITH_EVEN] THEN
    MATCH_ACCEPT_TAC(NUMBER_RULE `!n a:num. (n + a == n) (mod a)`);
    X_GEN_TAC `n:num` THEN
    REWRITE_TAC[ARITH_RULE `4 * a = 2 * 2 * a`] THEN
    REWRITE_TAC[COPRIME_RMUL; COPRIME_2; GSYM NOT_EVEN] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CX_INJ; GSYM int_of_num_th; GSYM int_eq] THEN
    REWRITE_TAC[INT_JACOBI_EQ_0; INT_OF_NUM_EQ; num_coprime] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS; INT_COPRIME_RABS] THEN
    SUBGOAL_THEN `~(n = 0)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[EVEN]; REWRITE_TAC[INT_COPRIME_SYM]];
    MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN REWRITE_TAC[EVEN_MULT] THEN
    ASM_CASES_TAC `EVEN m` THEN ASM_REWRITE_TAC[COMPLEX_MUL_LZERO] THEN
    ASM_CASES_TAC `EVEN n` THEN ASM_REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM int_mul_th; GSYM INT_JACOBI_RMUL;
                INT_OF_NUM_MUL]]);;

(* ------------------------------------------------------------------------- *)
(* QFP_MOD_8: what the residue of n modulo 8 says, for the residues 1, 3 and *)
(* 5: n is odd; whether n is 1 modulo 4; and the value of (2/n)              *)
(* (JACOBI_OF_2_CASES). The residues of n modulo 2 and modulo 4 are those of *)
(* n MOD 8 (MOD_MOD).                                                        *)
(* ------------------------------------------------------------------------- *)

let QFP_MOD_8 = prove
 (`!n. ((n == 1) (mod 8)
        ==> ODD n /\ (n == 1) (mod 4) /\ jacobi(2,n) = &1) /\
       ((n == 3) (mod 8)
        ==> ODD n /\ ~((n == 1) (mod 4)) /\ jacobi(2,n) = -- &1) /\
       ((n == 5) (mod 8)
        ==> ODD n /\ (n == 1) (mod 4) /\ jacobi(2,n) = -- &1)`,
  X_GEN_TAC `n:num` THEN
  REWRITE_TAC[JACOBI_OF_2_CASES; CONG; ODD_MOD; EVEN_MOD] THEN
  ONCE_REWRITE_TAC
   [GSYM(CONV_RULE NUM_REDUCE_CONV (SPECL [`n:num`; `2`; `4`] MOD_MOD));
    GSYM(CONV_RULE NUM_REDUCE_CONV (SPECL [`n:num`; `4`; `2`] MOD_MOD))] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT CONJ_TAC THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* QFP_JACOBI_NONRESIDUE: if the odd number m is not a square, then          *)
(* (m/n) = -1 for some n that is 1 modulo 8. As m is odd and not a square,   *)
(* it is not 2^e k^2, so the character (t/m) of t is not principal           *)
(* (JACOBI_CHARACTER_NONPRINCIPAL): some t has (t/m) = -1, the symbol being  *)
(* 0 exactly if t is not prime to m. Take n with n = t modulo m and n = 1    *)
(* modulo 8 (CHINESE_REMAINDER_USUAL; m is prime to 8). Then (m/n) = (n/m),  *)
(* as n is 1 modulo 4 (QFP_JACOBI_RECIPROCITY_CASES), and (n/m) = (t/m)      *)
(* (JACOBI_CONG).                                                            *)
(* ------------------------------------------------------------------------- *)

let QFP_JACOBI_NONRESIDUE = prove
 (`!m. ODD m /\ ~(?k. m = k EXP 2)
       ==> ?n. (n == 1) (mod 8) /\ jacobi(m,n) = -- &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m:num` JACOBI_CHARACTER_NONPRINCIPAL) THEN ANTS_TAC THENL
   [REWRITE_TAC[NOT_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`e:num`; `k:num`] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `ODD(2 EXP e * k EXP 2)` THEN
    REWRITE_TAC[ODD_MULT; ODD_EXP; ARITH] THEN
    DISCH_THEN(SUBST_ALL_TAC o CONJUNCT1) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o
      GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
    REWRITE_TAC[EXP; MULT_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; jacobi_character; chi_0; NOT_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `t:num`) THEN
  SUBGOAL_THEN `jacobi(t,m) = -- &1` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN MP_TAC(SPECL [`t:num`; `m:num`] JACOBI_EQ_0) THEN
    STRIP_ASSUME_TAC(SPECL [`t:num`; `m:num`] JACOBI_CASES) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
    SIMP_TAC[int_of_num_th];
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:num`; `8`; `t:num`; `1`] CHINESE_REMAINDER_USUAL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ARITH_RULE `8 = 2 * 2 * 2`; COPRIME_RMUL; COPRIME_2] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP (CONJUNCT1(SPEC_ALL QFP_MOD_8))) THEN
  MP_TAC(SPECL [`m:num`; `n:num`] QFP_JACOBI_RECIPROCITY_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_MESON_TAC[JACOBI_CONG]);;

(* ------------------------------------------------------------------------- *)
(* QFP_INT_JACOBI_NONRESIDUE: if the integer d is not a square, then         *)
(* (d/n) = -1 for some odd natural number n. Write |d| = 2^e m with m odd    *)
(* (EVEN_ODD_DECOMPOSITION), so that (|d|/n) = (2/n)^e (m/n), and (d/n) is   *)
(* this or its negative as in QFP_INT_JACOBI_NUM.                            *)
(* - If m is not a square, take n = 1 modulo 8 with (m/n) = -1               *)
(*   (QFP_JACOBI_NONRESIDUE): then (2/n) = 1 and the sign is +.              *)
(* - If m = k^2, take n = 1 modulo k^2, and n = 3 modulo 8 if e is even,     *)
(*   n = 5 modulo 8 if e is odd (CHINESE_REMAINDER_USUAL). Then (m/n) = 1,   *)
(*   as n is prime to k (JACOBI_SQUARED), and (2/n) = -1 (QFP_MOD_8). For    *)
(*   odd e, (|d|/n) = -1 and the sign is +, as n is 1 modulo 4. For even     *)
(*   e = 2 f, (|d|/n) = 1 and n is 3 modulo 4, so (d/n) = -1 unless d > 0;   *)
(*   but then d = |d| = (2^f k)^2 is a square.                               *)
(* ------------------------------------------------------------------------- *)

let QFP_INT_JACOBI_NONRESIDUE = prove
 (`!d. ~(?m. d = m pow 2) ==> ?n. ODD n /\ int_jacobi(d,&n) = -- &1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(d:int = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_ARITH `&0:int = &0 pow 2`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?n. ODD n /\
        (if &0 < d \/ (n == 1) (mod 4) then jacobi(num_of_int(abs d),n)
         else --jacobi(num_of_int(abs d),n)) = -- &1`
  MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[QFP_INT_JACOBI_NUM]] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP QFP_INT_SIGN) THEN
  ABBREV_TAC `a = num_of_int(abs d)` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(SPEC `a:num` EVEN_ODD_DECOMPOSITION) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:num` (X_CHOOSE_THEN `m:num`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC))) THEN
  REWRITE_TAC[JACOBI_LMUL; JACOBI_LEXP] THEN
  ASM_CASES_TAC `?k. m = k EXP 2` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THEN
    MP_TAC(SPECL [`k EXP 2`; `8`; `1`; `if EVEN e then 3 else 5`]
      CHINESE_REMAINDER_USUAL) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ARITH_RULE `8 = 2 * 2 * 2`; COPRIME_RMUL; COPRIME_2] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP (NUMBER_RULE
     `!k n:num. (n == 1) (mod (k EXP 2)) ==> coprime(k,n)`)) MP_TAC) THEN
    ASM_REWRITE_TAC[JACOBI_SQUARED; INT_MUL_RID] THEN
    ASM_CASES_TAC `EVEN e` THEN ASM_REWRITE_TAC[] THENL
     [DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP
       (CONJUNCT1(CONJUNCT2(SPEC_ALL QFP_MOD_8)))) THEN
      ASM_REWRITE_TAC[INT_POW_NEG; INT_POW_ONE] THEN
      SUBGOAL_THEN `~(&0:int < d)` (fun th -> REWRITE_TAC[th]) THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `f:num` SUBST_ALL_TAC o
        GEN_REWRITE_RULE I [EVEN_EXISTS]) THEN
      UNDISCH_TAC `~(?m:int. d = m pow 2)` THEN REWRITE_TAC[] THEN
      EXISTS_TAC `&(2 EXP f * k):int` THEN
      REWRITE_TAC[INT_OF_NUM_POW; MULT_EXP; EXP_EXP] THEN
      ONCE_REWRITE_TAC[ARITH_RULE `f * 2 = 2 * f`] THEN
      MP_TAC(SPEC `2 EXP (2 * f) * k EXP 2` INT_POS) THEN
      ASM_INT_ARITH_TAC;
      DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP
       (CONJUNCT2(CONJUNCT2(SPEC_ALL QFP_MOD_8)))) THEN
      ASM_REWRITE_TAC[INT_POW_NEG; INT_POW_ONE]];
    MP_TAC(SPEC `m:num` QFP_JACOBI_NONRESIDUE) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP
      (CONJUNCT1(SPEC_ALL QFP_MOD_8))) ASSUME_TAC) THEN
    ASM_REWRITE_TAC[INT_POW_ONE; INT_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* QFP_INT_JACOBI_PRIME: the symbol (d/p) of an integer d and a prime p is   *)
(* the Legendre symbol: 0 if p divides d, 1 if d is a square modulo p, and   *)
(* -1 otherwise. This is JACOBI_PRIME for the natural number r = d rem p     *)
(* (INT_OF_NUM_OF_INT_REM), by which int_jacobi is defined: p divides r      *)
(* exactly if it divides d, and r is the square of a natural number modulo p *)
(* exactly if it is the square of an integer modulo p                        *)
(* (INT_OF_NUM_POWER_RESIDUE), that is, exactly if d is (INT_CONG_RREM).     *)
(* ------------------------------------------------------------------------- *)

let QFP_INT_JACOBI_PRIME = prove
 (`!d p. prime p
         ==> int_jacobi(d,&p) =
             if &p divides d then &0
             else if ?x. (x pow 2 == d) (mod &p) then &1 else -- &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[int_jacobi; INT_OF_NUM_EQ; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
               JACOBI_PRIME; INT_OF_NUM_POWER_RESIDUE; num_divides;
               INT_OF_NUM_OF_INT_REM] THEN
  REWRITE_TAC[INT_CONG_RREM; GSYM INT_REM_EQ_0; INT_REM_REM]);;

(* ------------------------------------------------------------------------- *)
(* QFP_KRONECKER_CHARACTER: for an integer d that is not a square, the       *)
(* character of QFP_CHARACTER with all that the theorems below use: its      *)
(* modulus q is 4 |d|, which is at least 4; it is not principal, since it is *)
(* -1 at some odd n (QFP_INT_JACOBI_NONRESIDUE); its values are real; it is  *)
(* 0 at 2; and at an odd prime p it is the Legendre symbol of d              *)
(* (QFP_INT_JACOBI_PRIME): 1 exactly if p does not divide d and d is a       *)
(* square modulo p, -1 exactly if d is not a square modulo p (if p divides   *)
(* d, then d is the square of 0 modulo p).                                   *)
(* ------------------------------------------------------------------------- *)

let QFP_KRONECKER_CHARACTER = prove
 (`!d:int. ~(?m. d = m pow 2)
           ==> ?q c. 3 <= q /\ &q = &4 * abs(real_of_int d) /\
                     dirichlet_character q c /\ ~(c = chi_0 q) /\
                     (!n. real(c n)) /\ c 2 = Cx(&0) /\
                     !p. prime p /\ ~(p = 2)
                         ==> (c p = Cx(&1) <=>
                              ~(&p divides d) /\
                              ?x. (x pow 2 == d) (mod &p)) /\
                             (c p = --Cx(&1) <=>
                              ~(?x. (x pow 2 == d) (mod &p)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(d:int = &0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[INT_ARITH `&0:int = &0 pow 2`]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`4 * num_of_int(abs d)`;
    `\n. if EVEN n then Cx(&0) else Cx(real_of_int(int_jacobi(d,&n)))`] THEN
  ASM_SIMP_TAC[QFP_CHARACTER] THEN REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP QFP_INT_SIGN) THEN ARITH_TAC;
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    SIMP_TAC[GSYM int_of_num_th; INT_OF_NUM_OF_INT; INT_ABS_POS; int_abs_th];
    FIRST_ASSUM(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o
      MATCH_MP QFP_INT_JACOBI_NONRESIDUE) THEN
    DISCH_THEN(MP_TAC o C AP_THM `n:num`) THEN
    ASM_REWRITE_TAC[chi_0; GSYM NOT_ODD] THEN
    COND_CASES_TAC THEN REWRITE_TAC[CX_INJ; int_neg_th; int_of_num_th] THEN
    REAL_ARITH_TAC;
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_CX];
    REWRITE_TAC[ARITH_EVEN];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~EVEN p` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[PRIME_ODD; NOT_EVEN]; ALL_TAC] THEN
    ASM_SIMP_TAC[QFP_INT_JACOBI_PRIME] THEN
    ASM_CASES_TAC `(&p:int) divides d` THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[int_of_num_th; GSYM CX_NEG; CX_INJ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[] THEN
      EXISTS_TAC `&0:int` THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE;
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[int_of_num_th; int_neg_th; GSYM CX_NEG; CX_INJ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV]]);;

(* ------------------------------------------------------------------------- *)
(* QUADRATIC_FIELD_LEAST_SPLIT_PRIME: for an integer d that is not a square  *)
(* some odd prime p <= C log(4 |d|)^2 does not divide d and has d as a       *)
(* square modulo p. With the character c modulo q = 4 |d| of                 *)
(* QFP_KRONECKER_CHARACTER, GRH_LEAST_PRIME_CHARACTER_ONE gives a prime      *)
(* p <= C log(q)^2 with c p = 1. It is not 2, as c 2 = 0, and at an odd      *)
(* prime c p = 1 says that p does not divide d and that d is a square modulo *)
(* p.                                                                        *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_FIELD_LEAST_SPLIT_PRIME = prove
 (`?C. !d:int. ~(?m. d = m pow 2)
               ==> ?p. prime p /\ ~(p = 2) /\ ~(&p divides d) /\
                       &p <= C * log(&4 * abs(real_of_int d)) pow 2 /\
                       ?x. (x pow 2 == d) (mod &p)`,
  X_CHOOSE_TAC `C:real` GRH_LEAST_PRIME_CHARACTER_ONE THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `d:int` THEN
  DISCH_THEN(MP_TAC o MATCH_MP QFP_KRONECKER_CHARACTER) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `c:num->complex`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `(c:num->complex) 2 = Cx(&1)` THEN
    ASM_REWRITE_TAC[CX_INJ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* QUADRATIC_FIELD_LEAST_INERT_PRIME: for an integer d that is not a square  *)
(* some odd prime p <= C log(4 |d|)^2 does not have d as a square modulo p.  *)
(* With the same character c, GRH_LEAST_PRIME_CHARACTER_NONRESIDUE gives a   *)
(* prime p <= C log(q)^2 at which c p is not 0 and not 1. It is not 2, as    *)
(* c 2 = 0; the value is -1, as c is real (DIRICHLET_CHARACTER_REAL_CASES);  *)
(* and at an odd prime c p = -1 says that d is not a square modulo p.        *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_FIELD_LEAST_INERT_PRIME = prove
 (`?C. !d:int. ~(?m. d = m pow 2)
               ==> ?p. prime p /\ ~(p = 2) /\
                       &p <= C * log(&4 * abs(real_of_int d)) pow 2 /\
                       ~(?x. (x pow 2 == d) (mod &p))`,
  X_CHOOSE_TAC `C:real` GRH_LEAST_PRIME_CHARACTER_NONRESIDUE THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `d:int` THEN
  DISCH_THEN(MP_TAC o MATCH_MP QFP_KRONECKER_CHARACTER) THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num` (X_CHOOSE_THEN `c:num->complex`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `c:num->complex`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p = 2)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`q:num`; `c:num->complex`] DIRICHLET_CHARACTER_REAL_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:num`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* QFP_SQUAREFREE_NOT_SQUARE: an integer d other than 1 whose absolute value *)
(* is squarefree is not a square. If d = m^2, then d * 1 is a square, and    *)
(* two squarefree integers whose product is a square are equal               *)
(* (INT_SQUAREFREE_MUL_SQUARE): so d = 1.                                    *)
(* ------------------------------------------------------------------------- *)

let QFP_SQUAREFREE_NOT_SQUARE = prove
 (`!d. squarefree(num_of_int(abs d)) /\ ~(d = &1) ==> ~(?m. d = m pow 2)`,
  GEN_TAC THEN STRIP_TAC THEN DISCH_THEN(X_CHOOSE_TAC `m:int`) THEN
  MP_TAC(SPECL [`d:int`; `&1:int`; `m:int`] INT_SQUAREFREE_MUL_SQUARE) THEN
  ASM_REWRITE_TAC[INT_MUL_RID; INT_ABS_NUM; NUM_OF_INT_OF_NUM;
                  SQUAREFREE_1]);;

(* ------------------------------------------------------------------------- *)
(* QUADRATIC_FIELD_LEAST_SPLIT_PRIME_IDEAL: in the quadratic field k of a    *)
(* squarefree d other than 1 some odd prime p <= C log(4 |d|)^2 splits: the  *)
(* ideal of p in the ring of integers is a product of two different prime    *)
(* ideals. Such a d is not a square (QFP_SQUAREFREE_NOT_SQUARE); the prime p *)
(* of QUADRATIC_FIELD_LEAST_SPLIT_PRIME is odd, does not divide d and has d  *)
(* as a square modulo p; and QUADRATIC_FIELD_ODD_PRIME says that such a      *)
(* prime splits.                                                             *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_FIELD_LEAST_SPLIT_PRIME_IDEAL = prove
 (`?C. !k:A ring x d.
         number_field k /\
         extension_degree (subfield_generated k {},k) I = 2 /\
         x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k d /\
         squarefree(num_of_int(abs d)) /\ ~(d = &1)
         ==> ?p. prime p /\ ~(p = 2) /\
                 &p <= C * log(&4 * abs(real_of_int d)) pow 2 /\
                 ?P Q. prime_ideal (ring_of_integers k) P /\
                       prime_ideal (ring_of_integers k) Q /\ ~(P = Q) /\
                       ideal_generated (ring_of_integers k)
                                       {ring_of_num k p} =
                       ideal_prod (ring_of_integers k) P Q`,
  X_CHOOSE_TAC `C:real` QUADRATIC_FIELD_LEAST_SPLIT_PRIME THEN
  EXISTS_TAC `C:real` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:int`) THEN
  ASM_SIMP_TAC[QFP_SQUAREFREE_NOT_SQUARE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `d:int`; `p:num`]
    QUADRATIC_FIELD_ODD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* QUADRATIC_FIELD_LEAST_INERT_PRIME_IDEAL: in the same field some odd prime *)
(* p <= C log(4 |d|)^2 is inert: the ideal of p in the ring of integers is a *)
(* prime ideal. The prime p of QUADRATIC_FIELD_LEAST_INERT_PRIME does not    *)
(* divide d, since d is not a square modulo p, and QUADRATIC_FIELD_ODD_PRIME *)
(* says that such a prime is inert.                                          *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_FIELD_LEAST_INERT_PRIME_IDEAL = prove
 (`?C. !k:A ring x d.
         number_field k /\
         extension_degree (subfield_generated k {},k) I = 2 /\
         x IN ring_carrier k /\ ring_pow k x 2 = ring_of_int k d /\
         squarefree(num_of_int(abs d)) /\ ~(d = &1)
         ==> ?p. prime p /\ ~(p = 2) /\
                 &p <= C * log(&4 * abs(real_of_int d)) pow 2 /\
                 prime_ideal (ring_of_integers k)
                             (ideal_generated (ring_of_integers k)
                                              {ring_of_num k p})`,
  X_CHOOSE_TAC `C:real` QUADRATIC_FIELD_LEAST_INERT_PRIME THEN
  EXISTS_TAC `C:real` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:int`) THEN
  ASM_SIMP_TAC[QFP_SQUAREFREE_NOT_SQUARE] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:A ring`; `x:A`; `d:int`; `p:num`]
    QUADRATIC_FIELD_ODD_PRIME) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~(?x:int. (x pow 2 == d) (mod &p))` THEN
    REWRITE_TAC[] THEN EXISTS_TAC `&0:int` THEN POP_ASSUM MP_TAC THEN
    CONV_TAC INTEGER_RULE;
    SIMP_TAC[]]);;

prioritize_real();;
prioritize_num();;
