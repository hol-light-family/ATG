(* ========================================================================= *)
(* The values of the quadratic Gauss sums.                                   *)
(*                                                                           *)
(* With e(x) = exp(2 pi i x), (x/d) = jacobi(x,d) the Jacobi symbol and      *)
(* (n/d) = int_jacobi(n,&d) for an integer n (Library/jacobi.ml):            *)
(*                                                                           *)
(*   QUADRATIC_GAUSS_SUM_SQUARES: for every odd d,                           *)
(*       sum_{x = 0}^{d - 1} e(x^2 / d) = sqrt(d)    if d = 1 (mod 4),       *)
(*                                      = i sqrt(d)  if d = 3 (mod 4).       *)
(*   QUADRATIC_GAUSS_SUM_VALUE: for every odd squarefree d the Gauss sum of  *)
(*     the Jacobi symbol has the same value,                                 *)
(*       sum_{x = 0}^{d - 1} (x/d) e(x / d) = sqrt(d) or i sqrt(d).          *)
(*   QUADRATIC_GAUSS_SUM_TWIST: for every odd squarefree d and every integer *)
(*     n,                                                                    *)
(*       sum_{x = 0}^{d - 1} (x/d) e(n x / d) =                              *)
(*       (n/d) * sum_{x = 0}^{d - 1} (x/d) e(x / d)                          *)
(*     (both sides are 0 if n is not prime to d).                            *)
(*                                                                           *)
(* So the Gauss sum itself is determined, not only its square (-1/d) d (the  *)
(* theorem of Gauss on the sign of the quadratic Gauss sum).                 *)
(*                                                                           *)
(* The exponentials are written as in Modular/weil_representation.ml,        *)
(* e(a / n) = cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int a / &n)) for an      *)
(* integer a, and the lemmas DWEIL_CEXP_ADD, DWEIL_CEXP_CONG, DWEIL_CEXP_0,  *)
(* DWEIL_CEXP_NEG and DWEIL_CEXP_ORTHOGONALITY of that file are used for     *)
(* them. Lemmas of this file:                                                *)
(*                                                                           *)
(*   QGSUM_VSUM_MUL: for f on the integers with the period n > 0 and c prime *)
(*     to n, the sum of the f(c j) over j = 0, ..., n - 1 is the sum of the  *)
(*     f(j).                                                                 *)
(*   QGSUM_VSUM_CRT: the Chinese remainder theorem for sums. For coprime     *)
(*     m, n > 0 and f with the period m n, the sum of the f(j) over          *)
(*     j = 0, ..., m n - 1 is the double sum of the f(n u + m w) over        *)
(*     u = 0, ..., m - 1 and w = 0, ..., n - 1. (Both are cases of           *)
(*     DWTH_VSUM_RESIDUES of Modular/weil_theta.ml, the sum over a complete  *)
(*     system of residues.)                                                  *)
(*   QGSUM_CRT_SQUARES, QGSUM_CRT_JACOBI: for coprime m, n > 0 and every     *)
(*     integer c,                                                            *)
(*       sum_{x mod m n} e(c x^2 / m n) =                                    *)
(*       sum_{u mod m} e(c n u^2 / m) * sum_{w mod n} e(c m w^2 / n),        *)
(*       sum_{x mod m n} (x/m n) e(c x / m n) =                              *)
(*       sum_{u mod m} (n u/m) e(c u / m) *                                  *)
(*       sum_{w mod n} (m w/n) e(c w / n).                                   *)
(*   QGSUM_TWIST_COPRIME: the formula of QUADRATIC_GAUSS_SUM_TWIST for every *)
(*     d > 0 and n prime to d.                                               *)
(*   QGSUM_ROOTS: for an odd prime p the number of the x < p with            *)
(*     x^2 = a (mod p) is 1 + (a/p).                                         *)
(*   QGSUM_PRIME: for an odd prime p not dividing c,                         *)
(*       sum_{x mod p} e(c x^2 / p) = sum_{x mod p} (x/p) e(c x / p).        *)
(*   QGSUM_SQUARES_JACOBI: the same for an odd squarefree d in the place of  *)
(*     p and c prime to d.                                                   *)
(*   QGSUM_CEXP_QUARTER, QGSUM_CEXP_4, QGSUM_EIGHTH: e(1/4) = i; e(d/4) = i  *)
(*     or -i for d = 1 or 3 (mod 4); e(1/8) sqrt(2) = 1 + i.                 *)
(*   QGSUM_SPLIT: for d > 0 the sum of the e(x^2 / 4d) over                  *)
(*     x = 0, ..., 4d - 1 is twice the sum over x = 0, ..., 2d - 1.          *)
(*   QGSUM_SUM_4, QGSUM_SQUARES_DOUBLE: for odd d, the sum of the            *)
(*     e(d u^2 / 4) over u = 0, ..., 3 is 2 (1 + e(d/4)), and the sum of the *)
(*     e(4 w^2 / d) over w = 0, ..., d - 1 is the sum of the e(x^2 / d).     *)
(*   QGSUM_JACOBI_SUM: for an odd prime p the sum of the (u/p) over          *)
(*     u = 0, ..., p - 1 is 0 (JACOBI_SUM_RESIDUES of Library/jacobi.ml as a *)
(*     complex sum).                                                         *)
(*   QGSUM_TWIST_ZERO: for odd squarefree d and n not prime to d the sum of  *)
(*     the (x/d) e(n x / d) is 0.                                            *)
(*   QGSUM_ODD_MOD_4, QGSUM_CX_MUL: an odd number is 1 or 3 modulo 4; the    *)
(*     embedding of the integers in the complex numbers is multiplicative.   *)
(*                                                                           *)
(* Method. The sum over the squares comes from the Gauss sum of the          *)
(* quadratic module (Z/2d, x^2/4d), DWEIL_GAUSS_SUM of Modular/weil_theta.ml *)
(* (a consequence of the transformation law of the theta series):            *)
(*   sum_{j = 0}^{2d - 1} e(j^2 / 4d) = e(1/8) sqrt(2d).                     *)
(* The sum of the e(x^2 / 4d) over the residues x modulo 4d is twice this.   *)
(* On the other hand these residues are the d u + 4 w with u modulo 4 and w  *)
(* modulo d, and (d u + 4 w)^2 / 4d = d u^2 / 4 + 4 w^2 / d modulo 1. So the *)
(* sum is the product of the sum of the e(d u^2 / 4), which is 2 (1 + i^d),  *)
(* and of the sum of the e((2 w)^2 / d), which is the sum Q of the           *)
(* e(x^2 / d) because w |-> 2 w permutes the residues modulo d. With         *)
(* e(1/8) sqrt(2) = 1 + i (the case d = 1 of DWEIL_GAUSS_SUM) this reads     *)
(* (1 + i^d) Q = (1 + i) sqrt(d).                                            *)
(*                                                                           *)
(* For the Jacobi symbol: modulo an odd prime p not dividing c, a residue y  *)
(* has 1 + (y/p) square roots and the sum of the e(c y / p) over y is 0, so  *)
(* the sum of the e(c x^2 / p) is the sum of the (y/p) e(c y / p). For n     *)
(* prime to d the map x |-> n x permutes the residues modulo d, and          *)
(* (n/d)^2 = 1: this is QGSUM_TWIST_COPRIME. For coprime m and n both kinds  *)
(* of sums over the residues x = n u + m w modulo m n are products.          *)
(* Induction on the number of primes of a squarefree d then gives            *)
(* QGSUM_SQUARES_JACOBI, and its case c = 1 together with                    *)
(* QUADRATIC_GAUSS_SUM_SQUARES is QUADRATIC_GAUSS_SUM_VALUE. If a prime p of *)
(* d divides n, the factor at p of the product for d = p (d / p) is a        *)
(* multiple of the sum of the (u/p) over u modulo p, which is 0:             *)
(* QGSUM_TWIST_ZERO.                                                         *)
(*                                                                           *)
(* Sources: C. F. Gauss, Summatio quarumdam serierum singularium (1811), for *)
(* the value of the sum; B. C. Berndt, R. J. Evans and K. S. Williams, Gauss *)
(* and Jacobi Sums (Wiley, 1998), chapter 1, for quadratic Gauss sums, their *)
(* reduction to prime moduli and the relation between the sum over the       *)
(* squares and the sum with the symbol; H. Davenport, Multiplicative Number  *)
(* Theory (Springer), chapter 2, for other evaluations of the sum.           *)
(* ========================================================================= *)

needs "Library/jacobi.ml";;
needs "Modular/weil_theta.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Sums of a periodic function over the residues modulo n: multiplication    *)
(* by a unit, and the Chinese remainder theorem.                             *)
(* ------------------------------------------------------------------------- *)

let QGSUM_VSUM_MUL = prove
 (`!n c (f:int->real^M).
        ~(n = 0) /\ coprime(c,&n) /\ (!x. f(x + &n) = f x)
        ==> vsum (0..n - 1) (\j. f(c * &j)) = vsum (0..n - 1) (\j. f(&j))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC DWTH_VSUM_RESIDUES THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG; IN_NUMSEG; LE_0] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `&n:int` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[];
    MAP_EVERY UNDISCH_TAC
     [`(c * &i:int == c * &j) (mod &n)`; `coprime(c:int,&n)`] THEN
    CONV_TAC INTEGER_RULE]);;

let QGSUM_VSUM_CRT = prove
 (`!m n (f:int->real^M).
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) /\
        (!x. f(x + &(m * n)) = f x)
        ==> vsum (0..m * n - 1) (\j. f(&j)) =
            vsum (0..m - 1)
                 (\u. vsum (0..n - 1) (\w. f(&n * &u + &m * &w)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m * n:num`; `f:int->real^M`;
    `\p:num#num. &n * &(FST p) + &m * &(SND p):int`;
    `(0..m - 1) CROSS (0..n - 1)`]
   DWTH_VSUM_RESIDUES) THEN
  ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; CARD_CROSS; CARD_NUMSEG;
               MULT_EQ_0; VSUM_CROSS] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_CROSS; IN_NUMSEG; LE_0; PAIR_EQ] THEN
  SUBGOAL_THEN `(m - 1 + 1) - 0 = m /\ (n - 1 + 1) - 0 = n`
   (fun th -> REWRITE_TAC[th])
  THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:num`; `w:num`; `u':num`; `w':num`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(&u:int == &u') (mod &m) /\ (&w:int == &w') (mod &n)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `coprime(m:num,n)` THEN REWRITE_TAC[num_coprime] THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    ASM_SMT_TAC[INT_CONG_IMP_EQ];
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The two kinds of sums for a product of coprime moduli.                    *)
(* ------------------------------------------------------------------------- *)

let QGSUM_CRT_SQUARES = prove
 (`!m n c.
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n)
        ==> vsum (0..m * n - 1)
                 (\x. cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(c * &x pow 2) / &(m * n)))) =
            vsum (0..m - 1)
                 (\u. cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int((c * &n) * &u pow 2) / &m))) *
            vsum (0..n - 1)
                 (\w. cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int((c * &m) * &w pow 2) / &n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`;
    `\x:int. cexp(Cx(&2) * Cx pi * ii *
                  Cx(real_of_int(c * x pow 2) / &(m * n)))`]
   QGSUM_VSUM_CRT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:int` THEN MATCH_MP_TAC DWEIL_CEXP_CONG THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG; GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `cexp(Cx(&2) * Cx pi * ii *
         Cx(real_of_int((c * &n pow 2) * &u pow 2 +
                        (c * &m pow 2) * &w pow 2) / &(m * n)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DWEIL_CEXP_CONG THEN REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[DWEIL_CEXP_ADD] THEN BINOP_TAC THEN
    REPLICATE_TAC 5 AP_TERM_TAC THEN
    REWRITE_TAC[int_mul_th; int_pow_th; int_of_num_th;
                GSYM REAL_OF_NUM_MUL] THEN
    MAP_EVERY UNDISCH_TAC [`~(m = 0)`; `~(n = 0)`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD]);;

let QGSUM_CRT_JACOBI = prove
 (`!m n c.
        ~(m = 0) /\ ~(n = 0) /\ coprime(m,n)
        ==> vsum (0..m * n - 1)
                 (\x. Cx(real_of_int(int_jacobi(&x,&(m * n)))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(c * &x) / &(m * n)))) =
            vsum (0..m - 1)
                 (\u. Cx(real_of_int(int_jacobi(&n * &u,&m))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(c * &u) / &m))) *
            vsum (0..n - 1)
                 (\w. Cx(real_of_int(int_jacobi(&m * &w,&n))) *
                      cexp(Cx(&2) * Cx pi * ii *
                           Cx(real_of_int(c * &w) / &n)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`m:num`; `n:num`;
    `\x:int. Cx(real_of_int(int_jacobi(x,&(m * n)))) *
             cexp(Cx(&2) * Cx pi * ii *
                  Cx(real_of_int(c * x) / &(m * n)))`]
   QGSUM_VSUM_CRT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:int` THEN BINOP_TAC THENL
     [REPLICATE_TAC 2 AP_TERM_TAC THEN MATCH_MP_TAC INT_JACOBI_CONG;
      MATCH_MP_TAC DWEIL_CEXP_CONG] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG; GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `w:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `int_jacobi(&n * &u + &m * &w,&(m * n)) =
    int_jacobi(&n * &u,&m) * int_jacobi(&m * &w,&n)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_MUL; INT_JACOBI_RMUL] THEN BINOP_TAC THEN
    MATCH_MP_TAC INT_JACOBI_CONG THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii *
         Cx(real_of_int(c * (&n * &u + &m * &w)) / &(m * n))) =
    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(c * &u) / &m)) *
    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(c * &w) / &n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_ADD; GSYM COMPLEX_ADD_LDISTRIB; GSYM CX_ADD] THEN
    REPLICATE_TAC 5 AP_TERM_TAC THEN
    REWRITE_TAC[int_mul_th; int_add_th; int_of_num_th;
                GSYM REAL_OF_NUM_MUL] THEN
    MAP_EVERY UNDISCH_TAC [`~(m = 0)`; `~(n = 0)`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[int_mul_th; CX_MUL] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The Gauss sum of the Jacobi symbol with e(n x / d), n prime to d.         *)
(* ------------------------------------------------------------------------- *)

let QGSUM_TWIST_COPRIME = prove
 (`!d n. ~(d = 0) /\ coprime(n,&d)
         ==> vsum (0..d - 1)
                  (\x. Cx(real_of_int(int_jacobi(&x,&d))) *
                       cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(n * &x) / &d))) =
             Cx(real_of_int(int_jacobi(n,&d))) *
             vsum (0..d - 1)
                  (\x. Cx(real_of_int(int_jacobi(&x,&d))) *
                       cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(&x) / &d)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`d:num`; `n:int`;
    `\y:int. Cx(real_of_int(int_jacobi(y,&d))) *
             cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int y / &d))`]
   QGSUM_VSUM_MUL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:int` THEN BINOP_TAC THENL
     [REPLICATE_TAC 2 AP_TERM_TAC THEN MATCH_MP_TAC INT_JACOBI_CONG;
      MATCH_MP_TAC DWEIL_CEXP_CONG] THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[INT_JACOBI_LMUL] THEN
  ONCE_REWRITE_TAC[int_mul_th] THEN
  SIMP_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC; VSUM_COMPLEX_LMUL;
    FINITE_NUMSEG] THEN
  ASM_SMT_TAC[CX_MUL; CX_INJ; int_of_num_th; INT_JACOBI_EQ_0; INT_JACOBI_CASES;
    COMPLEX_MUL_ASSOC;
    COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Prime moduli: the number of the square roots of a residue, and the sum    *)
(* over the squares as a sum with the Legendre symbol.                       *)
(* ------------------------------------------------------------------------- *)

let QGSUM_ROOTS = prove
 (`!p a. prime p /\ ~(p = 2)
         ==> &(CARD {x | x < p /\ (x EXP 2 == a) (mod p)}):int =
             &1 + jacobi(a,p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_SIMP_TAC[JACOBI_PRIME] THEN
  ASM_CASES_TAC `(p:num) divides a` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `{x | x < p /\ (x EXP 2 == a) (mod p)} = {0}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
      X_GEN_TAC `x:num` THEN
      SUBGOAL_THEN `(x EXP 2 == a) (mod p) <=> p divides x` SUBST1_TAC THENL
       [MP_TAC(SPECL [`2`; `p:num`; `x:num`] PRIME_DIVEXP_EQ) THEN
        ASM_REWRITE_TAC[ARITH_EQ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        UNDISCH_TAC `(p:num) divides a` THEN CONV_TAC NUMBER_RULE;
        ASM_MESON_TAC[DIVIDES_LE; DIVIDES_0; NOT_LT; LT_NZ]];
      REWRITE_TAC[CARD_SING] THEN CONV_TAC INT_REDUCE_CONV];
    MP_TAC(SPECL [`p:num`; `a:num`; `2`]
      COUNT_ROOTS_MODULO_PRIMITIVE_GEN) THEN
    ASM_SIMP_TAC[PHI_PRIME; ARITH_EQ; PRIME_COPRIME_EQ] THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[PRIMITIVE_ROOT_MODULO_PRIME];
      ALL_TAC] THEN
    SUBGOAL_THEN `gcd(2,p - 1) = 2` SUBST1_TAC THENL
     [SUBGOAL_THEN `?m. p - 1 = 2 * m` (CHOOSE_THEN SUBST1_TAC) THENL
       [ASM_SMT_TAC[PRIME_ODD];
        REWRITE_TAC[GSYM DIVIDES_GCD_LEFT] THEN CONV_TAC NUMBER_RULE];
      ALL_TAC] THEN
    ASM_SMT_TAC[HAS_SIZE; EULER_CRITERION]]);;

let QGSUM_PRIME = prove
 (`!p c. prime p /\ ~(p = 2) /\ ~((&p:int) divides c)
         ==> vsum (0..p - 1)
                  (\x. cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(c * &x pow 2) / &p))) =
             vsum (0..p - 1)
                  (\x. Cx(real_of_int(int_jacobi(&x,&p))) *
                       cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(c * &x) / &p)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ABBREV_TAC
   `q = \y:num. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(c * &y) / &p))` THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..p - 1) (\x. (q:num->complex)((x EXP 2) MOD p))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    EXPAND_TAC "q" THEN
    MATCH_MP_TAC DWEIL_CEXP_CONG THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_POW] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(a:int == b) (mod n) ==> (c * a == c * b) (mod n)`) THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN REWRITE_TAC[INT_REM_MOD_SELF];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:num. (x EXP 2) MOD p`; `\x:num. (q:num->complex)((x EXP 2) MOD p)`;
    `0..p - 1`; `0..p - 1`] VSUM_GROUP) THEN
  REWRITE_TAC[FINITE_NUMSEG; SUBSET; FORALL_IN_IMAGE; IN_NUMSEG; LE_0] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..p - 1)
         (\y. (Cx(&1) + Cx(real_of_int(jacobi(y,p)))) *
              (q:num->complex) y)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `y:num` THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `{x | x <= p - 1 /\ (x EXP 2) MOD p = y} =
      {x | x < p /\ (x EXP 2 == y) (mod p)}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[CONG; MOD_LT];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `vsum {x | x < p /\ (x EXP 2 == y) (mod p)}
           (\x:num. (q:num->complex) y)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[VSUM_EQ; CONG; MOD_LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `FINITE {x | x < p /\ (x EXP 2 == y) (mod p)}`
    ASSUME_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN ASM_SMT_TAC[FINITE_NUMSEG_LT];
      ALL_TAC] THEN
    ASM_SMT_TAC[VSUM_CONST; COMPLEX_CMUL; CX_ADD; QGSUM_ROOTS];
    ALL_TAC] THEN
  SIMP_TAC[COMPLEX_ADD_RDISTRIB; COMPLEX_MUL_LID; VSUM_ADD; FINITE_NUMSEG] THEN
  SUBGOAL_THEN `vsum (0..p - 1) (q:num->complex) = Cx(&0)`
  SUBST1_TAC THENL
   [EXPAND_TAC "q" THEN
    MP_TAC(ONCE_REWRITE_RULE[INT_MUL_SYM]
     (SPECL [`p:num`; `c:int`] DWEIL_CEXP_ORTHOGONALITY)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[COMPLEX_ADD_LID; VSUM_EQ; INT_JACOBI_NUMS]);;

(* ------------------------------------------------------------------------- *)
(* Squarefree moduli, by induction on the number of prime factors.           *)
(* ------------------------------------------------------------------------- *)

let QGSUM_CX_MUL = prove
 (`!x y. Cx(real_of_int(x * y)) = Cx(real_of_int x) * Cx(real_of_int y)`,
  REWRITE_TAC[int_mul_th; CX_MUL]);;

let QGSUM_PRIME_FACTOR = prove
 (`!d p. ODD d /\ squarefree d /\ prime p /\ p divides d
         ==> ?e. d = p * e /\ e < d /\ ~(p = 0) /\ ~(p = 1) /\ ~(p = 2) /\
                 ~(e = 0) /\ ODD e /\ squarefree e /\ coprime(p,e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[divides; IMP_CONJ; LEFT_IMP_EXISTS_THM] THEN
  REPEAT DISCH_TAC THEN X_GEN_TAC `e:num` THEN DISCH_THEN SUBST_ALL_TAC THEN
  EXISTS_TAC `e:num` THEN REPEAT(POP_ASSUM MP_TAC) THEN
  ASM_CASES_TAC `p = 0` THEN ASM_CASES_TAC `p = 1` THEN
  ASM_CASES_TAC `p = 2` THEN ASM_CASES_TAC `e = 0` THEN
  ASM_SIMP_TAC[PRIME_1; ODD_MULT; SQUAREFREE_MUL; ARITH;
    ARITH_RULE `e < p * e <=> 1 * e < p * e`; LT_MULT_RCANCEL;
    ARITH_RULE `1 < p <=> ~(p = 0) /\ ~(p = 1)`]);;

let QGSUM_SQUARES_JACOBI = prove
 (`!d c. ODD d /\ squarefree d /\ coprime(c,&d)
         ==> vsum (0..d - 1)
                  (\x. cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(c * &x pow 2) / &d))) =
             vsum (0..d - 1)
                  (\x. Cx(real_of_int(int_jacobi(&x,&d))) *
                       cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(c * &x) / &d)))`,
  GEN_REWRITE_TAC (BINDER_CONV o BINDER_CONV)
   [TAUT `a /\ b /\ c ==> d <=> a /\ b ==> c ==> d`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  STRIP_TAC THEN ASM_CASES_TAC `d = 1` THENL
   [ASM_REWRITE_TAC[SUB_REFL; VSUM_SING_NUMSEG; INT_JACOBI_1;
                    INT_POW_ZERO; ARITH_EQ; int_of_num_th;
                    COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(SPEC `d:num` PRIME_FACTOR) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL QGSUM_PRIME_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "d") STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "d" SUBST_ALL_TAC THEN
  X_GEN_TAC `c:int` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o
    REWRITE_RULE[GSYM INT_OF_NUM_MUL; INT_COPRIME_RMUL]) THEN
  SUBGOAL_THEN
   `coprime(c * &e:int,&p) /\ coprime(c * &p:int,&e) /\
    ~((&p:int) divides c * &e)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INT_PRIME_COPRIME_EQ; INT_PRIME; INT_COPRIME_RMUL; num_coprime;
     INT_COPRIME_SYM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[QGSUM_CRT_SQUARES; QGSUM_CRT_JACOBI; QGSUM_PRIME] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c * &p:int`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_JACOBI_LMUL; QGSUM_CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  ASM_SIMP_TAC[QGSUM_TWIST_COPRIME] THEN
  REWRITE_TAC[INT_JACOBI_LMUL; QGSUM_CX_MUL] THEN
  SPEC_TAC(`vsum (0..p - 1)
             (\x. Cx(real_of_int(int_jacobi(&x,&p))) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&x) / &p)))`,
           `gp:complex`) THEN
  SPEC_TAC(`vsum (0..e - 1)
             (\x. Cx(real_of_int(int_jacobi(&x,&e))) *
                  cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&x) / &e)))`,
           `ge:complex`) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The value of the sum over the squares, from the Gauss sum of the          *)
(* quadratic module (Z/2d, x^2/4d): the sum over the residues modulo 4d is   *)
(* computed in two ways.                                                     *)
(* ------------------------------------------------------------------------- *)

let QGSUM_CEXP_QUARTER = prove
 (`cexp(Cx(&2) * Cx pi * ii * Cx(&1 / &4)) = ii`,
  SUBGOAL_THEN `Cx(&2) * Cx pi * ii * Cx(&1 / &4) = ii * Cx(pi / &2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_PI2; SIN_PI2] THEN
    CONV_TAC COMPLEX_RING]);;

let QGSUM_ODD_MOD_4 = prove
 (`!d. ODD d ==> (d == 1) (mod 4) \/ (d == 3) (mod 4)`,
  GEN_TAC THEN REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`d:num`; `4`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`d MOD 4`,`r:num`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH] THEN
  ASM_SMT_TAC[]);;

let QGSUM_CEXP_4 = prove
 (`!d. ODD d
       ==> cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&d) / &4)) =
           if (d == 1) (mod 4) then ii else --ii`,
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_TAC o MATCH_MP QGSUM_ODD_MOD_4) THENL
   [ASM_SMT_TAC[DWEIL_CEXP_CONG; num_congruent; QGSUM_CEXP_QUARTER];
    SUBGOAL_THEN `~((d == 1) (mod 4))` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SMT_TAC[CONG];
      ALL_TAC] THEN
    MP_TAC(SPECL [`4`; `&d:int`; `-- &1:int`] DWEIL_CEXP_CONG) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [num_congruent]) THEN
      MATCH_MP_TAC(INTEGER_RULE
       `(c:int == e) (mod n) ==> (a == c) (mod n) ==> (a == e) (mod n)`) THEN
      ASM_SMT_TAC[INT_CONG; int_divides];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[DWEIL_CEXP_NEG; CEXP_NEG; int_of_num_th;
                QGSUM_CEXP_QUARTER; COMPLEX_INV_II]]);;

let QGSUM_EIGHTH = prove
 (`cexp(Cx pi * ii / Cx(&4)) * Cx(sqrt(&2)) = Cx(&1) + ii`,
  MP_TAC(SPEC `1` DWEIL_GAUSS_SUM) THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  ASM_SMT_TAC[QGSUM_CEXP_QUARTER; COMPLEX_MUL_RZERO; CEXP_0]);;

let QGSUM_SPLIT = prove
 (`!d. ~(d = 0)
       ==> vsum (0..4 * d - 1)
                (\x. cexp(Cx(&2) * Cx pi * ii *
                          Cx(real_of_int(&x pow 2) / &(4 * d)))) =
           Cx(&2) *
           vsum (0..2 * d - 1)
                (\j. cexp(Cx(&2) * Cx pi * ii *
                          Cx(&(j EXP 2) / &(4 * d))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `4 * d - 1 = (2 * d - 1) + 2 * d` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[VSUM_ADD_SPLIT; LE_0] THEN
  SUBGOAL_THEN `(2 * d - 1) + 1 = 0 + 2 * d` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VSUM_OFFSET] THEN
  MATCH_MP_TAC(COMPLEX_RING `a = s /\ b = s ==> a + b = Cx(&2) * s`) THEN
  CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `j:num` THEN
  DISCH_TAC THEN REWRITE_TAC[] THENL
   [REWRITE_TAC[int_pow_th; int_of_num_th; REAL_OF_NUM_POW];
    TRANS_TAC EQ_TRANS
     `cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&j pow 2) / &(4 * d)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DWEIL_CEXP_CONG THEN MATCH_MP_TAC DWTH_SQUARE_CONG THEN
      REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN CONV_TAC INTEGER_RULE;
      REWRITE_TAC[int_pow_th; int_of_num_th; REAL_OF_NUM_POW]]]);;

let QGSUM_SUM_4 = prove
 (`!d. ODD d
       ==> vsum (0..3)
                (\u. cexp(Cx(&2) * Cx pi * ii *
                          Cx(real_of_int(&d * &u pow 2) / &4))) =
           Cx(&2) * (Cx(&1) + (if (d == 1) (mod 4) then ii else --ii))`,
  REPEAT STRIP_TAC THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_VSUM_CONV) THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[INT_MUL_RID; DWEIL_CEXP_0] THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&d * &4) / &4)) = Cx(&1) /\
    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&d * &9) / &4)) =
    cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(&d) / &4))`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `4` DWEIL_CEXP_0)]; ALL_TAC] THEN
    MATCH_MP_TAC DWEIL_CEXP_CONG THEN REWRITE_TAC[INT_CONG; int_divides] THENL
     [EXISTS_TAC `&d:int`; EXISTS_TAC `&2 * &d:int`] THEN
    INT_ARITH_TAC;
    ASM_SIMP_TAC[QGSUM_CEXP_4] THEN CONV_TAC COMPLEX_RING]);;

let QGSUM_SQUARES_DOUBLE = prove
 (`!d. ODD d
       ==> vsum (0..d - 1)
                (\w. cexp(Cx(&2) * Cx pi * ii *
                          Cx(real_of_int(&4 * &w pow 2) / &d))) =
           vsum (0..d - 1)
                (\x. cexp(Cx(&2) * Cx pi * ii * Cx(&(x EXP 2) / &d)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`d:num`; `&2:int`;
    `\x:int. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(x pow 2) / &d))`]
   QGSUM_VSUM_MUL) THEN
  ASM_REWRITE_TAC[GSYM num_coprime; COPRIME_2] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:int` THEN MATCH_MP_TAC DWEIL_CEXP_CONG THEN
    CONV_TAC INTEGER_RULE;
    REWRITE_TAC[INT_RING `(&2 * x:int) pow 2 = &4 * x pow 2`] THEN
    ASM_SIMP_TAC[int_pow_th; int_of_num_th; REAL_OF_NUM_POW]]);;

let QUADRATIC_GAUSS_SUM_SQUARES = prove
 (`!d. ODD d
       ==> vsum (0..d - 1)
                (\x. cexp(Cx(&2) * Cx pi * ii * Cx(&(x EXP 2) / &d))) =
           if (d == 1) (mod 4) then Cx(sqrt(&d)) else ii * Cx(sqrt(&d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[ODD];
    ALL_TAC] THEN
  MP_TAC(SPECL [`4`; `d:num`; `&1:int`] QGSUM_CRT_SQUARES) THEN
  ASM_REWRITE_TAC[ARITH_EQ; INT_MUL_LID] THEN ANTS_TAC THENL
   [SUBST1_TAC(ARITH_RULE `4 = 2 * 2`) THEN
    ASM_REWRITE_TAC[COPRIME_LMUL; COPRIME_2];
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUB_CONV) THEN
  ASM_SIMP_TAC[QGSUM_SPLIT; DWEIL_GAUSS_SUM; QGSUM_SUM_4; QGSUM_SQUARES_DOUBLE;
    GSYM REAL_OF_NUM_MUL; SQRT_MUL; CX_MUL] THEN
  MP_TAC QGSUM_EIGHTH THEN MP_TAC COMPLEX_POW_II_2 THEN
  SPEC_TAC(`vsum (0..d - 1)
             (\x. cexp(Cx(&2) * Cx pi * ii * Cx(&(x EXP 2) / &d)))`,
           `q:complex`) THEN
  SPEC_TAC(`cexp(Cx pi * ii / Cx(&4))`,`w:complex`) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Gauss sum of the Jacobi symbol: its value, and the sums with          *)
(* e(n x / d) for every integer n.                                           *)
(* ------------------------------------------------------------------------- *)

let QUADRATIC_GAUSS_SUM_VALUE = prove
 (`!d. ODD d /\ squarefree d
       ==> vsum (0..d - 1)
                (\x. Cx(real_of_int(jacobi(x,d))) *
                     cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d))) =
           if (d == 1) (mod 4) then Cx(sqrt(&d)) else ii * Cx(sqrt(&d))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM QUADRATIC_GAUSS_SUM_SQUARES] THEN
  MP_TAC(SPECL [`d:num`; `&1:int`] QGSUM_SQUARES_JACOBI) THEN
  ASM_REWRITE_TAC[INT_COPRIME_1; INT_MUL_LID; INT_JACOBI_NUMS; int_pow_th;
                  int_of_num_th; REAL_OF_NUM_POW; CX_DIV] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let QGSUM_JACOBI_SUM = prove
 (`!p. prime p /\ ~(p = 2)
       ==> vsum (0..p - 1) (\u. Cx(real_of_int(int_jacobi(&u,&p)))) =
           Cx(&0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ) THEN
  ASM_REWRITE_TAC[INT_JACOBI_NUMS; VSUM_CX; GSYM int_isum] THEN
  ASM_SMT_TAC[JACOBI_SUM_RESIDUES; NUMSEG_LT]);;

let QGSUM_TWIST_ZERO = prove
 (`!d n. ODD d /\ squarefree d /\ ~coprime(n,&d)
         ==> vsum (0..d - 1)
                  (\x. Cx(real_of_int(int_jacobi(&x,&d))) *
                       cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(n * &x) / &d))) =
             Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?p. prime p /\ p divides d /\ (&p:int) divides n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:int`; `&d:int`] INT_GCD_POS) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_EXISTS] THEN
    ASM_SMT_TAC[PRIME_FACTOR; INT_COPRIME_GCD; INT_DIVIDES_GCD; num_divides];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL QGSUM_PRIME_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:num`
   (CONJUNCTS_THEN2 (LABEL_TAC "d") STRIP_ASSUME_TAC)) THEN
  REMOVE_THEN "d" SUBST_ALL_TAC THEN
  ASM_SIMP_TAC[QGSUM_CRT_JACOBI] THEN
  MATCH_MP_TAC(COMPLEX_RING `a = Cx(&0) ==> a * b = Cx(&0)`) THEN
  SUBGOAL_THEN
   `!u. cexp(Cx(&2) * Cx pi * ii * Cx(real_of_int(n * &u) / &p)) = Cx(&1)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM(SPEC `p:num` DWEIL_CEXP_0)] THEN
    MATCH_MP_TAC DWEIL_CEXP_CONG THEN
    UNDISCH_TAC `(&p:int) divides n` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RID; INT_JACOBI_LMUL; QGSUM_CX_MUL;
    VSUM_COMPLEX_LMUL; FINITE_NUMSEG; QGSUM_JACOBI_SUM; COMPLEX_MUL_RZERO]);;

let QUADRATIC_GAUSS_SUM_TWIST = prove
 (`!d n. ODD d /\ squarefree d
         ==> vsum (0..d - 1)
                  (\x. Cx(real_of_int(jacobi(x,d))) *
                       cexp(Cx(&2) * Cx pi * ii *
                            Cx(real_of_int(n * &x)) / Cx(&d))) =
             Cx(real_of_int(int_jacobi(n,&d))) *
             vsum (0..d - 1)
                  (\x. Cx(real_of_int(jacobi(x,d))) *
                       cexp(Cx(&2) * Cx pi * ii * Cx(&x) / Cx(&d)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(d = 0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `coprime(n:int,&d)` THENL
   [MP_TAC(SPEC_ALL QGSUM_TWIST_COPRIME) THEN
    ASM_REWRITE_TAC[INT_JACOBI_NUMS; int_of_num_th; CX_DIV];
    MP_TAC(SPEC_ALL QGSUM_TWIST_ZERO) THEN
    ASM_REWRITE_TAC[INT_JACOBI_NUMS; CX_DIV] THEN ASM_SMT_TAC[INT_JACOBI_EQ_0;
      COMPLEX_MUL_LZERO]]);;
