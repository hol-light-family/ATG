(* ========================================================================= *)
(* Hilbert's tenth problem over Q: contact primes and heights of rationals.  *)
(*                                                                           *)
(* Let G(X) = (X^2 - 1)(X^2 - 9)(X^2 - 25), the sextic of M. Bhargava and    *)
(* A. Burungale, "A Diophantine definition of Z in Q" (arXiv 2611.16130).    *)
(* A contact prime of a rational number xi is a prime p not dividing 14 at   *)
(* which G(xi) has odd positive valuation (h10_contact xi p). The proof      *)
(* needs a bound for the height of xi by a multiple of the product of its    *)
(* contact primes; section 3 of the paper has a bound of this kind for the   *)
(* logarithmic height and the primes above 25. Here the bound is the         *)
(* property h10_height_bound C of H10/inputs.ml, which some C has by the     *)
(* abc conjecture (H10_HEIGHT_BOUND of H10/squaring.ml); it speaks of        *)
(* coprime integers x, y and of the binary form                              *)
(* F(x,y) = (x^2 - y^2)(x^2 - 9 y^2)(x^2 - 25 y^2). This file gives it the   *)
(* form in which the proof uses it, for rational numbers:                    *)
(*                                                                           *)
(* - H10_CONTACT_INDEX: for xi = x / y in lowest terms with F(x,y) nonzero,  *)
(*   the contact primes of xi are the primes not dividing 14 that occur in   *)
(*   F(x,y) to an odd power. (G(xi) = F(x,y) / y^6, and F(x,y) is prime to   *)
(*   y, so the valuation of G(xi) at p is negative if p divides y and is     *)
(*   the exponent of p in F(x,y) otherwise.)                                 *)
(*                                                                           *)
(* - H10_CONTACT_HEIGHT: if h10_height_bound C holds, xi is rational with    *)
(*   G(xi) nonzero and D is a nonzero integer divisible by every contact     *)
(*   prime of xi, then H(xi) <= C |D|. Here H = rat_height is the height of  *)
(*   Elliptic/qheight.ml, H(x / y) = max(|x|,|y|) in lowest terms.           *)
(*                                                                           *)
(* - Three estimates for the height of rational numbers:                     *)
(*   H(x - y) <= 2 H(x) H(y) (H10_RAT_HEIGHT_SUB),                           *)
(*   H(x - n) <= (1 + |n|) H(x) for an integer n (H10_RAT_HEIGHT_SUB_INT),   *)
(*   and p^e <= H(x) for nonzero x whose valuation at the prime p is at      *)
(*   least e (H10_RAT_HEIGHT_VALUATION).                                     *)
(* ========================================================================= *)

(* The height of a rational number, the prime ideals pZ, their valuations on *)
(* Q, and the proposition h10_height_bound. The files of Elliptic/ come      *)
(* first, so that the files below them are read with the overloading of a    *)
(* new session; H10/inputs.ml ends with the real numbers prioritized.        *)

needs "Elliptic/qheight.ml";;
needs "Elliptic/nfreduce.ml";;
needs "Elliptic/nflocal.ml";;
needs "H10/inputs.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The sextic and the contact primes of a rational number.                   *)
(* ------------------------------------------------------------------------- *)

let h10_sextic = new_definition
 `h10_sextic (x:real) = (x pow 2 - &1) * (x pow 2 - &9) * (x pow 2 - &25)`;;

let h10_contact = new_definition
 `h10_contact (xi:real) (p:num) <=>
        prime p /\ ~(p divides 14) /\
        &0 < dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime p) (h10_sextic xi) /\
        ~((&2:int) divides
          dedekind_valuation
               (ring_of_integers rational_field,rational_field) I
               (rat_prime p) (h10_sextic xi))`;;

let H10_SEXTIC_EQ_0 = prove
 (`!x. h10_sextic x = &0 <=>
       x = &1 \/ x = -- &1 \/ x = &3 \/ x = -- &3 \/ x = &5 \/ x = -- &5`,
  GEN_TAC THEN REWRITE_TAC[h10_sextic] THEN CONV_TAC REAL_RING);;

let H10_SEXTIC_RATIONAL = prove
 (`!x. rational x ==> rational(h10_sextic x)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `rational(x pow 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RATIONAL_CLOSED];
    ASM_SIMP_TAC[h10_sextic; RATIONAL_CLOSED]]);;

(* ------------------------------------------------------------------------- *)
(* The value at a fraction: G(x / y) = F(x,y) / y^6, and F(x,y) is prime to  *)
(* y when x is.                                                              *)
(* ------------------------------------------------------------------------- *)

let HCT_SEXTIC_FRAC = prove
 (`!x y. ~(y = &0)
         ==> h10_sextic(x / y) =
             ((x pow 2 - y pow 2) * (x pow 2 - &9 * y pow 2) *
              (x pow 2 - &25 * y pow 2)) / y pow 6`,
  REWRITE_TAC[h10_sextic] THEN CONV_TAC REAL_FIELD);;

let HCT_SEXTIC_COPRIME = prove
 (`!x y:int.
        coprime(x,y)
        ==> coprime((x pow 2 - y pow 2) * (x pow 2 - &9 * y pow 2) *
                    (x pow 2 - &25 * y pow 2),y)`,
  INTEGER_TAC);;

(* ------------------------------------------------------------------------- *)
(* The valuation at p of a rational number of absolute value m / n is the    *)
(* difference of the exponents of p in m and in n.                           *)
(* ------------------------------------------------------------------------- *)

let HCT_NUM_OF_INT_ABS = prove
 (`!a:int. &(num_of_int(abs a)):int = abs a /\
           &(num_of_int(abs a)):real = abs(real_of_int a) /\
           (num_of_int(abs a) = 0 <=> a = &0)`,
  ASM_SMT_TAC[]);;

let HCT_VAL_RAT = prove
 (`!p x m n.
        prime p /\ ~(m = 0) /\ ~(n = 0) /\ abs x = &m / &n
        ==> dedekind_valuation
              (ring_of_integers rational_field,rational_field) I
              (rat_prime p) x =
            &(index p m) - &(index p n)`,
  REWRITE_TAC[rat_prime; SEX_RAT_VAL_RAT]);;

(* ------------------------------------------------------------------------- *)
(* The contact primes through the integer form. With n = |y| the valuation   *)
(* of G(x / y) at p is the exponent of p in m = |F(x,y)| minus six times     *)
(* its exponent in n, and one of the two exponents is zero.                  *)
(* ------------------------------------------------------------------------- *)

let HCT_ODD_POSITIVE = prove
 (`!a b. a = 0 \/ b = 0
         ==> ((&0:int) < &a - &(6 * b) /\
              ~((&2:int) divides (&a - &(6 * b))) <=>
              ODD a)`,
  ASM_SMT_TAC[ODD; INT_OF_NUM_LT; LT; MULT_CLAUSES; INT_SUB_RZERO; num_divides;
    DIVIDES_2; NOT_EVEN; LT_NZ]);;

let H10_CONTACT_INDEX = prove
 (`!(x:int) (y:int) (m:num) p.
        coprime(x,y) /\ ~(y = &0) /\
        &m = abs((real_of_int x pow 2 - real_of_int y pow 2) *
                 (real_of_int x pow 2 - &9 * real_of_int y pow 2) *
                 (real_of_int x pow 2 - &25 * real_of_int y pow 2)) /\
        ~(m = 0)
        ==> (h10_contact (real_of_int x / real_of_int y) p <=>
             prime p /\ ~(p divides 14) /\ ODD(index p m))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[h10_contact] THEN
  ASM_CASES_TAC `prime p` THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `&m:int = abs((x pow 2 - y pow 2) * (x pow 2 - &9 * y pow 2) *
                 (x pow 2 - &25 * y pow 2))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[int_eq; int_abs_th; int_mul_th; int_sub_th; int_pow_th;
                    int_of_num_th];
    ALL_TAC] THEN
  ABBREV_TAC `n = num_of_int(abs(y:int))` THEN
  MP_TAC(SPEC `y:int` HCT_NUM_OF_INT_ABS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `dedekind_valuation (ring_of_integers rational_field,rational_field) I
      (rat_prime p) (h10_sextic(real_of_int x / real_of_int y)) =
    &(index p m) - &(6 * index p n)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[HCT_VAL_RAT; INDEX_EXP; EXP_EQ_0; HCT_SEXTIC_FRAC;
     REAL_OF_NUM_POW; REAL_ABS_DIV; REAL_ABS_POW];
    ALL_TAC] THEN
  MATCH_MP_TAC HCT_ODD_POSITIVE THEN
  SUBGOAL_THEN `~(p divides m /\ p divides n)` MP_TAC THENL
   [ALL_TAC; REWRITE_TAC[INDEX_EQ_0] THEN CONV_TAC TAUT] THEN
  MP_TAC(SPEC_ALL HCT_SEXTIC_COPRIME) THEN
  ASM_REWRITE_TAC[num_divides; INT_DIVIDES_RABS] THEN
  DISCH_THEN(MP_TAC o SPEC `&p:int` o MATCH_MP (INTEGER_RULE
   `coprime(a:int,b)
    ==> !d. d divides a /\ d divides b ==> d divides &1`)) THEN
  REWRITE_TAC[GSYM num_divides; DIVIDES_ONE] THEN ASM_MESON_TAC[PRIME_1]);;

(* ------------------------------------------------------------------------- *)
(* The height bound for rational numbers: xi = x / y in lowest terms, and    *)
(* the height of xi is max(|x|,|y|).                                         *)
(* ------------------------------------------------------------------------- *)

let H10_CONTACT_HEIGHT = prove
 (`!C. h10_height_bound C
       ==> !xi (D:int).
              rational xi /\ ~(h10_sextic xi = &0) /\ ~(D = &0) /\
              (!p. h10_contact xi p ==> (&p:int) divides D)
              ==> &(rat_height xi) <= C * real_of_int(abs D)`,
  GEN_TAC THEN REWRITE_TAC[h10_height_bound] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `xi:real` RAT_HEIGHT_LOWEST_TERMS) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  ABBREV_TAC
   `m = num_of_int(abs((x pow 2 - y pow 2) * (x pow 2 - &9 * y pow 2) *
                       (x pow 2 - &25 * y pow 2)))` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:int`; `y:int`; `m:num`; `D:int`]) THEN
  MP_TAC(SPECL [`x:int`; `y:int`; `m:num`] H10_CONTACT_INDEX) THEN
  ASM_SMT_TAC[RAT_HEIGHT_COPRIME; HCT_SEXTIC_FRAC; REAL_ABS_ZERO; real_div;
    REAL_MUL_LZERO]);;

(* ------------------------------------------------------------------------- *)
(* Heights of differences. A rational x is p / q with |p|, |q| <= H(x), and  *)
(* the height of a fraction is at most the larger of the absolute values     *)
(* of its numerator and denominator.                                         *)
(* ------------------------------------------------------------------------- *)

let HCT_ABS_MUL_LE = prove
 (`!a b x y:int. abs a <= x /\ abs b <= y ==> abs(a * b) <= x * y`,
  ASM_SMT_TAC[INT_ABS_MUL; INT_LE_MUL2]);;

let H10_RAT_HEIGHT_SUB = prove
 (`!x y. rational x /\ rational y
         ==> rat_height(x - y) <= 2 * rat_height x * rat_height y`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_MUL] THEN
  MP_TAC(SPEC `y:real` RAT_HEIGHT_WORKS) THEN
  MP_TAC(SPEC `x:real` RAT_HEIGHT_WORKS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&(rat_height y):int`,`h2:int`) THEN
  SPEC_TAC(`&(rat_height x):int`,`h1:int`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h1:int`; `h2:int`; `p1:int`; `q1:int`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p2:int`; `q2:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x - y = real_of_int(p1 * q2 - p2 * q1) / real_of_int(q1 * q2)`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(q1:int = &0)`; `~(q2:int = &0)`;
      `x = real_of_int p1 / real_of_int q1`;
      `y = real_of_int p2 / real_of_int q2`] THEN
    REWRITE_TAC[int_eq; int_sub_th; int_mul_th; int_of_num_th] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  TRANS_TAC INT_LE_TRANS `max (abs(p1 * q2 - p2 * q1)) (abs(q1 * q2:int))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RAT_HEIGHT_LE THEN ASM_REWRITE_TAC[INT_ENTIRE];
    ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL t HCT_ABS_MUL_LE))
   [[`p1:int`; `q2:int`; `h1:int`; `h2:int`];
    [`p2:int`; `q1:int`; `h2:int`; `h1:int`];
    [`q1:int`; `q2:int`; `h1:int`; `h2:int`]] THEN
  ASM_REWRITE_TAC[INT_MAX_LE] THEN INT_ARITH_TAC);;

let H10_RAT_HEIGHT_SUB_INT = prove
 (`!x (n:int). rational x
               ==> &(rat_height(x - real_of_int n)) <=
                   (&1 + real_of_int(abs n)) * &(rat_height x)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_add_th; GSYM int_mul_th;
              GSYM int_le] THEN
  MP_TAC(SPEC `x:real` RAT_HEIGHT_WORKS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&(rat_height x):int`,`h:int`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `x - real_of_int n = real_of_int(p - n * q) / real_of_int q`
  SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(q:int = &0)`; `x = real_of_int p / real_of_int q`] THEN
    REWRITE_TAC[int_eq; int_sub_th; int_mul_th; int_of_num_th] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  TRANS_TAC INT_LE_TRANS `max (abs(p - n * q)) (abs(q:int))` THEN
  ASM_SIMP_TAC[RAT_HEIGHT_LE] THEN
  MATCH_MP_TAC(INT_ARITH
   `abs(p:int) <= h /\ abs q <= h /\ abs r <= k * h
    ==> max (abs(p - r)) (abs q) <= (&1 + k) * h`) THEN
  ASM_SMT_TAC[INT_ABS_MUL; INT_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* A lower bound: if x = a / b is nonzero and has valuation at least e at    *)
(* p, then p^e divides a, so that p^e <= |a| <= H(x).                        *)
(* ------------------------------------------------------------------------- *)

let H10_RAT_HEIGHT_VALUATION = prove
 (`!x p e. rational x /\ ~(x = &0) /\ prime p /\
           &e <= dedekind_valuation
                   (ring_of_integers rational_field,rational_field) I
                   (rat_prime p) x
           ==> p EXP e <= rat_height x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `x:real` RAT_HEIGHT_WORKS) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
  SPEC_TAC(`&(rat_height x):int`,`h:int`) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`h:int`; `a:int`; `b:int`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a:int = &0)` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `x:real`; `num_of_int(abs(a:int))`;
                `num_of_int(abs(b:int))`] HCT_VAL_RAT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[HCT_NUM_OF_INT_ABS; REAL_ABS_DIV];
    DISCH_THEN SUBST_ALL_TAC] THEN
  TRANS_TAC INT_LE_TRANS `abs(a:int)` THEN
  ASM_SMT_TAC[DIVIDES_LE; PRIMEPOW_DIVIDES_INDEX;
    INT_OF_NUM_LE]);;
