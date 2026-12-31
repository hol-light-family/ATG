(* ========================================================================= *)
(* The integral of a product of two sawtooth functions: for positive         *)
(* integers a and b, the integral over [0,1] of {a t} {b t} is               *)
(* 1/4 + gcd(a,b)^2 / (12 a b), where {x} is the fractional part of x.       *)
(*                                                                           *)
(*   FRAC_PRODUCT_INTEGRAL                                                   *)
(*     |- !a b. 1 <= a /\ 1 <= b                                             *)
(*              ==> ((\t. frac(&a * t) * frac(&b * t)) has_real_integral     *)
(*                   (&1 / &4 + &(gcd(a,b)) pow 2 / (&12 * &a * &b)))        *)
(*                  (real_interval[&0,&1])                                   *)
(*                                                                           *)
(* In the statement:                                                         *)
(*                                                                           *)
(* - a and b are natural numbers, & embeds them in the real numbers, and     *)
(*   gcd(a,b) is their greatest common divisor.                              *)
(* - frac x = x - floor x is the fractional part of the real number x        *)
(*   (Library/floor.ml of HOL Light), so that 0 <= frac x < 1; the function  *)
(*   t |-> frac(&a * t) is the sawtooth function with a teeth on [0,1].      *)
(* - (f has_real_integral i) (real_interval[&0,&1]) says that f is           *)
(*   integrable over the closed interval [0,1] and that its integral is i    *)
(*   (the gauge integral of Multivariate/realanalysis.ml of HOL Light; the   *)
(*   function here is bounded and piecewise a polynomial). So the theorem    *)
(*   gives the integrability together with the value.                        *)
(* - Both hypotheses are needed: for a = 0 the integrand is 0, and the right *)
(*   side is 1/4 (in HOL Light x / &0 = &0).                                 *)
(*                                                                           *)
(* The integral of {a t} over [0,1] is 1/2, so that the theorem is the       *)
(* classical formula                                                         *)
(*   the integral over [0,1] of ({a t} - 1/2) ({b t} - 1/2)                  *)
(*     = gcd(a,b)^2 / (12 a b)                                               *)
(* in another form (that form is not stated here). It is the integral on     *)
(* which the formula of Franel for the Farey fractions rests: there the      *)
(* square of a linear combination of the functions {k t}, k <= n, is         *)
(* integrated over [0,1] term by term (Extras/franel_landau.ml). See         *)
(* J. Franel, Les suites de Farey et le probleme des nombres premiers, and   *)
(* E. Landau, Bemerkungen zu der vorstehenden Abhandlung von Herrn Franel,   *)
(* Goettinger Nachrichten (1924), and H. M. Edwards, Riemann's zeta function *)
(* (1974), chapter 12.                                                       *)
(*                                                                           *)
(* The route is elementary (no Fourier series). Let g = gcd(a,b), a = g c    *)
(* and b = g d, so that c and d are coprime.                                 *)
(* (a) Cells. If for each i < n the function s |-> f((i + s) / n) has the    *)
(*     integral c(i) over [0,1], then f has the integral                     *)
(*     (c(0) + ... + c(n - 1)) / n over [0,1] (SAWTOOTH_INTEGRAL_CELLS): the *)
(*     cell [i / n, (i + 1) / n] is carried to [0,1] by t = (i + s) / n, and *)
(*     the integrals over adjacent intervals add up (induction on the number *)
(*     of the cells).                                                        *)
(* (b) The period. If f has period 1 and n >= 1, then the integral over      *)
(*     [0,1] of f(n t) is that of f (SAWTOOTH_INTEGRAL_DILATION): this is    *)
(*     (a) with n equal cells. The function u |-> {c u} {d u} has period 1,  *)
(*     and {a t} {b t} is its value at u = g t. So the theorem follows from  *)
(*     its case for c and d, where the value is                              *)
(*     1/4 + 1 / (12 c d) = 1/4 + g^2 / (12 a b).                            *)
(* (c) One cell, for a, b >= 1. At t = (i + s) / (a b) the two arguments     *)
(*     are a t = (i + s) / b and b t = (i + s) / a, and for 0 <= s < 1       *)
(*       {(i + s) / n} = ((i mod n) + s) / n                                 *)
(*     (SAWTOOTH_FRAC_CELL). So on the cell i the integrand is               *)
(*     (p + s) (q + s) / (a b) with p = i mod b and q = i mod a, except      *)
(*     perhaps at the two ends, which do not matter for the integral; and    *)
(*     the integral of (p + s) (q + s) over [0,1] is p q + (p + q) / 2 + 1/3 *)
(*     by the fundamental theorem of calculus (SAWTOOTH_QUADRATIC_INTEGRAL,  *)
(*     SAWTOOTH_CELL_INTEGRAL).                                              *)
(* (d) The residues, for coprime a and b. By the Chinese remainder theorem   *)
(*     the pairs (i mod a, i mod b), i < a b, are the pairs (r,s) with       *)
(*     r < a and s < b, each of them once; so the sum over i < a b of        *)
(*     F(i mod a, i mod b) is the double sum of F(r,s), for every F          *)
(*     (SAWTOOTH_RESIDUE_SUM). With 0 + 1 + ... + (n - 1) = n (n - 1) / 2    *)
(*     (SAWTOOTH_SUM_NUMBERS) the double sum of r s + (r + s) / 2 + 1/3 is   *)
(*       a (a - 1) b (b - 1) / 4 + a b (a - 1) / 4 + a b (b - 1) / 4         *)
(*         + a b / 3 = (a b)^2 / 4 + a b / 12,                               *)
(*     and by (a) and (c) the integral is this divided by (a b)^2, which is  *)
(*     1/4 + 1 / (12 a b) (FRAC_PRODUCT_INTEGRAL_COPRIME).                   *)
(*                                                                           *)
(* Lemmas:                                                                   *)
(*   SAWTOOTH_INTEGRAL_CELLS        the integral over [0,1] from the         *)
(*                                  integrals over n cells of length 1/n     *)
(*   SAWTOOTH_INTEGRAL_DILATION     the integral over [0,1] of f(n t), for f *)
(*                                  of period 1                              *)
(*   SAWTOOTH_FRAC_CELL             {(i + s) / n} = ((i mod n) + s) / n for  *)
(*                                  0 <= s < 1                               *)
(*   SAWTOOTH_QUADRATIC_INTEGRAL    the integral of (p + s) (q + s) over     *)
(*                                  [0,1]                                    *)
(*   SAWTOOTH_CELL_INTEGRAL         the integral of {a t} {b t} over one     *)
(*                                  cell of length 1 / (a b), carried to     *)
(*                                  [0,1]                                    *)
(*   SAWTOOTH_SUM_NUMBERS           0 + 1 + ... + (n - 1) = n (n - 1) / 2    *)
(*   SAWTOOTH_RESIDUE_SUM           the Chinese remainder theorem as a sum   *)
(*   FRAC_PRODUCT_INTEGRAL_COPRIME  the theorem for coprime a and b          *)
(*                                                                           *)
(* Needs Library/floor.ml (FRAC_UNIQUE, REAL_FRAC_ADD, FRAC_NUM, FLOOR_FRAC, *)
(* INTEGER_CLOSED), Library/prime.ml (GCD_COPRIME_EXISTS),                   *)
(* Library/pocklington.ml (CHINESE_REMAINDER_UNIQUE) and                     *)
(* Multivariate/realanalysis.ml (HAS_REAL_INTEGRAL_AFFINITY,                 *)
(* HAS_REAL_INTEGRAL_COMBINE, HAS_REAL_INTEGRAL_SPIKE_INTERIOR,              *)
(* HAS_REAL_INTEGRAL_RMUL, HAS_REAL_INTEGRAL_REFL,                           *)
(* REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS, IMAGE_AFFINITY_REAL_INTERVAL,       *)
(* REAL_DIFF_TAC; and of Multivariate/misc.ml, which it reads,               *)
(* IN_REAL_INTERVAL and REAL_INTERVAL_EQ_EMPTY) of HOL Light, and no file of *)
(* the repository. Priority: real.                                           *)
(* ========================================================================= *)

(* This file reads no file of the repository. A file that needs it beside    *)
(* files of the repository names those first: they read the proof of the     *)
(* Riemann hypothesis and with it Multivariate/make_complex.ml of HOL Light, *)
(* which must be read before the files that need parts of it.                *)

type_invention_error := false;;
needs "Library/floor.ml";;
type_invention_error := false;;
needs "Library/prime.ml";;
type_invention_error := false;;
needs "Library/pocklington.ml";;
type_invention_error := false;;
needs "Multivariate/realanalysis.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The integral over [0,1] from the integrals over the n cells               *)
(* [i/n, (i + 1)/n]: each cell is carried to [0,1] by t = (i + s)/n, and the *)
(* integrals over adjacent intervals add up (induction on the number of the  *)
(* cells).                                                                   *)
(* ------------------------------------------------------------------------- *)

let SAWTOOTH_INTEGRAL_CELLS = prove
 (`!f c n.
        1 <= n /\
        (!i. i < n
             ==> ((\s. f((&i + s) / &n)) has_real_integral c i)
                 (real_interval[&0,&1]))
        ==> (f has_real_integral sum {i | i < n} c / &n)
            (real_interval[&0,&1])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&n = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m <= n
        ==> (f has_real_integral sum {i | i < m} c / &n)
            (real_interval[&0,&m / &n])`
  MP_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    ASM_SIMP_TAC[LE_REFL; REAL_DIV_REFL]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[SUM_CLAUSES_NUMSEG_LT; real_div; REAL_MUL_LZERO;
                HAS_REAL_INTEGRAL_REFL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG_LT; REAL_ARITH
   `(x + y) / n = x / n + inv n * y`] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_COMBINE THEN EXISTS_TAC `&m / &n` THEN
  ASM_SIMP_TAC[ARITH_RULE `SUC m <= n ==> m <= n`; REAL_LE_DIV; REAL_POS;
               REAL_LE_DIV2_EQ; REAL_OF_NUM_LT; LE_1; REAL_OF_NUM_LE;
               ARITH_RULE `m <= SUC m`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  ASM_REWRITE_TAC[GSYM LE_SUC_LT] THEN
  DISCH_THEN(MP_TAC o SPECL [`&n`; `-- &m`] o MATCH_MP
   (REWRITE_RULE[IMP_CONJ] HAS_REAL_INTEGRAL_AFFINITY)) THEN
  ASM_REWRITE_TAC[REAL_ABS_NUM; IMAGE_AFFINITY_REAL_INTERVAL; REAL_ARITH
   `inv n * (x - -- m) = inv n * x + inv n * m`] THEN
  REWRITE_TAC[REAL_INTERVAL_EQ_EMPTY; REAL_LE_INV_EQ; REAL_POS;
              REAL_OF_NUM_LT; ARITH] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUC; REAL_FIELD
   `~(n = &0) ==> (m + n * x + -- m) / n = x`] THEN
  REWRITE_TAC[ETA_AX; REAL_ARITH
   `inv n * &0 + inv n * m = m / n /\
    inv n * &1 + inv n * m = (m + &1) / n`]);;

(* ------------------------------------------------------------------------- *)
(* A function f of period 1: the integral over [0,1] of f(n t) is that of    *)
(* f. The n cells of the lemma above all give the integral of f.             *)
(* ------------------------------------------------------------------------- *)

let SAWTOOTH_INTEGRAL_DILATION = prove
 (`!f i n.
        1 <= n /\ (!x. f(x + &1) = f x) /\
        (f has_real_integral i) (real_interval[&0,&1])
        ==> ((\t. f(&n * t)) has_real_integral i) (real_interval[&0,&1])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&n = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; LE_1]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real. (f:real->real)(&n * t)`; `\j:num. i:real`; `n:num`]
        SAWTOOTH_INTEGRAL_CELLS) THEN
  ASM_SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT; REAL_FIELD
   `~(n = &0) ==> (n * i) / n = i /\ n * (j + s) / n = s + j`] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j x. (f:real->real)(x + &j) = f x`
   (fun th -> ASM_REWRITE_TAC[th; ETA_AX]) THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[REAL_ADD_RID; GSYM REAL_OF_NUM_SUC; REAL_ADD_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The fractional part on a cell: {(i + s)/n} = ((i mod n) + s)/n for        *)
(* 0 <= s < 1, as (i + s)/n = (i div n) + ((i mod n) + s)/n.                 *)
(* ------------------------------------------------------------------------- *)

let SAWTOOTH_FRAC_CELL = prove
 (`!n i s. 1 <= n /\ &0 <= s /\ s < &1
           ==> frac((&i + s) / &n) = (&(i MOD n) + s) / &n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM FRAC_UNIQUE] THEN
  MP_TAC(SPECL [`i:num`; `n:num`] DIVISION) THEN ASM_SIMP_TAC[LE_1] THEN
  ABBREV_TAC `q = i DIV n` THEN ABBREV_TAC `r = i MOD n` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `(&(q * n + r) + s) / &n - (&r + s) / &n = &q`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
    SUBGOAL_THEN `~(&n = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_OF_NUM_EQ; LE_1]; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; REAL_LE_DIV; REAL_LE_ADD; REAL_POS;
               REAL_LT_LDIV_EQ; REAL_OF_NUM_LT; LE_1; REAL_MUL_LID] THEN
  MATCH_MP_TAC(REAL_ARITH `r + &1 <= n /\ s < &1 ==> r + s < n`) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The integral over [0,1] of (p + s) (q + s), by the fundamental theorem    *)
(* of calculus with the primitive s^3 / 3 + (p + q) s^2 / 2 + p q s.         *)
(* ------------------------------------------------------------------------- *)

let SAWTOOTH_QUADRATIC_INTEGRAL = prove
 (`!p q. ((\s. (p + s) * (q + s)) has_real_integral
          (p * q + (p + q) / &2 + &1 / &3)) (real_interval[&0,&1])`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\s. s pow 3 / &3 + (p + q) * s pow 2 / &2 + p * q * s`;
    `\s. (p + s) * (q + s)`; `&0`; `&1`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[REAL_POS] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* One cell of length 1/(a b), carried to [0,1]: for 0 < s < 1 the two       *)
(* fractional parts are ((i mod b) + s)/b and ((i mod a) + s)/a. The two     *)
(* ends of the cell do not matter for the integral.                          *)
(* ------------------------------------------------------------------------- *)

let SAWTOOTH_CELL_INTEGRAL = prove
 (`!a b i.
        1 <= a /\ 1 <= b
        ==> ((\s. frac(&a * (&i + s) / &(a * b)) *
                  frac(&b * (&i + s) / &(a * b))) has_real_integral
             (&(i MOD b) * &(i MOD a) + (&(i MOD b) + &(i MOD a)) / &2 +
              &1 / &3) / (&a * &b))
            (real_interval[&0,&1])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&a = &0) /\ ~(&b = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; LE_1]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE_INTERIOR THEN
  EXISTS_TAC `\s. ((&(i MOD b) + s) * (&(i MOD a) + s)) * inv(&a * &b)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `&a * (&i + s) / &(a * b) = (&i + s) / &b /\
      &b * (&i + s) / &(a * b) = (&i + s) / &a`
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
      MAP_EVERY UNDISCH_TAC [`~(&a = &0)`; `~(&b = &0)`] THEN
      CONV_TAC REAL_FIELD;
      ASM_SIMP_TAC[SAWTOOTH_FRAC_CELL; REAL_LT_IMP_LE] THEN
      REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC];
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_RMUL THEN
    REWRITE_TAC[GSYM real_div; SAWTOOTH_QUADRATIC_INTEGRAL]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the numbers below n: 0 + 1 + ... + (n - 1) = n (n - 1) / 2.    *)
(* ------------------------------------------------------------------------- *)

let SAWTOOTH_SUM_NUMBERS = prove
 (`!n. sum {i | i < n} (\i. &i) = &n * (&n - &1) / &2`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[SUM_CLAUSES_NUMSEG_LT; GSYM REAL_OF_NUM_SUC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Chinese remainder theorem as a sum: for coprime a and b the pairs     *)
(* (i mod a, i mod b), i < a b, are the pairs (r,s) with r < a and s < b,    *)
(* each of them once. (For a = 0 or b = 0 both sides are empty sums.)        *)
(* ------------------------------------------------------------------------- *)

let SAWTOOTH_RESIDUE_SUM = prove
 (`!(f:num->num->real) a b.
        coprime(a,b)
        ==> sum {i | i < a * b} (\i. f (i MOD a) (i MOD b)) =
            sum {r | r < a} (\r. sum {s | s < b} (f r))`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `a = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; SUM_CLAUSES_NUMSEG_LT]; ALL_TAC] THEN
  ASM_CASES_TAC `b = 0` THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; SUM_CLAUSES_NUMSEG_LT; SUM_0]; ALL_TAC] THEN
  SIMP_TAC[SUM_SUM_PRODUCT; FINITE_NUMSEG_LT] THEN
  MATCH_MP_TAC SUM_EQ_GENERAL THEN EXISTS_TAC `\i. i MOD a,i MOD b` THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; PAIR_EQ; MOD_LT_EQ] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`; `m:num`; `n:num`]
    CHINESE_REMAINDER_UNIQUE) THEN
  ASM_SIMP_TAC[CONG; MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* The theorem for coprime a and b: the a b cells of length 1/(a b), and     *)
(* the sum over the residues, which is (a b)^2 / 4 + a b / 12.               *)
(* ------------------------------------------------------------------------- *)

let FRAC_PRODUCT_INTEGRAL_COPRIME = prove
 (`!a b. coprime(a,b) /\ 1 <= a /\ 1 <= b
         ==> ((\t. frac(&a * t) * frac(&b * t)) has_real_integral
              (&1 / &4 + &1 / (&12 * &a * &b))) (real_interval[&0,&1])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&a = &0) /\ ~(&b = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_OF_NUM_EQ; LE_1]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. frac(&a * t) * frac(&b * t)`;
    `\i. (&(i MOD b) * &(i MOD a) + (&(i MOD b) + &(i MOD a)) / &2 +
          &1 / &3) / (&a * &b)`;
    `a * b:num`] SAWTOOTH_INTEGRAL_CELLS) THEN
  ASM_SIMP_TAC[SAWTOOTH_CELL_INTEGRAL; LE_1; MULT_EQ_0] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`\r s. (&s * &r + (&s + &r) / &2 + &1 / &3) / (&a * &b)`;
    `a:num`; `b:num`] SAWTOOTH_RESIDUE_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[real_div; SUM_LMUL; SUM_RMUL; SUM_ADD; SUM_CONST; FINITE_NUMSEG_LT;
           CARD_NUMSEG_LT; REWRITE_RULE[ETA_AX] SAWTOOTH_SUM_NUMBERS] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
  MAP_EVERY UNDISCH_TAC [`~(&a = &0)`; `~(&b = &0)`] THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The theorem: a = g c and b = g d with g = gcd(a,b) and c, d coprime, and  *)
(* {a t} {b t} is the function {c u} {d u}, of period 1, at u = g t.         *)
(* ------------------------------------------------------------------------- *)

let FRAC_PRODUCT_INTEGRAL = prove
 (`!a b. 1 <= a /\ 1 <= b
         ==> ((\t. frac(&a * t) * frac(&b * t)) has_real_integral
              (&1 / &4 + &(gcd(a,b)) pow 2 / (&12 * &a * &b)))
             (real_interval[&0,&1])`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`a:num`; `b:num`] GCD_COPRIME_EXISTS) THEN
  SPEC_TAC(`gcd(a:num,b)`,`g:num`) THEN GEN_TAC THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:num`; `d:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC
   (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; MULT_EQ_0; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\u. frac(&c * u) * frac(&d * u)`; `&1 / &4 + &1 / (&12 * &c * &d)`;
    `g:num`] SAWTOOTH_INTEGRAL_DILATION) THEN
  ASM_SIMP_TAC[FRAC_PRODUCT_INTEGRAL_COPRIME; LE_1] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_MUL_RID; REAL_FRAC_ADD; FRAC_NUM;
              REAL_ADD_RID; FLOOR_FRAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(&c = &0) /\ ~(&d = &0) /\ ~(&g = &0)` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; CONV_TAC REAL_FIELD]);;

prioritize_real();;
prioritize_num();;
