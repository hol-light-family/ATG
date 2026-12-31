(* ========================================================================= *)
(* Powerful values of polynomials, from the abc conjecture: a polynomial     *)
(* with integer coefficients, of degree at least 3 and without multiple      *)
(* root, takes only finitely many powerful values at the integers; and the   *)
(* conjecture of Schinzel and Tijdeman for the polynomials all of whose      *)
(* roots are simple.                                                         *)
(*                                                                           *)
(*   ABC_APP_POWERFUL_VALUES                                                 *)
(*     |- !a d. 3 <= d /\ (!i. integer(a i)) /\ ~(a d = &0) /\               *)
(*              ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\         *)
(*                    vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) =        *)
(*                    Cx(&0))                                                *)
(*              ==> FINITE                                                   *)
(*                  {x | ?m. &m = abs(sum(0..d)                              *)
(*                                     (\i. a i * real_of_int x pow i)) /\   *)
(*                           ~(m = 0) /\                                     *)
(*                           (!p. prime p /\ p divides m                     *)
(*                                ==> p EXP 2 divides m)}                    *)
(*                                                                           *)
(*   ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE                                        *)
(*     |- !a d. 3 <= d /\ (!i. integer(a i)) /\ ~(a d = &0) /\               *)
(*              ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\         *)
(*                    vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) =        *)
(*                    Cx(&0))                                                *)
(*              ==> FINITE                                                   *)
(*                  {x | ?y z. ~(y = &0) /\ ~(z = &0) /\                     *)
(*                             real_of_int(y pow 2 * z pow 3) =              *)
(*                             sum(0..d) (\i. a i * real_of_int x pow i)}    *)
(*                                                                           *)
(* In the usual notation: let f(x) = a_0 + a_1 x + ... + a_d x^d be a        *)
(* polynomial with integer coefficients, of degree d >= 3 (a_d is not 0),    *)
(* and without multiple root: no complex number z has f(z) = 0 and           *)
(* f'(z) = 0, where f'(z) = a_1 + 2 a_2 z + ... + d a_d z^(d - 1). A         *)
(* natural number m is powerful when p^2 divides m for every prime p that    *)
(* divides m; the predicate is written inline, as in Extras/abc_app_erdos.ml *)
(* (so 1 is powerful). The first theorem: there are only finitely many       *)
(* integers x for which the natural number abs(f(x)) is powerful and not 0.  *)
(* The second theorem: there are only finitely many integers x for which     *)
(*                                                                           *)
(*   y^2 z^3 = f(x)                                                          *)
(*                                                                           *)
(* has a solution in integers y and z that are both different from 0. (The   *)
(* variables x, y, z are of the type int. For a given x the equation has     *)
(* only finitely many such solutions y, z, as abs(y) and abs(z) are at most  *)
(* abs(f(x)); so the theorem says as much as: the equation has only finitely *)
(* many solutions x, y, z with y z different from 0.)                        *)
(*                                                                           *)
(* The conjecture of Schinzel and Tijdeman: if a polynomial P with rational  *)
(* coefficients has at least three simple zeros, then y^2 z^3 = P(x) has     *)
(* only finitely many solutions in integers x, y, z with y z different from  *)
(* 0. The second theorem is this conjecture for the polynomials with integer *)
(* coefficients all of whose roots are simple (three of them at least). It   *)
(* is not the full conjecture, in which the polynomial may have multiple     *)
(* roots beside its three simple ones: that form is not proved here.         *)
(*                                                                           *)
(* Both theorems are consequences of the abc conjecture, which is a theorem  *)
(* of this repository; they are stated without hypothesis. The abc           *)
(* conjecture is used through ABC_APP_LANGEVIN and nowhere else. The         *)
(* theorems give no bound for the integers x: the constant of                *)
(* ABC_APP_LANGEVIN is ineffective.                                          *)
(*                                                                           *)
(* Remarks. The degree 3 cannot be lowered: x^2 + 1 = 125 w^2 has infinitely *)
(* many solutions in integers (x = 682, w = 61 is one, and the equation is   *)
(* of Pell's kind), and 125 w^2 = w^2 5^3 is powerful. An example in degree  *)
(* 3: x^3 + 1 is powerful at x = 2 and at x = 23, where it is 3^2 and        *)
(* 12168 = 2^3 3^2 13^2. Every powerful number is of the form y^2 z^3 with   *)
(* y, z >= 1, and the sign of f(x) can be put into z, so that the two sets   *)
(* are in fact the same; this is not proved here, where only the inclusion   *)
(* of the second set in the first is needed. HOL Light has the theorem of    *)
(* Schinzel and Tijdeman of the same paper, on the equation y^m = P(x), in   *)
(* Baker/schinzel_general.ml; it does not need the abc conjecture and is     *)
(* not used here.                                                            *)
(*                                                                           *)
(* The route. Write rad(m) for the radical of m, the product of the primes   *)
(* that divide m (abc_radical).                                              *)
(* - The natural numbers. Let n >= 1 and let m = abs(f(n)) be powerful and   *)
(*   not 0. The bound of Langevin for the radical of the values of a         *)
(*   polynomial without multiple root (ABC_APP_LANGEVIN of                   *)
(*   Extras/abc_app_restored_belyi.ml, the consequence of the abc            *)
(*   conjecture; here with e = 1/4) gives a constant c > 0 that depends on   *)
(*   f only, with c n^(d - 5/4) <= rad(m). A powerful number has             *)
(*   rad(m)^2 <= m (ABC_APP_RADICAL_POWERFUL of Extras/abc_app_restored.ml), *)
(*   and m <= A n^d with A the sum of the abs(a_i)                           *)
(*   (ABC_APP_LANGEVIN_FORM_UPPER of ABC/abc_app_langevin.ml). Together      *)
(*     c^4 n^(4 d - 5) <= rad(m)^4 <= m^2 <= A^2 n^(2 d),                    *)
(*   and as 4 d - 5 >= 2 d + 1 this gives n <= A^2 / c^4                     *)
(*   (ABC_APP_POWERFUL_REAL, ABC_APP_POWERFUL_BOUND).                        *)
(* - The negative integers. The polynomial f(-x) has the coefficients        *)
(*   (-1)^i a_i, which are integers, and the degree d; its value at z is     *)
(*   f(-z) and the value of its derivative is -f'(-z)                        *)
(*   (ABC_APP_POWERFUL_REFLECT), so it has no multiple root, and the first   *)
(*   step holds for it as well. Hence every integer x of the first set has   *)
(*   abs(x) <= N for some N, and such a set of integers is finite            *)
(*   (FINITE_INT_SEG).                                                       *)
(* - The equation. For y and z different from 0 the number                   *)
(*   m = abs(y)^2 abs(z)^3 is not 0 and powerful: a prime that divides it    *)
(*   divides y or z, and then its square divides y^2 or z^3                  *)
(*   (ABC_APP_SCHINZEL_POWERFUL). If y^2 z^3 = f(x) then m = abs(f(x)), so   *)
(*   the set of the second theorem is a subset of the set of the first.      *)
(*                                                                           *)
(* Sources. A. Schinzel and R. Tijdeman, On the equation y^m = P(x), Acta    *)
(* Arith. 31 (1976), where the conjecture is stated; P. G. Walsh (1999)      *)
(* derived it from the abc conjecture. For the bound of Langevin see the     *)
(* sources at the head of ABC/abc_app_langevin.ml.                           *)
(*                                                                           *)
(* Lemmas (the first, the second and the fourth do not use the abc           *)
(* conjecture):                                                              *)
(*   ABC_APP_POWERFUL_REAL      from c H^(d - 5/4) <= R and R^2 <= A H^d to  *)
(*                              H <= A^2 / c^4, for H >= 1 and d >= 3        *)
(*   ABC_APP_POWERFUL_REFLECT   the values of the polynomial f(-x) and of    *)
(*                              its derivative                               *)
(*   ABC_APP_POWERFUL_BOUND     the natural numbers n for which abs(f(n)) is *)
(*                              powerful and not 0 are bounded               *)
(*   ABC_APP_SCHINZEL_POWERFUL  the square of a prime that divides y^2 z^3   *)
(*                              divides it                                   *)
(*                                                                           *)
(* Needs: Extras/abc_app_restored_belyi.ml (ABC_APP_LANGEVIN),               *)
(* Extras/abc_app_restored.ml (ABC_APP_RADICAL_POWERFUL) and                 *)
(* ABC/abc_app_langevin.ml (ABC_APP_LANGEVIN_FORM_UPPER,                     *)
(* ABC_APP_LANGEVIN_NUM_ABS). Of HOL Light: Multivariate/transcendentals.ml  *)
(* (rpow, RPOW_POW, RPOW_RPOW, RPOW_MONO_LE, RPOW_POS_LT), Library/prime.ml  *)
(* (PRIME_DIVPROD, PRIME_DIVEXP) and Library/floor.ml (INTEGER_CLOSED), with *)
(* the files below them (the complex numbers and vsum: COMPLEX_POW_NEG,      *)
(* COMPLEX_NEG_EQ_0, VSUM_EQ_NUMSEG, VSUM_NEG), and of the core the integers *)
(* (INT_IMAGE, INT_BOUNDS_LE, FINITE_INT_SEG, num_of_int) and                *)
(* REAL_ARCH_SIMPLE, REAL_POW_LE2, REAL_POW_NEG, NUMBER_RULE. The load of    *)
(* the three files of this repository reads all of these files of HOL Light. *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_app_langevin.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored.ml";;
type_invention_error := false;;
needs "Extras/abc_app_restored_belyi.ml";;
type_invention_error := false;;
needs "Library/floor.ml";;
needs "Library/prime.ml";;
needs "Multivariate/transcendentals.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The step of real algebra: if c H^(d - 5/4) <= R and R^2 <= A H^d, where   *)
(* c > 0, H >= 1 and d >= 3, then H <= A^2 / c^4. The fourth power of the    *)
(* first inequality is c^4 H^(4 d - 5) <= R^4, the square of the second is   *)
(* R^4 <= A^2 H^(2 d), and H^(2 d + 1) <= H^(4 d - 5).                       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POWERFUL_REAL = prove
 (`!c A H R d.
        &0 < c /\ &1 <= H /\ 3 <= d /\
        c * H rpow (&d - &1 - &1 / &4) <= R /\ R pow 2 <= A * H pow d
        ==> H <= A pow 2 / c pow 4`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < H` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT] THEN
  MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `(H pow d) pow 2` THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN
  TRANS_TAC REAL_LE_TRANS `(c * H rpow (&d - &1 - &1 / &4)) pow 4` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; REAL_ARITH `(h * c) * p = c * h * p`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[REAL_POW_POW; GSYM(CONJUNCT2 real_pow)] THEN
    ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE] THEN
    ASM_SMT_TAC[RPOW_MONO_LE; REAL_OF_NUM_SUC; REAL_OF_NUM_MUL;
                REAL_OF_NUM_LE];
    TRANS_TAC REAL_LE_TRANS `(R pow 2) pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; RPOW_POS_LT];
      REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2]]]);;

(* ------------------------------------------------------------------------- *)
(* The polynomial f(-x), with the coefficients (-1)^i a_i: its value at a    *)
(* real number x is f(-x), its value at a complex number z is f(-z), and the *)
(* value of its derivative at z is -f'(-z).                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POWERFUL_REFLECT = prove
 (`!(a:num->real) d.
        (!x. sum(0..d) (\i. (-- &1 pow i * a i) * x pow i) =
             sum(0..d) (\i. a i * --x pow i)) /\
        (!z. vsum(0..d) (\i. Cx(-- &1 pow i * a i) * z pow i) =
             vsum(0..d) (\i. Cx(a i) * --z pow i)) /\
        (!z. vsum(1..d) (\i. Cx(&i * -- &1 pow i * a i) * z pow (i - 1)) =
             --vsum(1..d) (\i. Cx(&i * a i) * --z pow (i - 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VSUM_NEG] THEN REPEAT CONJ_TAC THEN
  GEN_TAC THEN
  (MATCH_MP_TAC SUM_EQ_NUMSEG ORELSE MATCH_MP_TAC VSUM_EQ_NUMSEG) THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  TRY(FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP
       (ARITH_RULE `1 <= i ==> i = SUC(i - 1)`))) THEN
  REWRITE_TAC[SUC_SUB1; EVEN; REAL_POW_NEG; COMPLEX_POW_NEG; REAL_POW_ONE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[CX_MUL; CX_NEG] THEN
  (CONV_TAC REAL_RING ORELSE CONV_TAC COMPLEX_RING));;

(* ------------------------------------------------------------------------- *)
(* The natural numbers n for which abs(f(n)) is powerful and not 0 are       *)
(* bounded: by ABC_APP_LANGEVIN with e = 1/4 the radical of m = abs(f(n)) is *)
(* at least c n^(d - 5/4), its square is at most m, and m is at most         *)
(* n^d times the sum of the abs(a_i).                                        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POWERFUL_BOUND = prove
 (`!(a:num->real) d.
        3 <= d /\ (!i. integer(a i)) /\ ~(a d = &0) /\
        ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
        ==> ?N. !n m. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\
                      ~(m = 0) /\
                      (!p. prime p /\ p divides m ==> p EXP 2 divides m)
                      ==> n <= N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`; `&1 / &4`] ABC_APP_LANGEVIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPEC `sum(0..d) (\i. abs(a i)) pow 2 / c pow 4` REAL_ARCH_SIMPLE) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `m:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL [ASM_REWRITE_TAC[LE_0]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  TRANS_TAC REAL_LE_TRANS `sum(0..d) (\i. abs(a i)) pow 2 / c pow 4` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ABC_APP_POWERFUL_REAL THEN
  MAP_EVERY EXISTS_TAC [`&(abc_radical m)`; `d:num`] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_LE; LE_1] THEN
  TRANS_TAC REAL_LE_TRANS `&m` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC ABC_APP_RADICAL_POWERFUL THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:num->real`; `d:num`; `&n`; `&1`]
      ABC_APP_LANGEVIN_FORM_UPPER) THEN
    REWRITE_TAC[REAL_POW_ONE; REAL_MUL_RID; REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> max x (&1) = x`; REAL_OF_NUM_LE;
                 LE_1]]);;

(* ------------------------------------------------------------------------- *)
(* Powerful values: a polynomial with integer coefficients, of degree at     *)
(* least 3 and without multiple root, has a powerful value abs(f(x)) other   *)
(* than 0 at only finitely many integers x. The bound of the last lemma for  *)
(* f gives x <= N1 for the x >= 0 of the set, and the bound for f(-x) gives  *)
(* -x <= N2 for the others.                                                  *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POWERFUL_VALUES = prove
 (`!a d. 3 <= d /\ (!i. integer(a i)) /\ ~(a d = &0) /\
         ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
               vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
         ==> FINITE {x:int | ?m. &m = abs(sum(0..d)
                                       (\i. a i * real_of_int x pow i)) /\
                                 ~(m = 0) /\
                                 !p. prime p /\ p divides m
                                     ==> p EXP 2 divides m}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`] ABC_APP_POWERFUL_BOUND) THEN
  MP_TAC(SPECL [`\i. -- &1 pow i * (a:num->real) i`; `d:num`]
    ABC_APP_POWERFUL_BOUND) THEN
  ASM_REWRITE_TAC[ABC_APP_POWERFUL_REFLECT; COMPLEX_NEG_EQ_0] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGER_CLOSED; REAL_ENTIRE; REAL_POW_EQ_0] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{x:int | -- &(N1 + N2) <= x /\ x <= &(N1 + N2)}` THEN
  REWRITE_TAC[FINITE_INT_SEG; SUBSET; IN_ELIM_THM; INT_BOUNDS_LE] THEN
  X_GEN_TAC `x:int` THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
    (SPEC `x:int` INT_IMAGE) THEN
  REWRITE_TAC[int_neg_th; int_of_num_th; INT_ABS_NEG; INT_ABS_NUM;
              INT_OF_NUM_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (ANTE_RES_THEN MP_TAC)) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The numbers y^2 z^3 are powerful: the square of a prime that divides      *)
(* y^2 z^3 divides it, as the prime divides y or z.                          *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SCHINZEL_POWERFUL = prove
 (`!y z p. prime p /\ p divides y EXP 2 * z EXP 3
           ==> p EXP 2 divides y EXP 2 * z EXP 3`,
  MESON_TAC[PRIME_DIVPROD; PRIME_DIVEXP; NUMBER_RULE
   `(p divides y ==> p EXP 2 divides y EXP 2 * z EXP 3) /\
    (p divides z ==> p EXP 2 divides y EXP 2 * z EXP 3)`]);;

(* ------------------------------------------------------------------------- *)
(* The conjecture of Schinzel and Tijdeman for the polynomials all of whose  *)
(* roots are simple: if f has integer coefficients, degree at least 3 and no *)
(* multiple root, then y^2 z^3 = f(x) has a solution in integers y, z        *)
(* different from 0 for only finitely many integers x. For such y and z the  *)
(* natural number abs(y)^2 abs(z)^3 is abs(f(x)), not 0 and powerful.        *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE = prove
 (`!a d. 3 <= d /\ (!i. integer(a i)) /\ ~(a d = &0) /\
         ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
               vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))
         ==> FINITE {x:int | ?y z:int.
                               ~(y = &0) /\ ~(z = &0) /\
                               real_of_int(y pow 2 * z pow 3) =
                               sum(0..d) (\i. a i * real_of_int x pow i)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABC_APP_POWERFUL_VALUES) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:int` THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int` (X_CHOOSE_THEN `z:int`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `num_of_int(abs y) EXP 2 * num_of_int(abs z) EXP 3` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[ABC_APP_SCHINZEL_POWERFUL; MULT_EQ_0; EXP_EQ_0; ARITH_EQ;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW;
                  ABC_APP_LANGEVIN_NUM_ABS; int_abs_th; int_mul_th;
                  int_pow_th; REAL_ABS_MUL; REAL_ABS_POW]);;

prioritize_real();;
prioritize_num();;
