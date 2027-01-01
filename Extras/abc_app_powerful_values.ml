(* ========================================================================= *)
(* Powerful values of polynomials, from the abc conjecture: a polynomial     *)
(* with rational coefficients and at least three simple roots takes only     *)
(* finitely many powerful values at the integers; and the conjecture of      *)
(* Schinzel and Tijdeman on the equation y^2 z^3 = f(x).                     *)
(*                                                                           *)
(*   ABC_APP_POWERFUL_VALUES_GENERAL                                         *)
(*     |- !a d. (!i. rational(a i)) /\                                       *)
(*              3 <= CARD {z | vsum(0..d) (\i. Cx(a i) * z pow i) =          *)
(*                             Cx(&0) /\                                     *)
(*                             ~(vsum(1..d)                                  *)
(*                                 (\i. Cx(&i * a i) * z pow (i - 1)) =      *)
(*                               Cx(&0))}                                    *)
(*              ==> FINITE                                                   *)
(*                  {x | ?m. &m = abs(sum(0..d)                              *)
(*                                     (\i. a i * real_of_int x pow i)) /\   *)
(*                           ~(m = 0) /\                                     *)
(*                           (!p. prime p /\ p divides m                     *)
(*                                ==> p EXP 2 divides m)}                    *)
(*                                                                           *)
(*   ABC_APP_SCHINZEL_TIJDEMAN                                               *)
(*     |- !a d. (!i. rational(a i)) /\                                       *)
(*              3 <= CARD {z | vsum(0..d) (\i. Cx(a i) * z pow i) =          *)
(*                             Cx(&0) /\                                     *)
(*                             ~(vsum(1..d)                                  *)
(*                                 (\i. Cx(&i * a i) * z pow (i - 1)) =      *)
(*                               Cx(&0))}                                    *)
(*              ==> FINITE                                                   *)
(*                  {x | ?y z. ~(y = &0) /\ ~(z = &0) /\                     *)
(*                             real_of_int(y pow 2 * z pow 3) =              *)
(*                             sum(0..d) (\i. a i * real_of_int x pow i)}    *)
(*                                                                           *)
(* and the same two conclusions for the polynomials with integer             *)
(* coefficients, of degree d at least 3 and without multiple root, that is,  *)
(* with the hypotheses                                                       *)
(*                                                                           *)
(*   3 <= d /\ (!i. integer(a i)) /\ ~(a d = &0) /\                          *)
(*   ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\                    *)
(*         vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0))           *)
(*                                                                           *)
(* in the place of the two above: ABC_APP_POWERFUL_VALUES and                *)
(* ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE.                                         *)
(*                                                                           *)
(* In the usual notation: let f(x) = a_0 + a_1 x + ... + a_d x^d be a        *)
(* polynomial with rational coefficients (d bounds its degree: a_d may be    *)
(* 0), and let f'(z) = a_1 + 2 a_2 z + ... + d a_d z^(d - 1) be its          *)
(* derivative. A simple root of f is a complex number z with f(z) = 0 and    *)
(* f'(z) not 0. The set of the simple roots is finite for every f (it is     *)
(* empty when f is the zero polynomial), so that the hypothesis on its       *)
(* number of elements says that f has at least three simple roots; f may     *)
(* have other roots, of any multiplicity. A natural number m is powerful     *)
(* when p^2 divides m for every prime p that divides m; the predicate is     *)
(* written inline, as in Extras/abc_app_erdos.ml (so 1 is powerful). The     *)
(* first theorem: there are only finitely many integers x for which          *)
(* abs(f(x)) is a natural number that is powerful and not 0. The second      *)
(* theorem: there are only finitely many integers x for which                *)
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
(* 0. The second theorem is this conjecture, for rational coefficients as it *)
(* is stated. In ABC_APP_POWERFUL_VALUES and                                 *)
(* ABC_APP_SCHINZEL_TIJDEMAN_SIMPLE all the roots of f are simple; the first *)
(* of these two is the base of the proof of ABC_APP_POWERFUL_VALUES_GENERAL. *)
(*                                                                           *)
(* The four theorems are consequences of the abc conjecture, which is a      *)
(* theorem of this repository; they are stated without hypothesis. The abc   *)
(* conjecture is used through ABC_APP_LANGEVIN, in the proof of              *)
(* ABC_APP_POWERFUL_VALUES, and nowhere else. The theorems give no bound     *)
(* for the integers x: the constant of ABC_APP_LANGEVIN is ineffective.      *)
(*                                                                           *)
(* Remarks. What this paragraph says is not proved in this file. The number  *)
(* three cannot be lowered: x^2 - 2 and x^2 + 1 have two simple roots and    *)
(* infinitely many powerful values. The equation x^2 - 2 = 7^3 w^2 has       *)
(* infinitely many solutions in integers (x = 11427, w = 617 is one, and     *)
(* the equation is of Pell's kind), and so has x^2 + 1 = 5^3 w^2 (x = 682,   *)
(* w = 61). Examples with three simple roots: x^3 + 1 is powerful at x = 2   *)
(* and at x = 23, where it is 3^2 and 12168 = 2^3 3^2 13^2; x^2 (x^3 - 2),   *)
(* with the double root 0, is powerful at x = 3, where it is 225 = 3^2 5^2.  *)
(* Every powerful number is of the form y^2 z^3 with y, z >= 1, and the sign *)
(* of f(x) can be put into z, so that the two sets of the theorems are in    *)
(* fact the same; only the inclusion of the second set in the first is       *)
(* needed, and that is proved (ABC_APP_SCHINZEL_SUBSET).                     *)
(*                                                                           *)
(* HOL Light has the theorem of Schinzel and Tijdeman of the same paper, on  *)
(* the equation y^m = P(x), in Baker/schinzel_general.ml; it does not need   *)
(* the abc conjecture and is not used here.                                  *)
(*                                                                           *)
(* The route. Write rad(m) for the radical of m, the product of the primes   *)
(* that divide m (abc_radical).                                              *)
(* - Without multiple root: the natural numbers. Let f have integer          *)
(*   coefficients, degree d >= 3 and no multiple root, let n >= 1 and let    *)
(*   m = abs(f(n)) be powerful and not 0. The bound of Langevin for the      *)
(*   radical of the values of a polynomial without multiple root             *)
(*   (ABC_APP_LANGEVIN of Extras/abc_app_restored_belyi.ml, the consequence  *)
(*   of the abc conjecture; here with e = 1/4) gives a constant c > 0 that   *)
(*   depends on f only, with c n^(d - 5/4) <= rad(m). A powerful number has  *)
(*   rad(m)^2 <= m (ABC_APP_RADICAL_POWERFUL of Extras/abc_app_restored.ml), *)
(*   and m <= A n^d with A the sum of the abs(a_i)                           *)
(*   (ABC_APP_LANGEVIN_FORM_UPPER of ABC/abc_app_langevin.ml). Together      *)
(*     c^4 n^(4 d - 5) <= rad(m)^4 <= m^2 <= A^2 n^(2 d),                    *)
(*   and as 4 d - 5 >= 2 d + 1 this gives n <= A^2 / c^4                     *)
(*   (ABC_APP_POWERFUL_REAL, ABC_APP_POWERFUL_BOUND).                        *)
(* - Without multiple root: the negative integers. The polynomial f(-x) has  *)
(*   the coefficients (-1)^i a_i, which are integers, and the degree d; its  *)
(*   value at z is f(-z) and the value of its derivative is -f'(-z)          *)
(*   (ABC_APP_POWERFUL_REFLECT), so it has no multiple root, and the first   *)
(*   step holds for it as well. Hence every integer x of the set has         *)
(*   abs(x) <= N for some N, and such a set of integers is finite            *)
(*   (FINITE_INT_SEG). This is ABC_APP_POWERFUL_VALUES.                      *)
(* - The part of the simple roots. Let f have rational coefficients and let  *)
(*   s be the set of its simple roots. Among the polynomial functions with   *)
(*   rational coefficients (abc_app_ratpoly of ABC/abc_app_belyi_lib.ml)     *)
(*   that vanish on s and are not zero, let G be one of least degree. By     *)
(*   the division with remainder (ABC_APP_RATPOLY_DIVISION) G divides every  *)
(*   such function (ABC_APP_POWERFUL_IDEAL), so f = G H, where H has         *)
(*   rational coefficients. If q has rational coefficients and no zero in    *)
(*   s, then U G + V q = 1 with U and V of rational coefficients             *)
(*   (ABC_APP_POWERFUL_BEZOUT): a function g, not zero and of least degree   *)
(*   among the U G + V q, divides G and q by the same lemma; G = g G1,       *)
(*   where G1 vanishes on s because g has no zero there; so the degree of    *)
(*   G1 is not below that of G, and g is a constant. For q = f' this shows   *)
(*   that G and f' have no common root: the roots of G are the simple        *)
(*   roots of f, and as f' = G' H + G H', neither G' nor H vanishes at a     *)
(*   root of G. So G has no multiple root, and with q = H there are U, V     *)
(*   with U G + V H = 1 (ABC_APP_POWERFUL_SIMPLE_ROOTS).                     *)
(* - The arithmetic. Let D be an integer, not 0, for which D G, D H, D U     *)
(*   and D V have integer coefficients (ABC_POLAR_RATIONAL_COMMON_DENOM of   *)
(*   ABC/abc_polar_linear_reduction.ml), and let x be an integer. The        *)
(*   integers g = D G(x), h = D H(x), u = D U(x), v = D V(x) satisfy         *)
(*   g h = D^2 f(x) and u g + v h = D^2. If abs(f(x)) is powerful and not    *)
(*   0, then D^2 abs(g) is powerful and not 0 (ABC_APP_POWERFUL_FACTOR):     *)
(*   a prime p that divides D^2 g and not D divides g, then g h = D^2 f(x),  *)
(*   and then f(x); so p^2 divides f(x), and it divides                      *)
(*   D^2 g = u g^2 + v g h = u g^2 + v D^2 f(x).                             *)
(* - At least three simple roots. The polynomial D^3 G has integer           *)
(*   coefficients and no multiple root, and its degree is at least 3         *)
(*   because G has at least three roots (COMPLEX_POLYFUN_ROOTBOUND); its     *)
(*   value at x is D^2 g. By ABC_APP_POWERFUL_VALUES only finitely many      *)
(*   integers x have a powerful value abs(D^3 G(x)) other than 0, and the    *)
(*   x of ABC_APP_POWERFUL_VALUES_GENERAL are among them.                    *)
(* - The equation. For y and z different from 0 the number                   *)
(*   m = abs(y)^2 abs(z)^3 is not 0 and powerful: a prime that divides it    *)
(*   divides y or z, and then its square divides y^2 or z^3                  *)
(*   (ABC_APP_SCHINZEL_POWERFUL). If y^2 z^3 = f(x) then m = abs(f(x)), so   *)
(*   for every polynomial the set of the equation is a subset of the set of  *)
(*   the powerful values (ABC_APP_SCHINZEL_SUBSET), and the two theorems on  *)
(*   the equation follow from the two on the powerful values.                *)
(*                                                                           *)
(* Sources. A. Schinzel and R. Tijdeman, On the equation y^m = P(x), Acta    *)
(* Arithmetica 31 (1976), 199-204, where the conjecture is stated; P. G.     *)
(* Walsh, On a conjecture of Schinzel and Tijdeman, in Number theory in      *)
(* progress (Zakopane 1997), de Gruyter 1999, 577-582, where it is derived   *)
(* from the abc conjecture. For the bound of Langevin see the sources at the *)
(* head of ABC/abc_app_langevin.ml.                                          *)
(*                                                                           *)
(* Lemmas (the abc conjecture is used in ABC_APP_POWERFUL_BOUND only):       *)
(*   ABC_APP_POWERFUL_REAL          from c H^(d - 5/4) <= R and              *)
(*                                  R^2 <= A H^d to H <= A^2 / c^4, for      *)
(*                                  H >= 1 and d >= 3                        *)
(*   ABC_APP_POWERFUL_REFLECT       the values of the polynomial f(-x) and   *)
(*                                  of its derivative                        *)
(*   ABC_APP_POWERFUL_BOUND         without multiple root: the natural       *)
(*                                  numbers n for which abs(f(n)) is         *)
(*                                  powerful and not 0 are bounded           *)
(*   ABC_APP_POWERFUL_IDEAL         a set of functions that is closed under  *)
(*                                  subtraction and under multiplication     *)
(*                                  by the polynomial functions with         *)
(*                                  rational coefficients: its member of     *)
(*                                  least degree divides the others          *)
(*   ABC_APP_POWERFUL_BEZOUT        U p + V q = 1 for a p of least degree    *)
(*                                  among those that vanish on a set and a   *)
(*                                  q without zero in the set                *)
(*   ABC_APP_POWERFUL_SIMPLE_ROOTS  the factor of the simple roots: f = G H  *)
(*                                  and U G + V H = 1                        *)
(*   ABC_APP_POWERFUL_FACTOR        from g h = D^2 f and u g + v h = D^2:    *)
(*                                  D^2 abs(g) is powerful when abs(f) is    *)
(*   ABC_APP_SCHINZEL_POWERFUL      the square of a prime that divides       *)
(*                                  y^2 z^3 divides it                       *)
(*   ABC_APP_SCHINZEL_SUBSET        the set of the equation in the set of    *)
(*                                  the powerful values                      *)
(*                                                                           *)
(* Needs: Extras/abc_app_restored_belyi.ml (ABC_APP_LANGEVIN,                *)
(* ABC_APP_RATPOLY_COMPLEX_DERIVATIVE), Extras/abc_app_restored.ml           *)
(* (ABC_APP_RADICAL_POWERFUL), ABC/abc_app_langevin.ml                       *)
(* (ABC_APP_LANGEVIN_FORM_UPPER, ABC_APP_LANGEVIN_NUM_ABS,                   *)
(* ABC_APP_LANGEVIN_INTEGER_INT), ABC/abc_app_belyi_lib.ml (abc_app_ratpoly  *)
(* with ABC_APP_RATPOLY_POLY, _MONO, _CONST, _SUB, _CMUL, _MUL, _DEGREE,     *)
(* _DIVISION and _HOLOMORPHIC, ABC_APP_POLY_EXTEND, ABC_APP_POLY_DERIVATIVE, *)
(* ABC_APP_POLY_CX) and ABC/abc_polar_linear_reduction.ml                    *)
(* (ABC_POLAR_RATIONAL_COMMON_DENOM). Of HOL Light:                          *)
(* Multivariate/transcendentals.ml (rpow, RPOW_POW, RPOW_RPOW, RPOW_MONO_LE, *)
(* RPOW_POS_LT), Library/prime.ml (PRIME_DIVPROD, PRIME_DIVEXP,              *)
(* PRIME_INT_DIVPROD_EQ) and Library/floor.ml (INTEGER_CLOSED, INTEGER_SUM,  *)
(* RATIONAL_INV), with the files below them: Multivariate/canal.ml           *)
(* (COMPLEX_DERIVATIVE_MUL, COMPLEX_DERIVATIVE_CONST,                        *)
(* HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT), Multivariate/complex_algebra.ml    *)
(* (COMPLEX_POLYFUN_ROOTBOUND, VSUM_COMPLEX_LMUL, COMPLEX_RING,              *)
(* COMPLEX_FIELD), the complex numbers and vsum (COMPLEX_POW_NEG,            *)
(* COMPLEX_NEG_EQ_0, VSUM_EQ_NUMSEG, VSUM_NEG, VSUM_SING_NUMSEG); and of the *)
(* core the integers (INT_IMAGE, INT_BOUNDS_LE, FINITE_INT_SEG, num_of_int,  *)
(* num_divides, INT_DIVIDES_RABS, INTEGER_REAL_OF_INT, INTEGER_RULE,         *)
(* INT_RING) and REAL_ARCH_SIMPLE, REAL_POW_LE2, REAL_POW_NEG, num_WOP,      *)
(* NUMBER_RULE. The load of the five files of this repository reads all of   *)
(* these files of HOL Light.                                                 *)
(* Priority: real.                                                           *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_app_belyi_lib.ml";;
type_invention_error := false;;
needs "ABC/abc_app_langevin.ml";;
type_invention_error := false;;
needs "ABC/abc_polar_linear_reduction.ml";;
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
(* The member of least degree. Let J be a set of complex functions that is   *)
(* closed under subtraction and under multiplication by the polynomial       *)
(* functions with rational coefficients (abc_app_ratpoly), and let some      *)
(* polynomial function with rational coefficients that is not zero lie in J. *)
(* Then J has such a member g of least degree k, with the coefficients       *)
(* b_0, ..., b_k, where b_k is not 0 (and b_i = 0 for i > k): every          *)
(* polynomial function h with rational coefficients in J, of degree at most  *)
(* n, has k <= n unless it is zero, and it is g q with q of rational         *)
(* coefficients and of degree at most n - k. The remainder of the division   *)
(* of h by g (ABC_APP_RATPOLY_DIVISION) lies in J and its degree is below k, *)
(* so it is zero. (The polynomial members of J are an ideal of Q[x]; the     *)
(* lemma says that it is principal.)                                         *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POWERFUL_IDEAL = prove
 (`!J. (!g h. g IN J /\ h IN J ==> (\z. g z - h z) IN J) /\
       (!h w n. h IN J /\ abc_app_ratpoly n w ==> (\z. h z * w z) IN J) /\
       (?n h. h IN J /\ abc_app_ratpoly n h /\ ~(!z. h z = Cx(&0)))
       ==> ?k g (b:num->real).
             g IN J /\ abc_app_ratpoly k g /\ ~(!z. g z = Cx(&0)) /\
             (!i. rational(b i)) /\ ~(b k = &0) /\ (!i. k < i ==> b i = &0) /\
             (!z. g z = vsum(0..k) (\i. Cx(b i) * z pow i)) /\
             !n h. h IN J /\ abc_app_ratpoly n h
                   ==> (~(!z. h z = Cx(&0)) ==> k <= n) /\
                       ?q. abc_app_ratpoly (n - k) q /\
                           !z. h z = g z * q z`,
  GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sub")
   (CONJUNCTS_THEN2 (LABEL_TAC "mul") MP_TAC)) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  REWRITE_TAC[NOT_EXISTS_THM; RIGHT_IMP_FORALL_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2
   (X_CHOOSE_THEN `g:complex->complex` STRIP_ASSUME_TAC)
   (LABEL_TAC "min"))) THEN
  MP_TAC(SPECL [`k:num`; `g:complex->complex`] ABC_APP_RATPOLY_DEGREE) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `c:num->real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "g" o GSYM)))) THEN
  SUBGOAL_THEN `N = k:num` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `N <= k /\ ~(N < k) ==> N:num = k`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REMOVE_THEN "min" (MP_TAC o SPECL [`N:num`; `g:complex->complex`]) THEN
    ASM_REWRITE_TAC[abc_app_ratpoly] THEN EXISTS_TAC `c:num->real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`k:num`; `g:complex->complex`;
    `\i. if i <= k then (c:num->real) i else &0`] THEN
  ASM_SIMP_TAC[ABC_APP_POLY_EXTEND; LE_REFL] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[RATIONAL_NUM];
    SIMP_TAC[GSYM NOT_LT];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `h:complex->complex`] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[NOT_LT]; ALL_TAC] THEN
  ASM_CASES_TAC `k = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC `\z. Cx(inv((c:num->real) 0)) * (h:complex->complex) z` THEN
    ASM_SIMP_TAC[ABC_APP_RATPOLY_CMUL; RATIONAL_INV; SUB_0] THEN
    REMOVE_THEN "g" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID;
                COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    ASM_SIMP_TAC[REAL_MUL_RID; REAL_MUL_RINV; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `h:complex->complex`; `c:num->real`; `k:num`]
    ABC_APP_RATPOLY_DIVISION) THEN
  ASM_SIMP_TAC[LE_1] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q:complex->complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `r:complex->complex` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!z. (r:complex->complex) z = Cx(&0)`
   (fun th -> REWRITE_TAC[th; COMPLEX_ADD_RID]) THEN
  REMOVE_THEN "min" (MP_TAC o SPECL [`k - 1`; `r:complex->complex`]) THEN
  ASM_SIMP_TAC[ARITH_RULE `~(k = 0) ==> k - 1 < k`] THEN
  MATCH_MP_TAC(TAUT `a ==> ~(a /\ ~b) ==> b`) THEN
  SUBGOAL_THEN `r = \z. (h:complex->complex) z - g z * q z` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  USE_THEN "sub" (MP_TAC o SPECL
   [`h:complex->complex`; `\z. (g:complex->complex) z * q z`]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "mul" MATCH_MP_TAC THEN EXISTS_TAC `n - k:num` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Bezout's identity. Let p be a polynomial function with rational           *)
(* coefficients, of degree at most k and not zero, that vanishes on a set s, *)
(* and of least degree there: every polynomial function with rational        *)
(* coefficients that vanishes on s and is not zero has a bound n >= k of its *)
(* degree. If q has rational coefficients and no zero in s, then             *)
(* U p + V q = 1 with U and V of rational coefficients. The functions        *)
(* U p + V q are a set J as in the last lemma; its member g of least degree  *)
(* divides p and q, p = g p1, and g has no zero in s; so p1 vanishes on s,   *)
(* the degree of p1 is not below k, and g is a constant c, not 0: divide the *)
(* identity for g by c. HOL Light has Bezout's identity for the polynomial   *)
(* ring over a field (PID_POLY_RING, PID_IMP_BEZOUT_RING and                 *)
(* BEZOUT_RING_IMP_BEZOUT of Library/ringtheory.ml), for the elements of     *)
(* ring_carrier(poly_ring k (:1)), which are functions from the monomials    *)
(* 1->num to the carrier of an abstract field k. It is proved here for the   *)
(* polynomial functions on the complex numbers with rational coefficients:   *)
(* the theorems of this file and of ABC/abc_app_belyi_lib.ml are written     *)
(* for these functions, with their complex roots and their derivatives, and  *)
(* that file has the division with remainder for them.                       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POWERFUL_BEZOUT = prove
 (`!s k (p:complex->complex).
         abc_app_ratpoly k p /\ ~(!z. p z = Cx(&0)) /\
         (!z. z IN s ==> p z = Cx(&0)) /\
         (!n h. abc_app_ratpoly n h /\ (!z. z IN s ==> h z = Cx(&0)) /\
                ~(!z. h z = Cx(&0))
                ==> k <= n)
         ==> !m q. abc_app_ratpoly m q /\ (!z. z IN s ==> ~(q z = Cx(&0)))
                   ==> ?u v l. abc_app_ratpoly l u /\ abc_app_ratpoly l v /\
                               !z. u z * p z + v z * q z = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `J = {h:complex->complex |
         ?u v l. abc_app_ratpoly l u /\ abc_app_ratpoly l v /\
                 !z. h z = u z * (p:complex->complex) z + v z * q z}` THEN
  SUBGOAL_THEN `(p:complex->complex) IN J /\ (q:complex->complex) IN J`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`\z:complex. Cx(&1)`; `\z:complex. Cx(&0)`; `0`];
      MAP_EVERY EXISTS_TAC
       [`\z:complex. Cx(&0)`; `\z:complex. Cx(&1)`; `0`]] THEN
    SIMP_TAC[ABC_APP_RATPOLY_CONST; RATIONAL_NUM] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(SPEC `J:(complex->complex)->bool` ABC_APP_POWERFUL_IDEAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ALL_TAC;
      CONJ_TAC THENL
       [ALL_TAC;
        MAP_EVERY EXISTS_TAC [`k:num`; `p:complex->complex`] THEN
        ASM_REWRITE_TAC[]]] THEN
    EXPAND_TAC "J" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    STRIP_TAC THENL
     [MAP_EVERY EXISTS_TAC
       [`\z. (u:complex->complex) z - u' z`;
        `\z. (v:complex->complex) z - v' z`; `l + l':num`] THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [ALL_TAC; CONJ_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_RING]] THEN
      MATCH_MP_TAC ABC_APP_RATPOLY_SUB THEN
      ASM_MESON_TAC[ABC_APP_RATPOLY_MONO; LE_ADD; LE_ADDR];
      MAP_EVERY EXISTS_TAC
       [`\z. (u:complex->complex) z * w z`;
        `\z. (v:complex->complex) z * w z`; `l + n:num`] THEN
      ASM_SIMP_TAC[ABC_APP_RATPOLY_MUL] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (X_CHOOSE_THEN `g:complex->complex`
   (X_CHOOSE_THEN `e:num->real` (CONJUNCTS_THEN2 (LABEL_TAC "gJ")
     (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))))) THEN
  SUBGOAL_THEN `j = 0` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`m:num`; `q:complex->complex`] th) THEN
      MP_TAC(SPECL [`k:num`; `p:complex->complex`] th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `p1:complex->complex`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "p1")))) THEN
    DISCH_THEN(X_CHOOSE_THEN `q1:complex->complex`
     (LABEL_TAC "q1" o CONJUNCT2) o CONJUNCT2) THEN
    MATCH_MP_TAC(ARITH_RULE `j <= k /\ k <= k - j ==> j = 0`) THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `p1:complex->complex` THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REMOVE_THEN "p1" (MP_TAC o SPEC `z:complex`) THEN
      REMOVE_THEN "q1" (MP_TAC o SPEC `z:complex`) THEN
      SUBGOAL_THEN
       `(p:complex->complex) z = Cx(&0) /\
        ~((q:complex->complex) z = Cx(&0))`
      MP_TAC THENL [ASM_SIMP_TAC[]; CONV_TAC COMPLEX_RING];
      DISCH_TAC THEN
      UNDISCH_TAC `~(!z. (p:complex->complex) z = Cx(&0))` THEN
      ASM_REWRITE_TAC[COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  REMOVE_THEN "gJ" MP_TAC THEN EXPAND_TAC "J" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\z. Cx(inv((e:num->real) 0)) * (u:complex->complex) z`;
    `\z. Cx(inv((e:num->real) 0)) * (v:complex->complex) z`; `l:num`] THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_CMUL; RATIONAL_INV] THEN
  X_GEN_TAC `z:complex` THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
  UNDISCH_TAC `~((e:num->real) 0 = &0)` THEN
  REWRITE_TAC[GSYM CX_INJ; CX_INV] THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The factor of the simple roots. Let f be a polynomial function with       *)
(* rational coefficients, of degree at most d. There are polynomials G (of   *)
(* the coefficients b_0, ..., b_n, b_n not 0), H (of degree at most d - n),  *)
(* U and V with rational coefficients such that f = G H and U G + V H = 1,   *)
(* the roots of G are the simple roots of f (the z with f(z) = 0 and f'(z)   *)
(* not 0), and G has no multiple root. G is a member of least degree of the  *)
(* set of the functions that vanish at the simple roots of f                 *)
(* (ABC_APP_POWERFUL_IDEAL), so it divides f. By ABC_APP_POWERFUL_BEZOUT it  *)
(* has no common root with f'; as f' = G H' + G' H, neither G' nor H         *)
(* vanishes at a root of G, and the same lemma gives U and V.                *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POWERFUL_SIMPLE_ROOTS = prove
 (`!d f. abc_app_ratpoly d f
         ==> ?n (b:num->real) h l u v.
               (!i. rational(b i) /\ rational(h i) /\ rational(u i) /\
                    rational(v i)) /\
               ~(b n = &0) /\ (!i. n < i ==> b i = &0) /\
               (!z. f z = vsum(0..n) (\i. Cx(b i) * z pow i) *
                          vsum(0..d-n) (\i. Cx(h i) * z pow i)) /\
               (!z. vsum(0..l) (\i. Cx(u i) * z pow i) *
                    vsum(0..n) (\i. Cx(b i) * z pow i) +
                    vsum(0..l) (\i. Cx(v i) * z pow i) *
                    vsum(0..d-n) (\i. Cx(h i) * z pow i) = Cx(&1)) /\
               (!z. vsum(0..n) (\i. Cx(b i) * z pow i) = Cx(&0) <=>
                    f z = Cx(&0) /\ ~(complex_derivative f z = Cx(&0))) /\
               ~(?z. vsum(0..n) (\i. Cx(b i) * z pow i) = Cx(&0) /\
                     vsum(1..n) (\i. Cx(&i * b i) * z pow (i - 1)) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `{h:complex->complex |
     !z. (f:complex->complex) z = Cx(&0) /\
         ~(complex_derivative f z = Cx(&0))
         ==> h z = Cx(&0)}`
   ABC_APP_POWERFUL_IDEAL) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [SIMP_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO] THEN
    ASM_CASES_TAC `!z. (f:complex->complex) z = Cx(&0)` THENL
     [MAP_EVERY EXISTS_TAC [`0`; `\z:complex. Cx(&1)`] THEN
      SIMP_TAC[ABC_APP_RATPOLY_CONST; RATIONAL_NUM; CX_INJ; REAL_OF_NUM_EQ;
               ARITH_EQ] THEN
      SUBGOAL_THEN `f = \z:complex. Cx(&0)` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM];
        REWRITE_TAC[COMPLEX_DERIVATIVE_CONST]];
      MAP_EVERY EXISTS_TAC [`d:num`; `f:complex->complex`] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `p:complex->complex`
   (X_CHOOSE_THEN `b:num->real` (CONJUNCTS_THEN2 (LABEL_TAC "van")
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
           (LABEL_TAC "p" o GSYM) (LABEL_TAC "div"))))))))))) THEN
  MP_TAC(ISPECL
   [`{z | (f:complex->complex) z = Cx(&0) /\
          ~(complex_derivative f z = Cx(&0))}`;
    `n:num`; `p:complex->complex`]
   ABC_APP_POWERFUL_BEZOUT) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "div" (fun th -> MESON_TAC[th]);
    DISCH_THEN(LABEL_TAC "bez")] THEN
  SUBGOAL_THEN
   `!z. (p:complex->complex) z = Cx(&0)
        ==> ~(complex_derivative (f:complex->complex) z = Cx(&0))`
  (LABEL_TAC "c1") THENL
   [USE_THEN "bez" (MP_TAC o SPECL
     [`d - 1`; `complex_derivative (f:complex->complex)`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[ABC_APP_RATPOLY_COMPLEX_DERIVATIVE]; STRIP_TAC] THEN
    X_GEN_TAC `z:complex` THEN REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  USE_THEN "div" (MP_TAC o SPECL [`d:num`; `f:complex->complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:complex->complex`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fH")) o CONJUNCT2) THEN
  SUBGOAL_THEN
   `!z. (p:complex->complex) z = Cx(&0)
        ==> ~(complex_derivative p z = Cx(&0)) /\
            ~((H:complex->complex) z = Cx(&0))`
  (LABEL_TAC "c2") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    USE_THEN "c1" (MP_TAC o SPEC `z:complex`) THEN
    SUBGOAL_THEN
     `complex_derivative (f:complex->complex) z =
      (p:complex->complex) z * complex_derivative H z +
      complex_derivative p z * H z`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `f = \w. (p:complex->complex) w * H w` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC COMPLEX_DERIVATIVE_MUL THEN CONJ_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `(:complex)` THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      ASM_MESON_TAC[ABC_APP_RATPOLY_HOLOMORPHIC];
      ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ENTIRE;
                      DE_MORGAN_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. (p:complex->complex) z = Cx(&0) <=>
        (f:complex->complex) z = Cx(&0) /\
        ~(complex_derivative f z = Cx(&0))`
  (LABEL_TAC "iff") THENL
   [MAP_EVERY (fun s -> USE_THEN s MP_TAC) ["van"; "c1"; "fH"] THEN
    MESON_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  REMOVE_THEN "bez" (MP_TAC o SPECL [`d - n:num`; `H:complex->complex`]) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MAP_EVERY (fun s -> USE_THEN s MP_TAC) ["van"; "c2"] THEN MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:complex->complex`
   (X_CHOOSE_THEN `V:complex->complex` (X_CHOOSE_THEN `l:num` MP_TAC))) THEN
  UNDISCH_TAC `abc_app_ratpoly (d - n) (H:complex->complex)` THEN
  REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num->real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "h" o GSYM))) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:num->real`
     (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "u" o GSYM)))
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `v:num->real`
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "v" o GSYM)))
     ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `b:num->real`; `h:num->real`; `l:num`; `u:num->real`;
    `v:num->real`] THEN
  REWRITE_TAC[GSYM ABC_APP_POLY_DERIVATIVE] THEN
  EVERY(map (fun s -> USE_THEN s (fun th -> REWRITE_TAC[th; ETA_AX]))
            ["p"; "h"; "u"; "v"]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_REWRITE_TAC[]; USE_THEN "c2" (fun th -> MESON_TAC[th])]);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic step. Let d, g, h, u, v be integers, d not 0, with         *)
(* g h = d^2 f and u g + v h = d^2. If the natural number m = abs(f) is      *)
(* powerful and not 0, then so is d^2 abs(g). A prime p that divides d^2 g   *)
(* and not d divides g, then g h = d^2 f, and then f; so p^2 divides f, and  *)
(* it divides d^2 g = u g^2 + v g h = u g^2 + v d^2 f.                       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POWERFUL_FACTOR = prove
 (`!d g h u v f m.
         integer d /\ integer g /\ integer h /\ integer u /\ integer v /\
         ~(d = &0) /\ g * h = d pow 2 * f /\ u * g + v * h = d pow 2 /\
         &m = abs f /\ ~(m = 0) /\
         (!p. prime p /\ p divides m ==> p EXP 2 divides m)
         ==> ?k. &k = abs(d pow 2 * g) /\ ~(k = 0) /\
                 !p. prime p /\ p divides k ==> p EXP 2 divides k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `integer f` ASSUME_TAC THENL
   [REWRITE_TAC[integer] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun (t,x) ->
    X_CHOOSE_THEN x (SUBST_ALL_TAC o SYM)
     (MATCH_MP ABC_APP_LANGEVIN_INTEGER_INT (ASSUME t)))
   [`integer d`,`dd:int`; `integer g`,`gg:int`; `integer h`,`hh:int`;
    `integer u`,`uu:int`; `integer v`,`vv:int`; `integer f`,`ff:int`] THEN
  SUBGOAL_THEN `m = num_of_int(abs ff)` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_EQ; ABC_APP_LANGEVIN_NUM_ABS;
                    int_abs_th];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(dd:int = &0) /\ gg * hh = dd pow 2 * ff /\
    uu * gg + vv * hh = dd pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[int_eq; int_add_th; int_mul_th; int_pow_th;
                    int_of_num_th];
    ALL_TAC] THEN
  EXISTS_TAC `num_of_int(abs dd) EXP 2 * num_of_int(abs gg)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW;
                ABC_APP_LANGEVIN_NUM_ABS; int_abs_th; REAL_ABS_MUL;
                REAL_ABS_POW];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`!p. prime p /\ p divides num_of_int(abs ff)
         ==> p EXP 2 divides num_of_int(abs ff)`;
    `~(num_of_int(abs ff) = 0)`] THEN
  ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ; num_divides;
                  GSYM INT_OF_NUM_MUL; GSYM INT_OF_NUM_POW;
                  ABC_APP_LANGEVIN_NUM_ABS; GSYM INT_ABS_POW;
                  GSYM INT_ABS_MUL; INT_DIVIDES_RABS] THEN
  REPEAT DISCH_TAC THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`~(ff:int = &0)`; `gg * hh:int = dd pow 2 * ff`; `~(dd:int = &0)`] THEN
    CONV_TAC INT_RING;
    ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `&p divides (dd:int)` THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  SUBGOAL_THEN `&p divides (gg:int)` ASSUME_TAC THENL
   [UNDISCH_TAC `&p divides (dd:int) pow 2 * gg` THEN
    ASM_SIMP_TAC[INT_POW_2; PRIME_INT_DIVPROD_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&p pow 2 divides (ff:int)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&p divides (dd:int) pow 2 * ff` MP_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`&p divides (gg:int)`; `gg * hh:int = dd pow 2 * ff`] THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[INT_POW_2; PRIME_INT_DIVPROD_EQ]];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`&p pow 2 divides (ff:int)`; `&p divides (gg:int)`;
    `uu * gg + vv * hh:int = dd pow 2`; `gg * hh:int = dd pow 2 * ff`] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Powerful values: a polynomial f with rational coefficients and at least   *)
(* three simple roots has a powerful value abs(f(x)) other than 0 at only    *)
(* finitely many integers x. Take G, H, U, V of                              *)
(* ABC_APP_POWERFUL_SIMPLE_ROOTS and an integer D, not 0, for which D G,     *)
(* D H, D U and D V have integer coefficients. The polynomial D^3 G has      *)
(* integer coefficients and no multiple root, and its degree n is at least 3 *)
(* because G has at least three roots. Its value D^2 (D G(x)) at an integer  *)
(* x is powerful and not 0 whenever abs(f(x)) is, by the last lemma for      *)
(* g = D G(x), h = D H(x), u = D U(x), v = D V(x). So the set is a subset of *)
(* the set that ABC_APP_POWERFUL_VALUES gives for D^3 G.                     *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POWERFUL_VALUES_GENERAL = prove
 (`!a d. (!i. rational(a i)) /\
         3 <= CARD {z | vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
                        ~(vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) =
                          Cx(&0))}
         ==> FINITE {x:int | ?m. &m = abs(sum(0..d)
                                       (\i. a i * real_of_int x pow i)) /\
                                 ~(m = 0) /\
                                 !p. prime p /\ p divides m
                                     ==> p EXP 2 divides m}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`d:num`; `\z. vsum(0..d) (\i. Cx((a:num->real) i) * z pow i)`]
   ABC_APP_POWERFUL_SIMPLE_ROOTS) THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY] THEN
  REWRITE_TAC[ABC_APP_POLY_DERIVATIVE; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`n:num`; `b:num->real`; `h:num->real`; `l:num`; `u:num->real`;
    `v:num->real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "fH")
     (CONJUNCTS_THEN2 (LABEL_TAC "UV")
       (CONJUNCTS_THEN2 (LABEL_TAC "iff") ASSUME_TAC)))))) THEN
  SUBGOAL_THEN `3 <= n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
     (ARITH_RULE `3 <= c ==> c <= n ==> 3 <= n`)) THEN
    USE_THEN "iff" (fun th -> REWRITE_TAC[GSYM th]) THEN
    MP_TAC(ISPECL [`n:num`; `\i. Cx((b:num->real) i)`]
      COMPLEX_POLYFUN_ROOTBOUND) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
      ASM_REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL; CX_INJ];
      SIMP_TAC[]];
    REMOVE_THEN "iff" (K ALL_TAC)] THEN
  MP_TAC(SPEC
   `IMAGE (b:num->real) (0..n) UNION IMAGE (h:num->real) (0..d-n) UNION
    IMAGE (u:num->real) (0..l) UNION IMAGE (v:num->real) (0..l)`
   ABC_POLAR_RATIONAL_COMMON_DENOM) THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_UNION;
               FORALL_IN_IMAGE] THEN
  REWRITE_TAC[IN_NUMSEG; LE_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. integer(D * (b:num->real) i)` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `i:num <= n` THEN
    ASM_SIMP_TAC[GSYM NOT_LE; REAL_MUL_RZERO; INTEGER_CLOSED];
    ALL_TAC] THEN
  MP_TAC(SPECL [`\i. D pow 3 * (b:num->real) i`; `n:num`]
    ABC_APP_POWERFUL_VALUES) THEN
  REWRITE_TAC[REAL_ARITH `i * D pow 3 * b:real = D pow 3 * i * b`;
              SPEC `D pow 3` CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG; GSYM REAL_MUL_ASSOC;
           SUM_LMUL] THEN
  ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; REAL_ENTIRE; REAL_POW_EQ_0] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_ARITH `D pow 3 * x = D pow 2 * D * x`] THEN
    ASM_SIMP_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:int` THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`D:real`;
    `D * sum(0..n) (\i. b i * real_of_int x pow i)`;
    `D * sum(0..d-n) (\i. h i * real_of_int x pow i)`;
    `D * sum(0..l) (\i. u i * real_of_int x pow i)`;
    `D * sum(0..l) (\i. v i * real_of_int x pow i)`;
    `sum(0..d) (\i. a i * real_of_int x pow i)`; `m:num`]
   ABC_APP_POWERFUL_FACTOR) THEN
  ASM_REWRITE_TAC[REAL_ARITH `D pow 2 * D * p = D pow 3 * p`] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THEN
  TRY(REWRITE_TAC[GSYM SUM_LMUL; REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC INTEGER_SUM THEN
      ASM_SIMP_TAC[IN_NUMSEG; INTEGER_CLOSED; INTEGER_REAL_OF_INT] THEN
      NO_TAC) THENL
   [USE_THEN "fH" (MP_TAC o SPEC `Cx(real_of_int x)`);
    USE_THEN "UV" (MP_TAC o SPEC `Cx(real_of_int x)`)] THEN
  REWRITE_TAC[ABC_APP_POLY_CX; GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
  CONV_TAC REAL_RING);;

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
(* For every polynomial f the integers x for which y^2 z^3 = f(x) has a      *)
(* solution in integers y, z different from 0 are among those for which      *)
(* abs(f(x)) is powerful and not 0: the natural number abs(y)^2 abs(z)^3 is  *)
(* abs(f(x)), not 0 and powerful.                                            *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SCHINZEL_SUBSET = prove
 (`!(a:num->real) d.
         {x:int | ?y z:int. ~(y = &0) /\ ~(z = &0) /\
                            real_of_int(y pow 2 * z pow 3) =
                            sum(0..d) (\i. a i * real_of_int x pow i)} SUBSET
         {x:int | ?m. &m = abs(sum(0..d) (\i. a i * real_of_int x pow i)) /\
                      ~(m = 0) /\
                      !p. prime p /\ p divides m ==> p EXP 2 divides m}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  X_GEN_TAC `x:int` THEN
  DISCH_THEN(X_CHOOSE_THEN `y:int` (X_CHOOSE_THEN `z:int`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `num_of_int(abs y) EXP 2 * num_of_int(abs z) EXP 3` THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[ABC_APP_SCHINZEL_POWERFUL; MULT_EQ_0; EXP_EQ_0; ARITH_EQ;
                  GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW;
                  ABC_APP_LANGEVIN_NUM_ABS; int_abs_th; int_mul_th;
                  int_pow_th; REAL_ABS_MUL; REAL_ABS_POW]);;

(* ------------------------------------------------------------------------- *)
(* The conjecture of Schinzel and Tijdeman for the polynomials all of whose  *)
(* roots are simple: if f has integer coefficients, degree at least 3 and no *)
(* multiple root, then y^2 z^3 = f(x) has a solution in integers y, z        *)
(* different from 0 for only finitely many integers x.                       *)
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
  REWRITE_TAC[ABC_APP_SCHINZEL_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The conjecture of Schinzel and Tijdeman: if f has rational coefficients   *)
(* and at least three simple roots, then y^2 z^3 = f(x) has a solution in    *)
(* integers y, z different from 0 for only finitely many integers x.         *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_SCHINZEL_TIJDEMAN = prove
 (`!a d. (!i. rational(a i)) /\
         3 <= CARD {z | vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
                        ~(vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) =
                          Cx(&0))}
         ==> FINITE {x:int | ?y z:int.
                               ~(y = &0) /\ ~(z = &0) /\
                               real_of_int(y pow 2 * z pow 3) =
                               sum(0..d) (\i. a i * real_of_int x pow i)}`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP ABC_APP_POWERFUL_VALUES_GENERAL) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] FINITE_SUBSET) THEN
  REWRITE_TAC[ABC_APP_SCHINZEL_SUBSET]);;

prioritize_real();;
prioritize_num();;
