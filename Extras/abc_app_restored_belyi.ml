(* ========================================================================= *)
(* Two lemmas on polynomials with rational coefficients, Belyi's theorem on  *)
(* P^1 as a map u/v with integer coefficients, and the radical bound for the *)
(* values of a polynomial, for the consequences of abc in this directory.    *)
(*                                                                           *)
(* They belong to three files of ABC/ that are cut down in this repository   *)
(* (the notice at their heads says so): the headline theorems of the         *)
(* repository do not need them. Roth's theorem (Extras/abc_app_roth.ml)      *)
(* uses the two lemmas, and the two theorems are results of the same         *)
(* circle (Extras/abc_consequences_belyi.ml lists them), so they stand       *)
(* here, with the statements and proofs that they have in the full files,    *)
(* in the order of those files.                                              *)
(*                                                                           *)
(* - Of ABC/abc_app_belyi_lib.ml (polynomial functions with rational         *)
(*   coefficients, abc_app_ratpoly): ABC_APP_RATPOLY_COMPLEX_DERIVATIVE (the *)
(*   derivative of such a function of degree at most n is one of degree at   *)
(*   most n - 1) and ABC_APP_RATPOLY_FACTOR (the factor theorem at a         *)
(*   rational root).                                                         *)
(* - Of ABC/abc_app_belyi.ml (Belyi's theorem on P^1 over Q in polynomial    *)
(*   form): ABC_APP_BELYI_P1. For f of degree d >= 1 with rational           *)
(*   coefficients there are N >= 1 and polynomials u, v with integer         *)
(*   coefficients, of degree at most N and not both of smaller degree,       *)
(*   without common zero, such that the zeros of u (v - u) v, together with  *)
(*   infinity when it is a mark, number N + 2, and every root of f is one    *)
(*   of them: u/v is a Belyi map of degree N whose marks (the points over    *)
(*   0, 1 and infinity) contain the roots of f. Here v is the constant       *)
(*   denominator D of the polynomial P of ABC_APP_BELYI_POLY and u = D P,    *)
(*   so infinity is always a mark; the marks are counted by                  *)
(*   ABC_APP_BELYI_SHABAT_COUNT of ABC/abc_app_belyi_count.ml. The abc       *)
(*   theorem is not used.                                                    *)
(*   G. V. Belyi, Izv. Akad. Nauk SSSR 43 (1979) 267-276.                    *)
(* - Of ABC/abc_app_langevin.ml (the radical bound for binary forms):        *)
(*   ABC_APP_LANGEVIN. For f of degree d >= 2 with integer coefficients and  *)
(*   no multiple root and every e > 0 there is c > 0 with                    *)
(*     c n^(d - 1 - e) <= rad(abs f(n))                                      *)
(*   for natural numbers n with f(n) nonzero: ABC_APP_LANGEVIN_FORM for the  *)
(*   form y F of degree d + 1 at (n,1). Like ABC_APP_LANGEVIN_FORM, from     *)
(*   which it follows, it is stated without the antecedent abc_conjecture;   *)
(*   the constant is ineffective.                                            *)
(*   M. Langevin, Liens entre le theoreme de Mason et la conjecture (abc),   *)
(*   CRM Proc. Lecture Notes 19 (1999) 187-213; N. D. Elkies, IMRN 1991      *)
(*   no. 7 99-109; A. Granville and T. J. Tucker, Notices AMS 49 (2002).     *)
(* Priority: real (the statements compare real numbers).                     *)
(* ========================================================================= *)

type_invention_error := false;;
needs "ABC/abc_app_belyi_lib.ml";;
needs "ABC/abc_app_belyi.ml";;
needs "ABC/abc_app_langevin.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Of ABC/abc_app_belyi_lib.ml: the derivative and the factor theorem.       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_RATPOLY_COMPLEX_DERIVATIVE = prove
 (`!n (f:complex->complex).
        abc_app_ratpoly n f
        ==> abc_app_ratpoly (n - 1) (complex_derivative f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [GSYM FUN_EQ_THM]) THEN
  REWRITE_TAC[ABC_APP_POLY_DERIVATIVE] THEN ASM_CASES_TAC `n = 0` THENL
   [EXISTS_TAC `\j:num. &0` THEN
    ASM_SIMP_TAC[RATIONAL_NUM; VSUM_TRIV_NUMSEG; ARITH; VSUM_SING_NUMSEG;
      COMPLEX_VEC_0; COMPLEX_MUL_LZERO];
    EXISTS_TAC `\j. &(j + 1) * (c:num->real)(j + 1)` THEN
    ASM_SIMP_TAC[RATIONAL_NUM; RATIONAL_MUL; ABC_APP_POLY_DERIVATIVE_SHIFT;
      LE_1]]);;

let ABC_APP_RATPOLY_FACTOR = prove
 (`!n (f:complex->complex) r.
        abc_app_ratpoly n f /\ rational r /\ f(Cx r) = Cx(&0)
        ==> ?g. abc_app_ratpoly (n - 1) g /\ !z. f z = (z - Cx r) * g z`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [abc_app_ratpoly] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `n = 0` THENL
   [EXISTS_TAC `\z:complex. Cx(&0)` THEN
    SIMP_TAC[ABC_APP_RATPOLY_CONST; RATIONAL_NUM; COMPLEX_MUL_RZERO] THEN
    UNDISCH_TAC `(f:complex->complex)(Cx r) = Cx(&0)` THEN
    ASM_REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  EXISTS_TAC `\z. vsum(0..n-1) (\j. Cx(sum(j+1..n)
                   (\i. (c:num->real) i * r pow (i - j - 1))) * z pow j)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABC_APP_RATPOLY_POLY THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC RATIONAL_SUM THEN ASM_SIMP_TAC[RATIONAL_MUL; RATIONAL_POW];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN
  MP_TAC(ISPECL [`\i. Cx((c:num->real) i)`; `z:complex`; `Cx r`; `n:num`]
    COMPLEX_SUB_POLYFUN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(f:complex->complex)(Cx r) = Cx(&0)` THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_SUB_RZERO] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; VSUM_CX]);;

(* ------------------------------------------------------------------------- *)
(* Of ABC/abc_app_belyi.ml: Belyi's theorem as a map u/v with N + 2 marks.   *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_P1 = prove
 (`!(a:num->real) d.
        1 <= d /\ (!i. rational(a i)) /\ ~(a d = &0)
        ==> ?N (u:num->real) (v:num->real).
              1 <= N /\ (!i. integer(u i) /\ integer(v i)) /\
              ~(u N = &0 /\ v N = &0) /\
              ~(?z. vsum(0..N) (\i. Cx(u i) * z pow i) = Cx(&0) /\
                    vsum(0..N) (\i. Cx(v i) * z pow i) = Cx(&0)) /\
              FINITE {z | vsum(0..N) (\i. Cx(u i) * z pow i) *
                          vsum(0..N) (\i. Cx(v i - u i) * z pow i) *
                          vsum(0..N) (\i. Cx(v i) * z pow i) = Cx(&0)} /\
              CARD {z | vsum(0..N) (\i. Cx(u i) * z pow i) *
                        vsum(0..N) (\i. Cx(v i - u i) * z pow i) *
                        vsum(0..N) (\i. Cx(v i) * z pow i) = Cx(&0)} +
              (if u N * (v N - u N) * v N = &0 then 1 else 0) = N + 2 /\
              (!z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0)
                   ==> vsum(0..N) (\i. Cx(u i) * z pow i) *
                       vsum(0..N) (\i. Cx(v i - u i) * z pow i) *
                       vsum(0..N) (\i. Cx(v i) * z pow i) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:num->real`; `d:num`] ABC_APP_BELYI_POLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `c:num->real`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`c:num->real`; `N:num`] ABC_APP_POLY_CLEAR_DENOMINATORS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `D:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`c:num->real`; `N:num`] ABC_APP_BELYI_SHABAT_COUNT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(D = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `N:num` THEN
  EXISTS_TAC `\i. if i <= N then D * (c:num->real) i else &0` THEN
  EXISTS_TAC `\i:num. if i = 0 then D else &0` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. vsum(0..N) (\i. Cx(if i <= N then D * c i else &0) * z pow i) =
        Cx D * vsum(0..N) (\i. Cx(c i) * z pow i)`
  ASSUME_TAC THENL
   [GEN_TAC THEN SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN SIMP_TAC[CX_MUL; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. vsum(0..N) (\i. Cx(if i = 0 then D else &0) * z pow i) = Cx D`
  ASSUME_TAC THENL
   [GEN_TAC THEN SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; complex_pow;
                          COMPLEX_MUL_RID] THEN
    MATCH_MP_TAC(COMPLEX_RING `y = Cx(&0) ==> x + y = x`) THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
    REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `0 + 1 <= i ==> ~(i = 0)`; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. vsum(0..N) (\i. Cx((if i = 0 then D else &0) -
                           (if i <= N then D * c i else &0)) * z pow i) =
        Cx D * (Cx(&1) - vsum(0..N) (\i. Cx(c i) * z pow i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    REWRITE_TAC[CX_SUB; COMPLEX_SUB_RDISTRIB; VSUM_SUB_NUMSEG] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!z. (Cx D * vsum(0..N) (\i. Cx(c i) * z pow i)) *
        (Cx D * (Cx(&1) - vsum(0..N) (\i. Cx(c i) * z pow i))) * Cx D =
        Cx(&0) <=>
        vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&0) \/
        vsum(0..N) (\i. Cx(c i) * z pow i) = Cx(&1)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[COMPLEX_ENTIRE; CX_INJ; COMPLEX_SUB_0] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LE_REFL; CX_INJ] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= N ==> ~(N = 0)`; REAL_ENTIRE] THEN
  REWRITE_TAC[REAL_MUL_RZERO] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    ASM_SIMP_TAC[INTEGER_CLOSED; LE_REFL];
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Of ABC/abc_app_langevin.ml: the radical of the values of a polynomial.    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_LANGEVIN = prove
 (`!(a:num->real) d e.
     2 <= d /\ (!i. integer(a i)) /\ ~(a d = &0) /\
     ~(?z. vsum(0..d) (\i. Cx(a i) * z pow i) = Cx(&0) /\
           vsum(1..d) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0)) /\
     &0 < e
     ==> ?c. &0 < c /\
             !n m:num. &m = abs(sum(0..d) (\i. a i * &n pow i)) /\ ~(m = 0)
                       ==> c * &n rpow (&d - &1 - e) <= &(abc_radical m)`,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC ABC_APP_LANGEVIN_FORM THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\i. if i <= d then (a:num->real) i else &0`; `d + 1`; `e:real`]) THEN
  REWRITE_TAC[ARITH_RULE `~(d + 1 <= d)`; ADD_SUB; LE_REFL] THEN
  REWRITE_TAC[GSYM ADD1; VSUM_CLAUSES_NUMSEG; SUM_CLAUSES_NUMSEG; LE_0;
              ARITH_RULE `1 <= SUC d`; ARITH_RULE `~(SUC d <= d)`] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_LZERO; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID; REAL_ADD_RID] THEN
  SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `m:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&n:int`; `&1:int`; `m:num`]) THEN
  ASM_REWRITE_TAC[INT_ABS_NUM; int_of_num_th; REAL_POW_ONE; REAL_MUL_RID;
    INTEGER_RULE `coprime(x:int,&1)`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC;
              REAL_ARITH `(&d + &1) - &2 - e = &d - &1 - e`] THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[REAL_ARITH `max (&0) (&1) = &1`; RPOW_ONE; RPOW_ZERO] THEN
    MP_TAC(SPEC `abc_radical m` REAL_POS) THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_ARITH `&1 <= x ==> max x (&1) = x`; REAL_OF_NUM_LE;
                 LE_1]]);;

prioritize_real();;
prioritize_num();;
