(* ========================================================================= *)
(* Polynomial toolkit for the Belyi cluster of the abc                       *)
(* applications (Belyi maps on P^1, Langevin).                               *)
(*                                                                           *)
(* Encoding. A polynomial is a coefficient sequence c:num->real with a      *)
(* degree bound n, evaluated as the complex polynomial function            *)
(*   z |-> vsum(0..n) of Cx(c i) z^i                                       *)
(* (the encoding of Baker/);                                                 *)
(* its exact degree is n when c n is nonzero. Its derivative is written     *)
(* vsum(1..n) of Cx(i c i) z^(i - 1), and the polynomial is squarefree      *)
(* when it has no common complex zero with its derivative. The binary form *)
(* of formal degree n with the same coefficients is the real function      *)
(*   (x,y) |-> sum(0..n) of c i x^i y^(n - i).                             *)
(* The HOL-only predicate abc_app_ratpoly n f says that f:complex->complex *)
(* is such a function of degree at most n with rational coefficients.      *)
(*                                                                           *)
(* Contents (all statements are interfaces of the Belyi cluster, the files   *)
(* ABC/abc_app_belyi*.ml).                                                   *)
(* - Coefficient level: ABC_APP_POLY_HAS_DERIVATIVE, ABC_APP_POLY_DERIVATIVE *)
(*   (the derivative of a polynomial function), ABC_APP_POLY_CX (real and   *)
(*   complex evaluation agree at real points), ABC_APP_POLY_FORM (a form is *)
(*   y^n times the polynomial at x/y), ABC_APP_POLY_CLEAR_DENOMINATORS.      *)
(* - Closure of abc_app_ratpoly: ABC_APP_RATPOLY_POLY, _MONO, _CONST, _ID,  *)
(*   _ADD, _SUB, _CMUL, _MUL, _POW, _COMPOSE, _HOLOMORPHIC,                 *)
(*   _DERIVATIVE_COMPOSE (chain rule), _VALUE (rational values at rational  *)
(*   points), _DEGREE and _DEGREE_NONCONSTANT (the exact degree),           *)
(*   _NONCONSTANT_COMPOSE.                                                   *)
(* - Division over Q and divisibility: ABC_APP_RATPOLY_DIVISION (division   *)
(*   with remainder), _DIVIDES_ZERO_ORDER (divisibility from the zero       *)
(*   orders of Multivariate/cauchy.ml), _DIVIDES_SQUAREFREE (a              *)
(*   squarefree polynomial divides every polynomial vanishing at its roots), *)
(*   _DIVIDES_POW (a polynomial of exact degree m divides the m-th power of *)
(*   every polynomial vanishing at its roots).                               *)
(* Uses: Multivariate/cauchy.ml (zero_order,                                 *)
(* NSUM_ZERO_ORDER_COMPLEX_POLYFUN, FTA), Multivariate/complex_algebra.ml    *)
(* (COMPLEX_POLYFUN_EQ_0, COMPLEX_POLYFUN_ROOTBOUND), Baker/algebraic.ml     *)
(* (COMPLEX_POLYFUN_EQ, COMPLEX_POLYFUN_FACTOR, CPRODUCT_LINEAR_POLYFUN, for *)
(* the files that need this file), ABC/abc_polar_linear_reduction.ml         *)
(* (ABC_POLAR_RATIONAL_COMMON_DENOM, a common denominator of finitely many   *)
(* rational numbers), Baker/lemmas.ml (COMPLEX_POLYFUN_TRUNCATE,             *)
(* VSUM_POLY_SHIFT; COMPLEX_SUBRING_POLY_DIVISION_DEGREE, the division with  *)
(* remainder by a monic polynomial over a subring of C, used for the subring *)
(* QinC of 100/transcendence.ml).                                            *)
(* Priority: real (the coefficients are real numbers).                       *)
(*                                                                           *)
(* Internal lemmas (proved here, reusable): ABC_APP_POLY_EXACT_DEGREE (drop  *)
(* zero top coefficients), ABC_APP_POLY_EXTEND (zero extension),             *)
(* ABC_APP_POLY_MONOMIAL, ABC_APP_POLY_SUB_CONST,                            *)
(* ABC_APP_POLY_SUB_CONST_REAL (P - w as a polynomial),                      *)
(* ABC_APP_POLY_DERIVATIVE_SHIFT (the derivative reindexed to 0..n - 1),     *)
(* ABC_APP_POLY_HOLOMORPHIC, ABC_APP_POLY_ROOT_FACTS (finite roots, zero     *)
(* orders summing to the degree, not eventually zero, order at least 1 at a  *)
(* root), ABC_APP_POLY_ZERO_ORDER_GE,                                        *)
(* ABC_APP_POLY_ZERO_ORDER_LEMMA (a polynomial of degree below m vanishing   *)
(* to the orders of a polynomial of exact degree m is zero),                 *)
(* ABC_APP_RATPOLY_VSUM, ABC_APP_RATPOLY_NOT_EVENTUALLY_ZERO,                *)
(* ABC_APP_BELYI_QINC_CX, ABC_APP_BELYI_QINC_REAL (QinC versus the rational  *)
(* reals).                                                                   *)
(* ========================================================================= *)
(* Pruned for this repository: 40 of the 51 theorems of this file are kept.  *)

type_invention_error := false;;
needs "ABC/abc_app_lib.ml";;
needs "Baker/algebraic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Rational polynomial functions of bounded degree.                          *)
(* ------------------------------------------------------------------------- *)

let abc_app_ratpoly = new_definition
 `abc_app_ratpoly n (f:complex->complex) <=>
        ?c:num->real. (!i. rational(c i)) /\
                      !z. f z = vsum(0..n) (\i. Cx(c i) * z pow i)`;;

(* ------------------------------------------------------------------------- *)
(* Coefficient-level lemmas.                                                 *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POLY_HAS_DERIVATIVE = prove
 (`!(c:num->real) n z.
        ((\w. vsum(0..n) (\i. Cx(c i) * w pow i)) has_complex_derivative
         vsum(1..n) (\i. Cx(&i * c i) * z pow (i - 1))) (at z)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INST
   [`\i. Cx(&i * (c:num->real) i) * z pow (i - 1)`,`f':num->complex`]
   (ISPECL [`\i w. Cx((c:num->real) i) * w pow i`; `at(z:complex)`; `0..n`]
     HAS_COMPLEX_DERIVATIVE_VSUM)) THEN
  SIMP_TAC[MATCH_MP VSUM_CLAUSES_LEFT (SPEC `n:num` LE_0); FINITE_NUMSEG;
    REAL_MUL_LZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; ADD_CLAUSES] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  COMPLEX_DIFF_TAC THEN REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING);;

let ABC_APP_POLY_DERIVATIVE = prove
 (`!(c:num->real) n z.
        complex_derivative (\w. vsum(0..n) (\i. Cx(c i) * w pow i)) z =
        vsum(1..n) (\i. Cx(&i * c i) * z pow (i - 1))`,
  ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DERIVATIVE; ABC_APP_POLY_HAS_DERIVATIVE]);;

let ABC_APP_POLY_DERIVATIVE_SHIFT = prove
 (`!(c:num->real) n z.
        1 <= n
        ==> vsum(1..n) (\i. Cx(&i * c i) * z pow (i - 1)) =
            vsum(0..n-1) (\i. Cx(&(i + 1) * c(i + 1)) * z pow i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1..n = (0 + 1)..((n - 1) + 1)` SUBST1_TAC THENL
   [BINOP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VSUM_OFFSET; ADD_SUB]);;

let ABC_APP_POLY_CX = prove
 (`!(c:num->real) n x.
        vsum(0..n) (\i. Cx(c i) * Cx x pow i) =
        Cx(sum(0..n) (\i. c i * x pow i))`,
  REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; VSUM_CX]);;

let ABC_APP_POLY_FORM = prove
 (`!(c:num->real) n x y.
        ~(y = &0)
        ==> sum(0..n) (\i. c i * x pow i * y pow (n - i)) =
            y pow n * sum(0..n) (\i. c i * (x / y) pow i)`,
  ASM_SMT_TAC[SUM_LMUL; SUM_EQ_NUMSEG; REAL_POW_SUB; REAL_POW_DIV]);;

let ABC_APP_POLY_CLEAR_DENOMINATORS = prove
 (`!(c:num->real) n.
        (!i. i <= n ==> rational(c i))
        ==> ?D. integer D /\ &1 <= D /\ !i. i <= n ==> integer(D * c i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `IMAGE (c:num->real) (0..n)` ABC_POLAR_RATIONAL_COMMON_DENOM) THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG; FORALL_IN_IMAGE; IN_NUMSEG;
               LE_0] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `abs d:real` THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; REAL_ABS_INTEGER_LEMMA] THEN
  ASM_MESON_TAC[INTEGER_CLOSED;
    REAL_ARITH `abs d * x = d * x \/ abs d * x = --(d * x)`]);;

(* ------------------------------------------------------------------------- *)
(* Closure properties of abc_app_ratpoly.                                    *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POLY_EXTEND = prove
 (`!(c:num->real) m n z.
        m <= n
        ==> vsum(0..n) (\i. Cx(if i <= m then c i else &0) * z pow i) =
            vsum(0..m) (\i. Cx(c i) * z pow i)`,
  REWRITE_TAC[MESON[] `Cx(if p then x else y) = if p then Cx x else Cx y`] THEN
  MATCH_ACCEPT_TAC COMPLEX_POLYFUN_TRUNCATE);;

let ABC_APP_POLY_MONOMIAL = prove
 (`!k n (a:real) z.
        k <= n
        ==> vsum(0..n) (\i. Cx(if i = k then a else &0) * z pow i) =
            Cx a * z pow k`,
  SIMP_TAC[COND_RAND; COND_RATOR; COMPLEX_MUL_LZERO; VSUM_DELTA_FUN;
    IN_NUMSEG; LE_0]);;

let ABC_APP_RATPOLY_POLY = prove
 (`!(c:num->real) n.
        (!i. i <= n ==> rational(c i))
        ==> abc_app_ratpoly n (\z. vsum(0..n) (\i. Cx(c i) * z pow i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  EXISTS_TAC `\i. if i <= n then (c:num->real) i else &0` THEN
  ASM_SMT_TAC[ABC_APP_POLY_EXTEND; RATIONAL_NUM]);;

let ABC_APP_RATPOLY_MONO = prove
 (`!m n (f:complex->complex).
        abc_app_ratpoly m f /\ m <= n ==> abc_app_ratpoly n f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `\i. if i <= m then (c:num->real) i else &0` THEN
  ASM_SMT_TAC[ABC_APP_POLY_EXTEND; RATIONAL_NUM]);;

let ABC_APP_RATPOLY_CONST = prove
 (`!n a. rational a ==> abc_app_ratpoly n (\z. Cx a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  EXISTS_TAC `\i. if i = 0 then (a:real) else &0` THEN
  ASM_SMT_TAC[ABC_APP_POLY_MONOMIAL; complex_pow; COMPLEX_MUL_RID; RATIONAL_NUM]);;

let ABC_APP_RATPOLY_ID = prove
 (`!n. 1 <= n ==> abc_app_ratpoly n (\z. z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  EXISTS_TAC `\i. if i = 1 then &1 else &0` THEN
  ASM_SMT_TAC[ABC_APP_POLY_MONOMIAL; COMPLEX_POW_1; COMPLEX_MUL_LID; RATIONAL_NUM]);;

let ABC_APP_RATPOLY_ADD = prove
 (`!n (f:complex->complex) g.
        abc_app_ratpoly n f /\ abc_app_ratpoly n g
        ==> abc_app_ratpoly n (\z. f z + g z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `d:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\i. (c:num->real) i + d i` THEN
  ASM_SIMP_TAC[RATIONAL_ADD; CX_ADD; COMPLEX_ADD_RDISTRIB; VSUM_ADD_NUMSEG]);;

let ABC_APP_RATPOLY_SUB = prove
 (`!n (f:complex->complex) g.
        abc_app_ratpoly n f /\ abc_app_ratpoly n g
        ==> abc_app_ratpoly n (\z. f z - g z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `d:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\i. (c:num->real) i - d i` THEN
  ASM_SIMP_TAC[RATIONAL_SUB; CX_SUB; COMPLEX_SUB_RDISTRIB; VSUM_SUB_NUMSEG]);;

let ABC_APP_RATPOLY_CMUL = prove
 (`!n a (f:complex->complex).
        rational a /\ abc_app_ratpoly n f
        ==> abc_app_ratpoly n (\z. Cx a * f z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\i. (a:real) * (c:num->real) i` THEN
  ASM_SIMP_TAC[RATIONAL_MUL; CX_MUL; GSYM COMPLEX_MUL_ASSOC;
               VSUM_COMPLEX_LMUL; FINITE_NUMSEG]);;

let ABC_APP_RATPOLY_VSUM = prove
 (`!N (h:A->complex->complex) s.
        FINITE s /\ (!i. i IN s ==> abc_app_ratpoly N (h i))
        ==> abc_app_ratpoly N (\z. vsum s (\i. h i z))`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; ABC_APP_RATPOLY_CONST; RATIONAL_NUM];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
    ASM_SMT_TAC[ABC_APP_RATPOLY_ADD]]);;

let ABC_APP_RATPOLY_MUL = prove
 (`!m n (f:complex->complex) g.
        abc_app_ratpoly m f /\ abc_app_ratpoly n g
        ==> abc_app_ratpoly (m + n) (\z. f z * g z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [abc_app_ratpoly] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC ABC_APP_RATPOLY_VSUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_APP_RATPOLY_CMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABC_APP_RATPOLY_MONO THEN EXISTS_TAC `i + n:num` THEN
  ASM_REWRITE_TAC[LE_ADD_RCANCEL] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [abc_app_ratpoly]) THEN
  ASM_REWRITE_TAC[GSYM VSUM_POLY_SHIFT; GSYM(MESON[]
   `Cx(if p then x else y) = if p then Cx x else Cx y`)] THEN
  MATCH_MP_TAC ABC_APP_RATPOLY_POLY THEN ASM_MESON_TAC[RATIONAL_NUM]);;

let ABC_APP_RATPOLY_POW = prove
 (`!n k (f:complex->complex).
        abc_app_ratpoly n f ==> abc_app_ratpoly (n * k) (\z. f z pow k)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[complex_pow; ABC_APP_RATPOLY_CONST;
    RATIONAL_NUM; MULT_SUC; ABC_APP_RATPOLY_MUL]);;

let ABC_APP_RATPOLY_COMPOSE = prove
 (`!m n (f:complex->complex) g.
        abc_app_ratpoly m f /\ abc_app_ratpoly n g
        ==> abc_app_ratpoly (m * n) (\z. f(g z))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [abc_app_ratpoly] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABC_APP_RATPOLY_VSUM THEN REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  MATCH_MP_TAC ABC_APP_RATPOLY_CMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABC_APP_RATPOLY_MONO THEN EXISTS_TAC `n * i:num` THEN
  ASM_SMT_TAC[ABC_APP_RATPOLY_POW; MULT_SYM; LE_MULT_LCANCEL]);;

let ABC_APP_RATPOLY_HOLOMORPHIC = prove
 (`!n (f:complex->complex).
        abc_app_ratpoly n f ==> f holomorphic_on (:complex)`,
  REWRITE_TAC[abc_app_ratpoly; GSYM FUN_EQ_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_COMPLEX_POLYFUN]);;

let ABC_APP_RATPOLY_DERIVATIVE_COMPOSE = prove
 (`!m n (f:complex->complex) g z.
        abc_app_ratpoly m f /\ abc_app_ratpoly n g
        ==> complex_derivative (\w. f(g w)) z =
            complex_derivative f (g z) * complex_derivative g z`,
  ASM_SMT_TAC[o_DEF; COMPLEX_DERIVATIVE_CHAIN; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT;
    OPEN_UNIV; ABC_APP_RATPOLY_HOLOMORPHIC]);;

let ABC_APP_RATPOLY_VALUE = prove
 (`!n (f:complex->complex) r.
        abc_app_ratpoly n f /\ rational r ==> ?s. rational s /\ f(Cx r) = Cx s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  EXISTS_TAC `sum(0..n) (\i. (c:num->real) i * r pow i)` THEN
  ASM_SIMP_TAC[ABC_APP_POLY_CX; RATIONAL_SUM; RATIONAL_MUL; RATIONAL_POW]);;

let ABC_APP_POLY_EXACT_DEGREE = prove
 (`!(e:num->complex) n.
        ~(!i. i IN 0..n ==> e i = Cx(&0))
        ==> ?N. N <= n /\ ~(e N = Cx(&0)) /\
                !z. vsum(0..n) (\i. e i * z pow i) =
                    vsum(0..N) (\i. e i * z pow i)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; IN_NUMSEG; LE_0] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `\i. i <= n /\ ~((e:num->complex) i = Cx(&0))` num_MAX) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `N:num` THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC VSUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_NUMSEG; LE_0] THEN
  ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_VEC_0]);;

let ABC_APP_RATPOLY_DEGREE = prove
 (`!n (f:complex->complex).
        abc_app_ratpoly n f /\ ~(!z. f z = Cx(&0))
        ==> ?N (c:num->real).
              N <= n /\ (!i. rational(c i)) /\ ~(c N = &0) /\
              !z. f z = vsum(0..N) (\i. Cx(c i) * z pow i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)
    MP_TAC) THEN
  ASM_REWRITE_TAC[COMPLEX_POLYFUN_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\i. Cx((c:num->real) i)`; `n:num`]
    ABC_APP_POLY_EXACT_DEGREE) THEN
  ASM_SMT_TAC[]);;

let ABC_APP_RATPOLY_DEGREE_NONCONSTANT = prove
 (`!n (f:complex->complex).
        abc_app_ratpoly n f /\ ~(?k. !z. f z = k)
        ==> ?N (c:num->real).
              1 <= N /\ N <= n /\ (!i. rational(c i)) /\ ~(c N = &0) /\
              !z. f z = vsum(0..N) (\i. Cx(c i) * z pow i)`,
  ASM_SMT_TAC[ABC_APP_RATPOLY_DEGREE; VSUM_SING_NUMSEG; complex_pow]);;

let ABC_APP_POLY_SUB_CONST = prove
 (`!(c:num->complex) n w z.
        vsum(0..n) (\i. (if i = 0 then c 0 - w else c i) * z pow i) =
        vsum(0..n) (\i. c i * z pow i) - w`,
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES; complex_pow;
    ARITH_RULE `1 <= i ==> ~(i = 0)`] THEN
  CONV_TAC COMPLEX_RING);;

let ABC_APP_RATPOLY_NONCONSTANT_COMPOSE = prove
 (`!m n (f:complex->complex) g.
        abc_app_ratpoly m f /\ abc_app_ratpoly n g /\
        ~(?k. !z. f z = k) /\ ~(?k. !z. g z = k)
        ==> ~(?k. !z. f(g z) = k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `g:complex->complex`]
    ABC_APP_RATPOLY_DEGREE_NONCONSTANT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` (X_CHOOSE_THEN `c:num->real`
    STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `~(?k. !z. (f:complex->complex) z = k)` THEN
  REWRITE_TAC[] THEN EXISTS_TAC `k:complex` THEN X_GEN_TAC `w:complex` THEN
  MP_TAC(ISPECL [`\i. if i = 0 then Cx((c:num->real) 0) - w else Cx(c i)`;
                 `N:num`] FTA) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[IN_NUMSEG; CX_INJ];
    DISCH_THEN(X_CHOOSE_THEN `z:complex` MP_TAC)] THEN
  SIMP_TAC[ABC_APP_POLY_SUB_CONST; COMPLEX_SUB_0] THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rational numbers inside C as the subring QinC.                       *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_BELYI_QINC_CX = prove
 (`!x. Cx x IN QinC <=> rational x`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[QinC; IN_ELIM_THM] THEN
    ASM_SMT_TAC[CX_MUL; CX_INJ; REAL_EQ_RDIV_EQ;
     RATIONAL_DIV; RATIONAL_INTEGER; INTEGER_REAL_OF_INT;
     RATIONAL_NUM];
    ASM_SMT_TAC[RATIONAL_ALT; CX_NEG; CX_DIV; neg_in_QinC; num_over_num_in_QinC]]);;

let ABC_APP_BELYI_QINC_REAL = prove
 (`!z. z IN QinC <=> ?x. rational x /\ z = Cx x`,
  GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[QinC; IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXISTS_TAC `real_of_int i / &d` THEN
    SIMP_TAC[RATIONAL_DIV; RATIONAL_INTEGER; INTEGER_REAL_OF_INT;
             RATIONAL_NUM; CX_DIV] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN UNDISCH_TAC `~(d = 0)` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    STRIP_TAC THEN ASM_REWRITE_TAC[ABC_APP_BELYI_QINC_CX]]);;

(* ------------------------------------------------------------------------- *)
(* Division with remainder over Q, exact quotients and divisibility.         *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_RATPOLY_DIVISION = prove
 (`!n (f:complex->complex) (a:num->real) m.
        abc_app_ratpoly n f /\ 1 <= m /\ (!i. rational(a i)) /\ ~(a m = &0)
        ==> ?q r. abc_app_ratpoly (n - m) q /\ abc_app_ratpoly (m - 1) r /\
                  !z. f z = vsum(0..m) (\i. Cx(a i) * z pow i) * q z + r z`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(n:num) < m` THENL
   [MAP_EVERY EXISTS_TAC [`\z:complex. Cx(&0)`; `f:complex->complex`] THEN
    SIMP_TAC[ABC_APP_RATPOLY_CONST; RATIONAL_NUM; COMPLEX_MUL_RZERO;
             COMPLEX_ADD_LID] THEN
    ASM_SMT_TAC[ABC_APP_RATPOLY_MONO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [abc_app_ratpoly]) THEN
  MP_TAC(ISPECL [`QinC`; `m:num`; `\k. Cx((a:num->real) k / a m)`]
    COMPLEX_SUBRING_POLY_DIVISION_DEGREE) THEN
  ASM_SIMP_TAC[QinC_subring_complex; ABC_APP_BELYI_QINC_CX; RATIONAL_DIV;
    REAL_DIV_REFL] THEN
  DISCH_THEN(MP_TAC o SPECL [`n - m:num`; `\k. Cx((c:num->real) k)`]) THEN
  ASM_SIMP_TAC[ABC_APP_BELYI_QINC_CX;
    ARITH_RULE `~(n < m) ==> m + n - m:num = n`] THEN
  REWRITE_TAC[ABC_APP_BELYI_QINC_REAL; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:num->complex` (X_CHOOSE_THEN `r:num->complex`
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `qq:num->real`)
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `rr:num->real`) ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC
   [`\z. vsum(0..n-m) (\k. Cx((qq:num->real) k / a m) * z pow k)`;
    `\z. vsum(0..m-1) (\k. Cx((rr:num->real) k) * z pow k)`] THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_POLY; RATIONAL_DIV] THEN
  X_GEN_TAC `z:complex` THEN
  ASM_SIMP_TAC[CX_DIV; complex_div; COMPLEX_RING `(x * i) * p:complex = i * x * p`;
    VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
   [COMPLEX_RING `q * i * p:complex = p * i * q`] THEN
  REWRITE_TAC[]);;

let ABC_APP_POLY_HOLOMORPHIC = prove
 (`!(c:num->complex) n.
        (\z. vsum(0..n) (\i. c i * z pow i)) holomorphic_on (:complex)`,
  REWRITE_TAC[HOLOMORPHIC_ON_COMPLEX_POLYFUN]);;

let ABC_APP_POLY_ZERO_ORDER_GE = prove
 (`!(f:complex->complex) z e.
        f holomorphic_on (:complex) /\
        ~(eventually (\w. f w = Cx(&0)) (at z)) /\
        (!k. k < e ==> higher_complex_derivative k f z = Cx(&0))
        ==> e <= zero_order f z`,
  ASM_SMT_TAC[HIGHER_COMPLEX_DERIVATIVE_ZERO_ORDER; OPEN_UNIV]);;

let ABC_APP_RATPOLY_NOT_EVENTUALLY_ZERO = prove
 (`!n (f:complex->complex) z.
        abc_app_ratpoly n f /\ ~(!w. f w = Cx(&0))
        ==> ~(eventually (\w. f w = Cx(&0)) (at z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[abc_app_ratpoly] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC)
    MP_TAC) THEN
  ASM_REWRITE_TAC[COMPLEX_POLYFUN_EVENTUALLY_ZERO; COMPLEX_POLYFUN_EQ_0]);;

let ABC_APP_POLY_ROOT_FACTS = prove
 (`!(c:num->real) n.
        ~(c n = &0)
        ==> FINITE {z | vsum(0..n) (\i. Cx(c i) * z pow i) = Cx(&0)} /\
            nsum {z | vsum(0..n) (\i. Cx(c i) * z pow i) = Cx(&0)}
                 (zero_order (\z. vsum(0..n) (\i. Cx(c i) * z pow i))) = n /\
            (!z. ~(eventually (\w. vsum(0..n) (\i. Cx(c i) * w pow i) = Cx(&0))
                   (at z))) /\
            (!z. vsum(0..n) (\i. Cx(c i) * z pow i) = Cx(&0)
                 ==> 1 <= zero_order (\z. vsum(0..n) (\i. Cx(c i) * z pow i)) z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(!i. i IN 0..n ==> Cx((c:num->real) i) = Cx(&0))`
  ASSUME_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[IN_NUMSEG; LE_0; LE_REFL; CX_INJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_POLYFUN_EVENTUALLY_ZERO] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_POLYFUN_ROOTBOUND];
    ASM_SIMP_TAC[NSUM_ZERO_ORDER_COMPLEX_POLYFUN; CX_INJ];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[ARITH_RULE `1 <= k <=> ~(k = 0)`] THEN
    MP_TAC(ISPECL [`\z. vsum(0..n) (\i. Cx((c:num->real) i) * z pow i)`;
                   `(:complex)`; `z:complex`] ZERO_ORDER_EQ_0) THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; ABC_APP_POLY_HOLOMORPHIC;
      COMPLEX_POLYFUN_EVENTUALLY_ZERO]]);;

let ABC_APP_POLY_ZERO_ORDER_LEMMA = prove
 (`!(A:complex->complex) (R:complex->complex) (a:num->real) (e:num->real) m d.
        (!z. A z = vsum(0..m) (\i. Cx(a i) * z pow i)) /\ ~(a m = &0) /\
        (!z. R z = vsum(0..d) (\i. Cx(e i) * z pow i)) /\ ~(e d = &0) /\
        d < m /\
        (!z. A z = Cx(&0) ==> zero_order A z <= zero_order R z)
        ==> F`,
  REPEAT STRIP_TAC THEN
  REPLICATE_TAC 2 (FIRST_X_ASSUM(SUBST_ALL_TAC o
    GEN_REWRITE_RULE I [GSYM FUN_EQ_THM])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  MP_TAC(SPECL [`a:num->real`; `m:num`] ABC_APP_POLY_ROOT_FACTS) THEN
  MP_TAC(SPECL [`e:num->real`; `d:num`] ABC_APP_POLY_ROOT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `SA = {z | vsum(0..m) (\i. Cx((a:num->real) i) * z pow i) =
                        Cx(&0)}` THEN
  ABBREV_TAC `SR = {z | vsum(0..d) (\i. Cx((e:num->real) i) * z pow i) =
                        Cx(&0)}` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(SA:complex->bool) SUBSET SR` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["SA"; "SR"] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[ZERO_ORDER_NONZERO;
                  ARITH_RULE `1 <= a /\ a <= b ==> ~(b = 0)`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nsum SA (zero_order (\z. vsum(0..m) (\i. Cx((a:num->real) i) * z pow i))) <=
    nsum SA (zero_order (\z. vsum(0..d) (\i. Cx((e:num->real) i) * z pow i)))`
  MP_TAC THENL
   [MATCH_MP_TAC NSUM_LE THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "SA" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[NSUM_SUBSET_SIMPLE]);;

let ABC_APP_RATPOLY_DIVIDES_ZERO_ORDER = prove
 (`!n (f:complex->complex) (a:num->real) m.
        abc_app_ratpoly n f /\ (!i. rational(a i)) /\ ~(a m = &0) /\
        (!z. zero_order (\w. vsum(0..m) (\i. Cx(a i) * w pow i)) z <=
             zero_order f z)
        ==> ?q. abc_app_ratpoly (n - m) q /\
                !z. f z = vsum(0..m) (\i. Cx(a i) * z pow i) * q z`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    EXISTS_TAC `\z. Cx(inv((a:num->real) 0)) * (f:complex->complex) z` THEN
    ASM_SIMP_TAC[ABC_APP_RATPOLY_CMUL; RATIONAL_INV; SUB_0] THEN
    ASM_SMT_TAC[VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID; COMPLEX_MUL_ASSOC;
      CX_MUL; REAL_MUL_RINV; COMPLEX_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABC_APP_RATPOLY_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:complex->complex`
   (X_CHOOSE_THEN `r:complex->complex` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `q:complex->complex` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!z. (r:complex->complex) z = Cx(&0)`
   (fun th -> REWRITE_TAC[th; COMPLEX_ADD_RID]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m - 1`; `r:complex->complex`] ABC_APP_RATPOLY_DEGREE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:num` (X_CHOOSE_THEN `e:num->real`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC ABC_APP_POLY_ZERO_ORDER_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`\w. vsum(0..m) (\i. Cx((a:num->real) i) * w pow i)`;
    `r:complex->complex`; `a:num->real`; `e:num->real`; `m:num`; `d:num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC ABC_APP_POLY_ZERO_ORDER_GE THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ABC_APP_RATPOLY_HOLOMORPHIC];
    ASM_SIMP_TAC[ABC_APP_RATPOLY_NOT_EVENTUALLY_ZERO];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [GSYM FUN_EQ_THM] o
    GEN_REWRITE_RULE BINDER_CONV
     [COMPLEX_RING `f = a + r <=> r = f - a:complex`]) THEN
  (let univ th = REWRITE_RULE[OPEN_UNIV; IN_UNIV]
     (INST [`(:complex)`,`s:complex->bool`] (SPEC_ALL th)) in
   ASM_SIMP_TAC[univ HIGHER_COMPLEX_DERIVATIVE_SUB;
     univ HIGHER_COMPLEX_DERIVATIVE_MUL; ABC_APP_RATPOLY_HOLOMORPHIC;
     HOLOMORPHIC_ON_MUL; ABC_APP_POLY_HOLOMORPHIC]) THEN
  ASM_SMT_TAC[COMPLEX_SUB_LZERO; COMPLEX_NEG_EQ_0;
    COMPLEX_VEC_0; VSUM_EQ_0; IN_NUMSEG; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
    HIGHER_COMPLEX_DERIVATIVE_LT_ZERO_ORDER]);;

let ABC_APP_RATPOLY_DIVIDES_SQUAREFREE = prove
 (`!n (f:complex->complex) (a:num->real) m.
        abc_app_ratpoly n f /\ (!i. rational(a i)) /\ ~(a m = &0) /\
        ~(?z. vsum(0..m) (\i. Cx(a i) * z pow i) = Cx(&0) /\
              vsum(1..m) (\i. Cx(&i * a i) * z pow (i - 1)) = Cx(&0)) /\
        (!z. vsum(0..m) (\i. Cx(a i) * z pow i) = Cx(&0) ==> f z = Cx(&0))
        ==> ?q. abc_app_ratpoly (n - m) q /\
                !z. f z = vsum(0..m) (\i. Cx(a i) * z pow i) * q z`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `!z. (f:complex->complex) z = Cx(&0)` THENL
   [EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_SIMP_TAC[ABC_APP_RATPOLY_CONST; RATIONAL_NUM; COMPLEX_MUL_RZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_APP_RATPOLY_DIVIDES_ZERO_ORDER THEN ASM_SMT_TAC[ZERO_ORDER_NONZERO;
    ZERO_ORDER_SIMPLE_ZERO; ABC_APP_POLY_DERIVATIVE; ZERO_ORDER_EQ_0;
    OPEN_UNIV; ABC_APP_RATPOLY_HOLOMORPHIC; ABC_APP_RATPOLY_NOT_EVENTUALLY_ZERO]);;

let ABC_APP_RATPOLY_DIVIDES_POW = prove
 (`!n (f:complex->complex) (a:num->real) m.
        abc_app_ratpoly n f /\ (!i. rational(a i)) /\ ~(a m = &0) /\
        (!z. vsum(0..m) (\i. Cx(a i) * z pow i) = Cx(&0) ==> f z = Cx(&0))
        ==> ?q. abc_app_ratpoly (n * m - m) q /\
                !z. f z pow m = vsum(0..m) (\i. Cx(a i) * z pow i) * q z`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `~(m = 0) /\ (!z. (f:complex->complex) z = Cx(&0))` THENL
   [EXISTS_TAC `\z:complex. Cx(&0)` THEN
    ASM_SIMP_TAC[ABC_APP_RATPOLY_CONST; RATIONAL_NUM; COMPLEX_MUL_RZERO;
                 COMPLEX_POW_ZERO];
    ALL_TAC] THEN
  MATCH_MP_TAC ABC_APP_RATPOLY_DIVIDES_ZERO_ORDER THEN
  ASM_SIMP_TAC[ABC_APP_RATPOLY_POW] THEN X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `vsum(0..m) (\i. Cx((a:num->real) i) * z pow i) = Cx(&0)`
  THENL
   [ALL_TAC;
    ASM_SMT_TAC[ZERO_ORDER_NONZERO]] THEN
  TRANS_TAC LE_TRANS `m:num` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`a:num->real`; `m:num`] ABC_APP_POLY_ROOT_FACTS) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o CONJUNCT1)) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM NSUM_SING] THEN
    ASM_SIMP_TAC[NSUM_SUBSET_SIMPLE; SING_SUBSET; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `(:complex)`; `z:complex`; `m:num`]
    ZERO_ORDER_POW) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ABC_APP_RATPOLY_HOLOMORPHIC;
                  ABC_APP_RATPOLY_NOT_EVENTUALLY_ZERO; VSUM_SING_NUMSEG; complex_pow;
                    COMPLEX_MUL_RID; CX_INJ];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_RULE `m <= m * k <=> m * 1 <= m * k`; LE_MULT_LCANCEL;
    ARITH_RULE `1 <= k <=> ~(k = 0)`] THEN ASM_SMT_TAC[ZERO_ORDER_EQ_0; OPEN_UNIV;
      ABC_APP_RATPOLY_HOLOMORPHIC; ABC_APP_RATPOLY_NOT_EVENTUALLY_ZERO]);;

(* ------------------------------------------------------------------------- *)
(* A further fact for the count file (internal, reusable).                   *)
(* ------------------------------------------------------------------------- *)

let ABC_APP_POLY_SUB_CONST_REAL = prove
 (`!(c:num->real) n w z.
        vsum(0..n) (\i. Cx(if i = 0 then c 0 - w else c i) * z pow i) =
        vsum(0..n) (\i. Cx(c i) * z pow i) - Cx w`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\i. Cx((c:num->real) i)`; `n:num`; `Cx w`; `z:complex`]
    ABC_APP_POLY_SUB_CONST) THEN
  REWRITE_TAC[COND_RAND; CX_SUB]);;
