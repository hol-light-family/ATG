(* ========================================================================= *)
(* The q-expansion principle on the Fermat model of X_0(64): a modular       *)
(* function for Gamma_0(64) whose expansion at +i oo has its coefficients in *)
(* a module of complex numbers is a Laurent polynomial in the theta          *)
(* coordinates with coefficients in the same module.                         *)
(*                                                                           *)
(* The functions s = fermat_s and t = fermat_t of Modular/fermat_theta.ml    *)
(* satisfy s^4 + t^4 = 1, have no zeros on the upper half-plane and are      *)
(* invariant under Gamma_0(64) = congruence_subgroup_0 64. Below,            *)
(* q = nome (&1) z = exp(2 pi i z), and a function f is the sum of a series  *)
(* with coefficients a(n) on a half-plane b < Im z if f(z) is the sum of the *)
(* a(n) q^n over n >= 0 for all z there. The coordinates have such series    *)
(* with integer coefficients on the upper half-plane (FERMAT_S_QSERIES,      *)
(* FERMAT_T_QSERIES of Modular/fermat_cusps.ml), and t = 1 - 4 q^4 + ...     *)
(*                                                                           *)
(* Throughout, l is a set of complex numbers that is closed under addition   *)
(* and negation, and for the main results also under division by 2: a module *)
(* over the ring Z[1/2].                                                     *)
(*                                                                           *)
(* Main results. Let G be holomorphic on the upper half-plane, invariant     *)
(* under Gamma_0(64) and of at most exponential growth in the height         *)
(* (halfplane_growth of Modular/halfplane_growth.ml), and let q^m G be, on   *)
(* some half-plane, the sum of a series with coefficients in l.              *)
(*   FERMAT_QEXPANSION_PRINCIPLE_GEN: for some e and d there are numbers     *)
(*     c i j in l such that on the upper half-plane                          *)
(*       (s t)^e G = the sum over i, j = 0..d of c i j s^i t^j.              *)
(*   FERMAT_QEXPANSION_PRINCIPLE: if the coefficients of q^m G are of the    *)
(*     form p x / 2^k with integers x, for a natural number p, then for some *)
(*     k, e and d there are integers c i j such that on the upper half-plane *)
(*       2^k (s t)^e G = p times the sum over i, j = 0..d of c i j s^i t^j.  *)
(*                                                                           *)
(* The steps:                                                                *)
(*   QSERIES_MODULE_MUL_INTEGER: the product of a series with coefficients   *)
(*     in l and a series with integer coefficients has its coefficients in   *)
(*     l (FQEX_QSERIES_MODULE_CMUL, FQEX_QSERIES_MODULE_SUB,                 *)
(*     FQEX_QSERIES_MODULE_VSUM, FQEX_QSERIES_MODULE_POLY: multiples by      *)
(*     elements of l, differences, finite sums, and polynomials with         *)
(*     coefficients in l in a series with integer coefficients).             *)
(*   QSERIES_QUARTER_SHIFT: if f(z + 1/4) = i^a f(z), then the coefficients  *)
(*     of f vanish except at the exponents congruent to a modulo 4.          *)
(*   FQEX_QUARTER_SPLIT: let f_0, ..., f_3 be sums of series with            *)
(*     f_a(z + 1/4) = i^(m + a) f_a(z). If f_0 + ... + f_3 has its           *)
(*     coefficients in l, so has every f_a.                                  *)
(*   FQEX_PEEL_GEN: let u = a(e) q^e + ... be the sum of a series with       *)
(*     integer coefficients, e > 0, and let a(e) x in l imply x in l. If     *)
(*     q^m u^M (c 0 + c 1 u + ... + c d u^d) has its coefficients in l,      *)
(*     then c 0, ..., c d are in l. QSERIES_PEEL is the case e = 4,          *)
(*     a(4) = 4, M = 0 for a module l over Z[1/2].                           *)
(*   FERMAT_NORMAL_FORM_MODULE: if (s t)^(4 k) G is the sum over a = 0..3 of *)
(*     s^a P_a(1 - t) for polynomials P_a with complex coefficients, and     *)
(*     q^m G has its coefficients in l, then the same holds for another k    *)
(*     with polynomials whose coefficients are in l. No other hypothesis on  *)
(*     G is needed here.                                                     *)
(*   FQEX_POLY_REFLECT: a polynomial in 1 - x of degree at most d with       *)
(*     coefficients in l is a polynomial in x of degree at most d with       *)
(*     coefficients in l.                                                    *)
(*   FERMAT_NORMAL_FORM_LAURENT: from the normal form to the double sum of   *)
(*     monomials s^i t^j.                                                    *)
(*                                                                           *)
(* Method. By FERMAT_FUNCTIONS_NORMAL_FORM of Modular/fermat_functions.ml,   *)
(* (s t)^(4 k) G is the sum over a = 0..3 of s^a P_a(u), u = 1 - t, with     *)
(* complex coefficients. The function F = q^m (s t)^(4 k) G has its          *)
(* coefficients in l, and it is the sum of the four functions                *)
(* F_a = q^m s^a P_a(u). As q(z + 1/4) = i q(z), s(z + 1/4) = i s(z) and     *)
(* t(z + 1/4) = t(z), the exponents of q in F_a are congruent to m + a       *)
(* modulo 4, so that every coefficient of F is a coefficient of exactly one  *)
(* F_a and the other coefficients of the F_a vanish: every F_a has its       *)
(* coefficients in l. Then so has s^(4 - a) t^4 F_a = q^m (s t)^4 P_a(u),    *)
(* and (s t)^4 P_a(u) = Q_a(u) for a polynomial Q_a, because s^4 = 1 - t^4.  *)
(*                                                                           *)
(* The coefficients of Q_a are now read off one by one. Since                *)
(* u = 4 q^4 + ..., the function q^m u^M (c 0 + c 1 u + ...) divided by      *)
(* q^(m + 4 M) tends to 4^M c 0 at +i oo; so its coefficients of index less  *)
(* than m + 4 M vanish, and the one of index m + 4 M is 4^M c 0. Hence c 0   *)
(* is in l, the function q^m u^(M + 1) (c 1 + c 2 u + ...) has again its     *)
(* coefficients in l, and the argument is repeated. Finally                  *)
(* (s t)^(4 k + 4) G is the sum of the s^a Q_a(1 - t), and the powers of     *)
(* 1 - t are expanded.                                                       *)
(*                                                                           *)
(* For l = p Z[1/2] the finitely many coefficients c i j with i, j <= d      *)
(* have a common denominator 2^k.                                            *)
(*                                                                           *)
(* Sources: the statement is the q-expansion principle of N. M. Katz,        *)
(* p-adic properties of modular schemes and modular forms, section 1.6, for  *)
(* the functions on X_0(64) that are regular outside the cusps; for the      *)
(* expansions in the nome, Multivariate/periodic_holomorphic.ml. The proof   *)
(* given here, by the exponents modulo 4 and a triangular system in 1 - t,   *)
(* is elementary.                                                            *)
(* ========================================================================= *)

needs "Modular/fermat_functions.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Sets of complex numbers that are closed under addition and negation: if   *)
(* not empty, they contain 0, and they contain the integer multiples and the *)
(* finite sums of their elements. If multiplication by w can be undone in    *)
(* the set, so can multiplication by the powers of w.                        *)
(* ------------------------------------------------------------------------- *)

let FQEX_MODULE_ZERO = prove
 (`!(l:complex->bool) x.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        x IN l
        ==> Cx(&0) IN l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `Cx(&0) = x + --x` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ASM_SIMP_TAC[]]);;

let FQEX_MODULE_CMUL = prove
 (`!(l:complex->bool) k x.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        integer k /\ x IN l
        ==> Cx k * x IN l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!n. Cx(&n) * x IN l` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_MUL_LZERO; FQEX_MODULE_ZERO];
      ASM_SMT_TAC[REAL_OF_NUM_SUC; CX_ADD; COMPLEX_ADD_RDISTRIB;
        COMPLEX_MUL_LID]];
    ALL_TAC] THEN
  ASM_SMT_TAC[INTEGER_CASES; CX_NEG; COMPLEX_MUL_LNEG]);;

let FQEX_MODULE_VSUM = prove
 (`!(l:complex->bool) (f:A->complex) s.
        Cx(&0) IN l /\
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        FINITE s /\ (!i. i IN s ==> f i IN l)
        ==> vsum s f IN l`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; FORALL_IN_INSERT]);;

let FQEX_MODULE_UNIT_POW = prove
 (`!(l:complex->bool) w.
        (!x. w * x IN l ==> x IN l)
        ==> !n x. w pow n * x IN l ==> x IN l`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[complex_pow; COMPLEX_MUL_LID; GSYM COMPLEX_MUL_ASSOC] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Series in the nome with coefficients in such a set l: the product with a  *)
(* series with integer coefficients (the Cauchy product), the multiple by an *)
(* element of l of a series with integer coefficients, differences and       *)
(* finite sums. A power of the nome is a series with integer coefficients    *)
(* (FCSP_CX_COND of Modular/fermat_cusps.ml moves the embedding of the real  *)
(* numbers into a conditional). Hence g times a polynomial in u with         *)
(* coefficients in l has its coefficients in l when g and u have integer     *)
(* coefficients.                                                             *)
(* ------------------------------------------------------------------------- *)

let QSERIES_MODULE_MUL_INTEGER = prove
 (`!(l:complex->bool) h f g b.
        &0 < h /\
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        (?a. (!n. a n IN l) /\
             !z. b < Im z
                 ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0))
        ==> ?a. (!n. a n IN l) /\
                !z. b < Im z
                    ==> ((\n. a n * nome h z pow n) sums f z * g z) (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:num->complex` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `a':num->real` STRIP_ASSUME_TAC))))) THEN
  EXISTS_TAC `\n. vsum (0..n) (\i. (a:num->complex) i * Cx(a' (n - i)))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FQEX_MODULE_VSUM; FINITE_NUMSEG; FQEX_MODULE_ZERO;
     COMPLEX_MUL_SYM; FQEX_MODULE_CMUL];
    MATCH_MP_TAC QSERIES_MUL THEN
    ASM_REWRITE_TAC[]]);;

let FQEX_QSERIES_MODULE_CMUL = prove
 (`!(l:complex->bool) h g b x.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        x IN l /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0))
        ==> ?a. (!n. a n IN l) /\
                !z. b < Im z
                    ==> ((\n. a n * nome h z pow n) sums x * g z) (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `\n. Cx((a:num->real) n) * x` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FQEX_MODULE_CMUL THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[COMPLEX_RING `(a * x) * q = x * a * q`] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]]);;

let FQEX_QSERIES_MODULE_SUB = prove
 (`!(l:complex->bool) h f g b.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        (?a. (!n. a n IN l) /\
             !z. b < Im z
                 ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (?a. (!n. a n IN l) /\
             !z. b < Im z
                 ==> ((\n. a n * nome h z pow n) sums g z) (from 0))
        ==> ?a. (!n. a n IN l) /\
                !z. b < Im z
                    ==> ((\n. a n * nome h z pow n) sums f z - g z) (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `a:num->complex` STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN `a':num->complex` STRIP_ASSUME_TAC)))) THEN
  EXISTS_TAC `\n. (a:num->complex) n - a' n` THEN
  REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN ASM_SIMP_TAC[complex_sub;
    SERIES_SUB]);;

let FQEX_QSERIES_MODULE_VSUM = prove
 (`!(l:complex->bool) h (f:A->complex->complex) k b.
        Cx(&0) IN l /\
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        FINITE k /\
        (!i. i IN k
             ==> ?a. (!n. a n IN l) /\
                     !z. b < Im z
                         ==> ((\n. a n * nome h z pow n) sums f i z) (from 0))
        ==> ?a. (!n. a n IN l) /\
                !z. b < Im z
                    ==> ((\n. a n * nome h z pow n) sums vsum k (\i. f i z))
                        (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_TAC `a:A->num->complex` o
      REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM])))) THEN
  EXISTS_TAC `\n. vsum k (\i. (a:A->num->complex) i n)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC FQEX_MODULE_VSUM THEN ASM_SIMP_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
    MATCH_MP_TAC SERIES_VSUM_FINITE THEN ASM_SIMP_TAC[]]);;

let FQEX_NOME_POW_QSERIES = prove
 (`!h b m. ?a. (!n. integer(a n)) /\
               !z. b < Im z
                   ==> ((\n. Cx(a n) * nome h z pow n) sums nome h z pow m)
                       (from 0)`,
  REPEAT GEN_TAC THEN EXISTS_TAC `\n:num. if n = m then &1:real else &0` THEN
  REWRITE_TAC[FCSP_CX_COND; QSERIES_NOME_POW] THEN
    ASM_SMT_TAC[INTEGER_CLOSED]);;

let FQEX_QSERIES_MODULE_POLY = prove
 (`!(l:complex->bool) h g u c d b.
        &0 < h /\
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        Cx(&0) IN l /\
        (!i. i <= d ==> c i IN l) /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0)) /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums u z) (from 0))
        ==> ?a. (!n. a n IN l) /\
                !z. b < Im z
                    ==> ((\n. a n * nome h z pow n) sums
                         g z * vsum (0..d) (\i. c i * u z pow i)) (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`l:complex->bool`; `h:real`;
    `\i z. (c:num->complex) i *
           ((g:complex->complex) z * (u:complex->complex) z pow i)`;
    `0..d`; `b:real`] FQEX_QSERIES_MODULE_VSUM) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[FQEX_QSERIES_MODULE_CMUL; INTEGER_QSERIES_MUL;
      INTEGER_QSERIES_POW];
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a':num->complex` THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The translation by 1/4 multiplies the nome by i. The powers of i depend   *)
(* on the exponent modulo 4 only and are different for different residues.   *)
(* So a series whose sum f satisfies f(z + 1/4) = i^a f(z) has only          *)
(* exponents congruent to a modulo 4.                                        *)
(* ------------------------------------------------------------------------- *)

let FQEX_NOME_QUARTER = prove
 (`nome (&1) (Cx(&1 / &4)) = ii`,
  REWRITE_TAC[nome; COMPLEX_DIV_1] THEN
  SUBGOAL_THEN `Cx(&2) * Cx pi * ii * Cx(&1 / &4) = ii * Cx(pi / &2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COS_PI2; SIN_PI2] THEN
    CONV_TAC COMPLEX_RING]);;

let FQEX_II_POW_MOD = prove
 (`!n. ii pow n = ii pow (n MOD 4)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ii pow n = ii pow (4 * n DIV 4 + n MOD 4)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_ADD; GSYM COMPLEX_POW_POW] THEN
  SUBGOAL_THEN `ii pow 4 = Cx(&1)`
   (fun th -> REWRITE_TAC[th; COMPLEX_POW_ONE; COMPLEX_MUL_LID]) THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

let FQEX_II_POW_EQ = prove
 (`!n a. ii pow n = ii pow a ==> (n == a) (mod 4)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[FQEX_II_POW_MOD] THEN
  REWRITE_TAC[CONG] THEN
  MP_TAC(ARITH_RULE `n MOD 4 < 4 /\ a MOD 4 < 4`) THEN
  SPEC_TAC(`a MOD 4`,`j:num`) THEN SPEC_TAC(`n MOD 4`,`i:num`) THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  SUBGOAL_THEN
   `ii pow 0 = Cx(&1) /\ ii pow 1 = ii /\ ii pow 2 = --Cx(&1) /\
    ii pow 3 = --ii`
  STRIP_ASSUME_TAC THENL
   [MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[COMPLEX_EQ; RE_NEG; IM_NEG; RE_CX; IM_CX; RE_II; IM_II] THEN
  REAL_ARITH_TAC);;

let QSERIES_QUARTER_SHIFT = prove
 (`!f a b c.
        (!z. b < Im z ==> ((\n. c n * nome (&1) z pow n) sums f z) (from 0)) /\
        (!z. b < Im z ==> f(z + Cx(&1 / &4)) = ii pow a * f z)
        ==> !n. ~((n == a) (mod 4)) ==> c n = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `\z. (f:complex->complex)(z + Cx(&1 / &4))`;
    `\n. (c:num->complex) n * nome (&1) (Cx(&1 / &4)) pow n`;
    `\n. ii pow a * (c:num->complex) n`; `b:real`; `b:real`]
   QSERIES_UNIQUE) THEN
  REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC QSERIES_TRANSLATION THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[FUN_EQ_THM; FQEX_NOME_QUARTER] THEN DISCH_TAC THEN
    X_GEN_TAC `n:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_CASES_TAC `(c:num->complex) n = Cx(&0)` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (COMPLEX_FIELD
     `c * x = y * c ==> ~(c = Cx(&0)) ==> x = y`)) THEN
    ASM_SIMP_TAC[FQEX_II_POW_EQ]]);;

(* ------------------------------------------------------------------------- *)
(* Four functions f 0, ..., f 3 that are sums of series, where the           *)
(* translation by 1/4 multiplies f a by i^(m + a): each coefficient of their *)
(* sum is a coefficient of exactly one of them, and the other three vanish   *)
(* at that index. So if the sum has its coefficients in l, each f a has.     *)
(* ------------------------------------------------------------------------- *)

let FQEX_QUARTER_SPLIT = prove
 (`!(l:complex->bool) (f:num->complex->complex) m b.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        (!a. a <= 3
             ==> (?c. !z. b < Im z
                          ==> ((\n. c n * nome (&1) z pow n) sums f a z)
                              (from 0)) /\
                 (!z. b < Im z
                      ==> f a (z + Cx(&1 / &4)) = ii pow (m + a) * f a z)) /\
        (?c. (!n. c n IN l) /\
             !z. b < Im z
                 ==> ((\n. c n * nome (&1) z pow n) sums
                      vsum (0..3) (\a. f a z)) (from 0))
        ==> !a. a <= 3
                ==> ?c. (!n. c n IN l) /\
                        !z. b < Im z
                            ==> ((\n. c n * nome (&1) z pow n) sums f a z)
                                (from 0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 MP_TAC
     (X_CHOOSE_THEN `A:num->complex` STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[TAUT `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`;
              FORALL_AND_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_TAC `c:num->num->complex` o
    REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) ASSUME_TAC) THEN
  SUBGOAL_THEN `Cx(&0) IN l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FQEX_MODULE_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!a n. a <= 3 /\ ~((n == m + a) (mod 4))
          ==> (c:num->num->complex) a n = Cx(&0)`
  (LABEL_TAC "zero") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
     [`(f:num->complex->complex) a`; `m + a:num`; `b:real`;
      `(c:num->num->complex) a`] QSERIES_QUARTER_SHIFT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. vsum (0..3) (\a. c a n) = (A:num->complex) n`
  (LABEL_TAC "sum") THENL
   [MP_TAC(ISPECL
     [`&1`; `\z. vsum (0..3) (\a. (f:num->complex->complex) a z)`;
      `\n. vsum (0..3) (\a. (c:num->num->complex) a n)`; `A:num->complex`;
      `b:real`; `b:real`] QSERIES_UNIQUE) THEN
    ASM_REWRITE_TAC[REAL_LT_01; FUN_EQ_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL; FINITE_NUMSEG; SERIES_VSUM_FINITE;
      IN_NUMSEG];
    ALL_TAC] THEN
  X_GEN_TAC `a:num` THEN DISCH_TAC THEN
  EXISTS_TAC `(c:num->num->complex) a` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `n:num` THEN
  ASM_CASES_TAC `(n == m + a) (mod 4)` THENL
   [ALL_TAC; USE_THEN "zero" (fun th -> ASM_SIMP_TAC[])] THEN
  SUBGOAL_THEN `(c:num->num->complex) a n = A n`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  USE_THEN "sum" (fun th -> REWRITE_TAC[GSYM th]) THEN
  CONV_TAC SYM_CONV THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..3)
     (\a'. if a' = a then (c:num->num->complex) a n else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a':num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[COMPLEX_VEC_0] THEN
    USE_THEN "zero" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `~(a':num = a)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `4` THEN
    REPEAT(CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    MATCH_MP_TAC(NUMBER_RULE
     `!n m a b k:num.
          (n == m + a) (mod k) /\ (n == m + b) (mod k)
          ==> (b == a) (mod k)`) THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `m:num`] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[VSUM_DELTA; IN_NUMSEG; LE_0]]);;

(* ------------------------------------------------------------------------- *)
(* The triangular lemma. Let u = a(e) q^e + ... have integer coefficients,   *)
(* e > 0, and let a(e) x in l imply x in l. If the function                  *)
(* q^m u^M g has its coefficients in l and g tends to r at +i oo, then r is  *)
(* in l: the function divided by q^(m + e M) tends to a(e)^M r, so that its  *)
(* coefficients of smaller index vanish and the one of index m + e M is      *)
(* a(e)^M r. For g = c 0 + c 1 u + ... + c d u^d this gives c 0, and the     *)
(* rest is q^m u^(M + 1) (c 1 + ... + c d u^(d - 1)): induction on d.        *)
(* ------------------------------------------------------------------------- *)

let FQEX_PEEL_FIRST = prove
 (`!(l:complex->bool) h u g r a e M m b.
        &0 < h /\
        (!x. Cx(a e) * x IN l ==> x IN l) /\
        (!n. n < e ==> a n = &0) /\
        (!z. b < Im z
             ==> ((\n. Cx(a n) * nome h z pow n) sums u z) (from 0)) /\
        (g --> r) at_im_posinfinity /\
        (?c. (!n. c n IN l) /\
             !z. b < Im z
                 ==> ((\n. c n * nome h z pow n) sums
                      nome h z pow m * u z pow M * g z) (from 0))
        ==> r IN l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `c:num->complex` STRIP_ASSUME_TAC)))))) THEN
  SUBGOAL_THEN
   `((\z. u z / nome h z pow e) --> Cx(a e)) at_im_posinfinity`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`h:real`; `\z. (u:complex->complex) z / nome h z pow e`;
      `\n. Cx((a:num->real)(n + e))`; `b:real`] QSERIES_LIMIT) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC QSERIES_DIV_NOME_POW THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\z. (nome h z pow m * u z pow M * g z) / nome h z pow (m + e * M)) -->
     Cx(a e) pow M * r) at_im_posinfinity`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\z. (nome h z pow m * (u:complex->complex) z pow M * g z) /
           nome h z pow (m + e * M)) =
      (\z. (u z / nome h z pow e) pow M * g z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:complex` THEN
      REWRITE_TAC[COMPLEX_POW_ADD; GSYM COMPLEX_POW_POW; COMPLEX_POW_DIV] THEN
      SUBGOAL_THEN
       `~(nome h z pow m = Cx(&0)) /\ ~((nome h z pow e) pow M = Cx(&0))`
      MP_TAC THENL
       [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; CONV_TAC COMPLEX_FIELD];
      MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_SMT_TAC[LIM_COMPLEX_POW]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:real`; `\z. nome h z pow m * (u:complex->complex) z pow M * g z`;
    `c:num->complex`; `b:real`; `(m:num) + e * M`]
   QSERIES_BOUNDED_DIV_NOME_POW) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[LIM_IMP_EVENTUALLY_BOUNDED];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`h:real`; `\z. nome h z pow m * (u:complex->complex) z pow M * g z`;
    `c:num->complex`; `b:real`; `(m:num) + e * M`] QSERIES_DIV_NOME_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`h:real`;
    `\z. (nome h z pow m * (u:complex->complex) z pow M * g z) /
         nome h z pow (m + e * M)`;
    `\n. (c:num->complex)(n + m + e * M)`; `b:real`] QSERIES_LIMIT) THEN
  ASM_SMT_TAC[LIM_UNIQUE; TRIVIAL_LIMIT_AT_IM_POSINFINITY;
    FQEX_MODULE_UNIT_POW]);;

let FQEX_PEEL_GEN = prove
 (`!(l:complex->bool) h u e b.
        &0 < h /\ ~(e = 0) /\
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        (?a. (!n. integer(a n)) /\ (!n. n < e ==> a n = &0) /\
             (!x. Cx(a e) * x IN l ==> x IN l) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums u z) (from 0))
        ==> !d M m c.
              (?a. (!n. a n IN l) /\
                   !z. b < Im z
                       ==> ((\n. a n * nome h z pow n) sums
                            nome h z pow m * u z pow M *
                            vsum (0..d) (\i. c i * u z pow i)) (from 0))
              ==> !i. i <= d ==> c i IN l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `((u:complex->complex) --> Cx(&0)) at_im_posinfinity`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`h:real`; `u:complex->complex`; `\n. Cx((a:num->real) n)`; `b:real`]
     QSERIES_LIMIT) THEN
    ASM_SIMP_TAC[LT_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d M m (c:num->complex).
        (?a. (!n. a n IN l) /\
             !z. b < Im z
                 ==> ((\n. a n * nome h z pow n) sums
                      nome h z pow m * u z pow M *
                      vsum (0..d) (\i. c i * u z pow i)) (from 0))
        ==> c 0 IN l`
  (LABEL_TAC "first") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FQEX_PEEL_FIRST THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `u:complex->complex`;
      `\z. vsum (0..d)
            (\i. (c:num->complex) i * (u:complex->complex) z pow i)`;
      `a:num->real`; `e:num`; `M:num`; `m:num`; `b:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(c:num->complex) 0 = vsum (0..d) (\i. c i * Cx(&0) pow i)`
      SUBST1_TAC THENL
       [SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; complex_pow; COMPLEX_MUL_RID] THEN
        MATCH_MP_TAC(COMPLEX_RING `y = Cx(&0) ==> x = x + y`) THEN
        REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
        REWRITE_TAC[IN_NUMSEG; COMPLEX_VEC_0; COMPLEX_POW_ZERO] THEN
        ASM_SMT_TAC[COMPLEX_MUL_RZERO];
        ASM_SIMP_TAC[LIM_VSUM; FINITE_NUMSEG; LIM_COMPLEX_LMUL;
          LIM_COMPLEX_POW]];
      EXISTS_TAC `a':num->complex` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[LE] THEN
    X_GEN_TAC `i:num` THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `d:num` THEN DISCH_THEN(LABEL_TAC "ih") THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(c:num->complex) 0 IN l` ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  USE_THEN "ih" (MP_TAC o SPECL
   [`SUC M`; `m:num`; `\i. (c:num->complex)(i + 1)`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MP_TAC(ISPECL
     [`l:complex->bool`; `h:real`;
      `\z. nome h z pow m * (u:complex->complex) z pow M *
           vsum (0..SUC d) (\i. (c:num->complex) i * u z pow i)`;
      `\z. (c:num->complex) 0 * (nome h z pow m * u z pow M)`; `b:real`]
     FQEX_QSERIES_MODULE_SUB) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC FQEX_QSERIES_MODULE_CMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC INTEGER_QSERIES_MUL THEN
      ASM_REWRITE_TAC[FQEX_NOME_POW_QSERIES] THEN
      MATCH_MP_TAC INTEGER_QSERIES_POW THEN ASM_SMT_TAC[];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a':num->complex` THEN
      MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
      MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FFUN_POLYFUN_HORNER; complex_pow] THEN
      CONV_TAC COMPLEX_RING];
    DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i = 0` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i - 1`) THEN
    ASM_SMT_TAC[]]);;

let QSERIES_PEEL = prove
 (`!(l:complex->bool) u c d m b.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        (!x. x IN l ==> x / Cx(&2) IN l) /\
        (?a. (!n. integer(a n)) /\ (!n. n < 4 ==> a n = &0) /\ a 4 = &4 /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome (&1) z pow n) sums u z) (from 0)) /\
        (?a. (!n. a n IN l) /\
             !z. b < Im z
                 ==> ((\n. a n * nome (&1) z pow n) sums
                      nome (&1) z pow m * vsum (0..d) (\j. c j * u z pow j))
                     (from 0))
        ==> !j. j <= d ==> c j IN l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`l:complex->bool`; `&1`; `u:complex->complex`; `4`; `b:real`]
   FQEX_PEEL_GEN) THEN
  ASM_REWRITE_TAC[REAL_LT_01; ARITH_EQ] THEN ANTS_TAC THENL
   [EXISTS_TAC `a:num->real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `x = (Cx(&4) * x) / Cx(&2) / Cx(&2)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_FIELD; ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`d:num`; `0`; `m:num`; `c:num->complex`]) THEN
    ASM_REWRITE_TAC[complex_pow; COMPLEX_MUL_LID]]);;

(* ------------------------------------------------------------------------- *)
(* The coordinates on a half-plane b < Im z with b >= 0: s, t and 1 - t are  *)
(* sums of series with integer coefficients, and 1 - t = 4 q^4 + ... Also    *)
(* (s t)^4 = (1 - t^4) t^4 is a polynomial in 1 - t.                         *)
(* ------------------------------------------------------------------------- *)

let FQEX_FERMAT_QSERIES = prove
 (`!b. &0 <= b
       ==> (?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome (&1) z pow n) sums fermat_s z)
                        (from 0)) /\
           (?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome (&1) z pow n) sums fermat_t z)
                        (from 0)) /\
           (?a. (!n. integer(a n)) /\ (!n. n < 4 ==> a n = &0) /\ a 4 = &4 /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                         Cx(&1) - fermat_t z) (from 0))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!z. b < Im z ==> &0 < Im z` ASSUME_TAC THENL
   [GEN_TAC THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_CHOOSE_THEN `s:num->real` STRIP_ASSUME_TAC FERMAT_S_QSERIES THEN
  X_CHOOSE_THEN `t:num->real` STRIP_ASSUME_TAC FERMAT_T_QSERIES THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `s:num->real` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `t:num->real` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `\n. (if n = 0 then &1 else &0) - (t:num->real) n` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[INTEGER_CLOSED];
      ASM_SMT_TAC[];
      ASM_REWRITE_TAC[ARITH_EQ] THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[CX_SUB; COMPLEX_SUB_RDISTRIB; SERIES_SUB; FCSP_CX_COND;
        QSERIES_CONST]]]);;

let FQEX_POLYFUN_FERMAT_ST = prove
 (`?d c. !z. z IN upper_halfplane
             ==> (fermat_s z * fermat_t z) pow 4 =
                 vsum (0..d) (\i. c i * (Cx(&1) - fermat_t z) pow i)`,
  SUBGOAL_THEN
   `?d c. !z. z IN upper_halfplane
              ==> (Cx(&1) - fermat_t z pow 4) * fermat_t z pow 4 =
                  vsum (0..d) (\i. c i * (Cx(&1) - fermat_t z) pow i)`
  MP_TAC THENL
   [ASM_SIMP_TAC[FFUN_POLYFUN_MUL; FFUN_POLYFUN_SUB; FFUN_POLYFUN_CONST;
      FFUN_POLYFUN_POW; FFUN_POLYFUN_FERMAT_T];
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    ASM_CASES_TAC `z IN upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(SPEC_ALL FERMAT_THETA_QUARTIC) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The normal form with coefficients in l. Only the normal form of G and the *)
(* series of q^m G are used. The functions F a = q^m s^a P_a(1 - t) are sums *)
(* of series, the translation by 1/4 multiplies F a by i^(m + a), and their  *)
(* sum q^m (s t)^(4 k) G has its coefficients in l; so each F a has, and     *)
(* then so has s^(4 - a) t^4 F a = q^m Q_a(1 - t), Q_a(1 - t) =              *)
(* (s t)^4 P_a(1 - t). The triangular lemma gives the coefficients of Q_a.   *)
(* ------------------------------------------------------------------------- *)

let FERMAT_NORMAL_FORM_MODULE = prove
 (`!(l:complex->bool) G m k d c.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        (!x. x IN l ==> x / Cx(&2) IN l) /\
        (!z. z IN upper_halfplane
             ==> (fermat_s z * fermat_t z) pow (4 * k) * G z =
                 vsum (0..3) (\a. fermat_s z pow a *
                    vsum (0..d) (\i. c a i * (Cx(&1) - fermat_t z) pow i))) /\
        (?a b. (!n. a n IN l) /\
               !z. b < Im z
                   ==> ((\n. a n * nome (&1) z pow n) sums
                        nome (&1) z pow m * G z) (from 0))
        ==> ?k' d' c'.
              (!a i. c' a i IN l) /\
              !z. z IN upper_halfplane
                  ==> (fermat_s z * fermat_t z) pow (4 * k') * G z =
                      vsum (0..3) (\a. fermat_s z pow a *
                         vsum (0..d')
                           (\i. c' a i * (Cx(&1) - fermat_t z) pow i))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "nf") MP_TAC)))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`a0:num->complex`; `b0:real`] THEN STRIP_TAC THEN
  ABBREV_TAC `b = max b0 (&0)` THEN
  SUBGOAL_THEN
   `&0 <= b /\ (!z. b < Im z ==> b0 < Im z /\ z IN upper_halfplane)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx(&0) IN l` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FQEX_MODULE_ZERO];
    ALL_TAC] THEN
  MP_TAC(SPEC `b:real` FQEX_FERMAT_QSERIES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "s")
   (CONJUNCTS_THEN2 (LABEL_TAC "t") (LABEL_TAC "u"))) THEN
  MP_TAC(ISPECL
   [`upper_halfplane`; `\z. Cx(&1) - fermat_t z`;
    `\a z. (fermat_s z * fermat_t z) pow 4 *
           vsum (0..d)
            (\i. (c:num->num->complex) a i * (Cx(&1) - fermat_t z) pow i)`;
    `3`] FFUN_POLYFUN_UNIFORM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `a:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC FFUN_POLYFUN_MUL THEN
    REWRITE_TAC[FQEX_POLYFUN_FERMAT_ST] THEN
    MAP_EVERY EXISTS_TAC [`d:num`; `(c:num->num->complex) a`] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(LABEL_TAC "poly") THEN
  MP_TAC(ISPECL
   [`l:complex->bool`;
    `\a z. nome (&1) z pow m * fermat_s z pow a *
           vsum (0..d)
            (\i. (c:num->num->complex) a i * (Cx(&1) - fermat_t z) pow i)`;
    `m:num`; `b:real`] FQEX_QUARTER_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `a:num` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL
         [`(:complex)`; `&1`; `\z. nome (&1) z pow m * fermat_s z pow a`;
          `\z. Cx(&1) - fermat_t z`; `(c:num->num->complex) a`; `d:num`;
          `b:real`] FQEX_QSERIES_MODULE_POLY) THEN
        REWRITE_TAC[IN_UNIV; REAL_LT_01; GSYM COMPLEX_MUL_ASSOC] THEN
        DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
         [ASM_SIMP_TAC[INTEGER_QSERIES_MUL; REAL_LT_01; FQEX_NOME_POW_QSERIES;
            INTEGER_QSERIES_POW];
          USE_THEN "u" MP_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[]];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        ASM_SIMP_TAC[FERMAT_THETA_QUARTER_SHIFT; NOME_ADD; FQEX_NOME_QUARTER;
          COMPLEX_POW_MUL; COMPLEX_POW_ADD; COMPLEX_MUL_AC]];
      MP_TAC(ISPECL
       [`l:complex->bool`; `&1`; `\z. nome (&1) z pow m * G z`;
        `\z. (fermat_s z * fermat_t z) pow (4 * k)`; `b:real`]
       QSERIES_MODULE_MUL_INTEGER) THEN
      ASM_REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [EXISTS_TAC `a0:num->complex` THEN ASM_SIMP_TAC[];
          ASM_SIMP_TAC[INTEGER_QSERIES_POW; REAL_LT_01; INTEGER_QSERIES_MUL]];
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:num->complex` THEN
        MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
        MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
        ASM_CASES_TAC `b < Im z` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        SIMP_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG] THEN
        USE_THEN "nf" (MP_TAC o SPEC `z:complex`) THEN
        ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
        CONV_TAC COMPLEX_RING]];
    DISCH_THEN(LABEL_TAC "split")] THEN
  SUBGOAL_THEN
   `!a j. a <= 3 /\ j <= d' ==> (c':num->num->complex) a j IN l`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num` THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
    DISCH_TAC THEN MATCH_MP_TAC QSERIES_PEEL THEN
    MAP_EVERY EXISTS_TAC [`\z. Cx(&1) - fermat_t z`; `m:num`; `b:real`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL
     [`l:complex->bool`; `&1`;
      `\z. nome (&1) z pow m * fermat_s z pow a *
           vsum (0..d)
            (\i. (c:num->num->complex) a i * (Cx(&1) - fermat_t z) pow i)`;
      `\z. fermat_s z pow (4 - a) * fermat_t z pow 4`; `b:real`]
     QSERIES_MODULE_MUL_INTEGER) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[INTEGER_QSERIES_MUL; REAL_LT_01; INTEGER_QSERIES_POW];
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:num->complex` THEN
      MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
      ASM_CASES_TAC `b < Im z` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      USE_THEN "poly" (MP_TAC o SPECL [`a:num`; `z:complex`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      SUBGOAL_THEN
       `fermat_s z pow 4 = fermat_s z pow a * fermat_s z pow (4 - a)`
      MP_TAC THENL
       [ASM_SMT_TAC[COMPLEX_POW_ADD];
        REWRITE_TAC[COMPLEX_POW_MUL] THEN CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`k + 1`; `d':num`;
    `\a i. if a <= 3 /\ i <= d' then (c':num->num->complex) a i
           else Cx(&0)`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `(fermat_s z * fermat_t z) pow 4 *
    (fermat_s z * fermat_t z) pow (4 * k) * G z` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `4 * (k + 1) = 4 * k + 4`; COMPLEX_POW_ADD] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  USE_THEN "nf" (MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV
   [GSYM(MATCH_MP VSUM_COMPLEX_LMUL (SPECL [`0`; `3`] FINITE_NUMSEG))] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `a:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [COMPLEX_RING `p * s * v = s * p * v`] THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Polynomials with coefficients in l. If b 0 + ... + b d x^d has its        *)
(* coefficients in l and a is in l, then a + (1 - x) (b 0 + ... + b d x^d)   *)
(* has; so, by Horner's rule and induction on the degree, a polynomial in    *)
(* 1 - x with coefficients in l is a polynomial in x of the same kind. The   *)
(* last lemma writes the sum over i <= n of x^i times a polynomial in y of   *)
(* degree at most d as a double sum over a square of exponents.              *)
(* ------------------------------------------------------------------------- *)

let FQEX_VSUM_PAD = prove
 (`!(f:num->complex) n e.
        n <= e
        ==> vsum (0..e) (\i. if i <= n then f i else Cx(&0)) = vsum (0..n) f`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; GSYM VSUM_RESTRICT_SET] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC);;

let FQEX_POLY_STEP = prove
 (`!(l:complex->bool) a b d.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        a IN l /\ (!i. i <= d ==> b i IN l)
        ==> ?c. (!i. i <= SUC d ==> c i IN l) /\
                !x. a + (Cx(&1) - x) * vsum (0..d) (\i. b i * x pow i) =
                    vsum (0..SUC d) (\i. c i * x pow i)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `\i. (if i = 0 then a else Cx(&0)) +
        (if i <= d then (b:num->complex) i else Cx(&0)) +
        --(if i = 0 then Cx(&0) else b(i - 1))` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[FQEX_MODULE_ZERO];
    X_GEN_TAC `x:complex` THEN
    REWRITE_TAC[COMPLEX_ADD_RDISTRIB; VSUM_ADD_NUMSEG; COMPLEX_MUL_LNEG;
                VSUM_NEG] THEN
    SUBGOAL_THEN
     `vsum (0..SUC d) (\i. (if i = 0 then a else Cx(&0)) * x pow i) = a /\
      vsum (0..SUC d)
           (\i. (if i <= d then (b:num->complex) i else Cx(&0)) * x pow i) =
      vsum (0..d) (\i. b i * x pow i) /\
      vsum (0..SUC d)
           (\i. (if i = 0 then Cx(&0) else (b:num->complex)(i - 1)) *
                x pow i) =
      x * vsum (0..d) (\i. b i * x pow i)`
     (fun th -> REWRITE_TAC[th] THEN CONV_TAC COMPLEX_RING) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[FFUN_POLYFUN_HORNER; ADD_EQ_0; ARITH_EQ;
                  COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC[GSYM COMPLEX_VEC_0; VSUM_0] THEN
      REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_ADD_RID];
      ASM_SMT_TAC[VSUM_CLAUSES_NUMSEG; COMPLEX_MUL_LZERO;
        COMPLEX_ADD_RID; VSUM_EQ_NUMSEG];
      REWRITE_TAC[FFUN_POLYFUN_HORNER; ADD_EQ_0; ARITH_EQ; ADD_SUB;
                  COMPLEX_ADD_LID]]]);;

let FQEX_POLY_REFLECT = prove
 (`!(l:complex->bool) d c.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        (!i. i <= d ==> c i IN l)
        ==> ?c'. (!i. i <= d ==> c' i IN l) /\
                 !x. vsum (0..d) (\i. c i * (Cx(&1) - x) pow i) =
                     vsum (0..d) (\i. c' i * x pow i)`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  INDUCT_TAC THEN X_GEN_TAC `c:num->complex` THEN DISCH_TAC THENL
   [EXISTS_TAC `c:num->complex` THEN
    ASM_REWRITE_TAC[VSUM_SING_NUMSEG; complex_pow];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. (c:num->complex)(i + 1)`) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`l:complex->bool`; `(c:num->complex) 0`; `b:num->complex`; `d:num`]
   FQEX_POLY_STEP) THEN
  ASM_SIMP_TAC[LE_0] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[FFUN_POLYFUN_HORNER]);;

let FQEX_DOUBLE_PAD = prove
 (`!(b:num->num->complex) x y n d e.
        n <= e /\ d <= e
        ==> vsum (0..e) (\i. vsum (0..e)
              (\j. (if i <= n /\ j <= d then b i j else Cx(&0)) *
                   x pow i * y pow j)) =
            vsum (0..n) (\i. x pow i * vsum (0..d) (\j. b i j * y pow j))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum (0..e)
     (\i. if i <= n
          then x pow i * vsum (0..d) (\j. (b:num->num->complex) i j * y pow j)
          else Cx(&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [TRANS_TAC EQ_TRANS
       `vsum (0..e)
         (\j. if j <= d then x pow i * (b:num->num->complex) i j * y pow j
              else Cx(&0))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN
        STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
        ASM_SIMP_TAC[FQEX_VSUM_PAD; VSUM_COMPLEX_LMUL; FINITE_NUMSEG]];
      REWRITE_TAC[COMPLEX_MUL_LZERO; GSYM COMPLEX_VEC_0; VSUM_0]];
    ASM_SIMP_TAC[FQEX_VSUM_PAD]]);;

(* ------------------------------------------------------------------------- *)
(* From the normal form to monomials: the polynomials in 1 - t become        *)
(* polynomials in t with coefficients in l, and the sum over a = 0..3 of     *)
(* s^a times a polynomial in t is a double sum of the c i j s^i t^j.         *)
(* ------------------------------------------------------------------------- *)

let FERMAT_NORMAL_FORM_LAURENT = prove
 (`!(l:complex->bool) G k d c.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        (!a i. c a i IN l) /\
        (!z. z IN upper_halfplane
             ==> (fermat_s z * fermat_t z) pow (4 * k) * G z =
                 vsum (0..3) (\a. fermat_s z pow a *
                    vsum (0..d) (\i. c a i * (Cx(&1) - fermat_t z) pow i)))
        ==> ?c' d' e.
              (!i j. c' i j IN l) /\
              !z. z IN upper_halfplane
                  ==> (fermat_s z * fermat_t z) pow e * G z =
                      vsum (0..d') (\i. vsum (0..d')
                        (\j. c' i j * fermat_s z pow i * fermat_t z pow j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nf")))) THEN
  MP_TAC(GEN `a:num` (ISPECL
   [`l:complex->bool`; `d:num`; `(c:num->num->complex) a`]
   FQEX_POLY_REFLECT)) THEN
  ASM_SIMP_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->num->complex` (LABEL_TAC "b")) THEN
  MAP_EVERY EXISTS_TAC
   [`\i j. if i <= 3 /\ j <= d then (b:num->num->complex) i j else Cx(&0)`;
    `d + 3`; `4 * k`] THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[FQEX_MODULE_ZERO];
      ALL_TAC] THEN
  ASM_SIMP_TAC[FQEX_DOUBLE_PAD; LE_ADD; LE_ADDR]);;

(* ------------------------------------------------------------------------- *)
(* The principle for a module l over Z[1/2].                                 *)
(* ------------------------------------------------------------------------- *)

let FERMAT_QEXPANSION_PRINCIPLE_GEN = prove
 (`!(l:complex->bool) G m.
        (!x y. x IN l /\ y IN l ==> x + y IN l) /\
        (!x. x IN l ==> --x IN l) /\
        (!x. x IN l ==> x / Cx(&2) IN l) /\
        G holomorphic_on upper_halfplane /\
        (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
               ==> G(fractional_linear g z) = G z) /\
        halfplane_growth G /\
        (?a b. (!n. a n IN l) /\
               !z. b < Im z
                   ==> ((\n. a n * nome (&1) z pow n) sums
                        nome (&1) z pow m * G z) (from 0))
        ==> ?c d e.
              (!i j. c i j IN l) /\
              !z. z IN upper_halfplane
                  ==> (fermat_s z * fermat_t z) pow e * G z =
                      vsum (0..d) (\i. vsum (0..d)
                        (\j. c i j * fermat_s z pow i * fermat_t z pow j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL FERMAT_FUNCTIONS_NORMAL_FORM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`k0:num`; `d0:num`; `c0:num->num->complex`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`l:complex->bool`; `G:complex->complex`; `m:num`; `k0:num`; `d0:num`;
    `c0:num->num->complex`] FERMAT_NORMAL_FORM_MODULE) THEN
  ASM_SIMP_TAC[FERMAT_NORMAL_FORM_LAURENT]);;

(* ------------------------------------------------------------------------- *)
(* The module p Z[1/2] of the numbers p x / 2^k, x an integer: it is closed  *)
(* under addition, negation and halving, and finitely many of its elements   *)
(* have a common denominator 2^k. Hence the principle with integers.         *)
(* ------------------------------------------------------------------------- *)

let FQEX_DYADIC_MODULE = prove
 (`!p l. l = {w | ?x k. integer x /\ w = Cx(&p * x / &2 pow k)}
         ==> (!x y. x IN l /\ y IN l ==> x + y IN l) /\
             (!x. x IN l ==> --x IN l) /\
             (!x. x IN l ==> x / Cx(&2) IN l)`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:complex`; `v:complex`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `j:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))
     (X_CHOOSE_THEN `y:real` (X_CHOOSE_THEN `k:num`
       (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
    MAP_EVERY EXISTS_TAC [`x * &2 pow k + y * &2 pow j`; `j + k:num`] THEN
    ASM_SIMP_TAC[INTEGER_CLOSED; GSYM CX_ADD; CX_INJ; REAL_POW_ADD] THEN
    SUBGOAL_THEN `~(&2 pow j = &0) /\ ~(&2 pow k = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ];
      CONV_TAC REAL_FIELD];
    X_GEN_TAC `u:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `k:num`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`--x:real`; `k:num`] THEN
    ASM_SMT_TAC[INTEGER_CLOSED; CX_NEG];
    X_GEN_TAC `u:complex` THEN
    DISCH_THEN(X_CHOOSE_THEN `x:real` (X_CHOOSE_THEN `k:num`
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`x:real`; `k + 1`] THEN
    ASM_REWRITE_TAC[GSYM CX_DIV; CX_INJ; REAL_POW_ADD; REAL_POW_1] THEN
    SUBGOAL_THEN `~(&2 pow k = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ];
      CONV_TAC REAL_FIELD]]);;

let FQEX_DYADIC_DENOMINATOR = prove
 (`!p (c:num->num->complex) d.
        (!i j. ?x k. integer x /\ c i j = Cx(&p * x / &2 pow k))
        ==> ?k y. (!i j. integer(y i j)) /\
                  !i j. i <= d /\ j <= d
                        ==> Cx(&2) pow k * c i j = Cx(&p) * Cx(y i j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num->num->real`; `kk:num->num->num`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\(i:num,j:num). (kk:num->num->num) i j`; `(0..d) CROSS (0..d)`]
   UPPER_BOUND_FINITE_SET) THEN
  SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; FORALL_PAIR_THM; IN_CROSS;
           IN_NUMSEG; LE_0] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  EXISTS_TAC
   `\i j. if i <= d /\ j <= d
          then (x:num->num->real) i j * &2 pow (k - kk i j) else &0` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[INTEGER_CLOSED];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; CX_INJ] THEN
    SUBGOAL_THEN
     `&2 pow k = &2 pow (k - kk i j) * &2 pow (kk (i:num) (j:num))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_POW_ADD];
      SUBGOAL_THEN `~(&2 pow (kk (i:num) (j:num)) = &0)` MP_TAC THENL
       [REWRITE_TAC[REAL_POW_EQ_0; REAL_OF_NUM_EQ; ARITH_EQ];
        CONV_TAC REAL_FIELD]]]);;

let FERMAT_QEXPANSION_PRINCIPLE = prove
 (`!G m p.
        G holomorphic_on upper_halfplane /\
        (!g z. g IN congruence_subgroup_0 64 /\ z IN upper_halfplane
               ==> G(fractional_linear g z) = G z) /\
        halfplane_growth G /\
        (?a b. (!n. ?x k. integer x /\ a n = Cx(&p * x / &2 pow k)) /\
               !z. b < Im z
                   ==> ((\n. a n * nome (&1) z pow n) sums
                        nome (&1) z pow m * G z) (from 0))
        ==> ?c d e k.
              (!i j. integer(c i j)) /\
              !z. z IN upper_halfplane
                  ==> Cx(&2) pow k * (fermat_s z * fermat_t z) pow e * G z =
                      Cx(&p) *
                      vsum (0..d) (\i. vsum (0..d)
                        (\j. Cx(c i j) * fermat_s z pow i *
                             fermat_t z pow j))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`p:num`; `{w | ?x k. integer x /\ w = Cx(&p * x / &2 pow k)}`]
   FQEX_DYADIC_MODULE) THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{w | ?x k. integer x /\ w = Cx(&p * x / &2 pow k)}`;
    `G:complex->complex`; `m:num`] FERMAT_QEXPANSION_PRINCIPLE_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "eq")) THEN
  MP_TAC(SPEC_ALL FQEX_DYADIC_DENOMINATOR) THEN
  ASM_SMT_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG;
    VSUM_EQ_NUMSEG; COMPLEX_MUL_ASSOC]);;
