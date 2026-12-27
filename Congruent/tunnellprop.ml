(* ========================================================================= *)
(* The twisted theta series of Tunnell's ternary form are proportional to    *)
(* the untwisted one: the sums of signs twisted by a cone character are      *)
(* multiples of the untwisted sums, and the twisted counts vanish.           *)
(*                                                                           *)
(* Q0(x,y,z) = 2 x^2 + y^2 + 8 z^2 is the form tunnell_q0 of                 *)
(* Congruent/tunnell.ml. Let d be squarefree, d = 1 (mod 8), and let w be a  *)
(* base vector that is a cone vector at every prime of d. For a natural      *)
(* number m, with sums over the integer vectors v = (x,y,z) such that        *)
(* Q0(v) = d m, and with the sign s(v) = tunnell_sign v = (-1)^z, put        *)
(*                                                                           *)
(*   T_d(m) = tunnell_twisted_sum d w m   = sum cone_character d v w * s(v), *)
(*   N_d(m) = tunnell_twisted_count d w m = sum cone_character d v w,        *)
(*   A(m)   = tunnell_sum m               = sum s(v) over Q0(v) = m.         *)
(*                                                                           *)
(* Then T_1(m) = A(m), and for every m = 1 (mod 8), squarefree or not and    *)
(* prime to d or not:                                                        *)
(*                                                                           *)
(*   TUNNELL_TWISTED_SUM:    2 T_d(m) = T_d(1) A(m);                         *)
(*   TUNNELL_TWISTED_COUNT:  N_d(m) = 0 if d > 1.                            *)
(*                                                                           *)
(* These are the equalities of the coefficients in                           *)
(*                                                                           *)
(*   TPR_SERIES_PROPORTIONAL, TPR_COUNT_SERIES_ZERO: on the upper half-plane *)
(*     2 F_d = T_d(1) F_1,  and  G_d = 0 if d > 1,                           *)
(*                                                                           *)
(* where F_d = tunnell_series d w and G_d = tunnell_count_series d w         *)
(* (Congruent/tunnelltheta.ml) are the sums over the m = 1 (mod 8) of        *)
(* T_d(m) exp(2 pi i m z / 8) and of N_d(m) exp(2 pi i m z / 8).             *)
(*                                                                           *)
(* Proof. Call a series sum_k a(k) exp(2 pi i (m k + n) z / N), k >= 0, a    *)
(* series in the exponent class (m k + n)/N. It is exp(2 pi i n z / N) times *)
(* a power series in the nome exp(2 pi i m z / N) (TPR_SERIES_NOME). Hence   *)
(* its coefficients are determined by its sum on the upper half-plane        *)
(* (TPR_SERIES_UNIQUE, TPR_SERIES_COEFFICIENTS); the quotient of two series  *)
(* in one class tends to the quotient of their coefficients a(0) as          *)
(* Im z -> +oo, if the second of these is not 0 (TPR_QUOTIENT_LIMIT); and    *)
(* that quotient is invariant under z -> z + t for a natural number t with   *)
(* N | t m, because both sums are multiplied by exp(2 pi i t n / N)          *)
(* (TPR_SERIES_SHIFT, TPR_QUOTIENT_SHIFT).                                   *)
(*                                                                           *)
(* TPR_QUOTIENT_CONSTANT: let f and g be holomorphic on the upper            *)
(* half-plane, g without zeros there, and let j2 and j3 be functions without *)
(* zeros there. Suppose that the three pairs of functions                    *)
(*                                                                           *)
(*   f(z), g(z);   f(-1/z) / j2(z), g(-1/z) / j2(z);                         *)
(*   f(-1/z + 1/2) / j3(z), g(-1/z + 1/2) / j3(z)                            *)
(*                                                                           *)
(* are sums of series in the exponent classes (m1 k + n1)/N1,                *)
(* (m2 k + n2)/N2 and (m3 k + n3)/N3, one class for each pair, with N1 | m1  *)
(* and N2 | 4 m2, and that the coefficients a'(0), b'(0), c'(0) of the three *)
(* series for g are not 0. Then f/g is constant on the upper half-plane:     *)
(* a'(0) f = a(0) g, b'(0) f = b(0) g and c'(0) f = c(0) g. Indeed r = f/g   *)
(* is holomorphic, r(z + 1) = r(z), r(-1/z) has the period 4, and r(z),      *)
(* r(-1/z), r(-1/z + 1/2) have limits at +i oo. So r is invariant under      *)
(* Gamma_0(4) and bounded at the three cusps +i oo, 0 and 1/2 of that group, *)
(* hence constant (GAMMA0_4_INVARIANT_CONSTANT of Congruent/tunnellconst.ml) *)
(* and the constant is each of the three limits.                             *)
(*                                                                           *)
(* This is applied to f = F_d, g = F_1 and to f = G_d, g = G_1, with         *)
(* j2(z) = j3(z) = sqrt(-i z)^3 (weight 3/2). The series F_1 and G_1 do not  *)
(* depend on w (TPR_SERIES_BASE) and have no zeros (TUNNELL_SERIES_NONZERO   *)
(* of Congruent/tunnellconst.ml). The expansions at +i oo are in the class   *)
(* (8 k + 1)/8 (TUNNELL_SERIES_SUMS of Congruent/tunnelltheta.ml), with the  *)
(* lowest coefficients T_1(1) = N_1(1) = 2 for d = 1, since the vectors with *)
(* Q0(v) = 1 are (0,1,0) and (0,-1,0) (TPR_VECTORS_1,                        *)
(* TPR_BASE_COEFFICIENTS). The expansions of the transforms are those of     *)
(* Congruent/tunnellcusps.ml: for F_d in the classes (4 k + 1)/16 and        *)
(* (8 k + 3)/32 (TUNNELL_SERIES_S, TUNNELL_SERIES_HALF_S), for G_d in the    *)
(* classes k/4 and (8 k + 5)/32 (TUNNELL_COUNT_SERIES_S,                     *)
(* TUNNELL_COUNT_SERIES_HALF_S), with lowest coefficients that are not 0 for *)
(* d = 1 (TUNNELL_BASE_LEADING), and with the constant term b(0) = 0 at the  *)
(* cusp 0 for G_d, d > 1. So 2 F_d = T_d(1) F_1 by the first relation, and   *)
(* b'(0) G_d = 0 for d > 1 by the second.                                    *)
(*                                                                           *)
(* Sources: J. B. Tunnell, "A classical Diophantine problem and modular      *)
(* forms of weight 3/2", Invent. Math. 72 (1983) (the form                   *)
(* 2 x^2 + y^2 + 8 z^2 and its theta series); N. Koblitz, "Introduction to   *)
(* Elliptic Curves and Modular Forms" (chapter III: the group Gamma_0(4),    *)
(* its cusps, and the constancy of the modular functions without poles;      *)
(* chapter IV: forms of half-integral weight for Gamma_0(4)); G. Shimura,    *)
(* "On modular forms of half integral weight", Ann. of Math. 97 (1973),      *)
(* section 2 (theta series with a periodic weight and their transforms).     *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

needs "Congruent/tunnellcusps.ml";;
needs "Congruent/tunnellconst.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Two cancellation rules for quotients of complex numbers (they hold for    *)
(* y = 0 as well, by the convention x / 0 = 0).                              *)
(* ------------------------------------------------------------------------- *)

let TPR_DIV_DIV = prove
 (`!x y j. ~(j = Cx(&0)) ==> (x / j) / (y / j) = x / y`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_INV_INV] THEN
  CONV_TAC COMPLEX_FIELD);;

let TPR_MUL_DIV_MUL = prove
 (`!x y c. ~(c = Cx(&0)) ==> (c * x) / (c * y) = x / y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[complex_div; COMPLEX_INV_MUL] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Series in an exponent class (m k + n)/N. The k-th exponential is          *)
(* exp(2 pi i n z / N) times the k-th power of the nome of period N/m, so    *)
(* the series divided by exp(2 pi i n z / N) is a q-series in that nome.     *)
(* ------------------------------------------------------------------------- *)

let TPR_CEXP_CLASS = prove
 (`!m n N k z.
        ~(m = 0) /\ ~(N = 0)
        ==> cexp(Cx(&2) * Cx pi * ii * Cx(&(m * k + n) / &N) * z) =
            cexp(Cx(&2) * Cx pi * ii * Cx(&n / &N) * z) *
            nome (&N / &m) z pow k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NOME_POW; nome; GSYM CEXP_ADD] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL; CX_ADD; CX_MUL;
              CX_DIV] THEN
  SUBGOAL_THEN `~(Cx(&m) = Cx(&0)) /\ ~(Cx(&N) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ]; CONV_TAC COMPLEX_FIELD]);;

let TPR_SERIES_NOME = prove
 (`!a f m n N.
        ~(m = 0) /\ ~(N = 0) /\
        (!z. &0 < Im z
             ==> ((\k. a k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m * k + n) / &N) * z))
                  sums f z) (from 0))
        ==> !z. &0 < Im z
                ==> ((\k. a k * nome (&N / &m) z pow k) sums
                     f z / cexp(Cx(&2) * Cx pi * ii * Cx(&n / &N) * z))
                    (from 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `inv(cexp(Cx(&2) * Cx pi * ii * Cx(&n / &N) * z))` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
    ASM_SIMP_TAC[TPR_CEXP_CLASS] THEN
    MP_TAC(SPEC `Cx(&2) * Cx pi * ii * Cx(&n / &N) * z` CEXP_NZ) THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[complex_div; COMPLEX_MUL_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* The quotient of two series in one exponent class tends, as Im z -> +oo,   *)
(* to the quotient of their lowest coefficients, if the lowest coefficient   *)
(* of the denominator is not 0 (the q-series tend to their constant terms:   *)
(* QSERIES_LIMIT of Multivariate/periodic_holomorphic.ml).                   *)
(* ------------------------------------------------------------------------- *)

let TPR_QUOTIENT_LIMIT = prove
 (`!a b f g m n N.
        ~(m = 0) /\ ~(N = 0) /\ ~(b 0 = Cx(&0)) /\
        (!z. &0 < Im z
             ==> ((\k. a k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m * k + n) / &N) * z))
                  sums f z) (from 0)) /\
        (!z. &0 < Im z
             ==> ((\k. b k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m * k + n) / &N) * z))
                  sums g z) (from 0))
        ==> ((\z. f z / g z) --> a 0 / b 0) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TPR_SERIES_NOME) THEN
  MP_TAC(ISPECL
   [`b:num->complex`; `g:complex->complex`; `m:num`; `n:num`; `N:num`]
   TPR_SERIES_NOME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`at_im_posinfinity`;
    `\z. (f:complex->complex) z /
         cexp(Cx(&2) * Cx pi * ii * Cx(&n / &N) * z)`;
    `\z. (g:complex->complex) z /
         cexp(Cx(&2) * Cx pi * ii * Cx(&n / &N) * z)`;
    `(a:num->complex) 0`; `(b:num->complex) 0`] LIM_COMPLEX_DIV) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[QSERIES_LIMIT; REAL_LT_DIV];
    ASM_SIMP_TAC[TPR_DIV_DIV; CEXP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of a series in an exponent class are determined by its   *)
(* sum on the upper half-plane (uniqueness of the coefficients of a          *)
(* q-series: QSERIES_UNIQUE of Multivariate/periodic_holomorphic.ml); so a   *)
(* linear relation c1 f = c2 g between the sums of two series in one class   *)
(* holds for their coefficients.                                             *)
(* ------------------------------------------------------------------------- *)

let TPR_SERIES_UNIQUE = prove
 (`!a b f m n N.
        ~(m = 0) /\ ~(N = 0) /\
        (!z. &0 < Im z
             ==> ((\k. a k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m * k + n) / &N) * z))
                  sums f z) (from 0)) /\
        (!z. &0 < Im z
             ==> ((\k. b k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m * k + n) / &N) * z))
                  sums f z) (from 0))
        ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TPR_SERIES_NOME) THEN
  MP_TAC(ISPECL
   [`b:num->complex`; `f:complex->complex`; `m:num`; `n:num`; `N:num`]
   TPR_SERIES_NOME) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC QSERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`&N / &m`;
    `\z. (f:complex->complex) z /
         cexp(Cx(&2) * Cx pi * ii * Cx(&n / &N) * z)`;
    `&0`; `&0`] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; LT_NZ]);;

let TPR_SERIES_COEFFICIENTS = prove
 (`!a b f g c1 c2 m n N.
        ~(m = 0) /\ ~(N = 0) /\
        (!z. &0 < Im z
             ==> ((\k. a k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m * k + n) / &N) * z))
                  sums f z) (from 0)) /\
        (!z. &0 < Im z
             ==> ((\k. b k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m * k + n) / &N) * z))
                  sums g z) (from 0)) /\
        (!z. &0 < Im z ==> c1 * f z = c2 * g z)
        ==> !k. c1 * a k = c2 * b k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\k. c1 * (a:num->complex) k`; `\k. c2 * (b:num->complex) k`;
    `\z. c1 * (f:complex->complex) z`; `m:num`; `n:num`; `N:num`]
   TPR_SERIES_UNIQUE) THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SERIES_COMPLEX_LMUL]; SIMP_TAC[FUN_EQ_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Translation by a natural number t with N | t m multiplies the sum of a    *)
(* series in the exponent class (m k + n)/N by exp(2 pi i t n / N): the      *)
(* factor exp(2 pi i t (m k + n) / N) of the k-th term does not depend on k. *)
(* So the quotient of two series in one class has the period t.              *)
(* ------------------------------------------------------------------------- *)

let TPR_SERIES_SHIFT = prove
 (`!a f m n N t.
        ~(N = 0) /\ N divides t * m /\
        (!z. &0 < Im z
             ==> ((\k. a k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m * k + n) / &N) * z))
                  sums f z) (from 0))
        ==> !z. &0 < Im z
                ==> f(z + Cx(&t)) =
                    cexp(Cx(&2) * Cx pi * ii * Cx(&(t * n) / &N)) * f z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC
   [`\k. (a:num->complex) k *
         cexp(Cx(&2) * Cx pi * ii * Cx(&(m * k + n) / &N) * (z + Cx(&t)))`;
    `from 0`] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o
    SPEC `cexp(Cx(&2) * Cx pi * ii * Cx(&(t * n) / &N))` o
    MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `k:num` THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii * Cx(&(m * k + n) / &N) * (z + Cx(&t))) =
    cexp(Cx(&2) * Cx pi * ii * Cx(&((t * m) * k) / &N)) *
    cexp(Cx(&2) * Cx pi * ii * Cx(&(t * n) / &N)) *
    cexp(Cx(&2) * Cx pi * ii * Cx(&(m * k + n) / &N) * z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL; CX_ADD; CX_MUL;
                CX_DIV; complex_div] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cexp(Cx(&2) * Cx pi * ii * Cx(&((t * m) * k) / &N)) = Cx(&1)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[COMPLEX_ROOT_UNITY_EQ_1; DIVIDES_RMUL];
    CONV_TAC COMPLEX_RING]);;

let TPR_QUOTIENT_SHIFT = prove
 (`!a b f g m n N t.
        ~(N = 0) /\ N divides t * m /\
        (!z. &0 < Im z
             ==> ((\k. a k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m * k + n) / &N) * z))
                  sums f z) (from 0)) /\
        (!z. &0 < Im z
             ==> ((\k. b k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m * k + n) / &N) * z))
                  sums g z) (from 0))
        ==> !z. &0 < Im z ==> f(z + Cx(&t)) / g(z + Cx(&t)) = f z / g z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TPR_SERIES_SHIFT) THEN
  MP_TAC(ISPECL
   [`b:num->complex`; `g:complex->complex`; `m:num`; `n:num`; `N:num`;
    `t:num`] TPR_SERIES_SHIFT) THEN
  ASM_SMT_TAC[TPR_MUL_DIV_MUL; CEXP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The constancy of a quotient. Let f, g be holomorphic on the upper         *)
(* half-plane, g without zeros, such that f(z) and g(z), f(-1/z) / j2(z) and *)
(* g(-1/z) / j2(z), f(-1/z + 1/2) / j3(z) and g(-1/z + 1/2) / j3(z) are sums *)
(* of series in one exponent class for each pair, the first class with       *)
(* N1 | m1 and the second with N2 | 4 m2, and the lowest coefficients of the *)
(* three series for g are not 0. Then r = f/g has the period 1, r(-1/z) has  *)
(* the period 4, and r(z), r(-1/z), r(-1/z + 1/2) have limits at +i oo; so r *)
(* is constant, equal to each of the three limits.                           *)
(* ------------------------------------------------------------------------- *)

let TPR_IM_NEG_INV = prove
 (`!z. &0 < Im(--inv z) <=> &0 < Im z`,
  REWRITE_TAC[IM_NEG; REAL_NEG_GT0; IM_COMPLEX_INV_LT_0]);;

let TPR_QUOTIENT_CONSTANT = prove
 (`!f g j2 j3 a a' b b' c c' m1 n1 N1 m2 n2 N2 m3 n3 N3.
        f holomorphic_on upper_halfplane /\
        g holomorphic_on upper_halfplane /\
        (!z. &0 < Im z ==> ~(g z = Cx(&0))) /\
        (!z. &0 < Im z ==> ~(j2 z = Cx(&0))) /\
        (!z. &0 < Im z ==> ~(j3 z = Cx(&0))) /\
        ~(m1 = 0) /\ ~(N1 = 0) /\ N1 divides m1 /\
        ~(m2 = 0) /\ ~(N2 = 0) /\ N2 divides 4 * m2 /\
        ~(m3 = 0) /\ ~(N3 = 0) /\
        ~(a' 0 = Cx(&0)) /\ ~(b' 0 = Cx(&0)) /\ ~(c' 0 = Cx(&0)) /\
        (!z. &0 < Im z
             ==> ((\k. a k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m1 * k + n1) / &N1) * z))
                  sums f z) (from 0)) /\
        (!z. &0 < Im z
             ==> ((\k. a' k * cexp(Cx(&2) * Cx pi * ii *
                                   Cx(&(m1 * k + n1) / &N1) * z))
                  sums g z) (from 0)) /\
        (!z. &0 < Im z
             ==> ((\k. b k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m2 * k + n2) / &N2) * z))
                  sums f(--inv z) / j2 z) (from 0)) /\
        (!z. &0 < Im z
             ==> ((\k. b' k * cexp(Cx(&2) * Cx pi * ii *
                                   Cx(&(m2 * k + n2) / &N2) * z))
                  sums g(--inv z) / j2 z) (from 0)) /\
        (!z. &0 < Im z
             ==> ((\k. c k * cexp(Cx(&2) * Cx pi * ii *
                                  Cx(&(m3 * k + n3) / &N3) * z))
                  sums f(--inv z + Cx(&1 / &2)) / j3 z) (from 0)) /\
        (!z. &0 < Im z
             ==> ((\k. c' k * cexp(Cx(&2) * Cx pi * ii *
                                   Cx(&(m3 * k + n3) / &N3) * z))
                  sums g(--inv z + Cx(&1 / &2)) / j3 z) (from 0))
        ==> !z. &0 < Im z
                ==> a' 0 * f z = a 0 * g z /\
                    b' 0 * f z = b 0 * g z /\
                    c' 0 * f z = c 0 * g z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `((\z. f z / g z) --> a 0 / a' 0) at_im_posinfinity /\
    ((\z. f(--inv z) / g(--inv z)) --> b 0 / b' 0) at_im_posinfinity /\
    ((\z. f(--inv z + Cx(&1 / &2)) / g(--inv z + Cx(&1 / &2))) -->
     c 0 / c' 0) at_im_posinfinity`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`a:num->complex`; `a':num->complex`; `f:complex->complex`;
        `g:complex->complex`; `m1:num`; `n1:num`; `N1:num`]
       TPR_QUOTIENT_LIMIT) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL
       [`b:num->complex`; `b':num->complex`;
        `\z. (f:complex->complex)(--inv z) / j2 z`;
        `\z. (g:complex->complex)(--inv z) / j2 z`;
        `m2:num`; `n2:num`; `N2:num`] TPR_QUOTIENT_LIMIT);
      MP_TAC(ISPECL
       [`c:num->complex`; `c':num->complex`;
        `\z. (f:complex->complex)(--inv z + Cx(&1 / &2)) / j3 z`;
        `\z. (g:complex->complex)(--inv z + Cx(&1 / &2)) / j3 z`;
        `m3:num`; `n3:num`; `N3:num`] TPR_QUOTIENT_LIMIT)] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] LIM_TRANSFORM_EVENTUALLY) THEN
    ASM_SMT_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT; TPR_DIV_DIV];
    ALL_TAC] THEN
  MP_TAC(SPEC `\z. (f:complex->complex) z / g z`
    GAMMA0_4_INVARIANT_CONSTANT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[HOLOMORPHIC_ON_DIV; IN_UPPER_HALFPLANE];
      MP_TAC(ISPECL
       [`a:num->complex`; `a':num->complex`; `f:complex->complex`;
        `g:complex->complex`; `m1:num`; `n1:num`; `N1:num`; `1`]
       TPR_QUOTIENT_SHIFT) THEN
      ASM_REWRITE_TAC[MULT_CLAUSES];
      MP_TAC(ISPECL
       [`b:num->complex`; `b':num->complex`;
        `\z. (f:complex->complex)(--inv z) / j2 z`;
        `\z. (g:complex->complex)(--inv z) / j2 z`;
        `m2:num`; `n2:num`; `N2:num`; `4`] TPR_QUOTIENT_SHIFT) THEN
      ASM_SMT_TAC[IM_ADD; IM_CX; TPR_IM_NEG_INV; TPR_DIV_DIV;
        COMPLEX_INV_NEG; COMPLEX_NEG_NEG; COMPLEX_INV_INV];
      ASM_SIMP_TAC[LIM_IMP_EVENTUALLY_BOUNDED];
      ASM_SIMP_TAC[LIM_IMP_EVENTUALLY_BOUNDED];
      ASM_SIMP_TAC[LIM_IMP_EVENTUALLY_BOUNDED]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:complex`) THEN
  SUBGOAL_THEN
   `(a:num->complex) 0 / a' 0 = l /\ (b:num->complex) 0 / b' 0 = l /\
    (c:num->complex) 0 / c' 0 = l`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(ISPEC `at_im_posinfinity` LIM_UNIQUE) THENL
     [EXISTS_TAC `\z. (f:complex->complex) z / g z`;
      EXISTS_TAC `\z. (f:complex->complex)(--inv z) / g(--inv z)`;
      EXISTS_TAC
       `\z. (f:complex->complex)(--inv z + Cx(&1 / &2)) /
            g(--inv z + Cx(&1 / &2))`] THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_AT_IM_POSINFINITY] THEN
    MATCH_MP_TAC LIM_EVENTUALLY THEN
    REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY_LT] THEN EXISTS_TAC `&0` THEN
    ASM_SMT_TAC[IM_ADD; IM_CX; TPR_IM_NEG_INV];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(f:complex->complex) z / g z = l` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((g:complex->complex) z = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(a:num->complex) 0 / a' 0 = l`; `(b:num->complex) 0 / b' 0 = l`;
    `(c:num->complex) 0 / c' 0 = l`;
    `~((a':num->complex) 0 = Cx(&0))`; `~((b':num->complex) 0 = Cx(&0))`;
    `~((c':num->complex) 0 = Cx(&0))`] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The untwisted series. The cone character of 1 is the empty product, so    *)
(* tunnell_twisted_sum 1 w m is tunnell_sum m and the two series for d = 1   *)
(* do not depend on the base vector. The vectors with Q0(v) = 1 are (0,1,0)  *)
(* and (0,-1,0), both with the sign +1, so the lowest coefficients of the    *)
(* two series are 2.                                                         *)
(* ------------------------------------------------------------------------- *)

let TPR_TWISTED_SUM_1 = prove
 (`!w m. tunnell_twisted_sum 1 w m = tunnell_sum m`,
  REWRITE_TAC[tunnell_twisted_sum; tunnell_sum; TTH_CONE_CHARACTER_1;
              MULT_CLAUSES; INT_MUL_LID; ETA_AX]);;

let TPR_SERIES_BASE = prove
 (`!w. tunnell_series 1 w = tunnell_series 1 (&0,&1,&0) /\
       tunnell_count_series 1 w = tunnell_count_series 1 (&0,&1,&0)`,
  REWRITE_TAC[FUN_EQ_THM; tunnell_series; tunnell_count_series;
              tunnell_twisted_sum; tunnell_twisted_count;
              TTH_CONE_CHARACTER_1]);;

let TPR_VECTORS_1_LEMMA_1 = prove
 (`!x:int. abs x <= x pow 2`,
  MATCH_ACCEPT_TAC INT_ABS_LE_POW_2);;

let TPR_VECTORS_1 = prove
 (`{v | tunnell_q0 v = &1} = {(&0,&1,&0), (&0,-- &1,&0)}`,
  REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_INSERT;
              NOT_IN_EMPTY; PAIR_EQ; tunnell_q0] THEN
  ASM_SMT_TAC[TPR_VECTORS_1_LEMMA_1]);;

let TPR_BASE_COEFFICIENTS = prove
 (`!w. tunnell_twisted_sum 1 w 1 = &2 /\ tunnell_twisted_count 1 w 1 = &2`,
  SIMP_TAC[tunnell_twisted_sum; tunnell_twisted_count; TTH_CONE_CHARACTER_1;
    MULT_CLAUSES; INT_MUL_LID; TPR_VECTORS_1; ISUM_CLAUSES; FINITE_INSERT;
    FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[tunnell_sign; INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The factor sqrt(-i z)^3 of weight 3/2 has no zero in the upper            *)
(* half-plane.                                                               *)
(* ------------------------------------------------------------------------- *)

let TPR_WEIGHT_NONZERO = prove
 (`!z. &0 < Im z ==> ~(csqrt(--ii * z) pow 3 = Cx(&0))`,
  ASM_SMT_TAC[COMPLEX_POW_EQ_0; CSQRT_EQ_0; COMPLEX_ENTIRE;
    COMPLEX_NEG_EQ_0; II_NZ; IM_CX]);;

(* ------------------------------------------------------------------------- *)
(* The proportionality of the series with signs: f = tunnell_series d w and  *)
(* g = tunnell_series 1 w have expansions in the classes (8 k + 1)/8 at      *)
(* +i oo, (4 k + 1)/16 at the cusp 0 and (8 k + 3)/32 at the cusp 1/2, and   *)
(* the lowest coefficient of g at +i oo is 2.                                *)
(* ------------------------------------------------------------------------- *)

let TPR_SERIES_PROPORTIONAL = prove
 (`!d w. squarefree d /\ (d == 1) (mod 8) /\
         (!p. prime p /\ p divides d ==> cone_vector p w)
         ==> !z. &0 < Im z
                 ==> Cx(&2) * tunnell_series d w z =
                     Cx(real_of_int(tunnell_twisted_sum d w 1)) *
                     tunnell_series 1 w z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ONCE_REWRITE_TAC[TPR_SERIES_BASE] THEN
  MP_TAC(SPEC_ALL TUNNELL_SERIES_HALF_S) THEN
  MP_TAC(SPEC_ALL TUNNELL_SERIES_S) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num->complex`) THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->complex`) THEN
  MP_TAC TUNNELL_BASE_LEADING THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b':num->complex` STRIP_ASSUME_TAC)
   (CONJUNCTS_THEN2
     (X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC) (K ALL_TAC))) THEN
  MP_TAC(ISPECL
   [`tunnell_series d w`; `tunnell_series 1 (&0,&1,&0)`;
    `\z. csqrt(--ii * z) pow 3`; `\z. csqrt(--ii * z) pow 3`;
    `\k. Cx(real_of_int(tunnell_twisted_sum d w (8 * k + 1)))`;
    `\k. Cx(real_of_int(tunnell_twisted_sum 1 (&0,&1,&0) (8 * k + 1)))`;
    `b:num->complex`; `b':num->complex`; `c:num->complex`;
    `c':num->complex`; `8`; `1`; `8`; `4`; `1`; `16`; `8`; `3`; `32`]
   TPR_QUOTIENT_CONSTANT) THEN
  ASM_SMT_TAC[DIVIDES_REFL; TUNNELL_SERIES_HOLOMORPHIC; TUNNELL_SERIES_NONZERO;
    TPR_WEIGHT_NONZERO; TUNNELL_SERIES_SUMS; TPR_BASE_COEFFICIENTS;
    CX_INJ]);;

(* ------------------------------------------------------------------------- *)
(* The vanishing of the series without signs for d > 1: the classes are      *)
(* (8 k + 1)/8, k/4 and (8 k + 5)/32, and the constant term of the expansion *)
(* of f = tunnell_count_series d w at the cusp 0 is 0.                       *)
(* ------------------------------------------------------------------------- *)

let TPR_COUNT_SERIES_ZERO = prove
 (`!d w. squarefree d /\ (d == 1) (mod 8) /\ 1 < d /\
         (!p. prime p /\ p divides d ==> cone_vector p w)
         ==> !z. &0 < Im z ==> tunnell_count_series d w z = Cx(&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TUNNELL_COUNT_SERIES_HALF_S) THEN
  MP_TAC(SPEC_ALL TUNNELL_COUNT_SERIES_S) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->complex` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_TAC `c:num->complex`) THEN
  MP_TAC TUNNELL_BASE_LEADING THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `b':num->complex` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `c':num->complex` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`tunnell_count_series d w`; `tunnell_count_series 1 (&0,&1,&0)`;
    `\z. csqrt(--ii * z) pow 3`; `\z. csqrt(--ii * z) pow 3`;
    `\k. Cx(real_of_int(tunnell_twisted_count d w (8 * k + 1)))`;
    `\k. Cx(real_of_int(tunnell_twisted_count 1 (&0,&1,&0) (8 * k + 1)))`;
    `b:num->complex`; `b':num->complex`; `c:num->complex`;
    `c':num->complex`; `8`; `1`; `8`; `1`; `0`; `4`; `8`; `5`; `32`]
   TPR_QUOTIENT_CONSTANT) THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN ASM_SMT_TAC[DIVIDES_REFL;
    TUNNELL_SERIES_HOLOMORPHIC; TUNNELL_SERIES_NONZERO; TPR_WEIGHT_NONZERO;
    TUNNELL_SERIES_SUMS; TPR_BASE_COEFFICIENTS; CX_INJ;
    COMPLEX_ENTIRE]);;

(* ------------------------------------------------------------------------- *)
(* The theorems: the coefficients of the two series at the numbers           *)
(* m = 8 k + 1.                                                              *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_TWISTED_SUM = prove
 (`!d w m. squarefree d /\ (d == 1) (mod 8) /\ (m == 1) (mod 8) /\
           (!p. prime p /\ p divides d ==> cone_vector p w)
           ==> &2 * tunnell_twisted_sum d w m =
               tunnell_twisted_sum d w 1 * tunnell_sum m`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  UNDISCH_TAC `(m == 1) (mod 8)` THEN REWRITE_TAC[CONG_TO_1; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE `1 + k * 8 = 8 * k + 1`] THEN
  MP_TAC(ISPECL
   [`\k. Cx(real_of_int(tunnell_twisted_sum d w (8 * k + 1)))`;
    `\k. Cx(real_of_int(tunnell_twisted_sum 1 w (8 * k + 1)))`;
    `tunnell_series d w`; `tunnell_series 1 w`; `Cx(&2)`;
    `Cx(real_of_int(tunnell_twisted_sum d w 1))`; `8`; `1`; `8`]
   TPR_SERIES_COEFFICIENTS) THEN
  ASM_SMT_TAC[TUNNELL_SERIES_SUMS; TPR_SERIES_PROPORTIONAL;
    TPR_TWISTED_SUM_1; CX_MUL; CX_INJ]);;

let TUNNELL_TWISTED_COUNT = prove
 (`!d w m. squarefree d /\ (d == 1) (mod 8) /\ 1 < d /\ (m == 1) (mod 8) /\
           (!p. prime p /\ p divides d ==> cone_vector p w)
           ==> tunnell_twisted_count d w m = &0`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  UNDISCH_TAC `(m == 1) (mod 8)` THEN REWRITE_TAC[CONG_TO_1; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE `1 + k * 8 = 8 * k + 1`] THEN
  MP_TAC(ISPECL
   [`\k. Cx(real_of_int(tunnell_twisted_count d w (8 * k + 1)))`;
    `\k. Cx(real_of_int(tunnell_twisted_count d w (8 * k + 1)))`;
    `tunnell_count_series d w`; `tunnell_count_series d w`; `Cx(&1)`;
    `Cx(&0)`; `8`; `1`; `8`] TPR_SERIES_COEFFICIENTS) THEN
  ASM_SMT_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_LID;
    TUNNELL_SERIES_SUMS; TPR_COUNT_SERIES_ZERO; CX_INJ]);;
