(* ========================================================================= *)
(* The form H1 of weight 3/2 on Gamma_0(16): the part of Tunnell's theta     *)
(* series with the exponents 1 (mod 8), as an eta quotient.                  *)
(*                                                                           *)
(*   tunnell_h1 z = eta(2 z)^6 / (eta(z) eta(4 z)^2)                         *)
(*                = eta(z) eta(2 z) theta(z) = eta(z)^3 / u(z)               *)
(*                = q^(1/8) (1 + q - 4 q^2 - 3 q^3 + 4 q^4 + ...)            *)
(*                                                                           *)
(* Here eta = modular_eta, theta = jacobi_theta (the sum of the              *)
(* exp(2 pi i n^2 z) over the integers n), q = exp(2 pi i z) = nome (&1) z   *)
(* and q^(1/8) = nome (&8) z. In the variable 8 z this is the part with the  *)
(* exponents 1 (mod 8) of Tunnell's form eta(8 z) eta(16 z) theta(2 z): the  *)
(* coefficient of q^(k + 1/8) in H1 is tunnell_sum (8 k + 1) / 2, where      *)
(* tunnell_sum n is the sum of the signs (-1)^z over the integer solutions   *)
(* of 2 x^2 + y^2 + 8 z^2 = n (Congruent/tunnell.ml). The functions          *)
(* u(z) = fermat_t(z / 4) = theta(z + 1/2) / theta(z) and                    *)
(* x = hauptmodul_16 = 4 u / (1 - u) = 1 / q - 2 + ... are the Hauptmoduln   *)
(* of Gamma_0(16) of Modular/hauptmodul_16.ml.                               *)
(*                                                                           *)
(*   TUNNELL_H1_THETA: H1 = eta(z) eta(2 z) theta(z) on the upper            *)
(*     half-plane.                                                           *)
(*   TUNNELL_H1_FERMAT: H1 u = eta^3 there.                                  *)
(*   TUNNELL_H1_NONZERO, HOLOMORPHIC_ON_TUNNELL_H1: H1 has no zero, and it   *)
(*     is holomorphic on the upper half-plane.                               *)
(*   TUNNELL_H1_SERIES: tunnell_series 1 w z = 2 H1(z), where the left side  *)
(*     is the sum of the tunnell_sum (8 k + 1) q^(k + 1/8)                   *)
(*     (Congruent/tunnelltheta.ml).                                          *)
(*   TUNNELL_H1_QSERIES: H1 / q^(1/8) is the sum of the a(n) q^n with        *)
(*     integers a(n), 2 a(n) = tunnell_sum (8 n + 1) and a(0) = a(1) = 1.    *)
(*   ETA_CUBE_QSERIES: eta^3 / q^(1/8) is the sum of the e(n) q^n with       *)
(*     integers e(n), e(0) = 1 and e(1) = -3.                                *)
(*   TUNNELL_POLE_FORMS: for every m >= 1 there are integers p(1), ...,      *)
(*     p(m) = 1 and b(0), b(1), ... with                                     *)
(*       H1 (p(1) x + ... + p(m) x^m) = q^(1/8 - m) + q^(1/8) sum b(n) q^n   *)
(*     on the upper half-plane.                                              *)
(*                                                                           *)
(* Method. The eta quotients of Modular/theta_derivatives.ml for theta(z),   *)
(* theta(z + 1/2) and theta(z) - theta(4 z) give the product with theta,     *)
(* H1 u = eta^3 and (theta(z / 8) - theta(z / 2)) theta(z + 1/2) =           *)
(* 2 eta(z) eta(2 z), which turns the product of three theta series of       *)
(* TUNNELL_SERIES_THETA into 2 H1.                                           *)
(*                                                                           *)
(* The expansions. With Euler's function E(q), the product of the 1 - q^n,   *)
(* eta(z) = q^(1/24) E(q), so that                                           *)
(*   H1 / q^(1/8) = E(q^2)^6 / (E(q) E(q^4)^2),   eta^3 / q^(1/8) = E(q)^3.  *)
(* E is a power series with integer coefficients                             *)
(* (EULER_FUNCTION_INTEGER_SERIES) that begins with 1 - q, since             *)
(* E(q) - (1 - q) = O(q^2) (TH1_EULER_QSERIES). Products, powers and         *)
(* inverses of power series in q with integer coefficients, and the          *)
(* substitutions q -> q^d, are followed together with the first two          *)
(* coefficients (TH1_QSERIES_MUL, TH1_QSERIES_POW, TH1_QSERIES_INV,          *)
(* TH1_QSERIES_DILATION). The coefficients of H1 / q^(1/8) are half the      *)
(* signed counts because a function has only one expansion in powers of q    *)
(* (QSERIES_UNIQUE).                                                         *)
(*                                                                           *)
(* The pole forms. Let f and q x be power series in q with integer           *)
(* coefficients and constant term 1. Then for all integers c(0), ...,        *)
(* c(m - 1) there are integers p(1), ..., p(m) with p(m) = c(0) such that    *)
(* q^m f (p(1) x + ... + p(m) x^m) is a power series in q with integer       *)
(* coefficients that begins with c(0) + c(1) q + ... + c(m - 1) q^(m - 1)    *)
(* (TH1_PRINCIPAL_PART). This is proved by induction on m: the series        *)
(* f (q x)^(m + 1) = 1 + g(1) q + ... times c(0) has the right constant      *)
(* term, and what is left is q times the same problem for m and the          *)
(* numbers c(i + 1) - c(0) g(i + 1). For f = H1 / q^(1/8), x = hauptmodul_16 *)
(* and c = (1, 0, ..., 0) this is the claim, after division by q^m.          *)
(*                                                                           *)
(* Sources: J. B. Tunnell, A classical Diophantine problem and modular forms *)
(* of weight 3/2 (Inventiones mathematicae 72, 1983); N. Koblitz,            *)
(* Introduction to Elliptic Curves and Modular Forms, chapter IV;            *)
(* E. T. Whittaker and G. N. Watson, A Course of Modern Analysis,            *)
(* chapter XXI, for the theta constants as infinite products.                *)
(* ========================================================================= *)
(* Pruned for this repository: 24 of the 25 theorems of this file are kept.  *)

needs "Congruent/tunnelltheta.ml";;
needs "Modular/hauptmodul_16.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The form H1.                                                              *)
(* ------------------------------------------------------------------------- *)

let tunnell_h1 = new_definition
 `tunnell_h1 z =
        modular_eta(Cx(&2) * z) pow 6 /
        (modular_eta z * modular_eta(Cx(&4) * z) pow 2)`;;

(* ------------------------------------------------------------------------- *)
(* The product with theta, by theta(z) eta(z)^2 eta(4 z)^2 = eta(2 z)^5; the *)
(* product with u = theta(z + 1/2) / theta(z), by                            *)
(* theta(z + 1/2) eta(2 z) = eta(z)^2; the zeros and the holomorphy, from    *)
(* those of eta.                                                             *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_H1_THETA = prove
 (`!z. z IN upper_halfplane
       ==> tunnell_h1 z =
           modular_eta z * modular_eta(Cx(&2) * z) * jacobi_theta z`,
  GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE; tunnell_h1] THEN
  DISCH_THEN(MP_TAC o MATCH_MP JACOBI_THETA_ETA) THEN
  MP_TAC(SPEC_ALL MODULAR_ETA_NONZERO) THEN
  MP_TAC(SPEC `Cx(&4) * z` MODULAR_ETA_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

let TUNNELL_H1_FERMAT = prove
 (`!z. z IN upper_halfplane
       ==> tunnell_h1 z * fermat_t(z / Cx(&4)) = modular_eta z pow 3`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o CONJUNCT1 o MATCH_MP HM16_FERMAT_T_QUARTER) THEN
  ASM_SIMP_TAC[TUNNELL_H1_THETA] THEN
  POP_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JACOBI_THETA_HALF_SHIFT_ETA) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JACOBI_THETA_NONZERO) THEN
  MP_TAC(SPEC `Cx(&2) * z` MODULAR_ETA_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

let TUNNELL_H1_NONZERO = prove
 (`!z. ~(tunnell_h1 z = Cx(&0))`,
  REWRITE_TAC[tunnell_h1; COMPLEX_DIV_EQ_0; COMPLEX_ENTIRE;
              COMPLEX_POW_EQ_0; MODULAR_ETA_NONZERO]);;

let TH1_HOLOMORPHIC_ETA_DILATION = prove
 (`!c. &0 < c
       ==> (\z. modular_eta(Cx c * z)) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. Cx c * z`; `modular_eta`;
    `upper_halfplane`; `upper_halfplane`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
  ASM_SIMP_TAC[o_DEF; HOLOMORPHIC_ON_MODULAR_ETA; HOLOMORPHIC_ON_MUL;
    HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST; IN_UPPER_HALFPLANE; IM_MUL_CX;
    REAL_LT_MUL]);;

let HOLOMORPHIC_ON_TUNNELL_H1 = prove
 (`tunnell_h1 holomorphic_on upper_halfplane`,
  SUBGOAL_THEN
   `tunnell_h1 =
    \z. modular_eta(Cx(&2) * z) pow 6 /
        (modular_eta z * modular_eta(Cx(&4) * z) pow 2)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; tunnell_h1]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
  REWRITE_TAC[COMPLEX_ENTIRE; COMPLEX_POW_EQ_0; MODULAR_ETA_NONZERO] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_POW;
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_MODULAR_ETA] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW] THEN
  MATCH_MP_TAC TH1_HOLOMORPHIC_ETA_DILATION THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The generating series of the signed counts tunnell_sum (8 k + 1) is       *)
(* (theta(z / 8) - theta(z / 2)) theta(z) theta(z + 1/2); the first factor   *)
(* is 2 eta(2 z)^2 / eta(z) and the last one is eta(z)^2 / eta(2 z).         *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_H1_SERIES = prove
 (`!w z. z IN upper_halfplane
         ==> tunnell_series 1 w z = Cx(&2) * tunnell_h1 z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[TUNNELL_H1_THETA] THEN
  POP_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  ASM_SIMP_TAC[TUNNELL_SERIES_THETA] THEN
  MP_TAC(SPEC `z / Cx(&8)` JACOBI_THETA_ODD_ETA) THEN
  ASM_SIMP_TAC[IM_DIV_CX; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH;
    COMPLEX_FIELD `Cx(&4) * z / Cx(&8) = z / Cx(&2)`;
    COMPLEX_FIELD `Cx(&8) * z / Cx(&8) = z`;
    COMPLEX_FIELD `Cx(&16) * z / Cx(&8) = Cx(&2) * z`] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JACOBI_THETA_HALF_SHIFT_ETA) THEN
  MP_TAC(SPEC_ALL MODULAR_ETA_NONZERO) THEN
  MP_TAC(SPEC `Cx(&2) * z` MODULAR_ETA_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Euler's function E(q), the product of the 1 - q^n, is a power series      *)
(* with integer coefficients that begins with 1 - q: the difference          *)
(* E(q) - (1 - q) is O(q^2), so its coefficients of 1 and q vanish.          *)
(* ------------------------------------------------------------------------- *)

let TH1_EULER_QSERIES = prove
 (`?a. (!n. integer(a n)) /\ a 0 = &1 /\ a 1 = -- &1 /\
       (!z. &0 < Im z
            ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                 euler_function(nome (&1) z)) (from 0))`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC
    EULER_FUNCTION_INTEGER_SERIES THEN
  EXISTS_TAC `a:num->real` THEN
  ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01] THEN
  MP_TAC(ISPECL
   [`&1`;
    `\z. euler_function(nome (&1) z) - (Cx(&1) - nome (&1) z pow 1)`;
    `\n. Cx(a n) -
         ((if n = 0 then Cx(&1) else Cx(&0)) -
          (if n = 1 then Cx(&1) else Cx(&0)))`;
    `&0`; `2`] QSERIES_BOUNDED_DIV_NOME_POW) THEN
  REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; SERIES_SUB; NORM_NOME_LT_1;
        REAL_LT_01; QSERIES_CONST; QSERIES_NOME_POW];
      EXISTS_TAC `&2 * exp(&1)` THEN
      MP_TAC(BETA_RULE(ISPECL
       [`&1`;
        `\q. norm((euler_function q - (Cx(&1) - q pow 1)) / q pow 2) <=
             &2 * exp(&1)`]
       EVENTUALLY_AT_IM_POSINFINITY_NOME)) THEN
      REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[EVENTUALLY_AT] THEN EXISTS_TAC `&1 / &2` THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN X_GEN_TAC `q:complex` THEN
      REWRITE_TAC[dist; COMPLEX_SUB_RZERO] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_NORM_DIV; COMPLEX_NORM_POW; REAL_LE_LDIV_EQ;
        REAL_POW_LT] THEN
      ASM_SMT_TAC[EULER_FUNCTION_PARTIAL_PRODUCT_BOUND; CPRODUCT_SING_NUMSEG]];
    DISCH_THEN(MP_TAC o SPEC `1`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM CX_INJ; CX_NEG] THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Power series in q with integer coefficients, with their first two         *)
(* coefficients: the product, the inverse of a series with constant term 1,  *)
(* the substitution q -> q^d for d >= 2, and the powers of a series with     *)
(* constant term 1.                                                          *)
(* ------------------------------------------------------------------------- *)

let TH1_QSERIES_MUL = prove
 (`!f g a0 a1 b0 b1.
        (?a. (!n. integer(a n)) /\ a 0 = a0 /\ a 1 = a1 /\
             (!z. &0 < Im z
                  ==> ((\n. Cx(a n) * nome (&1) z pow n) sums f z)
                      (from 0))) /\
        (?a. (!n. integer(a n)) /\ a 0 = b0 /\ a 1 = b1 /\
             (!z. &0 < Im z
                  ==> ((\n. Cx(a n) * nome (&1) z pow n) sums g z)
                      (from 0)))
        ==> ?a. (!n. integer(a n)) /\ a 0 = a0 * b0 /\
                a 1 = a0 * b1 + a1 * b0 /\
                (!z. &0 < Im z
                     ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                          f z * g z) (from 0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:num->real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `v:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\n. sum(0..n) (\i. (u:num->real) i * v(n - i))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC INTEGER_SUM THEN ASM_SIMP_TAC[INTEGER_MUL];
    ASM_REWRITE_TAC[SUM_SING_NUMSEG; SUB_0];
    ASM_SMT_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG];
    MP_TAC(ISPECL
     [`&1:real`; `f:complex->complex`; `g:complex->complex`;
      `\n. Cx((u:num->real) n)`; `\n. Cx((v:num->real) n)`; `&0:real`]
     QSERIES_MUL) THEN
    ASM_REWRITE_TAC[REAL_LT_01; GSYM CX_MUL; VSUM_CX]]);;

let TH1_QSERIES_INV = prove
 (`!f a1.
        (?a. (!n. integer(a n)) /\ a 0 = &1 /\ a 1 = a1 /\
             (!z. &0 < Im z
                  ==> ((\n. Cx(a n) * nome (&1) z pow n) sums f z)
                      (from 0))) /\
        (!z. &0 < Im z ==> ~(f z = Cx(&0)))
        ==> ?a. (!n. integer(a n)) /\ a 0 = &1 /\ a 1 = --a1 /\
                (!z. &0 < Im z
                     ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                          inv(f z)) (from 0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:num->real` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`&1:real`; `f:complex->complex`; `u:num->real`; `&0:real`]
   INTEGER_QSERIES_INV) THEN
  ASM_SMT_TAC[SUM_CLAUSES_LEFT; SUM_SING_NUMSEG]);;

let TH1_QSERIES_DILATION = prove
 (`!f d a0 a1.
        2 <= d /\
        (?a. (!n. integer(a n)) /\ a 0 = a0 /\ a 1 = a1 /\
             (!z. &0 < Im z
                  ==> ((\n. Cx(a n) * nome (&1) z pow n) sums f z)
                      (from 0)))
        ==> ?a. (!n. integer(a n)) /\ a 0 = a0 /\ a 1 = &0 /\
                (!z. &0 < Im z
                     ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                          f(Cx(&d) * z)) (from 0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `u:num->real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\n. if d divides n then (u:num->real)(n DIV d) else &0` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[INTEGER_CLOSED];
    ASM_REWRITE_TAC[DIVIDES_0; DIV_0];
    ASM_SIMP_TAC[DIVIDES_ONE; ARITH_RULE `2 <= d ==> ~(d = 1)`];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`&1:real`; `f:complex->complex`; `\n. Cx((u:num->real) n)`;
      `&0:real`; `d:num`] QSERIES_DILATION) THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= d ==> ~(d = 0)`] THEN
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    REWRITE_TAC[MESON[]
     `Cx(if p then x else &0) = if p then Cx x else Cx(&0)`] THEN
    ASM_SMT_TAC[REAL_LT_MUL]]);;

let TH1_QSERIES_POW = prove
 (`!f a1 m.
        (?a. (!n. integer(a n)) /\ a 0 = &1 /\ a 1 = a1 /\
             (!z. &0 < Im z
                  ==> ((\n. Cx(a n) * nome (&1) z pow n) sums f z)
                      (from 0)))
        ==> ?a. (!n. integer(a n)) /\ a 0 = &1 /\ a 1 = &m * a1 /\
                (!z. &0 < Im z
                     ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                          f z pow m) (from 0))`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[complex_pow] THENL
   [EXISTS_TAC `\n. if n = 0 then &1 else &0` THEN
    REWRITE_TAC[ARITH_EQ; REAL_MUL_LZERO] THEN CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED];
      REWRITE_TAC[MESON[] `Cx(if p then &1 else &0) = if p then Cx(&1) else
        Cx(&0)`; QSERIES_CONST]];
    MP_TAC(ISPECL
     [`f:complex->complex`; `\z. (f:complex->complex) z pow m`;
      `&1`; `a1:real`; `&1`; `&m * a1`] TH1_QSERIES_MUL) THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* H1 and eta^3 through Euler's function, from eta(z) = q^(1/24) E(q), and   *)
(* their expansions: H1 / q^(1/8) = 1 + q + ... and                          *)
(* eta^3 / q^(1/8) = 1 - 3 q + ..., with integer coefficients.               *)
(* ------------------------------------------------------------------------- *)

let TH1_EULER_QUOTIENT = prove
 (`!z. &0 < Im z
       ==> tunnell_h1 z / nome (&8) z =
           euler_function(nome (&1) (Cx(&2) * z)) pow 6 *
           inv(euler_function(nome (&1) z)) *
           inv(euler_function(nome (&1) (Cx(&4) * z)) pow 2)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tunnell_h1; MODULAR_ETA_NOME; IM_MUL_CX;
    REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
  SUBGOAL_THEN
   `nome (&24) (Cx(&2) * z) pow 6 =
    nome (&24) z * nome (&24) (Cx(&4) * z) pow 2 * nome (&8) z`
  MP_TAC THENL
   [REWRITE_TAC[NOME_POW; nome; GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&24`; `z:complex`] NOME_NZ) THEN
  MP_TAC(SPECL [`&24`; `Cx(&4) * z`] NOME_NZ) THEN
  MP_TAC(SPECL [`&8`; `z:complex`] NOME_NZ) THEN
  MP_TAC(SPEC `nome (&1) z` EULER_FUNCTION_NONZERO) THEN
  MP_TAC(SPEC `nome (&1) (Cx(&4) * z)` EULER_FUNCTION_NONZERO) THEN
  ASM_SIMP_TAC[NORM_NOME_LT_1; IM_MUL_CX; REAL_LT_MUL;
               REAL_OF_NUM_LT; ARITH] THEN
  CONV_TAC COMPLEX_FIELD);;

let TH1_EULER_CUBE = prove
 (`!z. &0 < Im z
       ==> modular_eta z pow 3 / nome (&8) z =
           euler_function(nome (&1) z) pow 3`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULAR_ETA_NOME] THEN
  SUBGOAL_THEN `nome (&24) z pow 3 = nome (&8) z` MP_TAC THENL
   [REWRITE_TAC[NOME_POW; nome] THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_FIELD;
    MP_TAC(SPECL [`&8`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD]);;

let TH1_H1_QSERIES_NZ1 = prove
 (`!z. &0 < Im z ==> ~(euler_function(nome (&1) z) = Cx(&0))`,
  SIMP_TAC[EULER_FUNCTION_NONZERO; NORM_NOME_LT_1; REAL_LT_01]);;

let TH1_H1_QSERIES_NZ4 = prove
 (`!z. &0 < Im z
       ==> ~(euler_function(nome (&1) (Cx(&4) * z)) pow 2 = Cx(&0))`,
  SIMP_TAC[COMPLEX_POW_EQ_0; EULER_FUNCTION_NONZERO; NORM_NOME_LT_1;
           IM_MUL_CX; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH]);;

let TH1_H1_QSERIES = prove
 (`?a. (!n. integer(a n)) /\ a 0 = &1 /\ a 1 = &1 /\
       (!z. &0 < Im z
            ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                 tunnell_h1 z / nome (&8) z) (from 0))`,
  let e2 = MATCH_MP TH1_QSERIES_DILATION (CONJ (ARITH_RULE `2 <= 2`)
                                          TH1_EULER_QSERIES)
  and e4 = MATCH_MP TH1_QSERIES_DILATION (CONJ (ARITH_RULE `2 <= 4`)
                                          TH1_EULER_QSERIES) in
  let p2 = SPEC `6` (MATCH_MP TH1_QSERIES_POW e2)
  and i1 = MATCH_MP TH1_QSERIES_INV (CONJ TH1_EULER_QSERIES TH1_H1_QSERIES_NZ1)
  and i4 = MATCH_MP TH1_QSERIES_INV
            (CONJ (SPEC `2` (MATCH_MP TH1_QSERIES_POW e4)) TH1_H1_QSERIES_NZ4)
              in
  let th = MATCH_MP TH1_QSERIES_MUL
            (CONJ p2 (MATCH_MP TH1_QSERIES_MUL (CONJ i1 i4))) in
  MP_TAC(CONV_RULE REAL_RAT_REDUCE_CONV th) THEN
  ASM_SMT_TAC[TH1_EULER_QUOTIENT]);;

let ETA_CUBE_QSERIES = prove
 (`?e. (!n. integer(e n)) /\ e 0 = &1 /\ e 1 = -- &3 /\
       !z. z IN upper_halfplane
           ==> ((\n. Cx(e n) * nome (&1) z pow n) sums
                modular_eta z pow 3 / nome (&8) z) (from 0)`,
  MP_TAC(CONV_RULE REAL_RAT_REDUCE_CONV
   (SPEC `3` (MATCH_MP TH1_QSERIES_POW TH1_EULER_QSERIES))) THEN
  ASM_SMT_TAC[IN_UPPER_HALFPLANE; TH1_EULER_CUBE]);;

(* ------------------------------------------------------------------------- *)
(* The coefficients of H1 are half the signed counts: for d = 1 the twisted  *)
(* sums are the sums tunnell_sum, their generating series is 2 H1, and the   *)
(* expansion of a function in powers of q is unique.                         *)
(* ------------------------------------------------------------------------- *)

let TH1_TWISTED_SUM_1 = prove
 (`!w m. tunnell_twisted_sum 1 w m = tunnell_sum m`,
  REWRITE_TAC[tunnell_twisted_sum; tunnell_sum; TTH_CONE_CHARACTER_1;
              MULT_CLAUSES; INT_MUL_LID; ETA_AX]);;

let TH1_TUNNELL_SUM_SERIES = prove
 (`!z. &0 < Im z
       ==> ((\k. Cx(real_of_int(tunnell_sum(8 * k + 1))) *
                 nome (&1) z pow k) sums
            Cx(&2) * tunnell_h1 z / nome (&8) z) (from 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`1`; `(&0:int,&0:int,&0:int)`; `z:complex`]
    TUNNELL_SERIES_SUMS) THEN
  ASM_SIMP_TAC[TH1_TWISTED_SUM_1; TTH_CEXP_NOME; TUNNELL_H1_SERIES;
               IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(nome (&8) z)` o
    MATCH_MP SERIES_COMPLEX_LMUL o CONJUNCT1) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&8`; `z:complex`] NOME_NZ) THEN CONV_TAC COMPLEX_FIELD);;

let TUNNELL_H1_QSERIES = prove
 (`?a. (!n. integer(a n)) /\
       (!n. &2 * a n = real_of_int(tunnell_sum(8 * n + 1))) /\
       a 0 = &1 /\ a 1 = &1 /\
       !z. z IN upper_halfplane
           ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                tunnell_h1 z / nome (&8) z) (from 0)`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TH1_H1_QSERIES THEN
  EXISTS_TAC `a:num->real` THEN ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  MP_TAC(ISPECL
   [`&1:real`; `\z. Cx(&2) * tunnell_h1 z / nome (&8) z`;
    `\n. Cx(&2 * (a:num->real) n)`;
    `\n. Cx(real_of_int(tunnell_sum(8 * n + 1)))`;
    `&0:real`; `&0:real`] QSERIES_UNIQUE) THEN
  REWRITE_TAC[REAL_LT_01; FUN_EQ_THM; CX_INJ; TH1_TUNNELL_SUM_SERIES] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[CX_MUL; GSYM COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Multiplication of a power series by q^k.                                  *)
(* ------------------------------------------------------------------------- *)

let TH1_QSERIES_SHIFT = prove
 (`!q k a l.
        ((\n. a n * q pow n) sums l) (from 0)
        ==> ((\n. (if n < k then Cx(&0) else a(n - k)) * q pow n) sums
             q pow k * l) (from 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\n. (if n < k then Cx(&0) else a (n - k)) * q pow n) =
    (\n. if n IN from k then a (n - k) * q pow n else vec 0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[IN_FROM; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
    ALL_TAC] THEN
  REWRITE_TAC[FROM_0; SERIES_RESTRICT] THEN
  MP_TAC(ISPECL
   [`k:num`; `\n. (a:num->complex) (n - k) * q pow n`;
    `q pow k * l:complex`; `0`] SUMS_REINDEX) THEN
  REWRITE_TAC[ADD_CLAUSES; ADD_SUB] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[COMPLEX_POW_ADD] THEN
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
   [COMPLEX_RING `a * q * p = p * a * q`] THEN
  MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Prescribed principal parts. Let f and q x be power series in q with       *)
(* integer coefficients and constant term 1. For all integers c(0), c(1),    *)
(* ... and every m there are integers p(1), ..., p(m) with p(m) = c(0) such  *)
(* that q^m f (p(1) x + ... + p(m) x^m) is a power series in q with integer  *)
(* coefficients d(n), and d(n) = c(n) for n < m. Induction on m: with        *)
(* f (q x)^(m + 1) = 1 + g(1) q + ... take p(m + 1) = c(0) and the p(j) that *)
(* belong to m and to the numbers c(i + 1) - c(0) g(i + 1).                  *)
(* ------------------------------------------------------------------------- *)

let TH1_PRINCIPAL_PART = prove
 (`!f x.
        (?a. (!n. integer(a n)) /\ a 0 = &1 /\
             (!z. &0 < Im z
                  ==> ((\n. Cx(a n) * nome (&1) z pow n) sums f z)
                      (from 0))) /\
        (?a. (!n. integer(a n)) /\ a 0 = &1 /\
             (!z. &0 < Im z
                  ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                       nome (&1) z * x z) (from 0)))
        ==> !m c. (!i. integer(c i))
                  ==> ?p d. (!j. integer(p j)) /\ p m = c 0 /\
                            (!n. integer(d n)) /\
                            (!n. n < m ==> d n = c n) /\
                            (!z. &0 < Im z
                                 ==> ((\n. Cx(d n) * nome (&1) z pow n) sums
                                      nome (&1) z pow m * f z *
                                      vsum (1..m)
                                           (\j. Cx(p j) * x z pow j))
                                     (from 0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `u:num->real` STRIP_ASSUME_TAC)
   (X_CHOOSE_THEN `v:num->real` STRIP_ASSUME_TAC)) THEN
  INDUCT_TAC THEN X_GEN_TAC `c:num->real` THEN DISCH_TAC THENL
   [MAP_EVERY EXISTS_TAC [`c:num->real`; `\n:num. &0`] THEN
    ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH; LT; INTEGER_CLOSED;
      COMPLEX_VEC_0; COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO] THEN
    REWRITE_TAC[GSYM COMPLEX_VEC_0; SERIES_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:complex->complex`;
    `\z. (nome (&1) z * (x:complex->complex) z) pow SUC m`;
    `&1`; `(u:num->real) 1`; `&1`; `&(SUC m) * (v:num->real) 1`]
   TH1_QSERIES_MUL) THEN
  REWRITE_TAC[REAL_MUL_LID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXISTS_TAC `u:num->real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC TH1_QSERIES_POW THEN
      EXISTS_TAC `v:num->real` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `g:num->real` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\i. (c:num->real)(SUC i) - c 0 * g(SUC i)`) THEN
  ASM_SIMP_TAC[INTEGER_SUB; INTEGER_MUL] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->real`
   (X_CHOOSE_THEN `d:num->real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC
   [`\j. if j = SUC m then (c:num->real) 0 else p j`;
    `\n. (c:num->real) 0 * g n + (if n < 1 then &0 else d(n - 1))`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[INTEGER_CLOSED];
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
  SUBGOAL_THEN
   `vsum (1..m)
         (\j. Cx(if j = SUC m then c 0 else p j) * x z pow j) =
    vsum (1..m) (\j. Cx(p j) * (x:complex->complex) z pow j)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ_NUMSEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`nome (&1) z`; `1`; `\n. Cx((d:num->real) n)`;
    `nome (&1) z pow m * (f:complex->complex) z *
     vsum (1..m) (\j. Cx(p j) * (x:complex->complex) z pow j)`]
   TH1_QSERIES_SHIFT) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `((\n. Cx(g n) * nome (&1) z pow n) sums
     f z * (nome (&1) z * x z) pow SUC m) (from 0)`
   (MP_TAC o SPEC `Cx((c:num->real) 0)` o MATCH_MP SERIES_COMPLEX_LMUL)
  THENL [ASM_SIMP_TAC[]; REWRITE_TAC[IMP_IMP]] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SERIES_ADD) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[CX_ADD; CX_MUL] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_POW_MUL; complex_pow; COMPLEX_POW_1] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The pole forms: f = H1 / q^(1/8), x = hauptmodul_16 and c = (1, 0, 0,     *)
(* ...). The series of q^m (H1 / q^(1/8)) (p(1) x + ... + p(m) x^m) begins   *)
(* with 1 and has no further term below q^m; subtract 1 and divide by q^m.   *)
(* ------------------------------------------------------------------------- *)

let TUNNELL_POLE_FORMS = prove
 (`!m. ~(m = 0)
       ==> ?p b. (!j. integer(p j)) /\ p m = &1 /\ (!n. integer(b n)) /\
                 !z. z IN upper_halfplane
                     ==> ((\n. Cx(b n) * nome (&1) z pow n) sums
                          (tunnell_h1 z *
                           vsum (1..m) (\j. Cx(p j) * hauptmodul_16 z pow j) -
                           nome (&8) z / nome (&1) z pow m) /
                          nome (&8) z) (from 0)`,
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\z. tunnell_h1 z / nome (&8) z`; `hauptmodul_16`]
   TH1_PRINCIPAL_PART) THEN
  REWRITE_TAC[REWRITE_RULE[IN_UPPER_HALFPLANE] HAUPTMODUL_16_QSERIES] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TH1_H1_QSERIES];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:num`; `\i. if i = 0 then &1 else &0`]) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num->real`
   (X_CHOOSE_THEN `d:num->real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`p:num->real`; `\n. (d:num->real)(n + m)`] THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1:real`;
    `\z. nome (&1) z pow m * tunnell_h1 z / nome (&8) z *
         vsum (1..m) (\j. Cx(p j) * hauptmodul_16 z pow j) - Cx(&1)`;
    `\n. Cx((d:num->real) n) - (if n = 0 then Cx(&1) else Cx(&0))`;
    `&0:real`; `m:num`] QSERIES_DIV_NOME_POW) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_SUB_RDISTRIB; SERIES_SUB; QSERIES_CONST];
      ASM_SMT_TAC[COMPLEX_SUB_REFL]];
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[ADD_EQ_0; COMPLEX_SUB_RZERO] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(nome (&1) z pow m = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[COMPLEX_POW_EQ_0; NOME_NZ]; ALL_TAC] THEN
    MP_TAC(SPECL [`&8`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD]);;
