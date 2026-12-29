(* ========================================================================= *)
(* Two classical forms of the Riemann hypothesis.                            *)
(*                                                                           *)
(* RH/riemann_hypothesis.ml proves the hypothesis for riemann_zeta, the zeta *)
(* function of HOL Light's library, which Multivariate/zeta.ml defines on    *)
(* the whole plane by way of the Hurwitz zeta function. This file gives it   *)
(* in two forms that can be checked against a textbook without that          *)
(* definition: Riemann's own, on the zeros of his entire function xi, and    *)
(* one on the zeros of a convergent series, with no analytic continuation.   *)
(* Both are proved from RH_MAIN_RIEMANN_HYPOTHESIS, and for each a lemma     *)
(* that does not use it shows that the form says no less.                    *)
(*                                                                           *)
(* 1. Riemann's form. In "Ueber die Anzahl der Primzahlen unter einer        *)
(* gegebenen Groesse" (Monatsberichte der Berliner Akademie, November 1859)  *)
(* Riemann sets s = 1/2 + t i and                                            *)
(*                                                                           *)
(*   xi(t) = Pi(s/2) (s - 1) pi^(-s/2) zeta(s)                               *)
(*                                                                           *)
(* where Pi(x) is Gamma(x + 1), so that Pi(s/2) = s/2 Gamma(s/2), and says   *)
(* of the roots of xi(t) = 0: "es ist sehr wahrscheinlich, dass alle         *)
(* Wurzeln reell sind" (it is very probable that all the roots are real):    *)
(*                                                                           *)
(*   RH_XI_REAL_ROOTS                                                        *)
(*     |- !t. riemann_xi(Cx(&1 / &2) + ii * t) = Cx(&0) ==> real t           *)
(*                                                                           *)
(* In terms of s: all the zeros of xi lie on the line Re s = 1/2,            *)
(*                                                                           *)
(*   RH_XI_ZEROS                                                             *)
(*     |- !s. riemann_xi s = Cx(&0) ==> Re s = &1 / &2                       *)
(*                                                                           *)
(* riemann_xi (Multivariate/zeta_functional_equation.ml) is Riemann's        *)
(* function as a function of s, the xi(s) of the later literature, so that   *)
(* his xi(t) is riemann_xi(1/2 + t i):                                       *)
(*                                                                           *)
(*   xi(s) = s/2 pi^(-s/2) Gamma(s/2) (s - 1) zeta(s)                        *)
(*                                                                           *)
(* for Re s > 0 (RIEMANN_XI_RE_POS; (s - 1) (zeta(s) - 1/(s - 1)) + 1 stands *)
(* there for (s - 1) zeta(s) and gives it the value 1 at s = 1), and         *)
(* xi(s) = xi(1 - s) (RIEMANN_XI_REFLECT). It is entire                      *)
(* (HOLOMORPHIC_ON_RIEMANN_XI) and real on the line Re s = 1/2, that is,     *)
(* Riemann's xi(t) is real for real t (REAL_RIEMANN_XI_CRITICAL_LINE). To    *)
(* see which function it is, the definitions of riemann_xi and riemann_zeta  *)
(* are not needed: an entire function is determined by its values for        *)
(* Re s > 1, and there                                                       *)
(*                                                                           *)
(*   RH_XI_RE_GT_1                                                           *)
(*     |- !s. &1 < Re s                                                      *)
(*            ==> ?z. ((\n. Cx(&1) / Cx(&n) cpow s) sums z) (from 1) /\      *)
(*                    riemann_xi s =                                         *)
(*                    s * (s - Cx(&1)) / Cx(&2) *                            *)
(*                    Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2)) * z   *)
(*                                                                           *)
(* (z is zeta(s), the sum of the series 1 + 1/2^s + 1/3^s + ...). The zeros  *)
(* of xi are exactly the zeros of zeta in the open strip:                    *)
(*                                                                           *)
(*   RH_XI_EQ_0                                                              *)
(*     |- !s. riemann_xi s = Cx(&0) <=>                                      *)
(*            &0 < Re s /\ Re s < &1 /\ riemann_zeta s = Cx(&0)              *)
(*                                                                           *)
(* So RH_XI_ZEROS says what rh_riemann_hypothesis says (RH/rh_rational.ml),  *)
(* and RH_XI_REAL_ROOTS says it once more, since 1/2 + t i has the real      *)
(* part 1/2 exactly when t is real.                                          *)
(*                                                                           *)
(* 2. The form with a convergent series. The alternating series, the sum     *)
(* over n >= 1 of (-1)^(n+1) / n^s,                                          *)
(*                                                                           *)
(*   1 - 1/2^s + 1/3^s - 1/4^s + ...                                         *)
(*                                                                           *)
(* (the series of Dirichlet's eta function) converges for Re s > 0, and the  *)
(* hypothesis is that it has no zero with 0 < Re s < 1 off the line          *)
(* Re s = 1/2:                                                               *)
(*                                                                           *)
(*   RH_ALTERNATING_SERIES                                                   *)
(*     |- !s. &0 < Re s /\ Re s < &1 /\                                      *)
(*            ((\n. Cx(-- &1) pow (n + 1) / Cx(&n) cpow s) sums Cx(&0))      *)
(*            (from 1)                                                       *)
(*            ==> Re s = &1 / &2                                             *)
(*                                                                           *)
(* In the statement (f sums l) (from 1) says that the series f 1 + f 2 +     *)
(* ... converges to l, that is, f 1 + ... + f n tends to l as n grows (sums  *)
(* of Multivariate/topology.ml, from of Multivariate/misc.ml); Cx(-- &1) is  *)
(* the number -1 and Cx(&n) cpow s is n^s = exp(s log n). No zeta function   *)
(* and no continuation enter the statement. What the series is:              *)
(*                                                                           *)
(*   RH_ALTERNATING_SERIES_SUMS                                              *)
(*     |- !s. &0 < Re s /\ ~(s = Cx(&1))                                     *)
(*            ==> ((\n. Cx(-- &1) pow (n + 1) / Cx(&n) cpow s) sums          *)
(*                 (Cx(&1) - Cx(&2) cpow (Cx(&1) - s)) * riemann_zeta s)     *)
(*                (from 1)                                                   *)
(*                                                                           *)
(* For Re s > 0 and s other than 1 its sum is (1 - 2^(1-s)) zeta(s). The     *)
(* factor 1 - 2^(1-s) has no zero off the line Re s = 1                      *)
(* (RH_ALTERNATING_FACTOR), so in the strip the zeros of the series are      *)
(* exactly the zeros of zeta:                                                *)
(*                                                                           *)
(*   RH_ALTERNATING_SERIES_ZETA                                              *)
(*     |- !s. &0 < Re s /\ Re s < &1                                         *)
(*            ==> (((\n. Cx(-- &1) pow (n + 1) / Cx(&n) cpow s) sums         *)
(*                  Cx(&0)) (from 1) <=>                                     *)
(*                 riemann_zeta s = Cx(&0))                                  *)
(*                                                                           *)
(* and RH_ALTERNATING_SERIES says what rh_riemann_hypothesis says. The       *)
(* condition Re s < 1 is needed there, for the series has a zero on the      *)
(* line Re s = 1, at the zero 1 + 2 pi i / log 2 of the factor:              *)
(*                                                                           *)
(*   RH_ALTERNATING_SERIES_ZERO_RE_1                                         *)
(*     |- ((\n. Cx(-- &1) pow (n + 1) /                                      *)
(*              Cx(&n) cpow (Cx(&1) + ii * Cx(&2 * pi / log(&2)))) sums      *)
(*         Cx(&0)) (from 1)                                                  *)
(*                                                                           *)
(* The argument for RH_XI_EQ_0. For Re s > 0 the factors s/2, pi^(-s/2) and  *)
(* Gamma(s/2) of xi(s) are not 0 (CGAMMA_NONZERO_RE_POS), and the last       *)
(* factor is 1 at s = 1 and (s - 1) zeta(s) elsewhere. So xi(s) = 0 exactly  *)
(* when zeta(s) = 0 and s is not 1, and a zero of zeta has Re s < 1          *)
(* (ZETA_NONZERO; in HOL Light zeta has a value at 1 as well, Euler's        *)
(* constant). For Re s <= 0, xi(s) = xi(1 - s) with Re(1 - s) >= 1, and      *)
(* this is not 0 by the first case.                                          *)
(*                                                                           *)
(* The argument for the series. The sequence c(n) = (-1)^(n+1) has the       *)
(* partial sums 1, 0, 1, 0, ... (RH_ALTERNATING_VSUM, RH_ALTERNATING_BOUND), *)
(* so its Dirichlet series converges for Re s > 0 and the sum, dseries c s,  *)
(* is holomorphic there (DSERIES_SUMS and HOLOMORPHIC_DSERIES of             *)
(* Sieve/dseries.ml, by partial summation). The sequence also has the        *)
(* period 2, and Multivariate/zeta.ml has the L-function of a periodic       *)
(* sequence on the whole plane, dirichlet_lfunction, a combination of        *)
(* Hurwitz zeta functions. For c it is entire, as c(1) + c(2) = 0            *)
(* (HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM), and c(n) = 2 [n odd] - 1    *)
(* gives it the value 2 (1 - 2^-s) zeta(s) - zeta(s) = (1 - 2^(1-s)) zeta(s) *)
(* at every s other than 1 (RH_ALTERNATING_LFUNCTION, from                   *)
(* DIRICHLET_LFUNCTION_EULER_FACTOR). For Re s > 1 both functions are the    *)
(* sum of the series (DIRICHLET_LFUNCTION_SUMS), so they agree for           *)
(* Re s > 0 (RH_ALTERNATING_DSERIES, by ANALYTIC_CONTINUATION). And          *)
(* |2^(1-s)| = exp((1 - Re s) log 2) is 1 only for Re s = 1, while           *)
(* 2^(1-s) = exp(-2 pi i) = 1 at s = 1 + 2 pi i / log 2 (CEXP_EQ_1).         *)
(*                                                                           *)
(* The file needs RH_MAIN_RIEMANN_HYPOTHESIS of RH/riemann_hypothesis.ml     *)
(* and rh_riemann_hypothesis of RH/rh_rational.ml. Of HOL Light it uses,     *)
(* besides the complex analysis of Multivariate/ (ANALYTIC_CONTINUATION is   *)
(* in Multivariate/cauchy.ml), the function xi of                            *)
(* Multivariate/zeta_functional_equation.ml, the zeta function and the       *)
(* L-functions of periodic sequences of Multivariate/zeta.ml, the gamma      *)
(* function of Multivariate/gamma.ml, ZETA_NONZERO of 100/pnt.ml, the        *)
(* Dirichlet series of Sieve/dseries.ml, LOG_2_BOUNDS of                     *)
(* Examples/mangoldt.ml, DIVIDES_2 of Library/prime.ml and INTEGER_CLOSED    *)
(* of Library/floor.ml: all are read by the load of                          *)
(* RH/riemann_hypothesis.ml.                                                 *)
(* ========================================================================= *)

needs "RH/riemann_hypothesis.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Riemann's xi for Re s > 1: the formula of RIEMANN_XI with the series of   *)
(* zeta (RIEMANN_ZETA_SUMS). With HOLOMORPHIC_ON_RIEMANN_XI this determines  *)
(* the function.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_XI_RE_GT_1 = prove
 (`!s. &1 < Re s
       ==> ?z. ((\n. Cx(&1) / Cx(&n) cpow s) sums z) (from 1) /\
               riemann_xi s =
               s * (s - Cx(&1)) / Cx(&2) *
               Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2)) * z`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `riemann_zeta s` THEN
  ASM_SIMP_TAC[RIEMANN_ZETA_SUMS] THEN MATCH_MP_TAC RIEMANN_XI THEN
  ASM_SMT_TAC[RE_CX; RE_NEG; REAL_POS]);;

(* ------------------------------------------------------------------------- *)
(* The zeros of xi are the zeros of zeta in the open strip: first for        *)
(* Re s > 0, where three factors of xi(s) are not 0 and the fourth is        *)
(* (s - 1) zeta(s), or 1 at s = 1; then for Re s <= 0 by xi(s) = xi(1 - s).  *)
(* ------------------------------------------------------------------------- *)

let RH_XI_EQ_0 = prove
 (`!s. riemann_xi s = Cx(&0) <=>
       &0 < Re s /\ Re s < &1 /\ riemann_zeta s = Cx(&0)`,
  SUBGOAL_THEN
   `!s. &0 < Re s
        ==> (riemann_xi s = Cx(&0) <=>
             Re s < &1 /\ riemann_zeta s = Cx(&0))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RIEMANN_XI_RE_POS; COMPLEX_ENTIRE; CPOW_EQ_0; CX_INJ; PI_NZ;
                 CGAMMA_NONZERO_RE_POS; RE_DIV_CX; REAL_HALF] THEN
    REWRITE_TAC[COMPLEX_FIELD
     `(s - Cx(&1)) * (z - inv(s - Cx(&1))) + Cx(&1) = Cx(&0) <=>
      ~(s = Cx(&1)) /\ z = Cx(&0)`] THEN
    ASM_SMT_TAC[ZETA_NONZERO; RE_CX; COMPLEX_DIV_EQ_0];
    ASM_SMT_TAC[RIEMANN_XI_REFLECT; RE_SUB; RE_CX]]);;

(* ------------------------------------------------------------------------- *)
(* The Riemann hypothesis in Riemann's form: the zeros of xi lie on the      *)
(* critical line; the roots t of xi(1/2 + t i) = 0 are real.                 *)
(* ------------------------------------------------------------------------- *)

let RH_XI_ZEROS = prove
 (`!s. riemann_xi s = Cx(&0) ==> Re s = &1 / &2`,
  MESON_TAC[RH_XI_EQ_0; RH_MAIN_RIEMANN_HYPOTHESIS; rh_riemann_hypothesis]);;

let RH_XI_REAL_ROOTS = prove
 (`!t. riemann_xi(Cx(&1 / &2) + ii * t) = Cx(&0) ==> real t`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RH_XI_ZEROS) THEN
  REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; real] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The alternating sequence c(n) = (-1)^(n+1): its partial sums are          *)
(* 1, 0, 1, 0, ...                                                           *)
(* ------------------------------------------------------------------------- *)

let RH_ALTERNATING_VSUM = prove
 (`!n. vsum(1..n) (\k. Cx(-- &1) pow (k + 1)) =
       if ODD n then Cx(&1) else Cx(&0)`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH; ODD; COMPLEX_VEC_0;
                  ARITH_RULE `1 <= SUC n`] THEN
  REWRITE_TAC[CX_NEG; COMPLEX_POW_NEG; COMPLEX_POW_ONE; EVEN_ADD; EVEN;
              ARITH; GSYM NOT_ODD] THEN
  ASM_CASES_TAC `ODD n` THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let RH_ALTERNATING_BOUND = prove
 (`!n. norm(vsum(1..n) (\k. Cx(-- &1) pow (k + 1))) <= &1`,
  GEN_TAC THEN REWRITE_TAC[RH_ALTERNATING_VSUM] THEN COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Its L-function as a sequence of period 2: c(n) = 2 [n odd] - 1, the       *)
(* L-function of [n odd] is (1 - 2^-s) zeta(s) and that of 1 is zeta(s).     *)
(* ------------------------------------------------------------------------- *)

let RH_ALTERNATING_LFUNCTION = prove
 (`!s. ~(s = Cx(&1))
       ==> dirichlet_lfunction 2 (\n. Cx(-- &1) pow (n + 1)) s =
           (Cx(&1) - Cx(&2) cpow (Cx(&1) - s)) * riemann_zeta s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\n. Cx(-- &1) pow (n + 1)) =
    (\n. Cx(&2) * (if EVEN n then Cx(&0) else Cx(&1)) - Cx(&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CX_NEG; COMPLEX_POW_NEG; COMPLEX_POW_ONE;
                EVEN_ADD; ARITH] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`1`; `2`; `\n:num. Cx(&1)`; `s:complex`]
    DIRICHLET_LFUNCTION_EULER_FACTOR) THEN
  ASM_SIMP_TAC[ARITH; DIVIDES_2; COMPLEX_MUL_LID; DIRICHLET_LFUNCTION_TRIVIAL;
               DIRICHLET_LFUNCTION_SUB; DIRICHLET_LFUNCTION_LMUL;
               DIRICHLET_LFUNCTION_ONE; CPOW_SUB; CPOW_N; CX_INJ;
               REAL_OF_NUM_EQ; COMPLEX_POW_1] THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* For Re s > 0 the sum of the series is this L-function: both are           *)
(* holomorphic there and for Re s > 1 both are the sum of the series.        *)
(* ------------------------------------------------------------------------- *)

let RH_ALTERNATING_DSERIES = prove
 (`!s. &0 < Re s
       ==> dseries (\n. Cx(-- &1) pow (n + 1)) s =
           dirichlet_lfunction 2 (\n. Cx(-- &1) pow (n + 1)) s`,
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  SUBGOAL_THEN
   `!s. s IN {s | Re s > &0}
        ==> dseries (\n. Cx(-- &1) pow (n + 1)) s -
            dirichlet_lfunction 2 (\n. Cx(-- &1) pow (n + 1)) s = Cx(&0)`
  MP_TAC THENL [ALL_TAC; REWRITE_TAC[IN_ELIM_THM; real_gt]] THEN
  MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
  MAP_EVERY EXISTS_TAC [`{s | Re s > &1}`; `Cx(&2)`] THEN
  SIMP_TAC[OPEN_HALFSPACE_RE_GT; CONVEX_CONNECTED; CONVEX_HALFSPACE_RE_GT;
           INTERIOR_LIMIT_POINT; INTERIOR_OPEN; SUBSET; IN_ELIM_THM; RE_CX;
           REAL_OF_NUM_GT; ARITH; COMPLEX_SUB_0] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    SIMP_TAC[ETA_AX; MATCH_MP HOLOMORPHIC_DSERIES RH_ALTERNATING_BOUND;
             HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM; ARITH;
             RH_ALTERNATING_VSUM];
    REAL_ARITH_TAC;
    X_GEN_TAC `s:complex` THEN REWRITE_TAC[real_gt; dseries] THEN
    DISCH_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC(ISPECL [`2`; `\n. Cx(-- &1) pow (n + 1)`; `s:complex`]
      DIRICHLET_LFUNCTION_SUMS) THEN
    ASM_REWRITE_TAC[ARITH; CX_NEG; COMPLEX_POW_NEG; COMPLEX_POW_ONE;
                    EVEN_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* The sum of the alternating series for Re s > 0, the zeros of the factor   *)
(* 1 - 2^(1-s), the zeros of the series in the open strip, and its zero      *)
(* 1 + 2 pi i / log 2 on the line Re s = 1: there 2^(1-s) is                 *)
(* exp(-2 pi i) = 1.                                                         *)
(* ------------------------------------------------------------------------- *)

let RH_ALTERNATING_SERIES_SUMS = prove
 (`!s. &0 < Re s /\ ~(s = Cx(&1))
       ==> ((\n. Cx(-- &1) pow (n + 1) / Cx(&n) cpow s) sums
            (Cx(&1) - Cx(&2) cpow (Cx(&1) - s)) * riemann_zeta s) (from 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\n. Cx(-- &1) pow (n + 1)`; `s:complex`; `&1`]
    DSERIES_SUMS) THEN
  ASM_SIMP_TAC[RH_ALTERNATING_BOUND; RH_ALTERNATING_DSERIES;
               RH_ALTERNATING_LFUNCTION]);;

let RH_ALTERNATING_FACTOR = prove
 (`!s. Cx(&1) - Cx(&2) cpow (Cx(&1) - s) = Cx(&0) ==> Re s = &1`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_SUB_0] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real` o SYM) THEN
  SIMP_TAC[NORM_CPOW_REAL; REAL_CX; RE_CX; REAL_OF_NUM_LT; ARITH;
           COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_EXP_EQ_1; REAL_ENTIRE;
           RE_SUB] THEN
  MP_TAC LOG_2_BOUNDS THEN REAL_ARITH_TAC);;

let RH_ALTERNATING_SERIES_ZETA = prove
 (`!s. &0 < Re s /\ Re s < &1
       ==> (((\n. Cx(-- &1) pow (n + 1) / Cx(&n) cpow s) sums Cx(&0))
            (from 1) <=>
            riemann_zeta s = Cx(&0))`,
  SMT_TAC[RH_ALTERNATING_SERIES_SUMS; SERIES_UNIQUE; COMPLEX_ENTIRE;
          COMPLEX_MUL_RZERO; RH_ALTERNATING_FACTOR; RE_CX]);;

let RH_ALTERNATING_SERIES_ZERO_RE_1 = prove
 (`((\n. Cx(-- &1) pow (n + 1) /
         Cx(&n) cpow (Cx(&1) + ii * Cx(&2 * pi / log(&2)))) sums Cx(&0))
   (from 1)`,
  MP_TAC(SPEC `Cx(&1) + ii * Cx(&2 * pi / log(&2))`
    RH_ALTERNATING_SERIES_SUMS) THEN
  SUBGOAL_THEN
   `Cx(&2) cpow (Cx(&1) - (Cx(&1) + ii * Cx(&2 * pi / log(&2)))) = Cx(&1)`
  SUBST1_TAC THENL
   [SIMP_TAC[cpow; CEXP_EQ_1; GSYM CX_LOG; CX_INJ; REAL_OF_NUM_EQ;
             REAL_OF_NUM_LT; ARITH] THEN
    REWRITE_TAC[COMPLEX_RING
     `(Cx(&1) - (Cx(&1) + ii * a)) * l = ii * --(a * l)`] THEN
    REWRITE_TAC[GSYM CX_MUL; GSYM CX_NEG; RE_MUL_II; IM_MUL_II; RE_CX; IM_CX;
                REAL_NEG_0] THEN
    EXISTS_TAC `-- &1` THEN SIMP_TAC[INTEGER_CLOSED] THEN
    MP_TAC LOG_2_BOUNDS THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_MUL_LZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
                IM_MUL_II] THEN
    MP_TAC LOG_2_BOUNDS THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* The Riemann hypothesis for the alternating series.                        *)
(* ------------------------------------------------------------------------- *)

let RH_ALTERNATING_SERIES = prove
 (`!s. &0 < Re s /\ Re s < &1 /\
       ((\n. Cx(-- &1) pow (n + 1) / Cx(&n) cpow s) sums Cx(&0)) (from 1)
       ==> Re s = &1 / &2`,
  MESON_TAC[RH_ALTERNATING_SERIES_ZETA; RH_MAIN_RIEMANN_HYPOTHESIS;
            rh_riemann_hypothesis]);;

prioritize_real();;
prioritize_num();;
