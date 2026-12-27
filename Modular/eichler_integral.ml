(* ========================================================================= *)
(* The Eichler integral of a function with an expansion in the nome.         *)
(*                                                                           *)
(* For a function f with a series f(z) = sum_{n >= 0} a(n) q^n in the nome   *)
(* q = exp(2 pi i z) (nome (&1) z of Multivariate/periodic_holomorphic.ml)   *)
(* on a half-plane b < Im z, the Eichler integral of f is the sum of the     *)
(* series with the coefficients a(n) / n:                                    *)
(*                                                                           *)
(*      eichler_integral f z = sum_{n >= 1} a(n) q^n / n,                    *)
(*                                                                           *)
(* where a(n) = qcoefficient (&1) f n. The series converges on the same      *)
(* half-plane (EICHLER_INTEGRAL_QSERIES: its terms are dominated by those of *)
(* the series of f, which converges absolutely). Its sum is a primitive of   *)
(* 2 pi i (f - a(0)) there (HAS_COMPLEX_DERIVATIVE_EICHLER_INTEGRAL, by      *)
(* differentiating the series term by term), and it tends to 0 as Im z tends *)
(* to infinity (LIM_EICHLER_INTEGRAL): it is the integral of                 *)
(* 2 pi i (f(w) - a(0)) dw from the cusp at infinity to z. For a cusp form f *)
(* of weight 2 this is the integral of the differential 2 pi i f(w) dw that  *)
(* M. Eichler studies in "Eine Verallgemeinerung der Abelschen Integrale".   *)
(* ========================================================================= *)

needs "Multivariate/periodic_holomorphic.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

let eichler_integral = new_definition
 `eichler_integral (f:complex->complex) (z:complex) =
        infsum (from 1)
          (\n. qcoefficient (&1) f n / Cx(&n) * nome (&1) z pow n)`;;

(* ------------------------------------------------------------------------- *)
(* The series of the Eichler integral.                                       *)
(* ------------------------------------------------------------------------- *)

let EICHLER_INTEGRAL_QSERIES = prove
 (`!(f:complex->complex) (a:num->complex) (b:real).
        (!z. b < Im z ==> ((\n. a n * nome (&1) z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. (if n = 0 then Cx(&0) else a n / Cx(&n)) *
                          nome (&1) z pow n) sums
                     eichler_integral f z) (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `f:complex->complex`; `a:num->complex`; `b:real`]
   QCOEFFICIENT_UNIQUE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[eichler_integral] THEN
  MP_TAC(ISPECL
   [`\n. (if n = 0 then Cx(&0) else a n / Cx(&n)) * nome (&1) z pow n`;
    `infsum (from 1) (\n. a n / Cx(&n) * nome (&1) z pow n)`;
    `1`; `0`] SUMS_OFFSET_REV) THEN
  REWRITE_TAC[ARITH; VSUM_SING_NUMSEG; COMPLEX_MUL_LZERO;
              COMPLEX_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\n. (a:num->complex) n / Cx(&n) * nome (&1) z pow n` THEN
  CONJ_TAC THENL
   [SIMP_TAC[IN_FROM; ARITH_RULE `1 <= n ==> ~(n = 0)`]; ALL_TAC] THEN
  REWRITE_TAC[SUMS_INFSUM] THEN MATCH_MP_TAC SUMMABLE_COMPARISON THEN
  EXISTS_TAC `\n. norm((a:num->complex) n * nome (&1) z pow n)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC SUMMABLE_FROM_ELSEWHERE THEN
    EXISTS_TAC `0` THEN MATCH_MP_TAC QSERIES_ABSCONV THEN
    MAP_EVERY EXISTS_TAC [`f:complex->complex`; `b:real`] THEN
    ASM_REWRITE_TAC[REAL_LT_01];
    EXISTS_TAC `1` THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[IN_FROM; GE] THEN STRIP_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
                REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[NORM_POS_LE; REAL_LE_LDIV_EQ;
      REAL_OF_NUM_LT; ARITH_RULE `1 <= n ==> 0 < n`] THEN
    ASM_SMT_TAC[REAL_MUL_RID; REAL_LE_LMUL; NORM_POS_LE; REAL_OF_NUM_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Its derivative is 2 pi i (f - a(0)).                                      *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_EICHLER_INTEGRAL = prove
 (`!(f:complex->complex) (a:num->complex) (b:real).
        (!z. b < Im z ==> ((\n. a n * nome (&1) z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> (eichler_integral f has_complex_derivative
                     Cx(&2) * Cx pi * ii * (f z - a 0)) (at z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `eichler_integral f`;
    `\n. if n = 0 then Cx(&0) else (a:num->complex) n / Cx(&n)`; `b:real`]
   HAS_COMPLEX_DERIVATIVE_QSERIES) THEN
  REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [MATCH_MP_TAC EICHLER_INTEGRAL_QSERIES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ASM_REWRITE_TAC[COMPLEX_DIV_1] THEN
  SUBGOAL_THEN
   `infsum (from 0)
     (\n. (Cx(&n) * (if n = 0 then Cx(&0) else a n / Cx(&n))) *
          nome (&1) z pow n) =
    (f:complex->complex) z - a 0`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC INFSUM_UNIQUE THEN
  MP_TAC(ISPECL
   [`\n. (Cx(&n) * (if n = 0 then Cx(&0) else a n / Cx(&n))) *
         nome (&1) z pow n`;
    `(f:complex->complex) z - a 0`; `1`; `0`] SUMS_OFFSET_REV) THEN
  REWRITE_TAC[ARITH; VSUM_SING_NUMSEG; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
  EXISTS_TAC `\n. (a:num->complex) n * nome (&1) z pow n` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN REWRITE_TAC[IN_FROM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= n ==> ~(n = 0)`] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(Cx(&n) = Cx(&0))` MP_TAC THENL
     [REWRITE_TAC[CX_INJ; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      CONV_TAC COMPLEX_FIELD];
    MP_TAC(ISPECL
     [`\n. (a:num->complex) n * nome (&1) z pow n`;
      `(f:complex->complex) z`; `0`; `1`] SUMS_OFFSET) THEN
    ASM_SIMP_TAC[ARITH; VSUM_SING_NUMSEG; complex_pow; COMPLEX_MUL_RID]]);;

(* ------------------------------------------------------------------------- *)
(* It vanishes at the cusp at infinity.                                      *)
(* ------------------------------------------------------------------------- *)

let LIM_EICHLER_INTEGRAL = prove
 (`!(f:complex->complex) (a:num->complex) (b:real).
        (!z. b < Im z ==> ((\n. a n * nome (&1) z pow n) sums f z) (from 0))
        ==> (eichler_integral f --> Cx(&0)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `eichler_integral f`;
    `\n. if n = 0 then Cx(&0) else (a:num->complex) n / Cx(&n)`; `b:real`]
   QSERIES_LIM_NULL) THEN
  REWRITE_TAC[REAL_LT_01] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC EICHLER_INTEGRAL_QSERIES THEN ASM_REWRITE_TAC[]);;
