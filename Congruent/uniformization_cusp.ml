(* ========================================================================= *)
(* The uniformization of the curve A: y^2 = x^3 + 4 x under the Fricke       *)
(* involution of level 32.                                                   *)
(*                                                                           *)
(* Notation of Congruent/uniformization.ml: w = tyz_period, the real period  *)
(* 2.62205... of y^2 = x^3 - x; Lambda = Z[i] a32_omega, a32_omega =         *)
(* w (1 + i) / 2, the lattice of A; u = tyz_eichler, minus the Eichler       *)
(* integral of the newform F = tyz_form of level 32, for which               *)
(* x032_point z is the point (wp(u(z)), wp'(u(z)) / 2) of A, written         *)
(* lattice_curve_point (ii * a32_omega) a32_omega (u z)                      *)
(* (X032_UNIFORMIZATION). The result:                                        *)
(*                                                                           *)
(*   TYZ_EICHLER_FRICKE                                                      *)
(*   |- !z. z IN upper_halfplane                                             *)
(*          ==> tyz_eichler(--inv(Cx(&32) * z)) =                            *)
(*              --(tyz_eichler z) - Cx(tyz_period / &4)                      *)
(*                                                                           *)
(*   the Fricke involution z |-> -1 / (32 z) acts on the parameter as        *)
(*   u |-> -u - w / 4.                                                       *)
(*                                                                           *)
(* Proof. The point of -1 / (32 z) is (2,4) minus the point of z             *)
(* (X032_POINT_FRICKE of Congruent/modparam.ml). So for a parameter c1 of    *)
(* the point (2,4) the function u(-1 / (32 z)) + u(z) - c1 on the upper half *)
(* plane takes its values in Lambda; being continuous, it is a constant l    *)
(* (CUSP32_LATTICE_VALUED_CONSTANT), and c = c1 + l is a parameter of (2,4)  *)
(* with                                                                      *)
(*                                                                           *)
(*      u(-1 / (32 z)) = -u(z) + c           (CUSP32_FRICKE_CONSTANT).       *)
(*                                                                           *)
(* Hence u(i y) = c - u(i / (32 y)) tends to c for y -> 0+, because u tends  *)
(* to 0 at the cusp at infinity (CUSP32_CUSP_LIMIT). It remains to see that  *)
(* c = -w / 4. On the imaginary axis u is real, since the coefficients of F  *)
(* are real, and increasing: the derivative of y |-> u(i y) is               *)
(* 2 pi F(i y), and F(i y) = q P(q^4)^2 P(q^8)^2 > 0, where                  *)
(* q = exp(-2 pi y) and P is Euler's product. As u(i y) tends to 0 for       *)
(* y -> oo, it is negative. Moreover 2 u(z) is never in Lambda: the second   *)
(* coordinate wp'(u(z)) / 2 = 4 s / (1 - t^2) of the point of z has no zero, *)
(* and wp' vanishes at the half periods. The real numbers in Lambda are the  *)
(* integer multiples of w (CUSP32_REAL_LATTICE), so u(i y) is never -w / 2,  *)
(* and by the intermediate value theorem -w / 2 < u(i y) < 0 for all y > 0   *)
(* (CUSP32_EICHLER_LOWER, CUSP32_EICHLER_NEG). Therefore c is real and       *)
(* -w / 2 <= c < 0. As the point (2,4) has order 4, with 2 (2,4) = (0,0),    *)
(* 4 c is in Lambda and 2 c is not: 4 c = -w.                                *)
(*                                                                           *)
(* Sources: J. E. Cremona, "Algorithms for Modular Elliptic Curves",         *)
(* chapter II (the modular parametrization as an integral of the newform,    *)
(* the Fricke involution, the image of the cusp 0); A. W. Knapp, "Elliptic   *)
(* Curves", chapters VI and XI.                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 28 theorems of this file are kept.  *)

needs "Modular/weierstrass_modular.ml";;
needs "Modular/weierstrass_lift.ml";;
needs "Modular/eichler_integral.ml";;
needs "Elliptic/ecweierstrass.ml";;
needs "Congruent/newform32.ml";;
needs "Congruent/modparam.ml";;
needs "Modular/fermat_theta.ml";;
needs "Modular/fermat_level.ml";;
needs "Congruent/uniformization.ml";;
needs "Modular/lfunction_level.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The real numbers in the lattice Lambda = Z[i] w (1 + i) / 2 are the       *)
(* integer multiples of w: the lattice point m i a32_omega + n a32_omega is  *)
(* (w / 2) ((n - m) + (n + m) i).                                            *)
(* ------------------------------------------------------------------------- *)

let CUSP32_REAL_LATTICE = prove
 (`!x:real.
        Cx x IN period_lattice (ii * a32_omega) a32_omega <=>
        ?n:int. x = real_of_int n * tyz_period`,
  GEN_TAC THEN REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; a32_omega] THEN
  SUBGOAL_THEN
   `!m n:int.
        Cx(real_of_int m) * ii * Cx tyz_period * (Cx(&1) + ii) / Cx(&2) +
        Cx(real_of_int n) * Cx tyz_period * (Cx(&1) + ii) / Cx(&2) =
        Cx((real_of_int n - real_of_int m) * tyz_period / &2) +
        ii * Cx((real_of_int n + real_of_int m) * tyz_period / &2)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_DIV] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
              REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID] THEN
  MP_TAC(CONJUNCT1 TYZ_PERIOD) THEN SPEC_TAC(`tyz_period`,`w:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `n:int` SUBST1_TAC) THEN
    MAP_EVERY EXISTS_TAC [`--n:int`; `n:int`] THEN
    REWRITE_TAC[int_neg_th] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The imaginary axis and the Fricke involution z |-> -1 / (32 z), which     *)
(* maps i x to i / (32 x).                                                   *)
(* ------------------------------------------------------------------------- *)

let CUSP32_II_CX_IN_UPPER_HALFPLANE = prove
 (`!y:real. &0 < y ==> ii * Cx y IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_MUL_II; RE_CX]);;

let CUSP32_FRICKE_IN_UPPER_HALFPLANE = prove
 (`!z:complex.
        z IN upper_halfplane ==> --inv(Cx(&32) * z) IN upper_halfplane`,
  ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_NEG; IM_COMPLEX_INV_LT_0;
    IM_MUL_CX]);;

let CUSP32_FRICKE_II_CX = prove
 (`!x:real.
        &0 < x ==> --inv(Cx(&32) * ii * Cx x) = ii * Cx(inv(&32 * x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CX_INV; CX_MUL] THEN
  SUBGOAL_THEN `~(Cx x = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* On the imaginary axis the parameter u is real, and the newform is         *)
(* positive: F(i y) = q P(q^4)^2 P(q^8)^2 with q = exp(-2 pi y) and Euler's  *)
(* product P, which is positive on the real interval (-1,1).                 *)
(* ------------------------------------------------------------------------- *)

let CUSP32_EICHLER_REAL = prove
 (`!y:real. &0 < y ==> real(tyz_eichler(ii * Cx y))`,
  ASM_SMT_TAC[REAL_CNJ; TYZ_EICHLER_CNJ; CUSP32_II_CX_IN_UPPER_HALFPLANE;
    CNJ_MUL; CNJ_II; CNJ_CX; COMPLEX_MUL_LNEG; COMPLEX_NEG_NEG]);;

let CUSP32_EULER_POS = prove
 (`!y:real.
        &0 < y
        ==> ?e. &0 < e /\ euler_function(nome (&1) (ii * Cx y)) = Cx e`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `Re(euler_function(nome (&1) (ii * Cx y)))` THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN REWRITE_TAC[GSYM REAL] THEN
  SUBGOAL_THEN
   `real(nome (&1) (ii * Cx y)) /\ norm(nome (&1) (ii * Cx y)) < &1`
  MP_TAC THENL
   [ASM_SIMP_TAC[NORM_NOME_LT_1; REAL_LT_01; IM_MUL_II; RE_CX] THEN
    SUBGOAL_THEN `nome (&1) (ii * Cx y) = Cx(exp(--(&2 * pi * y)))`
     (fun th -> REWRITE_TAC[th; REAL_CX]) THEN
    REWRITE_TAC[nome; CX_EXP; CX_NEG; CX_MUL; COMPLEX_DIV_1] THEN
    AP_TERM_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    SIMP_TAC[EULER_FUNCTION_POS; REAL_EULER_FUNCTION]]);;

let CUSP32_FORM_POS = prove
 (`!y:real. &0 < y ==> ?r. &0 < r /\ tyz_form(ii * Cx y) = Cx r`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NF32_TYZ_FORM_NOME; IM_MUL_II; RE_CX;
    COMPLEX_RING `Cx(&4) * ii * Cx y = ii * Cx(&4) * Cx y`;
    COMPLEX_RING `Cx(&8) * ii * Cx y = ii * Cx(&8) * Cx y`; GSYM CX_MUL] THEN
  MP_TAC(SPEC `&8 * y` CUSP32_EULER_POS) THEN
  MP_TAC(SPEC `&4 * y` CUSP32_EULER_POS) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `e4:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e8:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `exp(--(&2 * pi * y)) * (e4 * e4) * (e8 * e8)` THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT; CX_MUL] THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[nome; CX_EXP; CX_NEG; CX_MUL; COMPLEX_DIV_1] THEN
  AP_TERM_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* So y |-> u(i y) has the derivative 2 pi F(i y) > 0 and is increasing; it  *)
(* tends to 0 for y -> oo, hence it is negative.                             *)
(* ------------------------------------------------------------------------- *)

let CUSP32_EICHLER_REAL_DERIVATIVE = prove
 (`!y:real.
        &0 < y
        ==> ((\y. Re(tyz_eichler(ii * Cx y))) has_real_derivative
             &2 * pi * Re(tyz_form(ii * Cx y))) (atreal y)`,
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_REAL_DERIVATIVE_AT_GEN THEN
  MAP_EVERY EXISTS_TAC [`\v:complex. tyz_eichler(ii * v)`; `y:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(ISPECL
     [`\v:complex. ii * v`; `tyz_eichler`; `ii`;
      `--(Cx(&2) * Cx pi * ii) * tyz_form(ii * Cx y)`; `Cx y`]
     COMPLEX_DIFF_CHAIN_AT) THEN
    REWRITE_TAC[o_DEF] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [COMPLEX_DIFF_TAC THEN REWRITE_TAC[COMPLEX_MUL_RID];
        ASM_SIMP_TAC[TYZ_EICHLER_DERIVATIVE; CUSP32_II_CX_IN_UPPER_HALFPLANE]];
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MP_TAC(SPEC `y:real` CUSP32_FORM_POS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[RE_CX; CX_MUL] THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING];
    ASM_SMT_TAC[REAL; CUSP32_EICHLER_REAL]]);;

let CUSP32_EICHLER_INCREASING = prove
 (`!a b:real.
        &0 < a /\ a < b
        ==> Re(tyz_eichler(ii * Cx a)) < Re(tyz_eichler(ii * Cx b))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\y:real. Re(tyz_eichler(ii * Cx y))`;
    `\y:real. &2 * pi * Re(tyz_form(ii * Cx y))`; `a:real`; `b:real`]
   HAS_REAL_DERIVATIVE_STRICTLY_INCREASING_IMP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN
  ASM_SMT_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN;
    CUSP32_EICHLER_REAL_DERIVATIVE; CUSP32_FORM_POS; RE_CX; REAL_LT_MUL;
    PI_POS]);;

let CUSP32_EICHLER_SMALL = prove
 (`!e:real.
        &0 < e ==> ?b. !z:complex. b <= Im z ==> norm(tyz_eichler z) < e`,
  MP_TAC TYZ_EICHLER_LIM THEN
  REWRITE_TAC[LIM_AT_IM_POSINFINITY; dist; COMPLEX_SUB_RZERO]);;

let CUSP32_EICHLER_NEG = prove
 (`!y:real. &0 < y ==> Re(tyz_eichler(ii * Cx y)) < &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`y:real`; `y + &1`] CUSP32_EICHLER_INCREASING) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPEC `Re(tyz_eichler(ii * Cx(y + &1)))` CUSP32_EICHLER_SMALL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real`
   (MP_TAC o SPEC `ii * Cx(max b (y + &2))`)) THEN
  REWRITE_TAC[IM_MUL_II; RE_CX; NOT_IMP] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`y + &1`; `max b (y + &2)`] CUSP32_EICHLER_INCREASING) THEN
  ASM_SMT_TAC[COMPLEX_NORM_GE_RE_IM]);;

(* ------------------------------------------------------------------------- *)
(* The parameter u(z) is never a half period: wp'(u(z)) / 2 is the second    *)
(* coordinate 4 s / (1 - t^2) of the point of z, which is not zero. As -w is *)
(* in the lattice, u(i y) is never -w / 2, and by the intermediate value     *)
(* theorem it stays above -w / 2.                                            *)
(* ------------------------------------------------------------------------- *)

let CUSP32_EICHLER_NOT_HALF_PERIOD = prove
 (`!z:complex.
        z IN upper_halfplane
        ==> ~(Cx(&2) * tyz_eichler z IN
              period_lattice (ii * a32_omega) a32_omega)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL X032_UNIFORMIZATION_WP) THEN
  MP_TAC(SPECL [`fermat_s z`; `fermat_t z`] UNIF32_FERMAT_CURVE) THEN
  ASM_SIMP_TAC[FERMAT_THETA_QUARTIC] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM LATTICE_WP_DERIV_EQ_0; A32_LATTICE] THEN
  DISCH_TAC THEN
  UNDISCH_TAC
   `~(Cx(&4) * fermat_s z / (Cx(&1) - fermat_t z pow 2) = Cx(&0))` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let CUSP32_EICHLER_LOWER = prove
 (`!y:real. &0 < y ==> --(tyz_period / &2) < Re(tyz_eichler(ii * Cx y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  MP_TAC(SPEC `tyz_period / &2` CUSP32_EICHLER_SMALL) THEN
  ANTS_TAC THENL
   [MP_TAC(CONJUNCT1 TYZ_PERIOD) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (MP_TAC o SPEC `ii * Cx(max b y)`)) THEN
  REWRITE_TAC[IM_MUL_II; RE_CX; REAL_MAX_MAX] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\y:real. Re(tyz_eichler(ii * Cx y))`; `y:real`; `max b y`;
    `--(tyz_period / &2)`] REAL_IVT_INCREASING) THEN
  ASM_REWRITE_TAC[REAL_MAX_MAX; IN_REAL_INTERVAL; NOT_IMP] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL;
      REAL_CONTINUOUS_ATREAL_WITHINREAL;
      HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL;
      CUSP32_EICHLER_REAL_DERIVATIVE];
    MP_TAC(SPEC `tyz_eichler(ii * Cx(max b y))` COMPLEX_NORM_GE_RE_IM) THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `x:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `ii * Cx x` CUSP32_EICHLER_NOT_HALF_PERIOD) THEN
    ASM_SIMP_TAC[CUSP32_II_CX_IN_UPPER_HALFPLANE] THEN
    SUBGOAL_THEN `tyz_eichler(ii * Cx x) = Cx(--(tyz_period / &2))`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL; CUSP32_EICHLER_REAL];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM CX_MUL; CUSP32_REAL_LATTICE] THEN
    EXISTS_TAC `-- &1:int` THEN REWRITE_TAC[int_neg_th; int_of_num_th] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A continuous function on a connected set with values in a lattice is      *)
(* constant.                                                                 *)
(* ------------------------------------------------------------------------- *)

let CUSP32_LATTICE_VALUED_CONSTANT = prove
 (`!(w1:complex) (w2:complex) (f:real^N->complex) (s:real^N->bool).
        lattice_basis w1 w2 /\ connected s /\ f continuous_on s /\
        (!x. x IN s ==> f x IN period_lattice w1 w2)
        ==> ?l. !x. x IN s ==> f x = l`,
  MATCH_ACCEPT_TAC UNIF32_LATTICE_VALUED_CONSTANT);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution on the parameter, up to the choice of a parameter   *)
(* of the point (2,4): u(-1 / (32 z)) + u(z) - c1 is in the lattice for      *)
(* every z, hence constant on the upper half plane.                          *)
(* ------------------------------------------------------------------------- *)

let CUSP32_FRICKE_CONSTANT = prove
 (`?c:complex.
        lattice_curve_point (ii * a32_omega) a32_omega c =
        SOME(Cx(&2),Cx(&4)) /\
        !z. z IN upper_halfplane
            ==> tyz_eichler(--inv(Cx(&32) * z)) = --(tyz_eichler z) + c`,
  MP_TAC(ISPECL [`ii * a32_omega`; `a32_omega`; `SOME(Cx(&2),Cx(&4))`]
    LATTICE_CURVE_POINT_ONTO) THEN
  REWRITE_TAC[A32_LATTICE; MODPARAM_TORSION] THEN
  DISCH_THEN(X_CHOOSE_TAC `c1:complex`) THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> (tyz_eichler(--inv(Cx(&32) * z)) + tyz_eichler z) - c1 IN
            period_lattice (ii * a32_omega) a32_omega`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`ii * a32_omega`; `a32_omega`;
      `tyz_eichler(--inv(Cx(&32) * z))`; `--(tyz_eichler z) + c1`]
     LATTICE_CURVE_POINT_EQ) THEN
    REWRITE_TAC[A32_LATTICE;
                COMPLEX_RING `a - (--b + c) = (a + b) - c:complex`] THEN
    ASM_SMT_TAC[X032_POINT_FRICKE; X032_UNIFORMIZATION;
      CUSP32_FRICKE_IN_UPPER_HALFPLANE; LATTICE_CURVE_POINT_ADD;
      LATTICE_CURVE_POINT_NEG; A32_LATTICE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ii * a32_omega`; `a32_omega`;
    `\z. (tyz_eichler(--inv(Cx(&32) * z)) + tyz_eichler z) - c1`;
    `upper_halfplane`] CUSP32_LATTICE_VALUED_CONSTANT) THEN
  ASM_REWRITE_TAC[A32_LATTICE; CONNECTED_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN
    REWRITE_TAC[UNIF32_HOLOMORPHIC_ON_TYZ_EICHLER] THEN
    SUBGOAL_THEN
     `(\z. tyz_eichler(--inv(Cx(&32) * z))) =
      tyz_eichler o (\z. --inv(Cx(&32) * z))`
    SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC `upper_halfplane` THEN
    REWRITE_TAC[UNIF32_HOLOMORPHIC_ON_TYZ_EICHLER;
                CUSP32_FRICKE_IN_UPPER_HALFPLANE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
    SIMP_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
             HOLOMORPHIC_ON_ID] THEN
    ASM_SMT_TAC[IN_UPPER_HALFPLANE; COMPLEX_ENTIRE; CX_INJ; IM_CX];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:complex`) THEN
  EXISTS_TAC `c1 + l:complex` THEN
  SUBGOAL_THEN `l IN period_lattice (ii * a32_omega) a32_omega`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_II];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[ECW_POINT_PERIODIC; A32_LATTICE];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The cusp 0: if u(-1 / (32 z)) = -u(z) + c on the upper half plane then    *)
(* u(i y) = c - u(i / (32 y)) tends to c for y -> 0+, and c is a real number *)
(* with -w / 2 <= c < 0.                                                     *)
(* ------------------------------------------------------------------------- *)

let CUSP32_CUSP_LIMIT = prove
 (`!c:complex.
        (!z. z IN upper_halfplane
             ==> tyz_eichler(--inv(Cx(&32) * z)) = --(tyz_eichler z) + c)
        ==> ((\y:real. tyz_eichler(ii * Cx y)) --> c)
            (atreal (&0) within {y | &0 < y})`,
  let lemma = prove
   (`!x k:real.
        &0 < x /\ &0 < k /\ x < inv(&32 * k) ==> k < inv(&32 * x)`,
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`x:real`; `inv(&32 * k)`] REAL_LT_INV2) THEN
    ASM_REWRITE_TAC[REAL_INV_INV; REAL_INV_MUL] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC) in
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LIM_WITHINREAL; IN_ELIM_THM; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` CUSP32_EICHLER_SMALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  EXISTS_TAC `inv(&32 * (abs b + &1))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx(inv(&32 * x))`) THEN
  REWRITE_TAC[IM_MUL_II; RE_CX] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`x:real`; `abs b + &1`] lemma) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx x`) THEN
  ASM_SIMP_TAC[CUSP32_II_CX_IN_UPPER_HALFPLANE; CUSP32_FRICKE_II_CX] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC NORM_ARITH);;

let CUSP32_CONSTANT_REAL = prove
 (`!c:complex.
        (!z. z IN upper_halfplane
             ==> tyz_eichler(--inv(Cx(&32) * z)) = --(tyz_eichler z) + c)
        ==> ?r. --(tyz_period / &2) <= r /\ r < &0 /\ c = Cx r`,
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC
   `Re(tyz_eichler(ii * Cx(inv(&32 * &1)))) +
    Re(tyz_eichler(ii * Cx(&1)))` THEN
  MATCH_MP_TAC(TAUT `(r ==> p) /\ q /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN(ASSUME_TAC o SYM) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP CUSP32_CUSP_LIMIT) THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`atreal (&0) within {y | &0 < y}`;
      `\y:real. tyz_eichler(ii * Cx y)`; `c:complex`;
      `--(tyz_period / &2)`] LIM_RE_LBOUND) THEN
    ASM_SMT_TAC[TRIVIAL_LIMIT_ATREAL_RIGHT; RE_CX; EVENTUALLY_WITHINREAL;
      CUSP32_EICHLER_LOWER];
    ASM_SMT_TAC[CUSP32_EICHLER_NEG];
    MP_TAC(SPEC `&1` CUSP32_EICHLER_REAL) THEN
    MP_TAC(SPEC `inv(&32 * &1)` CUSP32_EICHLER_REAL) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[REAL; CX_ADD] THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ii * Cx(&1)`) THEN
    SIMP_TAC[CUSP32_II_CX_IN_UPPER_HALFPLANE; CUSP32_FRICKE_II_CX;
             REAL_LT_01] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The constant is -w / 4: it is a parameter of the point (2,4), for which   *)
(* 2 (2,4) = (0,0) and 4 (2,4) = O, so 4 c = n w for an integer n with       *)
(* -2 <= n < 0, and n = -2 would put 2 c in the lattice.                     *)
(* ------------------------------------------------------------------------- *)

let CUSP32_FRICKE_QUARTER = prove
 (`lattice_curve_point (ii * a32_omega) a32_omega (--Cx(tyz_period / &4)) =
   SOME(Cx(&2),Cx(&4)) /\
   !z:complex.
        z IN upper_halfplane
        ==> tyz_eichler(--inv(Cx(&32) * z)) =
            --(tyz_eichler z) + --Cx(tyz_period / &4)`,
  X_CHOOSE_THEN `c:complex` STRIP_ASSUME_TAC CUSP32_FRICKE_CONSTANT THEN
  SUBGOAL_THEN `c = --Cx(tyz_period / &4)`
   (fun th -> SUBST_ALL_TAC th THEN ASM_REWRITE_TAC[]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CUSP32_CONSTANT_REAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`ii * a32_omega`; `a32_omega`; `Cx r`; `Cx r`]
    LATTICE_CURVE_POINT_ADD) THEN
  ASM_REWRITE_TAC[A32_LATTICE; MODPARAM_TORSION] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ii * a32_omega`; `a32_omega`; `Cx r + Cx r`; `Cx r + Cx r`]
    LATTICE_CURVE_POINT_ADD) THEN
  ASM_REWRITE_TAC[A32_LATTICE; MODPARAM_TORSION; ECW_POINT_EQ_NONE] THEN
  SUBGOAL_THEN
   `~(Cx r + Cx r IN period_lattice (ii * a32_omega) a32_omega)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM ECW_POINT_EQ_NONE; option_DISTINCT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM CX_ADD; CUSP32_REAL_LATTICE] THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `n:int`) THEN
  SUBGOAL_THEN `n:int = -- &1 \/ n = -- &2` MP_TAC THENL
   [MATCH_MP_TAC(INT_ARITH
     `-- &2 <= n /\ n < &0 ==> n:int = -- &1 \/ n = -- &2`) THEN
    REWRITE_TAC[int_le; int_lt; int_neg_th; int_of_num_th] THEN
    MP_TAC(SPECL [`-- &2`; `real_of_int n`; `tyz_period`]
      REAL_LE_RMUL_EQ) THEN
    MP_TAC(SPECL [`real_of_int n`; `&0`; `tyz_period`] REAL_LT_RMUL_EQ) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[CX_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The main statement.                                                       *)
(* ------------------------------------------------------------------------- *)

let TYZ_EICHLER_FRICKE = prove
 (`!z:complex.
        z IN upper_halfplane
        ==> tyz_eichler(--inv(Cx(&32) * z)) =
            --(tyz_eichler z) - Cx(tyz_period / &4)`,
  SIMP_TAC[CUSP32_FRICKE_QUARTER; complex_sub]);;
