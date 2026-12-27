(* ========================================================================= *)
(* The theta constants as quotients of the Dedekind eta function, and        *)
(* Jacobi's formulas for the derivatives of the theta constants.             *)
(*                                                                           *)
(* In the classical notation, with the three theta constants                 *)
(*                                                                           *)
(*   theta_3(v) = the sum over all integers n of exp(pi i n^2 v),            *)
(*   theta_4(v) = the sum of the (-1)^n exp(pi i n^2 v) = theta_3(v + 1),    *)
(*   theta_2(v) = the sum of the exp(pi i (n + 1/2)^2 v),                    *)
(*                                                                           *)
(* the results are the formulas of Gauss and Jacobi                          *)
(*                                                                           *)
(*   theta_4(v) eta(v) = eta(v / 2)^2,                                       *)
(*   theta_2(v) eta(v) = 2 eta(2 v)^2,                                       *)
(*   theta_3(v) eta(v / 2)^2 eta(2 v)^2 = eta(v)^5                           *)
(*                                                                           *)
(* and Jacobi's formulas for the logarithmic derivatives with respect to v,  *)
(*                                                                           *)
(*   theta_2' / theta_2 = (pi i / 12) (E_2 + theta_3^4 + theta_4^4),         *)
(*   theta_3' / theta_3 = (pi i / 12) (E_2 + theta_2^4 - theta_4^4),         *)
(*   theta_4' / theta_4 = (pi i / 12) (E_2 - theta_2^4 - theta_3^4),         *)
(*                                                                           *)
(* with the Eisenstein series E_2 = eisenstein_e 2.                          *)
(*                                                                           *)
(* Here they are stated for jacobi_theta z = theta_3(2 z), the sum of the    *)
(* exp(2 pi i n^2 z) (Modular/theta.ml), at the points z of the upper        *)
(* half-plane, &0 < Im z. Then theta_4(2 z) = jacobi_theta(z + 1/2), the     *)
(* terms of odd index of the series at z / 4 give theta_2(2 z) =             *)
(* jacobi_theta(z / 4) - jacobi_theta z, and a derivative with respect to z  *)
(* is twice the derivative with respect to v = 2 z:                          *)
(*   JACOBI_THETA_HALF_SHIFT_ETA:                                            *)
(*     jacobi_theta(z + 1/2) eta(2 z) = eta(z)^2.                            *)
(*   JACOBI_THETA_ODD_ETA:                                                   *)
(*     (jacobi_theta z - jacobi_theta(4 z)) eta(8 z) = 2 eta(16 z)^2.        *)
(*   JACOBI_THETA_ETA:                                                       *)
(*     jacobi_theta(z) eta(z)^2 eta(4 z)^2 = eta(2 z)^5.                     *)
(*   HAS_COMPLEX_DERIVATIVE_JACOBI_THETA,                                    *)
(*   HAS_COMPLEX_DERIVATIVE_JACOBI_THETA_HALF_SHIFT,                         *)
(*   HAS_COMPLEX_DERIVATIVE_JACOBI_THETA_ODD: with                           *)
(*     a = jacobi_theta(z / 4) - jacobi_theta z, b = jacobi_theta z,         *)
(*     c = jacobi_theta(z + 1/2) and e = eisenstein_e 2 (2 z),               *)
(*     the derivatives at z of jacobi_theta, of \z. jacobi_theta(z + 1/2)    *)
(*     and of \z. jacobi_theta(z / 4) - jacobi_theta z are                   *)
(*       (pi i / 6) (e + a^4 - c^4) b,   (pi i / 6) (e - a^4 - b^4) c,       *)
(*       (pi i / 6) (e + b^4 + c^4) a.                                       *)
(*   THETA_DERIVATIVE_POW_4: the fourth powers of the three functions have   *)
(*     the derivatives (2 pi i / 3) (e + b^4 + c^4) a^4,                     *)
(*     (2 pi i / 3) (e + a^4 - c^4) b^4 and (2 pi i / 3) (e - a^4 - b^4) c^4.*)
(*                                                                           *)
(* The eta quotients. The duplication formulas theta_4(2 v)^2 =              *)
(* theta_3(v) theta_4(v) and theta_2(v)^2 = 2 theta_2(2 v) theta_3(2 v) of   *)
(* Modular/theta_duplication.ml and the product formula                      *)
(* theta_2 theta_3 theta_4 = 2 eta^3 of Modular/theta_constants.ml, taken at *)
(* v and at 2 v, give (theta_4(2 v) eta(2 v))^3 = eta(v)^6. So the cube of   *)
(* the function jacobi_theta(z + 1/2) eta(2 z) / eta(z)^2 is 1 on the upper  *)
(* half-plane (THETA_DERIVATIVE_ETA_QUOTIENT_CUBE). The function is          *)
(* continuous there, so it is constant, and it tends to 1 at +i oo           *)
(* (THETA_DERIVATIVE_ETA_QUOTIENT_LIM): it is 1. The formula for theta_2     *)
(* then follows from the first duplication formula and the product formula,  *)
(* and the formula for theta_3 from the other two and the product formula.   *)
(*                                                                           *)
(* The derivatives. Put A = a^4, B = b^4, C = c^4 with a, b, c as above, as  *)
(* functions of z. In Modular/theta_constants.ml it is shown that            *)
(*   B = A + C,   2 E_4(2 z) = A^2 + B^2 + C^2,                              *)
(*   2 E_6(2 z) = (A + B) (B + C) (C - A)                                    *)
(* on the upper half-plane, which is open, so that the derivatives of the    *)
(* two sides of each identity agree (THETA_DERIVATIVE_UNIQUE). For the       *)
(* Eisenstein series these are given by Ramanujan's equations                *)
(*   E_4' = (2 pi i / 3) (E_2 E_4 - E_6),   E_6' = pi i (E_2 E_6 - E_4^2)    *)
(* of Modular/derivatives.ml. With B' = A' + C' the last two identities      *)
(* become two linear equations for the derivatives A' and C' at a point z,   *)
(* and the determinant of this system is a constant multiple of A B C,       *)
(* which is not zero, since no theta constant has a zero in the upper        *)
(* half-plane. So the system has only the solution                           *)
(*   A' = (2 pi i / 3) (e + B + C) A,   C' = (2 pi i / 3) (e - A - B) C,     *)
(* and then B' = (2 pi i / 3) (e + A - C) B (THETA_DERIVATIVE_ALGEBRA is the *)
(* algebraic step, THETA_DERIVATIVE_POW_4 the result). The derivative of a   *)
(* function without zeros is a quarter of the derivative of its fourth power *)
(* divided by its cube (THETA_DERIVATIVE_ROOT). The argument is pointwise:   *)
(* no q-expansion is compared and no identity theorem is used.               *)
(*                                                                           *)
(* Sources: E. T. Whittaker and G. N. Watson, A Course of Modern Analysis,   *)
(* chapter 21 (the theta functions as infinite products); S. Ramanujan, On   *)
(* certain arithmetical functions (the differential equations of E_2, E_4    *)
(* and E_6); J. M. Borwein and P. B. Borwein, Pi and the AGM, chapters 2     *)
(* and 3.                                                                    *)
(* ========================================================================= *)

needs "Modular/theta.ml";;
needs "Modular/eta.ml";;
needs "Modular/theta_constants.ml";;
needs "Modular/theta_duplication.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Holomorphy of the theta constants theta_4(2 z) and theta_2(2 z) on the    *)
(* upper half-plane: compositions of functions that are holomorphic there.   *)
(* ------------------------------------------------------------------------- *)

let THETA_DERIVATIVE_HOLOMORPHIC_COMPOSE = prove
 (`!f g. f holomorphic_on upper_halfplane /\
         g holomorphic_on upper_halfplane /\
         (!z. &0 < Im z ==> &0 < Im(g z))
         ==> (\z. f(g z)) holomorphic_on upper_halfplane`,
  ASM_SMT_TAC[HOLOMORPHIC_ON_COMPOSE_GEN; o_DEF; IN_UPPER_HALFPLANE]);;

let THETA_DERIVATIVE_HOLOMORPHIC_HALF_SHIFT = prove
 (`(\z. jacobi_theta(z + Cx(&1 / &2))) holomorphic_on upper_halfplane`,
  ASM_SIMP_TAC[THETA_DERIVATIVE_HOLOMORPHIC_COMPOSE;
    HOLOMORPHIC_ON_JACOBI_THETA; HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_ID;
    HOLOMORPHIC_ON_CONST; IM_ADD; IM_CX; REAL_ADD_RID]);;

let THETA_DERIVATIVE_HOLOMORPHIC_ODD = prove
 (`(\z. jacobi_theta(z / Cx(&4)) - jacobi_theta z) holomorphic_on
   upper_halfplane`,
  ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_JACOBI_THETA;
    THETA_DERIVATIVE_HOLOMORPHIC_COMPOSE; IM_DIV_CX; REAL_LT_DIV;
    REAL_OF_NUM_LT; ARITH; complex_div; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_ID;
    HOLOMORPHIC_ON_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The quotient theta_4(2 z) eta(2 z) / eta(z)^2: it tends to 1 at +i oo,    *)
(* and its cube is 1.                                                        *)
(* ------------------------------------------------------------------------- *)

let THETA_DERIVATIVE_ETA_QUOTIENT_LIM = prove
 (`((\z. jacobi_theta(z + Cx(&1 / &2)) * modular_eta(Cx(&2) * z) /
         modular_eta z pow 2) --> Cx(&1)) at_im_posinfinity`,
  SUBGOAL_THEN
   `(\z. jacobi_theta(z + Cx(&1 / &2)) * modular_eta(Cx(&2) * z) /
         modular_eta z pow 2) =
    (\z. jacobi_theta(Cx(&1) * z + Cx(&1 / &2)) *
         (modular_eta(Cx(&2) * z + Cx(&0)) /
          nome (&24) (Cx(&2) * z + Cx(&0))) /
         (modular_eta z / nome (&24) z) pow 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_MUL_LID; COMPLEX_ADD_RID] THEN
    X_GEN_TAC `z:complex` THEN
    SUBGOAL_THEN `nome (&24) (Cx(&2) * z) = nome (&24) z pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[nome; GSYM CEXP_N] THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_FIELD;
      MP_TAC(SPECL [`&24`; `z:complex`] NOME_NZ) THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
   [COMPLEX_FIELD `Cx(&1) = Cx(&1) * Cx(&1) / Cx(&1) pow 2`] THEN
  MATCH_MP_TAC LIM_COMPLEX_MUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LIM_AT_IM_POSINFINITY_AFFINE; REAL_LT_01; LIM_JACOBI_THETA];
    MATCH_MP_TAC LIM_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[LIM_AT_IM_POSINFINITY_AFFINE; LIM_MODULAR_ETA_DIV_NOME];
      ASM_SIMP_TAC[LIM_COMPLEX_POW; LIM_MODULAR_ETA_DIV_NOME];
      CONV_TAC COMPLEX_RING]]);;

let THETA_DERIVATIVE_ETA_QUOTIENT_CUBE = prove
 (`!z. &0 < Im z
       ==> (jacobi_theta(z + Cx(&1 / &2)) * modular_eta(Cx(&2) * z) /
            modular_eta z pow 2) pow 3 = Cx(&1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(e = Cx(&0)) /\ (b * f) pow 3 = e pow 6
    ==> (b * f / e pow 2) pow 3 = Cx(&1)`) THEN
  REWRITE_TAC[MODULAR_ETA_NONZERO] THEN
  MP_TAC(SPEC_ALL MODULAR_ETA_JACOBI_THETA) THEN
  MP_TAC(SPEC `z / Cx(&8)` JACOBI_THETA_ODD_DUPLICATION) THEN
  MP_TAC(SPEC `z / Cx(&2)` MODULAR_ETA_JACOBI_THETA) THEN
  MP_TAC(SPEC `z / Cx(&2)` JACOBI_THETA_HALF_SHIFT_DUPLICATION) THEN
  ASM_SIMP_TAC[IM_DIV_CX; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH;
    COMPLEX_FIELD `z / Cx(&2) / Cx(&4) = z / Cx(&8) /\ Cx(&2) * z / Cx(&2) = z
    /\ Cx(&4) * z / Cx(&8) = z / Cx(&2) /\ Cx(&2) * z / Cx(&8) = z / Cx(&4) /\
    Cx(&8) * z / Cx(&8) = z`] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Gauss's formulas for theta_4, theta_2 and theta_3.                        *)
(* ------------------------------------------------------------------------- *)

let JACOBI_THETA_HALF_SHIFT_ETA = prove
 (`!z. &0 < Im z
       ==> jacobi_theta(z + Cx(&1 / &2)) * modular_eta(Cx(&2) * z) =
           modular_eta z pow 2`,
  SUBGOAL_THEN
   `?a. !z. z IN upper_halfplane
            ==> jacobi_theta(z + Cx(&1 / &2)) * modular_eta(Cx(&2) * z) /
                modular_eta z pow 2 = a`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_FINITE_RANGE_CONSTANT THEN
    REWRITE_TAC[CONNECTED_UPPER_HALFPLANE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC[THETA_DERIVATIVE_HOLOMORPHIC_HALF_SHIFT] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
      SIMP_TAC[COMPLEX_POW_EQ_0; MODULAR_ETA_NONZERO; HOLOMORPHIC_ON_POW;
        HOLOMORPHIC_ON_MODULAR_ETA] THEN
      MATCH_MP_TAC THETA_DERIVATIVE_HOLOMORPHIC_COMPOSE THEN
      SIMP_TAC[HOLOMORPHIC_ON_MODULAR_ETA; HOLOMORPHIC_ON_MUL;
               HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST; IM_MUL_CX] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{w | w pow 3 = Cx(&1)}` THEN
      SIMP_TAC[FINITE_COMPLEX_ROOTS_UNITY; ARITH_EQ; SUBSET; FORALL_IN_IMAGE;
        IN_ELIM_THM; IN_UPPER_HALFPLANE; THETA_DERIVATIVE_ETA_QUOTIENT_CUBE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `a = Cx(&1)` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[LIM_UNIQUE; TRIVIAL_LIMIT_AT_IM_POSINFINITY;
      THETA_DERIVATIVE_ETA_QUOTIENT_LIM; LIM_EVENTUALLY;
      EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE; EVENTUALLY_MONO];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN
    ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
    MP_TAC(SPEC_ALL MODULAR_ETA_NONZERO) THEN
    CONV_TAC COMPLEX_FIELD]);;

let JACOBI_THETA_ODD_ETA = prove
 (`!z. &0 < Im z
       ==> (jacobi_theta z - jacobi_theta(Cx(&4) * z)) *
           modular_eta(Cx(&8) * z) =
           Cx(&2) * modular_eta(Cx(&16) * z) pow 2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(COMPLEX_FIELD
   `~(e = Cx(&0)) /\ e pow 4 * x = e pow 3 * y ==> x * e = y`) THEN
  REWRITE_TAC[MODULAR_ETA_NONZERO] THEN
  MP_TAC(SPEC `Cx(&8) * z` JACOBI_THETA_HALF_SHIFT_ETA) THEN
  MP_TAC(SPEC `Cx(&4) * z` MODULAR_ETA_JACOBI_THETA) THEN
  MP_TAC(SPEC `Cx(&4) * z` JACOBI_THETA_HALF_SHIFT_DUPLICATION) THEN
  ASM_SIMP_TAC[IM_MUL_CX; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH;
    COMPLEX_FIELD `(Cx(&4) * z) / Cx(&4) = z /\ Cx(&2) * Cx(&4) * z = Cx(&8) *
    z /\ Cx(&2) * Cx(&8) * z = Cx(&16) * z`] THEN
  CONV_TAC COMPLEX_RING);;

let JACOBI_THETA_ETA = prove
 (`!z. &0 < Im z
       ==> jacobi_theta z * modular_eta z pow 2 *
           modular_eta(Cx(&4) * z) pow 2 =
           modular_eta(Cx(&2) * z) pow 5`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `z / Cx(&4)` JACOBI_THETA_ODD_ETA) THEN
  MP_TAC(SPEC_ALL JACOBI_THETA_HALF_SHIFT_ETA) THEN
  MP_TAC(SPEC_ALL MODULAR_ETA_JACOBI_THETA) THEN
  ASM_SIMP_TAC[IM_DIV_CX; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH;
    COMPLEX_FIELD `Cx(&4) * z / Cx(&4) = z /\ Cx(&8) * z / Cx(&4) = Cx(&2) * z
    /\ Cx(&16) * z / Cx(&4) = Cx(&4) * z`] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Differentiation in the upper half-plane: functions that agree there have  *)
(* the same derivative at each of its points; the derivative of w |-> f(c w) *)
(* for c > 0; the derivatives of the two polynomials in three functions      *)
(* that occur in the formulas for E_4 and E_6.                               *)
(* ------------------------------------------------------------------------- *)

let THETA_DERIVATIVE_UNIQUE = prove
 (`!f g f' g' z.
        (!w. &0 < Im w ==> f w = g w) /\ &0 < Im z /\
        (f has_complex_derivative f') (at z) /\
        (g has_complex_derivative g') (at z)
        ==> f' = g'`,
  ASM_SMT_TAC[COMPLEX_DERIVATIVE_UNIQUE_AT;
    HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN; OPEN_UPPER_HALFPLANE;
    IN_UPPER_HALFPLANE]);;

let THETA_DERIVATIVE_DILATION = prove
 (`!f c z.
        f holomorphic_on upper_halfplane /\ &0 < c /\ &0 < Im z
        ==> ((\w. f(Cx c * w)) has_complex_derivative
             complex_derivative f (Cx c * z) * Cx c) (at z)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[o_DEF] COMPLEX_DIFF_CHAIN_AT) THEN CONJ_TAC THENL
   [COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
      HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UPPER_HALFPLANE;
      IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL]]);;

let THETA_DERIVATIVE_CUBIC = prove
 (`!u v w u' v' w' z.
        (u has_complex_derivative u') (at z) /\
        (v has_complex_derivative v') (at z) /\
        (w has_complex_derivative w') (at z)
        ==> ((\x. u x * u x + v x * v x + w x * w x) has_complex_derivative
             (u z * u' + u' * u z) + (v z * v' + v' * v z) +
             (w z * w' + w' * w z)) (at z) /\
            ((\x. (u x + v x) * (v x + w x) * (w x - u x))
             has_complex_derivative
             (u z + v z) *
             ((v z + w z) * (w' - u') + (v' + w') * (w z - u z)) +
             (u' + v') * (v z + w z) * (w z - u z)) (at z)`,
  ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_ADD; HAS_COMPLEX_DERIVATIVE_SUB;
    HAS_COMPLEX_DERIVATIVE_MUL_AT]);;

(* ------------------------------------------------------------------------- *)
(* The algebraic step. A, B, C stand for the fourth powers of theta_2,       *)
(* theta_3, theta_4 and a', b', c' for their derivatives, e, E4, E6 for the  *)
(* values of E_2, E_4, E_6, D4 and D6 for the derivatives of E_4 and E_6,    *)
(* and p for 2 pi i. The last two hypotheses are the derivatives of the      *)
(* formulas for 2 E_4 and 2 E_6 at the argument 2 z, in the form in which    *)
(* the product rule gives them.                                              *)
(* ------------------------------------------------------------------------- *)

let THETA_DERIVATIVE_ALGEBRA = prove
 (`!A B C a' b' c' e p E4 E6 D4 D6.
        ~(p = Cx(&0)) /\
        ~(A = Cx(&0)) /\ ~(B = Cx(&0)) /\ ~(C = Cx(&0)) /\
        B = A + C /\
        Cx(&2) * E4 = A * A + B * B + C * C /\
        Cx(&2) * E6 = (A + B) * (B + C) * (C - A) /\
        D4 / p = (e * E4 - E6) / Cx(&3) /\
        D6 / p = (e * E6 - E4 pow 2) / Cx(&2) /\
        b' = a' + c' /\
        Cx(&2) * D4 * Cx(&2) =
        (A * a' + a' * A) + (B * b' + b' * B) + (C * c' + c' * C) /\
        Cx(&2) * D6 * Cx(&2) =
        (A + B) * ((B + C) * (c' - a') + (b' + c') * (C - A)) +
        (a' + b') * (B + C) * (C - A)
        ==> a' = p / Cx(&3) * (e + B + C) * A /\
            b' = p / Cx(&3) * (e + A - C) * B /\
            c' = p / Cx(&3) * (e - A - B) * C`,
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The derivatives of the fourth powers of the theta constants.              *)
(* ------------------------------------------------------------------------- *)

let THETA_DERIVATIVE_POW_4 = prove
 (`!z. &0 < Im z
       ==> ((\w. (jacobi_theta(w / Cx(&4)) - jacobi_theta w) pow 4)
            has_complex_derivative
            (Cx(&2) * Cx pi * ii) / Cx(&3) *
            (eisenstein_e 2 (Cx(&2) * z) + jacobi_theta z pow 4 +
             jacobi_theta(z + Cx(&1 / &2)) pow 4) *
            (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4) (at z) /\
           ((\w. jacobi_theta w pow 4) has_complex_derivative
            (Cx(&2) * Cx pi * ii) / Cx(&3) *
            (eisenstein_e 2 (Cx(&2) * z) +
             (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4 -
             jacobi_theta(z + Cx(&1 / &2)) pow 4) *
            jacobi_theta z pow 4) (at z) /\
           ((\w. jacobi_theta(w + Cx(&1 / &2)) pow 4) has_complex_derivative
            (Cx(&2) * Cx pi * ii) / Cx(&3) *
            (eisenstein_e 2 (Cx(&2) * z) -
             (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4 -
             jacobi_theta z pow 4) *
            jacobi_theta(z + Cx(&1 / &2)) pow 4) (at z)`,
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `?a' b' c'.
        ((\w. (jacobi_theta(w / Cx(&4)) - jacobi_theta w) pow 4)
         has_complex_derivative a') (at z) /\
        ((\w. jacobi_theta w pow 4) has_complex_derivative b') (at z) /\
        ((\w. jacobi_theta(w + Cx(&1 / &2)) pow 4)
         has_complex_derivative c') (at z)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM;
      GSYM complex_differentiable] THEN
    ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UPPER_HALFPLANE;
      IN_UPPER_HALFPLANE; HOLOMORPHIC_ON_POW; THETA_DERIVATIVE_HOLOMORPHIC_ODD;
      HOLOMORPHIC_ON_JACOBI_THETA; THETA_DERIVATIVE_HOLOMORPHIC_HALF_SHIFT];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`(jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4`;
    `jacobi_theta z pow 4`;
    `jacobi_theta(z + Cx(&1 / &2)) pow 4`;
    `a':complex`; `b':complex`; `c':complex`;
    `eisenstein_e 2 (Cx(&2) * z)`; `Cx(&2) * Cx pi * ii`;
    `eisenstein_e 4 (Cx(&2) * z)`; `eisenstein_e 6 (Cx(&2) * z)`;
    `complex_derivative (eisenstein_e 4) (Cx(&2) * z)`;
    `complex_derivative (eisenstein_e 6) (Cx(&2) * z)`]
   THETA_DERIVATIVE_ALGEBRA) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `&0 < Im(Cx(&2) * z)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IM_MUL_CX; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[CX_2PII_NZ];
    MP_TAC(SPEC `z / Cx(&4)` JACOBI_THETA_ODD_NONZERO) THEN
    ASM_SIMP_TAC[IM_DIV_CX; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH;
      COMPLEX_FIELD `Cx(&4) * z / Cx(&4) = z`; COMPLEX_POW_EQ_0;
        COMPLEX_SUB_0];
    ASM_SIMP_TAC[COMPLEX_POW_EQ_0; JACOBI_THETA_NONZERO];
    ASM_SIMP_TAC[COMPLEX_POW_EQ_0; JACOBI_THETA_NONZERO; IM_ADD; IM_CX;
                 REAL_ADD_RID];
    ASM_SIMP_TAC[JACOBI_THETA_QUARTIC];
    ASM_SIMP_TAC[EISENSTEIN_E_4_JACOBI_THETA] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[EISENSTEIN_E_6_JACOBI_THETA];
    ASM_SIMP_TAC[RAMANUJAN_EISENSTEIN_E_4; IN_UPPER_HALFPLANE];
    ASM_SIMP_TAC[RAMANUJAN_EISENSTEIN_E_6; IN_UPPER_HALFPLANE];
    MATCH_MP_TAC THETA_DERIVATIVE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\w. jacobi_theta w pow 4`;
      `\w. (jacobi_theta(w / Cx(&4)) - jacobi_theta w) pow 4 +
           jacobi_theta(w + Cx(&1 / &2)) pow 4`;
      `z:complex`] THEN
    ASM_SIMP_TAC[JACOBI_THETA_QUARTIC; HAS_COMPLEX_DERIVATIVE_ADD];
    MATCH_MP_TAC THETA_DERIVATIVE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\w. Cx(&2) * eisenstein_e 4 (Cx(&2) * w)`;
      `\w. (jacobi_theta(w / Cx(&4)) - jacobi_theta w) pow 4 *
           (jacobi_theta(w / Cx(&4)) - jacobi_theta w) pow 4 +
           jacobi_theta w pow 4 * jacobi_theta w pow 4 +
           jacobi_theta(w + Cx(&1 / &2)) pow 4 *
           jacobi_theta(w + Cx(&1 / &2)) pow 4`;
      `z:complex`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[EISENSTEIN_E_4_JACOBI_THETA] THEN CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      ASM_SMT_TAC[THETA_DERIVATIVE_DILATION; HOLOMORPHIC_ON_EISENSTEIN_E];
      ASM_SIMP_TAC[THETA_DERIVATIVE_CUBIC]];
    MATCH_MP_TAC THETA_DERIVATIVE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [`\w. Cx(&2) * eisenstein_e 6 (Cx(&2) * w)`;
      `\w. ((jacobi_theta(w / Cx(&4)) - jacobi_theta w) pow 4 +
            jacobi_theta w pow 4) *
           (jacobi_theta w pow 4 + jacobi_theta(w + Cx(&1 / &2)) pow 4) *
           (jacobi_theta(w + Cx(&1 / &2)) pow 4 -
            (jacobi_theta(w / Cx(&4)) - jacobi_theta w) pow 4)`;
      `z:complex`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[EISENSTEIN_E_6_JACOBI_THETA];
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      ASM_SMT_TAC[THETA_DERIVATIVE_DILATION; HOLOMORPHIC_ON_EISENSTEIN_E];
      ASM_SIMP_TAC[THETA_DERIVATIVE_CUBIC]]]);;

(* ------------------------------------------------------------------------- *)
(* From the fourth power to the function: if f is holomorphic on the upper   *)
(* half-plane and f(z) is not zero, the derivative of f at z is              *)
(* (f^4)'(z) / (4 f(z)^3).                                                   *)
(* ------------------------------------------------------------------------- *)

let THETA_DERIVATIVE_ROOT = prove
 (`!f k z.
        f holomorphic_on upper_halfplane /\ &0 < Im z /\ ~(f z = Cx(&0)) /\
        ((\w. f w pow 4) has_complex_derivative
         (Cx(&2) * Cx pi * ii) / Cx(&3) * k * f z pow 4) (at z)
        ==> (f has_complex_derivative Cx pi * ii / Cx(&6) * k * f z) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?d. (f has_complex_derivative d) (at z)`
   (X_CHOOSE_TAC `d:complex`)
  THENL
   [ASM_SMT_TAC[complex_differentiable; HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT;
     OPEN_UPPER_HALFPLANE; IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cx pi * ii / Cx(&6) * k * (f:complex->complex) z = d`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `4` o MATCH_MP HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
  UNDISCH_TAC
   `((\w. f w pow 4) has_complex_derivative
     (Cx(&2) * Cx pi * ii) / Cx(&3) * k * f z pow 4) (at z)` THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPLEX_DERIVATIVE_UNIQUE_AT) THEN
  UNDISCH_TAC `~((f:complex->complex) z = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Jacobi's formulas for the derivatives of theta_3, theta_4 and theta_2.    *)
(* ------------------------------------------------------------------------- *)

let HAS_COMPLEX_DERIVATIVE_JACOBI_THETA = prove
 (`!z. &0 < Im z
       ==> (jacobi_theta has_complex_derivative
            Cx pi * ii / Cx(&6) *
            (eisenstein_e 2 (Cx(&2) * z) +
             (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4 -
             jacobi_theta(z + Cx(&1 / &2)) pow 4) *
            jacobi_theta z) (at z)`,
  ASM_SMT_TAC[THETA_DERIVATIVE_ROOT; HOLOMORPHIC_ON_JACOBI_THETA;
    JACOBI_THETA_NONZERO; THETA_DERIVATIVE_POW_4]);;

let HAS_COMPLEX_DERIVATIVE_JACOBI_THETA_HALF_SHIFT = prove
 (`!z. &0 < Im z
       ==> ((\z. jacobi_theta(z + Cx(&1 / &2))) has_complex_derivative
            Cx pi * ii / Cx(&6) *
            (eisenstein_e 2 (Cx(&2) * z) -
             (jacobi_theta(z / Cx(&4)) - jacobi_theta z) pow 4 -
             jacobi_theta z pow 4) *
            jacobi_theta(z + Cx(&1 / &2))) (at z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC THETA_DERIVATIVE_ROOT THEN
  ASM_SIMP_TAC[THETA_DERIVATIVE_HOLOMORPHIC_HALF_SHIFT; THETA_DERIVATIVE_POW_4;
               JACOBI_THETA_NONZERO; IM_ADD; IM_CX; REAL_ADD_RID]);;

let HAS_COMPLEX_DERIVATIVE_JACOBI_THETA_ODD = prove
 (`!z. &0 < Im z
       ==> ((\z. jacobi_theta(z / Cx(&4)) - jacobi_theta z)
            has_complex_derivative
            Cx pi * ii / Cx(&6) *
            (eisenstein_e 2 (Cx(&2) * z) +
             jacobi_theta z pow 4 +
             jacobi_theta(z + Cx(&1 / &2)) pow 4) *
            (jacobi_theta(z / Cx(&4)) - jacobi_theta z)) (at z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC THETA_DERIVATIVE_ROOT THEN
  ASM_SIMP_TAC[THETA_DERIVATIVE_HOLOMORPHIC_ODD; THETA_DERIVATIVE_POW_4] THEN
  MP_TAC(SPEC `z / Cx(&4)` JACOBI_THETA_ODD_NONZERO) THEN
  ASM_SIMP_TAC[IM_DIV_CX; REAL_LT_DIV; REAL_OF_NUM_LT; ARITH;
    COMPLEX_FIELD `Cx(&4) * z / Cx(&4) = z`; COMPLEX_SUB_0]);;
