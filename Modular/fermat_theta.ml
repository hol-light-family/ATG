(* ========================================================================= *)
(* The theta coordinates of the modular curve X_0(64).                       *)
(*                                                                           *)
(*   fermat_s z = jacobi_theta z / jacobi_theta(4 z) - 1                     *)
(*   fermat_t z = 2 jacobi_theta(16 z) / jacobi_theta(4 z) - 1               *)
(*                                                                           *)
(* These are quotients of Jacobi's theta constants. With theta_3(v) the sum  *)
(* of the exp(pi i n^2 v) over the integers n, theta_4(v) = theta_3(v + 1)   *)
(* and theta_2(v) the sum of the exp(pi i (n + 1/2)^2 v), the theta series   *)
(* of Modular/theta.ml is jacobi_theta z = theta_3(2 z), and                 *)
(*                                                                           *)
(*   theta_2(2 z) = jacobi_theta(z / 4) - jacobi_theta z,                    *)
(*   theta_4(2 z) = jacobi_theta(z + 1/2)                                    *)
(*                = 2 jacobi_theta(4 z) - jacobi_theta z,                    *)
(*                                                                           *)
(* so that on the upper half-plane, for s = fermat_s and t = fermat_t        *)
(* (FERMAT_THETA_QUOTIENTS),                                                 *)
(*                                                                           *)
(*   s(z) = theta_2(8 z) / theta_3(8 z)                                      *)
(*        = (jacobi_theta z - jacobi_theta(4 z)) / jacobi_theta(4 z),        *)
(*   t(z) = theta_4(8 z) / theta_3(8 z)                                      *)
(*        = jacobi_theta(4 z + 1/2) / jacobi_theta(4 z).                     *)
(*                                                                           *)
(* By Jacobi's identity theta_3^4 = theta_2^4 + theta_4^4 the pair (s,t)     *)
(* lies on the Fermat quartic s^4 + t^4 = 1, a model of X_0(64).             *)
(*                                                                           *)
(* Results, for z in the upper half-plane:                                   *)
(*   HOLOMORPHIC_ON_FERMAT_THETA, FERMAT_THETA_LIM: s and t are holomorphic  *)
(*     on the upper half-plane; s tends to 0 and t to 1 at +i oo.            *)
(*   FERMAT_THETA_QUARTIC, FERMAT_THETA_UNITS: s^4 + t^4 = 1, and none of    *)
(*     s, t, 1 - t, 1 + t, 1 + t^2, 1 - s, 1 + s, 1 + s^2 has a zero.        *)
(*   FERMAT_THETA_QUARTER_SHIFT: s(z + 1/4) = i s(z), t(z + 1/4) = t(z).     *)
(*   FERMAT_THETA_EIGHTH_SHIFT: s(z + 1/8) = exp(pi i / 4) s(z) / t(z) and   *)
(*     t(z + 1/8) = 1 / t(z); hence s(z + 1/8)^4 t(z)^4 = -s(z)^4            *)
(*     (FERMAT_THETA_EIGHTH_SHIFT_POW_4).                                    *)
(*   FERMAT_THETA_FRICKE: the Fricke involution z -> -1 / (64 z) exchanges   *)
(*     s and t.                                                              *)
(*   FERMAT_THETA_CNJ: s(-cnj z) = cnj(s(z)), t(-cnj z) = cnj(t(z)).         *)
(*   KLEIN_J_FERMAT_THETA, KLEIN_J_FERMAT_S_POW_4: with j = klein_j,         *)
(*     j(8 z) (s t)^8 = 256 (1 - s^4 t^4)^3; that is, L = s^4 (the modular   *)
(*     function lambda at 8 z) satisfies                                     *)
(*     j(8 z) L^2 (1 - L)^2 = 256 (1 - L + L^2)^3.                           *)
(*   FERMAT_THETA_DUPLICATION: s(2 z) = (1 - t^2) / s^2 and                  *)
(*     t(2 z)^2 = 2 t / (1 + t^2), with s and t taken at z.                  *)
(*                                                                           *)
(* Method. Everything is algebra on the identities for the theta series of   *)
(* Modular/theta_constants.ml (the shifts of z by 1/8 and 1/4, the inversion *)
(* formulas for theta_2 and theta_4, Jacobi's identity, E_4 and the          *)
(* discriminant in theta constants, the absence of zeros) and of             *)
(* Modular/theta_duplication.ml (Landen's formulas), applied at the point    *)
(* 4 z: in the variable v = 8 z the translation v -> v + 1 is z -> z + 1/8,  *)
(* and the inversion v -> -1 / v is the Fricke involution z -> -1 / (64 z).  *)
(*                                                                           *)
(* Sources: C. G. J. Jacobi, Fundamenta nova theoriae functionum             *)
(* ellipticarum; E. T. Whittaker and G. N. Watson, A Course of Modern        *)
(* Analysis, chapter XXI.                                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

needs "Modular/theta_constants.ml";;
needs "Modular/theta_duplication.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

let fermat_s = new_definition
 `fermat_s z = jacobi_theta z / jacobi_theta(Cx(&4) * z) - Cx(&1)`;;

let fermat_t = new_definition
 `fermat_t z =
        Cx(&2) * jacobi_theta(Cx(&16) * z) / jacobi_theta(Cx(&4) * z) -
        Cx(&1)`;;

(* ------------------------------------------------------------------------- *)
(* The points c z and c z + r for real c > 0 and r, and the theta series at  *)
(* c z: it is holomorphic on the upper half-plane and tends to 1 at +i oo.   *)
(* ------------------------------------------------------------------------- *)

let FTHETA_IM = prove
 (`!c r z. &0 < c /\ &0 < Im z
           ==> &0 < Im(Cx c * z) /\ &0 < Im(Cx c * z + Cx r)`,
  ASM_SIMP_TAC[IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID; REAL_LT_MUL]);;

let FTHETA_HOLOMORPHIC = prove
 (`!c. &0 < c
       ==> (\z. jacobi_theta(Cx c * z)) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. Cx c * z`; `jacobi_theta`;
    `upper_halfplane`; `upper_halfplane`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
  REWRITE_TAC[o_DEF; HOLOMORPHIC_ON_JACOBI_THETA] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID;
    IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL]);;

let FTHETA_LIM = prove
 (`!c. &0 < c
       ==> ((\z. jacobi_theta(Cx c * z)) --> Cx(&1)) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LIM_AT_IM_POSINFINITY_COMPOSE THEN
  REWRITE_TAC[LIM_JACOBI_THETA; EVENTUALLY_AT_IM_POSINFINITY; IM_MUL_CX] THEN
  X_GEN_TAC `b:real` THEN EXISTS_TAC `b / c:real` THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The three theta constants at v = 8 z, in terms of the theta series:       *)
(* theta_3 = jacobi_theta(4 z), theta_4 = jacobi_theta(4 z + 1/2) and        *)
(* theta_2 = jacobi_theta z - jacobi_theta(4 z). None of them vanishes, and  *)
(* theta_3^4 = theta_2^4 + theta_4^4.                                        *)
(* ------------------------------------------------------------------------- *)

let FTHETA_CONSTANTS = prove
 (`!z. &0 < Im z
       ==> ~(jacobi_theta(Cx(&4) * z) = Cx(&0)) /\
           ~(jacobi_theta(Cx(&4) * z + Cx(&1 / &2)) = Cx(&0)) /\
           ~(jacobi_theta z = jacobi_theta(Cx(&4) * z)) /\
           jacobi_theta(Cx(&4) * z + Cx(&1 / &2)) =
           Cx(&2) * jacobi_theta(Cx(&16) * z) - jacobi_theta(Cx(&4) * z) /\
           jacobi_theta(Cx(&4) * z) pow 4 =
           (jacobi_theta z - jacobi_theta(Cx(&4) * z)) pow 4 +
           jacobi_theta(Cx(&4) * z + Cx(&1 / &2)) pow 4`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[JACOBI_THETA_NONZERO; JACOBI_THETA_ODD_NONZERO;
    JACOBI_THETA_HALF_SHIFT; JACOBI_THETA_QUARTIC;
    COMPLEX_RING `Cx(&4) * Cx(&4) * z = Cx(&16) * z`;
    COMPLEX_FIELD `(Cx(&4) * z) / Cx(&4) = z`; FTHETA_IM; REAL_OF_NUM_LT;
      ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The two functions as quotients of theta constants.                        *)
(* ------------------------------------------------------------------------- *)

let FERMAT_THETA_QUOTIENTS = prove
 (`!z. z IN upper_halfplane
       ==> fermat_s z =
           (jacobi_theta z - jacobi_theta(Cx(&4) * z)) /
           jacobi_theta(Cx(&4) * z) /\
           fermat_t z =
           jacobi_theta(Cx(&4) * z + Cx(&1 / &2)) /
           jacobi_theta(Cx(&4) * z)`,
  GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP FTHETA_CONSTANTS) THEN
  ASM_REWRITE_TAC[fermat_s; fermat_t] THEN
  UNDISCH_TAC `~(jacobi_theta(Cx(&4) * z) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Holomorphy, and the values at the cusp +i oo.                             *)
(* ------------------------------------------------------------------------- *)

let FTHETA_FUNCTIONS = prove
 (`fermat_s = (\z. jacobi_theta z / jacobi_theta(Cx(&4) * z) - Cx(&1)) /\
   fermat_t =
   (\z. Cx(&2) * jacobi_theta(Cx(&16) * z) / jacobi_theta(Cx(&4) * z) -
        Cx(&1))`,
  REWRITE_TAC[FUN_EQ_THM; fermat_s; fermat_t]);;

let HOLOMORPHIC_ON_FERMAT_THETA = prove
 (`fermat_s holomorphic_on upper_halfplane /\
   fermat_t holomorphic_on upper_halfplane`,
  REWRITE_TAC[FTHETA_FUNCTIONS] THEN
  CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_DIV;
    HOLOMORPHIC_ON_JACOBI_THETA; FTHETA_HOLOMORPHIC; REAL_OF_NUM_LT; ARITH;
    IN_UPPER_HALFPLANE; FTHETA_CONSTANTS]);;

let FERMAT_THETA_LIM = prove
 (`(fermat_s --> Cx(&0)) at_im_posinfinity /\
   (fermat_t --> Cx(&1)) at_im_posinfinity`,
  REWRITE_TAC[FTHETA_FUNCTIONS] THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
     [COMPLEX_FIELD `Cx(&0) = Cx(&1) / Cx(&1) - Cx(&1)`];
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
     [COMPLEX_FIELD `Cx(&1) = Cx(&2) * Cx(&1) / Cx(&1) - Cx(&1)`]] THEN
  MATCH_MP_TAC LIM_SUB THEN ASM_SIMP_TAC[LIM_CONST; LIM_COMPLEX_LMUL;
    LIM_COMPLEX_DIV; LIM_JACOBI_THETA; FTHETA_LIM; REAL_OF_NUM_LT; ARITH;
    CX_INJ; REAL_OF_NUM_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The Fermat quartic, from Jacobi's identity.                               *)
(* ------------------------------------------------------------------------- *)

let FERMAT_THETA_QUARTIC = prove
 (`!z. z IN upper_halfplane
       ==> fermat_s z pow 4 + fermat_t z pow 4 = Cx(&1) /\
           ~(fermat_s z = Cx(&0)) /\ ~(fermat_t z = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FERMAT_THETA_QUOTIENTS th]) THEN
  POP_ASSUM(MP_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP FTHETA_CONSTANTS) THEN
  REWRITE_TAC[COMPLEX_POW_DIV; COMPLEX_DIV_EQ_0; COMPLEX_SUB_0] THEN
  CONV_TAC COMPLEX_FIELD);;

let FERMAT_THETA_UNITS = prove
 (`!z. z IN upper_halfplane
       ==> ~(Cx(&1) - fermat_t z = Cx(&0)) /\
           ~(Cx(&1) + fermat_t z = Cx(&0)) /\
           ~(Cx(&1) + fermat_t z pow 2 = Cx(&0)) /\
           ~(Cx(&1) - fermat_s z = Cx(&0)) /\
           ~(Cx(&1) + fermat_s z = Cx(&0)) /\
           ~(Cx(&1) + fermat_s z pow 2 = Cx(&0))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP FERMAT_THETA_QUARTIC) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Translations of z by 1/4 and 1/8. The last one is the translation         *)
(* v -> v + 1 of the variable v = 8 z, under which theta_3 and theta_4 are   *)
(* exchanged and theta_2 is multiplied by exp(pi i / 4).                     *)
(* ------------------------------------------------------------------------- *)

let FERMAT_THETA_QUARTER_SHIFT = prove
 (`!z. z IN upper_halfplane
       ==> fermat_s(z + Cx(&1 / &4)) = ii * fermat_s z /\
           fermat_t(z + Cx(&1 / &4)) = fermat_t z`,
  GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[fermat_s; fermat_t; COMPLEX_RING `Cx(&4) * (z + Cx(&1 / &4)) =
    Cx(&4) * z + Cx(&1) /\ Cx(&16) * (z + Cx(&1 / &4)) = Cx(&16) * z + Cx(&4)`;
    JACOBI_THETA_TRANSLATION; INTEGER_CLOSED; JACOBI_THETA_QUARTER_SHIFT] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP FTHETA_CONSTANTS) THEN
  CONV_TAC COMPLEX_FIELD);;

let FERMAT_THETA_EIGHTH_SHIFT = prove
 (`!z. z IN upper_halfplane
       ==> fermat_s(z + Cx(&1 / &8)) =
           cexp(ii * Cx(pi / &4)) * fermat_s z / fermat_t z /\
           fermat_t(z + Cx(&1 / &8)) = inv(fermat_t z)`,
  GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[fermat_s; fermat_t; COMPLEX_RING `Cx(&4) * (z + Cx(&1 / &8)) =
    Cx(&4) * z + Cx(&1 / &2) /\ Cx(&16) * (z + Cx(&1 / &8)) = Cx(&16) * z +
    Cx(&2)`; JACOBI_THETA_TRANSLATION; INTEGER_CLOSED;
    JACOBI_THETA_EIGHTH_SHIFT] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FTHETA_CONSTANTS) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> MP_TAC(el i (CONJUNCTS th))) [0; 1; 3]) THEN
  SPEC_TAC(`cexp(ii * Cx(pi / &4))`,`e:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

let FERMAT_THETA_EIGHTH_SHIFT_POW_4 = prove
 (`!z. z IN upper_halfplane
       ==> fermat_s(z + Cx(&1 / &8)) pow 4 * fermat_t z pow 4 =
           --(fermat_s z pow 4)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[MATCH_MP FERMAT_THETA_EIGHTH_SHIFT th]) THEN
  MP_TAC(CONJUNCT2 THETA_CONSTANT_CEXP_POW) THEN
  FIRST_ASSUM(MP_TAC o el 2 o CONJUNCTS o MATCH_MP FERMAT_THETA_QUARTIC) THEN
  SPEC_TAC(`cexp(ii * Cx(pi / &4))`,`e:complex`) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Fricke involution z -> -1 / (64 z), the inversion v -> -1 / v of the  *)
(* variable v = 8 z: it exchanges theta_2 and theta_4 up to the common       *)
(* factor csqrt(-i v) of the three theta constants.                          *)
(* ------------------------------------------------------------------------- *)

let FERMAT_THETA_FRICKE = prove
 (`!z. z IN upper_halfplane
       ==> fermat_s(--inv(Cx(&64) * z)) = fermat_t z /\
           fermat_t(--inv(Cx(&64) * z)) = fermat_s z`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`64`; `z:complex`] FRICKE_IN_UPPER_HALFPLANE) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP FERMAT_THETA_QUOTIENTS th]) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FERMAT_THETA_QUOTIENTS th]) THEN
  POP_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP FTHETA_CONSTANTS) THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&4) * --inv(Cx(&64) * z) = --inv(Cx(&4) * Cx(&4) * z) /\
    --inv(Cx(&64) * z) = --inv(Cx(&16) * Cx(&4) * z)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `~(csqrt(--(Cx(&2) * ii * Cx(&4) * z)) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[CSQRT_EQ_0; COMPLEX_NEG_EQ_0; COMPLEX_ENTIRE; II_NZ;
                    CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(SPEC `Cx(&4) * z` JACOBI_THETA_INVERSION_ODD) THEN
  MP_TAC(SPEC `Cx(&4) * z` JACOBI_THETA_INVERSION_HALF_SHIFT) THEN
  MP_TAC(SPEC `Cx(&4) * z` JACOBI_THETA_INVERSION) THEN
  ASM_SIMP_TAC[COMPLEX_FIELD `(Cx(&4) * z) / Cx(&4) = z`; FTHETA_IM;
    REAL_OF_NUM_LT; ARITH] THEN
  UNDISCH_TAC `~(jacobi_theta(Cx(&4) * z) = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The reflection z -> -cnj z in the imaginary axis: the q-coefficients of   *)
(* the theta series are real.                                                *)
(* ------------------------------------------------------------------------- *)

let FERMAT_THETA_CNJ = prove
 (`!z. z IN upper_halfplane
       ==> fermat_s(--cnj z) = cnj(fermat_s z) /\
           fermat_t(--cnj z) = cnj(fermat_t z)`,
  GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN DISCH_TAC THEN
  REWRITE_TAC[fermat_s; fermat_t; CNJ_SUB; CNJ_DIV; CNJ_MUL; CNJ_CX] THEN
  SUBGOAL_THEN
   `Cx(&4) * --cnj z = --cnj(Cx(&4) * z) /\
    Cx(&16) * --cnj z = --cnj(Cx(&16) * z)`
   (CONJUNCTS_THEN SUBST1_TAC)
  THENL
   [REWRITE_TAC[CNJ_MUL; CNJ_CX] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[FTHETA_IM; REAL_OF_NUM_LT; ARITH; JACOBI_THETA_CNJ]);;

let KLEIN_J_FERMAT_THETA_LEMMA_1 = prove
 (`!e d s t y.
      Cx(&2) * e = (s * y) pow 8 + y pow 8 + (t * y) pow 8 /\
      Cx(&256) * d = ((s * y) * y * t * y) pow 8 /\
      s pow 4 + t pow 4 = Cx(&1) /\
      ~(s = Cx(&0)) /\ ~(t = Cx(&0)) /\ ~(y = Cx(&0))
      ==> e pow 3 / d * (s * t) pow 8 =
          Cx(&256) * (Cx(&1) - s pow 4 * t pow 4) pow 3`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(COMPLEX_FIELD
   `!e d u v p.
      e = u * v /\ Cx(&256) * d = u pow 3 * p /\
      ~(u = Cx(&0)) /\ ~(p = Cx(&0))
      ==> e pow 3 / d * p = Cx(&256) * v pow 3`) THEN
  EXISTS_TAC `(y:complex) pow 8` THEN
  ASM_REWRITE_TAC[COMPLEX_POW_EQ_0; COMPLEX_ENTIRE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(COMPLEX_RING
     `Cx(&2) * e = (s * y) pow 8 + y pow 8 + (t * y) pow 8 /\
      s pow 4 + t pow 4 = Cx(&1)
      ==> e = y pow 8 * (Cx(&1) - s pow 4 * t pow 4)`) THEN
    ASM_REWRITE_TAC[];
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The relation with the j-invariant at v = 8 z. With the theta constants at *)
(* v, 2 E_4(v) = theta_2^8 + theta_3^8 + theta_4^8 and 256 Delta(v) =        *)
(* (theta_2 theta_3 theta_4)^8; by Jacobi's identity E_4(v) = theta_3^8 -    *)
(* theta_2^4 theta_4^4, and j = E_4^3 / Delta. So s^4 is the modular         *)
(* function lambda at v, and j = 256 (1 - L + L^2)^3 / (L^2 (1 - L)^2) for   *)
(* L = lambda.                                                               *)
(* ------------------------------------------------------------------------- *)

let KLEIN_J_FERMAT_THETA = prove
 (`!z. z IN upper_halfplane
       ==> klein_j(Cx(&8) * z) * (fermat_s z * fermat_t z) pow 8 =
           Cx(&256) * (Cx(&1) - fermat_s z pow 4 * fermat_t z pow 4) pow 3`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FERMAT_THETA_QUARTIC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FERMAT_THETA_QUOTIENTS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o MATCH_MP FTHETA_CONSTANTS) THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o MATCH_MP (COMPLEX_FIELD
     `s = x / y ==> ~(y = Cx(&0)) ==> x = s * y`))
   (MP_TAC o MATCH_MP (COMPLEX_FIELD
     `t = x / y ==> ~(y = Cx(&0)) ==> x = t * y`))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MP_TAC(SPEC `Cx(&4) * z` MODULAR_DISCRIMINANT_JACOBI_THETA) THEN
  MP_TAC(SPEC `Cx(&4) * z` EISENSTEIN_E_4_JACOBI_THETA) THEN
  ASM_SIMP_TAC[COMPLEX_FIELD `(Cx(&4) * z) / Cx(&4) = z`;
    COMPLEX_RING `Cx(&2) * Cx(&4) * z = Cx(&8) * z`; FTHETA_IM; REAL_OF_NUM_LT;
    ARITH; klein_j; KLEIN_J_FERMAT_THETA_LEMMA_1]);;

let KLEIN_J_FERMAT_S_POW_4 = prove
 (`!z. z IN upper_halfplane
       ==> klein_j(Cx(&8) * z) * fermat_s z pow 8 *
           (Cx(&1) - fermat_s z pow 4) pow 2 =
           Cx(&256) *
           (Cx(&1) - fermat_s z pow 4 + fermat_s z pow 8) pow 3`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP KLEIN_J_FERMAT_THETA) THEN
  REWRITE_TAC[COMPLEX_POW_MUL; COMPLEX_RING `(t:complex) pow 8 = (t pow 4) pow
    2`] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP FERMAT_THETA_QUARTIC) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (COMPLEX_RING
   `s + t = Cx(&1) ==> t = Cx(&1) - s`)) THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Duplication, by Landen's formulas at v = 8 z:                             *)
(*   theta_2(v)^2 = 2 theta_2(2 v) theta_3(2 v),                             *)
(*   theta_3(v)^2 + theta_4(v)^2 = 2 theta_3(2 v)^2,                         *)
(*   theta_3(v) theta_4(v) = theta_4(2 v)^2.                                 *)
(* Hence s(2 z) = s^2 / (1 + t^2) = (1 - t^2) / s^2 and t(2 z)^2 =           *)
(* 2 t / (1 + t^2).                                                          *)
(* ------------------------------------------------------------------------- *)

let FERMAT_THETA_DUPLICATION = prove
 (`!z. z IN upper_halfplane
       ==> fermat_s(Cx(&2) * z) =
           (Cx(&1) - fermat_t z pow 2) / fermat_s z pow 2 /\
           fermat_t(Cx(&2) * z) pow 2 =
           Cx(&2) * fermat_t z / (Cx(&1) + fermat_t z pow 2)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP FERMAT_THETA_QUOTIENTS th]) THEN
  POP_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  MP_TAC(SPEC `Cx(&8) * z` JACOBI_THETA_NONZERO) THEN
  MP_TAC(SPEC_ALL JACOBI_THETA_ODD_DUPLICATION) THEN
  MP_TAC(SPEC `Cx(&4) * z` JACOBI_THETA_DUPLICATION) THEN
  MP_TAC(SPEC `Cx(&4) * z` JACOBI_THETA_HALF_SHIFT_DUPLICATION) THEN
  MP_TAC(SPEC `Cx(&2) * z` FERMAT_THETA_QUOTIENTS) THEN
  ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX; REAL_LT_MUL; REAL_OF_NUM_LT;
    ARITH; COMPLEX_RING `Cx(&2) * Cx(&4) * z = Cx(&8) * z`;
    COMPLEX_RING `Cx(&4) * Cx(&2) * z = Cx(&8) * z`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FTHETA_CONSTANTS) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY (fun i -> MP_TAC(el i (CONJUNCTS th))) [0; 1; 2; 4]) THEN
  CONV_TAC COMPLEX_FIELD);;
