(* ========================================================================= *)
(* The Hauptmodul of Gamma_0(16), and the functions on X_0(16) with at most  *)
(* a simple pole at the cusp 1/2.                                            *)
(*                                                                           *)
(*   hauptmodul_16 z = eta(z)^2 eta(8 z) / (eta(2 z) eta(16 z)^2)            *)
(*                   = 1 / q - 2 + 2 q^3 + ...       (q = exp(2 pi i z))     *)
(*                                                                           *)
(* Here eta = modular_eta, theta = jacobi_theta, and s = fermat_s and        *)
(* t = fermat_t are the theta quotients of Modular/fermat_theta.ml. The      *)
(* function u(z) = t(z / 4) = theta(z + 1/2) / theta(z) is invariant under   *)
(* Gamma_0(16) and has its only pole at the cusp 1/2, a simple one, and      *)
(* x = hauptmodul_16 = 4 u / (1 - u) has its only pole at +i oo. The cusps   *)
(* +i oo, 0, 1/4, 1/8, 3/4 and 1/2 of Gamma_0(16) are approached by z,       *)
(* -1 / z, z / (4 z + 1), z / (8 z + 1), z / (1 - 4 z) and z / (2 z + 1) as  *)
(* Im z -> +oo (Modular/gamma0_16.ml); q^(1/4) is nome (&4) z.               *)
(*                                                                           *)
(*   FERMAT_T_QUARTER_INVERSION: u(-1 / z) = s(z / 16) and                   *)
(*     u(z / (2 z + 1)) = exp(-pi i / 4) t(z / 4) / s(z / 4).                *)
(*   FERMAT_T_QUARTER_CUSPS: as Im z -> +oo the function u tends to 1, 0,    *)
(*     -i, -1 and i along the first five maps, and q^(1/4) u(z / (2 z + 1))  *)
(*     tends to exp(-pi i / 4) / 2.                                          *)
(*   HAUPTMODUL_16_FERMAT, HAUPTMODUL_16_THETA: on the upper half-plane      *)
(*     x = 4 u / (1 - u) = theta(z + 1/2) eta(8 z) / eta(16 z)^2.            *)
(*   HOLOMORPHIC_ON_HAUPTMODUL_16, HAUPTMODUL_16_INVARIANT: x is holomorphic *)
(*     on the upper half-plane and invariant under Gamma_0(16).              *)
(*   HAUPTMODUL_16_QSERIES: q x is the sum of a power series in q with       *)
(*     integer coefficients and constant term 1.                             *)
(*   HAUPTMODUL_16_CUSPS: x is bounded at the five cusps other than +i oo.   *)
(*   GAMMA0_16_SIMPLE_POLE: let r be holomorphic on the upper half-plane,    *)
(*     invariant under Gamma_0(16) and bounded at the cusps +i oo, 0, 1/4,   *)
(*     1/8 and 3/4, and let q^(1/4) r(z / (2 z + 1)) be bounded as           *)
(*     Im z -> +oo. Then r = a + b u for two constants a and b.              *)
(*                                                                           *)
(* Method. The function u at the cusps 0 and 1/2: the involution             *)
(* z |-> -1 / (64 z) exchanges s and t (FERMAT_THETA_FRICKE), and the        *)
(* translation by 1/8 carries t to 1 / t and s to exp(pi i / 4) s / t        *)
(* (FERMAT_THETA_EIGHTH_SHIFT). Now (-1 / z) / 4 = -1 / (64 (z / 16)), and   *)
(* (z / (2 z + 1)) / 4 = 1/8 - 1 / (64 y) with y = z / 4 + 1/8. The limits   *)
(* follow from t -> 1 and s / (2 q) -> 1 at +i oo and from the laws of u     *)
(* under T and the powers of the matrix with the rows (1,0) and (4,1)        *)
(* (FERMAT_T_QUARTER_LAWS).                                                  *)
(*                                                                           *)
(* The Hauptmodul: theta(z + 1/2) eta(2 z) = eta(z)^2 and                    *)
(* (theta(z) - theta(4 z)) eta(8 z) = 2 eta(16 z)^2                          *)
(* (Modular/theta_derivatives.ml), and theta(z + 1/2) = 2 theta(4 z) -       *)
(* theta(z); so x = 2 theta(z + 1/2) / (theta(z) - theta(4 z)) =             *)
(* 4 u / (1 - u). Hence q x is the quotient of 2 theta(4 z) - theta(z) by    *)
(* (theta(z) - theta(4 z)) / (2 q), two series in q with integer             *)
(* coefficients and constant term 1 (FCSP_THETA_QSERIES, FCSP_ODD_QSERIES,   *)
(* INTEGER_QSERIES_INV).                                                     *)
(*                                                                           *)
(* The uniqueness lemma: z |-> z / (2 z + 1) carries the translation by 4    *)
(* to the matrix with the rows (-7,4) and (-16,9) of Gamma_0(16), so that    *)
(* r(z / (2 z + 1)) and u(z / (2 z + 1)) have the period 4. The function     *)
(* q^(1/4) r(z / (2 z + 1)) is holomorphic, bounded and of period 4, so it   *)
(* has a limit c at +i oo (HOLOMORPHIC_PERIODIC_LIMIT). Put                  *)
(* b = 2 c exp(pi i / 4) and r1 = r - b u. Then q^(1/4) r1(z / (2 z + 1))    *)
(* tends to 0, so r1(z / (2 z + 1)) is bounded                               *)
(* (HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED); r1 is bounded at the other five  *)
(* cusps as r and u are; so r1 is constant (GAMMA0_16_INVARIANT_CONSTANT).   *)
(*                                                                           *)
(* Sources: E. T. Whittaker and G. N. Watson, A Course of Modern Analysis,   *)
(* chapter XXI, for the theta constants and their transformations;           *)
(* G. Shimura, Introduction to the Arithmetic Theory of Automorphic          *)
(* Functions, chapter 2, for the functions on a modular curve.               *)
(* ========================================================================= *)

needs "Modular/gamma0_16.ml";;
needs "Modular/theta_derivatives.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The function u(z) = t(z / 4) at the cusps 0 and 1/2: (-1 / z) / 4 is      *)
(* the image of z / 16 under the involution z |-> -1 / (64 z), which         *)
(* exchanges s and t; and (z / (2 z + 1)) / 4 = w + 1/8 for the image w of   *)
(* y = z / 4 + 1/8 under that involution, so that                            *)
(* u(z / (2 z + 1)) = 1 / t(w) = 1 / s(y).                                   *)
(* ------------------------------------------------------------------------- *)

let FERMAT_T_QUARTER_INVERSION = prove
 (`!z. z IN upper_halfplane
       ==> fermat_t(--inv z / Cx(&4)) = fermat_s(z / Cx(&16)) /\
           fermat_t(z / (Cx(&2) * z + Cx(&1)) / Cx(&4)) =
           cexp(--(Cx pi * ii / Cx(&4))) *
           fermat_t(z / Cx(&4)) / fermat_s(z / Cx(&4))`,
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `~(z = Cx(&0)) /\ z / Cx(&16) IN upper_halfplane /\
    z / Cx(&4) IN upper_halfplane /\
    z / Cx(&4) + Cx(&1 / &8) IN upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_CX; IM_ADD; IM_DIV_CX];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPEC `z / Cx(&16)` FERMAT_THETA_FRICKE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    AP_TERM_TAC THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `y = z / Cx(&4) + Cx(&1 / &8)` THEN
  SUBGOAL_THEN `--inv(Cx(&64) * y) IN upper_halfplane` ASSUME_TAC THENL
   [MATCH_MP_TAC FRICKE_IN_UPPER_HALFPLANE THEN ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `z / (Cx(&2) * z + Cx(&1)) / Cx(&4) =
    --inv(Cx(&64) * y) + Cx(&1 / &8)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`&2:real`; `z:complex`] G16_LOWER_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    EXPAND_TAC "y" THEN REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC `--inv(Cx(&64) * y)` FERMAT_THETA_EIGHTH_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(SPEC `y:complex` FERMAT_THETA_FRICKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  EXPAND_TAC "y" THEN
  MP_TAC(SPEC `z / Cx(&4)` FERMAT_THETA_EIGHTH_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[CX_DIV; COMPLEX_RING `ii * p / Cx(&4) = p * ii / Cx(&4)`] THEN
  REWRITE_TAC[complex_div; COMPLEX_INV_MUL; COMPLEX_INV_INV; CEXP_NEG] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Limits at +i oo: composition with z |-> z / c for c > 0, functions that   *)
(* agree on the upper half-plane, and s(z) / (2 q) -> 1.                     *)
(* ------------------------------------------------------------------------- *)

let HM16_LIM_DIV = prove
 (`!f:complex->complex l c.
        &0 < c /\ (f --> l) at_im_posinfinity
        ==> ((\z. f(z / Cx c)) --> l) at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LIM_AT_IM_POSINFINITY_COMPOSE THEN
  ASM_REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY; IM_DIV_CX] THEN
  ASM_SMT_TAC[REAL_LE_RDIV_EQ]);;

let HM16_LIM_TRANSFORM = prove
 (`!f g:complex->complex l.
        (!z. z IN upper_halfplane ==> f z = g z) /\
        (f --> l) at_im_posinfinity
        ==> (g --> l) at_im_posinfinity`,
  ASM_SMT_TAC[LIM_TRANSFORM_EVENTUALLY; EVENTUALLY_MONO;
    EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE]);;

let HM16_NOME_QUARTER = prove
 (`!z. nome (&1) (z / Cx(&4)) = nome (&4) z`,
  REWRITE_TAC[nome; COMPLEX_DIV_1]);;

let HM16_FERMAT_S_LIM = prove
 (`((\z. fermat_s z / (Cx(&2) * nome (&1) z)) --> Cx(&1))
   at_im_posinfinity`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC FERMAT_S_UNIT_QSERIES THEN
  MP_TAC(ISPECL
   [`&1:real`; `\z. fermat_s z / (Cx(&2) * nome (&1) z)`;
    `\n. Cx((a:num->real) n)`; `&0:real`] QSERIES_LIMIT) THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* The limits of u along the six maps. Along z / (2 z + 1) the function u    *)
(* has a simple pole in q^(1/4):                                             *)
(* q^(1/4) u(z / (2 z + 1)) = exp(-pi i / 4) t(z / 4) / (2 v(z / 4)),        *)
(* where v(z) = s(z) / (2 q) tends to 1.                                     *)
(* ------------------------------------------------------------------------- *)

let FERMAT_T_QUARTER_CUSPS = prove
 (`((\z. fermat_t(z / Cx(&4))) --> Cx(&1)) at_im_posinfinity /\
   ((\z. fermat_t(--inv z / Cx(&4))) --> Cx(&0)) at_im_posinfinity /\
   ((\z. fermat_t(z / (Cx(&4) * z + Cx(&1)) / Cx(&4))) --> --ii)
   at_im_posinfinity /\
   ((\z. fermat_t(z / (Cx(&8) * z + Cx(&1)) / Cx(&4))) --> --Cx(&1))
   at_im_posinfinity /\
   ((\z. fermat_t(z / (Cx(&1) - Cx(&4) * z) / Cx(&4))) --> ii)
   at_im_posinfinity /\
   ((\z. nome (&4) z * fermat_t(z / (Cx(&2) * z + Cx(&1)) / Cx(&4)))
    --> cexp(--(Cx pi * ii / Cx(&4))) / Cx(&2)) at_im_posinfinity`,
  SUBGOAL_THEN
   `((\z. fermat_t(z / Cx(&4))) --> Cx(&1)) at_im_posinfinity`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[HM16_LIM_DIV; FERMAT_THETA_LIM; REAL_OF_NUM_LT; ARITH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HM16_LIM_TRANSFORM THEN
    EXISTS_TAC `\z. fermat_s(z / Cx(&16))` THEN
    ASM_SIMP_TAC[FERMAT_T_QUARTER_INVERSION; HM16_LIM_DIV; FERMAT_THETA_LIM;
      REAL_OF_NUM_LT; ARITH];
    MATCH_MP_TAC HM16_LIM_TRANSFORM THEN
    EXISTS_TAC `\z. --ii * fermat_t(z / Cx(&4))` THEN
    SIMP_TAC[FERMAT_T_QUARTER_LAWS] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
     [COMPLEX_RING `--ii = --ii * Cx(&1)`] THEN
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HM16_LIM_TRANSFORM THEN
    EXISTS_TAC `\z. --fermat_t(z / Cx(&4))` THEN
    ASM_SMT_TAC[FERMAT_T_QUARTER_LAWS; LIM_NEG];
    MATCH_MP_TAC HM16_LIM_TRANSFORM THEN
    EXISTS_TAC `\z. ii * fermat_t(z / Cx(&4))` THEN
    SIMP_TAC[FERMAT_T_QUARTER_LAWS] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
     [COMPLEX_RING `ii = ii * Cx(&1)`] THEN
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HM16_LIM_TRANSFORM THEN
  EXISTS_TAC
   `\z. cexp(--(Cx pi * ii / Cx(&4))) * fermat_t(z / Cx(&4)) /
        (Cx(&2) * fermat_s(z / Cx(&4)) /
                  (Cx(&2) * nome (&1) (z / Cx(&4))))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[FERMAT_T_QUARTER_INVERSION; HM16_NOME_QUARTER] THEN
    MP_TAC(SPEC `z / Cx(&4)` FERMAT_THETA_QUARTIC) THEN
    ASM_SIMP_TAC[G16_QUARTER_IN_UPPER_HALFPLANE] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(SPECL [`&4:real`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `cexp(--(Cx pi * ii / Cx(&4))) / Cx(&2) =
    cexp(--(Cx pi * ii / Cx(&4))) * Cx(&1) / (Cx(&2) * Cx(&1))`
  SUBST1_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_LMUL THEN
  MATCH_MP_TAC LIM_COMPLEX_DIV THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
  MATCH_MP_TAC LIM_COMPLEX_LMUL THEN
  MP_TAC(ISPECL
   [`\z. fermat_s z / (Cx(&2) * nome (&1) z)`; `Cx(&1)`; `&4:real`]
   HM16_LIM_DIV) THEN
  REWRITE_TAC[HM16_FERMAT_S_LIM; REAL_OF_NUM_LT; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The Hauptmodul with its pole at +i oo.                                    *)
(* ------------------------------------------------------------------------- *)

let hauptmodul_16 = new_definition
 `hauptmodul_16 z =
        modular_eta z pow 2 * modular_eta(Cx(&8) * z) /
        (modular_eta(Cx(&2) * z) * modular_eta(Cx(&16) * z) pow 2)`;;

(* ------------------------------------------------------------------------- *)
(* The Hauptmodul in terms of the theta series and of u: by the eta          *)
(* quotients for theta(z + 1/2) and for theta(z) - theta(4 z), and by        *)
(* theta(z + 1/2) = 2 theta(4 z) - theta(z). The function u is               *)
(* theta(z + 1/2) / theta(z), and u and 1 - u have no zeros.                 *)
(* ------------------------------------------------------------------------- *)

let HAUPTMODUL_16_THETA = prove
 (`!z. z IN upper_halfplane
       ==> hauptmodul_16 z =
           jacobi_theta(z + Cx(&1 / &2)) * modular_eta(Cx(&8) * z) /
           modular_eta(Cx(&16) * z) pow 2`,
  GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE; hauptmodul_16] THEN
  DISCH_THEN(MP_TAC o MATCH_MP JACOBI_THETA_HALF_SHIFT_ETA) THEN
  MP_TAC(SPEC `Cx(&2) * z` MODULAR_ETA_NONZERO) THEN
  MP_TAC(SPEC `Cx(&16) * z` MODULAR_ETA_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

let HM16_FERMAT_T_QUARTER = prove
 (`!z. z IN upper_halfplane
       ==> fermat_t(z / Cx(&4)) =
           jacobi_theta(z + Cx(&1 / &2)) / jacobi_theta z /\
           ~(fermat_t(z / Cx(&4)) = Cx(&0)) /\
           ~(Cx(&1) - fermat_t(z / Cx(&4)) = Cx(&0))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP G16_QUARTER_IN_UPPER_HALFPLANE) THEN
  ASM_SIMP_TAC[FERMAT_THETA_QUARTIC; FERMAT_THETA_UNITS;
    FERMAT_THETA_QUOTIENTS; COMPLEX_FIELD `Cx(&4) * z / Cx(&4) = z`]);;

let HAUPTMODUL_16_FERMAT = prove
 (`!z. z IN upper_halfplane
       ==> hauptmodul_16 z =
           Cx(&4) * fermat_t(z / Cx(&4)) / (Cx(&1) - fermat_t(z / Cx(&4)))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP HM16_FERMAT_T_QUARTER) THEN
  ASM_SIMP_TAC[HAUPTMODUL_16_THETA] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  POP_ASSUM(ASSUME_TAC o REWRITE_RULE[IN_UPPER_HALFPLANE]) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP JACOBI_THETA_HALF_SHIFT) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JACOBI_THETA_ODD_ETA) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JACOBI_THETA_NONZERO) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JACOBI_THETA_ODD_NONZERO) THEN
  MP_TAC(SPEC `Cx(&8) * z` MODULAR_ETA_NONZERO) THEN
  MP_TAC(SPEC `Cx(&16) * z` MODULAR_ETA_NONZERO) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Holomorphy and invariance under Gamma_0(16).                              *)
(* ------------------------------------------------------------------------- *)

let HM16_HOLOMORPHIC_FERMAT_T_QUARTER = prove
 (`(\z. fermat_t(z / Cx(&4))) holomorphic_on upper_halfplane`,
  MP_TAC(ISPECL
   [`\z:complex. z / Cx(&4)`; `fermat_t`;
    `upper_halfplane`; `upper_halfplane`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
  REWRITE_TAC[o_DEF; HOLOMORPHIC_ON_FERMAT_THETA] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[G16_QUARTER_IN_UPPER_HALFPLANE; HOLOMORPHIC_ON_DIV;
           HOLOMORPHIC_ON_ID; HOLOMORPHIC_ON_CONST; CX_INJ;
           REAL_OF_NUM_EQ; ARITH_EQ]);;

let HOLOMORPHIC_ON_HAUPTMODUL_16 = prove
 (`hauptmodul_16 holomorphic_on upper_halfplane`,
  MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
  EXISTS_TAC
   `\z. Cx(&4) * fermat_t(z / Cx(&4)) /
        (Cx(&1) - fermat_t(z / Cx(&4)))` THEN
  ASM_SIMP_TAC[HAUPTMODUL_16_FERMAT; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
    HOLOMORPHIC_ON_DIV; HM16_HOLOMORPHIC_FERMAT_T_QUARTER; HOLOMORPHIC_ON_SUB;
    HM16_FERMAT_T_QUARTER]);;

let HAUPTMODUL_16_INVARIANT = prove
 (`!g z. g IN congruence_subgroup_0 16 /\ z IN upper_halfplane
         ==> hauptmodul_16(fractional_linear g z) = hauptmodul_16 z`,
  ASM_SMT_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
    IN_CONGRUENCE_SUBGROUP_0; HAUPTMODUL_16_FERMAT;
      FERMAT_T_QUARTER_GAMMA0_16]);;

(* ------------------------------------------------------------------------- *)
(* The expansion at +i oo: q x is the quotient of the series of              *)
(* 2 theta(4 z) - theta(z) by the series of (theta(z) - theta(4 z)) / (2 q), *)
(* both with integer coefficients and constant term 1.                       *)
(* ------------------------------------------------------------------------- *)

let HAUPTMODUL_16_QSERIES = prove
 (`?a. (!n. integer(a n)) /\ a 0 = &1 /\
       !z. z IN upper_halfplane
           ==> ((\n. Cx(a n) * nome (&1) z pow n) sums
                nome (&1) z * hauptmodul_16 z) (from 0)`,
  MP_TAC(SPEC `4` FCSP_THETA_QSERIES) THEN
  MP_TAC(SPEC `1` FCSP_THETA_QSERIES) THEN
  REWRITE_TAC[ARITH_EQ; COMPLEX_MUL_LID] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num->real` STRIP_ASSUME_TAC) THEN
  X_CHOOSE_THEN `d:num->real` STRIP_ASSUME_TAC FCSP_ODD_QSERIES THEN
  MP_TAC(ISPECL
   [`&1:real`;
    `\z. (jacobi_theta z - jacobi_theta(Cx(&4) * z)) /
         (Cx(&2) * nome (&1) z)`;
    `d:num->real`; `&0:real`] INTEGER_QSERIES_INV) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[COMPLEX_DIV_EQ_0; COMPLEX_ENTIRE; NOME_NZ; CX_INJ;
     COMPLEX_SUB_0; JACOBI_THETA_ODD_NONZERO];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n. sum(0..n) (\i. (&2 * (v:num->real) i - u i) * c(n - i))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[INTEGER_SUM; INTEGER_CLOSED];
    ASM_REWRITE_TAC[SUM_SING_NUMSEG; SUB_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1:real`;
    `\z. Cx(&2) * jacobi_theta(Cx(&4) * z) - jacobi_theta z`;
    `\z. inv((jacobi_theta z - jacobi_theta(Cx(&4) * z)) /
             (Cx(&2) * nome (&1) z))`;
    `\n. Cx(&2 * (v:num->real) n - u n)`; `\n. Cx((c:num->real) n)`;
    `&0:real`] QSERIES_MUL) THEN
  ASM_REWRITE_TAC[REAL_LT_01; GSYM CX_MUL; VSUM_CX] THEN ANTS_TAC THENL
   [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[CX_SUB; CX_MUL; COMPLEX_SUB_RDISTRIB;
                GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_SUB THEN ASM_SIMP_TAC[SERIES_COMPLEX_LMUL];
    DISCH_THEN(MP_TAC o SPEC `z:complex`)] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPEC_ALL HAUPTMODUL_16_FERMAT) THEN
  MP_TAC(SPEC_ALL HM16_FERMAT_T_QUARTER) THEN
  ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP JACOBI_THETA_HALF_SHIFT) THEN
  DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN POP_ASSUM MP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JACOBI_THETA_NONZERO) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP JACOBI_THETA_ODD_NONZERO) THEN
  MP_TAC(SPECL [`&1:real`; `z:complex`] NOME_NZ) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Hauptmodul along a map g of the upper half-plane to itself along      *)
(* which u tends to a limit other than 1; the maps z |-> -1 / z and          *)
(* z |-> z / (1 - 4 z).                                                      *)
(* ------------------------------------------------------------------------- *)

let HM16_HAUPTMODUL_LIM = prove
 (`!g l. (!z. z IN upper_halfplane ==> g z IN upper_halfplane) /\
         ((\z. fermat_t(g z / Cx(&4))) --> l) at_im_posinfinity /\
         ~(l = Cx(&1))
         ==> ((\z. hauptmodul_16(g z)) --> Cx(&4) * l / (Cx(&1) - l))
             at_im_posinfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HM16_LIM_TRANSFORM THEN
  EXISTS_TAC
   `\z. Cx(&4) * fermat_t(g z / Cx(&4)) /
        (Cx(&1) - fermat_t((g:complex->complex) z / Cx(&4)))` THEN
  ASM_SIMP_TAC[HAUPTMODUL_16_FERMAT] THEN
  MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_COMPLEX_DIV THEN
  ASM_SIMP_TAC[LIM_SUB; LIM_CONST] THEN
  UNDISCH_TAC `~(l = Cx(&1))` THEN CONV_TAC COMPLEX_RING);;

let HM16_INVERSION_IN_UPPER_HALFPLANE = prove
 (`!z. z IN upper_halfplane ==> --inv z IN upper_halfplane`,
  ASM_SMT_TAC[FRICKE_IN_UPPER_HALFPLANE; COMPLEX_MUL_LID]);;

let HM16_LOWER_UNIPOTENT_NEG = prove
 (`!z. z IN upper_halfplane
       ==> ~(Cx(&1) - Cx(&4) * z = Cx(&0)) /\
           z / (Cx(&1) - Cx(&4) * z) IN upper_halfplane`,
  GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `-- &4:real` o MATCH_MP
   (ONCE_REWRITE_RULE[SWAP_FORALL_THM] G16_LOWER_UNIPOTENT)) THEN
  REWRITE_TAC[CX_NEG; COMPLEX_RING
   `--Cx(&4) * z + Cx(&1) = Cx(&1) - Cx(&4) * z`]);;

(* ------------------------------------------------------------------------- *)
(* The Hauptmodul is bounded at the cusps 0, 1/4, 1/8, 3/4 and 1/2: it       *)
(* tends to 0, -2 - 2 i, -2, -2 + 2 i and -4. At the cusp 1/2, where u has   *)
(* its pole, x = 4 (q^(1/4) u) / (q^(1/4) - q^(1/4) u).                      *)
(* ------------------------------------------------------------------------- *)

let HAUPTMODUL_16_CUSPS = prove
 (`(?B. eventually (\z. norm(hauptmodul_16(--inv z)) <= B)
                   at_im_posinfinity) /\
   (?B. eventually (\z. norm(hauptmodul_16(z / (Cx(&4) * z + Cx(&1)))) <= B)
                   at_im_posinfinity) /\
   (?B. eventually (\z. norm(hauptmodul_16(z / (Cx(&8) * z + Cx(&1)))) <= B)
                   at_im_posinfinity) /\
   (?B. eventually (\z. norm(hauptmodul_16(z / (Cx(&1) - Cx(&4) * z))) <= B)
                   at_im_posinfinity) /\
   (?B. eventually (\z. norm(hauptmodul_16(z / (Cx(&2) * z + Cx(&1)))) <= B)
                   at_im_posinfinity)`,
  REPEAT CONJ_TAC THEN MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THENL
   [EXISTS_TAC `Cx(&4) * Cx(&0) / (Cx(&1) - Cx(&0))` THEN
    MATCH_MP_TAC HM16_HAUPTMODUL_LIM THEN
    REWRITE_TAC[FERMAT_T_QUARTER_CUSPS; HM16_INVERSION_IN_UPPER_HALFPLANE] THEN
    CONV_TAC COMPLEX_RING;
    EXISTS_TAC `Cx(&4) * --ii / (Cx(&1) - --ii)` THEN
    MATCH_MP_TAC HM16_HAUPTMODUL_LIM THEN
    SIMP_TAC[FERMAT_T_QUARTER_CUSPS; G16_LOWER_UNIPOTENT] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    EXISTS_TAC `Cx(&4) * --Cx(&1) / (Cx(&1) - --Cx(&1))` THEN
    MATCH_MP_TAC HM16_HAUPTMODUL_LIM THEN
    SIMP_TAC[FERMAT_T_QUARTER_CUSPS; G16_LOWER_UNIPOTENT] THEN
    CONV_TAC COMPLEX_RING;
    EXISTS_TAC `Cx(&4) * ii / (Cx(&1) - ii)` THEN
    MATCH_MP_TAC HM16_HAUPTMODUL_LIM THEN
    SIMP_TAC[FERMAT_T_QUARTER_CUSPS; HM16_LOWER_UNIPOTENT_NEG] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  EXISTS_TAC
   `Cx(&4) * (cexp(--(Cx pi * ii / Cx(&4))) / Cx(&2)) /
    (Cx(&0) - cexp(--(Cx pi * ii / Cx(&4))) / Cx(&2))` THEN
  MATCH_MP_TAC HM16_LIM_TRANSFORM THEN
  EXISTS_TAC
   `\z. Cx(&4) *
        (nome (&4) z * fermat_t(z / (Cx(&2) * z + Cx(&1)) / Cx(&4))) /
        (nome (&4) z -
         nome (&4) z * fermat_t(z / (Cx(&2) * z + Cx(&1)) / Cx(&4)))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`&2:real`; `z:complex`] G16_LOWER_UNIPOTENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
    ASM_SIMP_TAC[HAUPTMODUL_16_FERMAT] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
      MATCH_MP HM16_FERMAT_T_QUARTER) THEN
    MP_TAC(SPECL [`&4:real`; `z:complex`] NOME_NZ) THEN
    CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_COMPLEX_DIV THEN
  REWRITE_TAC[FERMAT_T_QUARTER_CUSPS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN ASM_SMT_TAC[FERMAT_T_QUARTER_CUSPS; ETA_AX;
     LIM_NOME_AT_IM_POSINFINITY];
    MP_TAC(SPEC `--(Cx pi * ii / Cx(&4))` CEXP_NZ) THEN
    CONV_TAC COMPLEX_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* A function that is invariant under Gamma_0(16) has the period 4 along     *)
(* z / (2 z + 1): the matrix with the rows (-7,4) and (-16,9) carries        *)
(* z / (2 z + 1) to (z + 4) / (2 (z + 4) + 1). Composition with              *)
(* z |-> z / (2 z + 1) preserves holomorphy on the upper half-plane.         *)
(* ------------------------------------------------------------------------- *)

let HM16_PERIOD_4 = prove
 (`!f:complex->A.
        (!g z. g IN congruence_subgroup_0 16 /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z)
        ==> !z. z IN upper_halfplane
                ==> f((z + Cx(&4)) / (Cx(&2) * (z + Cx(&4)) + Cx(&1))) =
                    f(z / (Cx(&2) * z + Cx(&1)))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`ring_mat2 (-- &7) (&4) (-- &16) (&9):int^2^2`;
    `z / (Cx(&2) * z + Cx(&1))`]) THEN
  ASM_SIMP_TAC[IN_CONGRUENCE_SUBGROUP_0_MAT2; FRACTIONAL_LINEAR_MAT2;
    G16_LOWER_UNIPOTENT] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [INT_ARITH_TAC; REWRITE_TAC[int_divides]] THEN
    EXISTS_TAC `-- &1:int` THEN INT_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  AP_TERM_TAC THEN REWRITE_TAC[int_of_num_th; int_neg_th; CX_NEG] THEN
  SUBGOAL_THEN `z + Cx(&4) IN upper_halfplane` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN upper_halfplane` THEN
    REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`&2:real`; `z:complex`] G16_LOWER_UNIPOTENT) THEN
  MP_TAC(SPECL [`&2:real`; `z + Cx(&4)`] G16_LOWER_UNIPOTENT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN POP_ASSUM MP_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let HM16_HOLOMORPHIC_HALF_CUSP = prove
 (`!f. f holomorphic_on upper_halfplane
       ==> (\z. f(z / (Cx(&2) * z + Cx(&1)))) holomorphic_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. z / (Cx(&2) * z + Cx(&1))`; `f:complex->complex`;
    `upper_halfplane`; `upper_halfplane`] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[G16_LOWER_UNIPOTENT; HOLOMORPHIC_ON_DIV; HOLOMORPHIC_ON_ID;
    HOLOMORPHIC_ON_ADD; HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST]);;

(* ------------------------------------------------------------------------- *)
(* The uniqueness lemma: a function on X_0(16) with at most a simple pole    *)
(* at the cusp 1/2 and no other pole is a + b u.                             *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_16_SIMPLE_POLE = prove
 (`!r. r holomorphic_on upper_halfplane /\
       (!g z. g IN congruence_subgroup_0 16 /\ z IN upper_halfplane
              ==> r(fractional_linear g z) = r z) /\
       (?B. eventually (\z. norm(r z) <= B) at_im_posinfinity) /\
       (?B. eventually (\z. norm(r(--inv z)) <= B) at_im_posinfinity) /\
       (?B. eventually (\z. norm(r(z / (Cx(&4) * z + Cx(&1)))) <= B)
                       at_im_posinfinity) /\
       (?B. eventually (\z. norm(r(z / (Cx(&8) * z + Cx(&1)))) <= B)
                       at_im_posinfinity) /\
       (?B. eventually (\z. norm(r(z / (Cx(&1) - Cx(&4) * z))) <= B)
                       at_im_posinfinity) /\
       (?B. eventually
             (\z. norm(nome (&4) z * r(z / (Cx(&2) * z + Cx(&1)))) <= B)
             at_im_posinfinity)
       ==> ?a b. !z. z IN upper_halfplane
                     ==> r z = a + b * fermat_t(z / Cx(&4))`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `lam = cexp(--(Cx pi * ii / Cx(&4))) / Cx(&2)` THEN
  SUBGOAL_THEN `~(lam = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "lam" THEN
    REWRITE_TAC[COMPLEX_DIV_EQ_0; CEXP_NZ; CX_INJ; REAL_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`&4:real`; `\z. nome (&4) z * r(z / (Cx(&2) * z + Cx(&1)))`; `&0:real`]
   HOLOMORPHIC_PERIODIC_LIMIT) THEN
  REWRITE_TAC[GSYM upper_halfplane; GSYM IN_UPPER_HALFPLANE] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_SIMP_TAC[ETA_AX; HOLOMORPHIC_ON_NOME; HM16_HOLOMORPHIC_HALF_CUSP];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[NOME_ADD_PERIOD] THEN ASM_SMT_TAC[HM16_PERIOD_4]];
    ALL_TAC] THEN
  ABBREV_TAC
   `c0 = qcoefficient (&4)
           (\z. nome (&4) z * r(z / (Cx(&2) * z + Cx(&1)))) 0` THEN
  DISCH_TAC THEN ABBREV_TAC `b:complex = c0 / lam` THEN
  ABBREV_TAC `r1 = \z. r z - b * fermat_t(z / Cx(&4))` THEN
  SUBGOAL_THEN `r1 holomorphic_on upper_halfplane` ASSUME_TAC THENL
   [EXPAND_TAC "r1" THEN ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; HOLOMORPHIC_ON_MUL;
      HOLOMORPHIC_ON_CONST; HM16_HOLOMORPHIC_FERMAT_T_QUARTER];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN congruence_subgroup_0 16 /\ z IN upper_halfplane
          ==> (r1:complex->complex)(fractional_linear g z) = r1 z`
  ASSUME_TAC THENL
   [EXPAND_TAC "r1" THEN ASM_SIMP_TAC[FERMAT_T_QUARTER_GAMMA0_16];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?B. eventually (\z. norm((r1:complex->complex)
                              (z / (Cx(&2) * z + Cx(&1)))) <= B)
                   at_im_posinfinity`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`&4:real`;
      `\z. nome (&4) z * (r1:complex->complex)(z / (Cx(&2) * z + Cx(&1)))`;
      `&0:real`] HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED) THEN
    SIMP_TAC[GSYM upper_halfplane; GSYM IN_UPPER_HALFPLANE; NOME_NZ;
      COMPLEX_FIELD `~(q = Cx(&0)) ==> (q * x) / q = x`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      ASM_SIMP_TAC[ETA_AX; HOLOMORPHIC_ON_NOME; HM16_HOLOMORPHIC_HALF_CUSP];
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      REWRITE_TAC[NOME_ADD_PERIOD] THEN ASM_SMT_TAC[HM16_PERIOD_4];
      EXPAND_TAC "r1" THEN
      REWRITE_TAC[COMPLEX_RING
       `n * (x - b * u):complex = n * x - b * n * u`] THEN
      SUBGOAL_THEN `Cx(&0) = c0 - b * lam` SUBST1_TAC THENL
       [EXPAND_TAC "b" THEN UNDISCH_TAC `~(lam = Cx(&0))` THEN
        CONV_TAC COMPLEX_FIELD;
        ALL_TAC] THEN
      MATCH_MP_TAC LIM_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN EXPAND_TAC "lam" THEN
      REWRITE_TAC[FERMAT_T_QUARTER_CUSPS]];
    ALL_TAC] THEN
  MP_TAC(SPEC `r1:complex->complex` GAMMA0_16_INVARIANT_CONSTANT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "r1" THEN ASM_SIMP_TAC[EVENTUALLY_BOUNDED_SUB;
      EVENTUALLY_BOUNDED_COMPLEX_MUL; EVENTUALLY_BOUNDED_CONST;
      LIM_IMP_EVENTUALLY_BOUNDED; FERMAT_T_QUARTER_CUSPS];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:complex`) THEN
  MAP_EVERY EXISTS_TAC [`a:complex`; `b:complex`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "r1" THEN CONV_TAC COMPLEX_RING);;
