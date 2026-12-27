(* ========================================================================= *)
(* The uniformization of the curve A: y^2 = x^3 + 4 x by the modular curve   *)
(* X_0(32): the modular parametrization of A is the Weierstrass              *)
(* parametrization of A composed with an Eichler integral.                   *)
(*                                                                           *)
(* tyz_period is the positive real number w for which the lattice Z[i] w     *)
(* has the invariants g2 = 4 and g3 = 0 (TYZ_PERIOD): the lattice of periods *)
(* of dx / (2 y) on y^2 = x^3 - x, w = 2.62205... Such a number exists       *)
(* because g2 of the lattice Z[i] w is (4 / 3) (pi / w)^4 E_4(i), and E_4(i) *)
(* is a real number that is at least 1, by its series in the nome            *)
(* exp(-2 pi); g3 vanishes for every lattice Z[i] w, as E_6(i) = 0.          *)
(*                                                                           *)
(* a32_omega = w (1 + i) / 2. The lattice Lambda = Z[i] a32_omega, with the  *)
(* basis (i a32_omega, a32_omega), has g2 = -16 and g3 = 0, so the curve     *)
(* y^2 = x^3 - (g2 / 4) x - g3 / 4 that the functions wp and wp' / 2 of      *)
(* Lambda parametrize is A (A32_LATTICE; lattice_curve of                    *)
(* Elliptic/ecweierstrass.ml, curve_a32 of Congruent/modparam.ml).           *)
(*                                                                           *)
(* tyz_eichler z = - sum_{n >= 1} a(n) q^n / n, q = exp(2 pi i z), where     *)
(* the a(n) are the coefficients of the newform F = eta(4 z)^2 eta(8 z)^2    *)
(* of level 32 (tyz_form of Congruent/newform32.ml): the primitive of        *)
(* - 2 pi i F on the upper half plane that tends to 0 at the cusp at         *)
(* infinity (TYZ_EICHLER_DERIVATIVE, TYZ_EICHLER_LIM).                       *)
(*                                                                           *)
(* The modular parametrization x032_point of A is given in the theta         *)
(* coordinates s = fermat_s z and t = fermat_t z, s^4 + t^4 = 1              *)
(* (FERMAT_THETA_QUARTIC of Modular/fermat_theta.ml), by                     *)
(* x = 2 s^2 / (1 - t^2) and y = 4 s / (1 - t^2). The main theorem:          *)
(*                                                                           *)
(*   X032_UNIFORMIZATION                                                     *)
(*   |- !z. z IN upper_halfplane                                             *)
(*          ==> x032_point z =                                               *)
(*              lattice_curve_point (ii * a32_omega) a32_omega               *)
(*                                  (tyz_eichler z)                          *)
(*                                                                           *)
(* that is, x = wp(u) and y = wp'(u) / 2 for u = tyz_eichler z, and u is not *)
(* in Lambda (X032_UNIFORMIZATION_WP). Proof: the pull-back of the invariant *)
(* differential dx / (2 y) of A is - 2 pi i F dz = du (X032_DIFFERENTIAL of  *)
(* Congruent/newform32.ml), so by the lifting theorem                        *)
(* LATTICE_WP_LIFT_NORMALIZED of Modular/weierstrass_lift.ml the functions   *)
(* x and 2 y are wp and wp' of u + c for a constant c, and c is a period     *)
(* because at the cusp at infinity u tends to 0 and x has a pole (s tends to *)
(* 0 and t to 1 there: FERMAT_THETA_LIM).                                    *)
(*                                                                           *)
(* Consequences. For g in Gamma_0(32) the difference u(g z) - u(z) is an     *)
(* element of Lambda that does not depend on z (TYZ_EICHLER_PERIODS): the    *)
(* points of z and g z are equal (FERMAT_THETA_INVARIANT_32 of               *)
(* Modular/fermat_level.ml), and a continuous function on the upper half     *)
(* plane with values in a lattice is constant. The translation by            *)
(* 1 / 4 is the complex multiplication by i: u(z + 1 / 4) = i u(z)           *)
(* (TYZ_EICHLER_QUARTER), since a(n) = 0 unless n = 1 (mod 4). The a(n) are  *)
(* real, so u(- conj z) = conj(u(z)) (TYZ_EICHLER_CNJ).                      *)
(*                                                                           *)
(* Sources: A. W. Knapp, "Elliptic Curves" (the Weierstrass functions of a   *)
(* lattice; Eichler-Shimura theory); N. Koblitz, "Introduction to Elliptic   *)
(* Curves and Modular Forms" (the lattices of the curves y^2 = x^3 - n^2 x); *)
(* J. E. Cremona, "Algorithms for Modular Elliptic Curves" (the modular      *)
(* parametrization as an integral of the newform, its periods).              *)
(* ========================================================================= *)

needs "Modular/weierstrass_modular.ml";;
needs "Modular/weierstrass_lift.ml";;
needs "Modular/eichler_integral.ml";;
needs "Elliptic/ecweierstrass.ml";;
needs "Congruent/newform32.ml";;
needs "Congruent/modparam.ml";;
needs "Modular/fermat_theta.ml";;
needs "Modular/fermat_level.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The value of E_4 at i is a real number, at least 1: all terms of its      *)
(* series in the nome exp(-2 pi) are nonnegative.                            *)
(* ------------------------------------------------------------------------- *)

let UNIF32_NOME_II = prove
 (`nome (&1) ii = Cx(exp(--(&2 * pi)))`,
  REWRITE_TAC[nome; CX_EXP; CX_NEG; CX_MUL] THEN AP_TERM_TAC THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let UNIF32_EISENSTEIN_E_4_II = prove
 (`?r. &1 <= r /\ eisenstein_e 4 ii = Cx r`,
  MP_TAC(SPECL [`4`; `ii`] EISENSTEIN_E_QSERIES) THEN
  REWRITE_TAC[IM_II; REAL_LT_01; BERNOULLI_CONV `bernoulli 4 (&0)`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[UNIF32_NOME_II; GSYM CX_POW; GSYM CX_NEG; GSYM CX_MUL;
              REAL_NEG_NEG] THEN
  ONCE_REWRITE_TAC[MESON[]
   `(if p then Cx a else Cx b) = Cx(if p then a else b)`] THEN
  REWRITE_TAC[GSYM CX_MUL] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] REAL_SERIES)) THEN
  REWRITE_TAC[REAL_CX] THEN GEN_REWRITE_TAC LAND_CONV [REAL] THEN
  ABBREV_TAC `r = Re(eisenstein_e 4 ii)` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  EXISTS_TAC `r:real` THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I
   [GSYM(REWRITE_RULE[o_DEF] REAL_SUMS_COMPLEX)]) THEN
  DISCH_THEN(MP_TAC o SPEC `1` o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    REAL_SUMS_OFFSET)) THEN
  ASM_SMT_TAC[SUM_SING_NUMSEG; REAL_SERIES_POS; REAL_LE_MUL; REAL_POW_LE;
    REAL_EXP_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The square lattices Z[i] w: g3 = 0 and g2 = (4 / 3) (pi / w)^4 E_4(i).    *)
(* ------------------------------------------------------------------------- *)

let UNIF32_LATTICE_BASIS_II = prove
 (`!w. ~(w = Cx(&0)) ==> lattice_basis (ii * w) w`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[lattice_basis] THEN
  SUBGOAL_THEN `w / (ii * w) = --ii` SUBST1_TAC THENL
   [MP_TAC COMPLEX_POW_II_2 THEN POP_ASSUM MP_TAC THEN
    MP_TAC II_NZ THEN CONV_TAC COMPLEX_FIELD;
    ASM_REWRITE_TAC[COMPLEX_ENTIRE; II_NZ; IM_NEG; IM_II] THEN
    REAL_ARITH_TAC]);;

let UNIF32_LATTICE_G2_II = prove
 (`!w. ~(w = Cx(&0))
       ==> lattice_g2 (ii * w) w =
           Cx(&4 / &3) * (Cx pi / w) pow 4 * eisenstein_e 4 ii`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ii * w`; `w:complex`] LATTICE_G2_EISENSTEIN_E) THEN
  ASM_SIMP_TAC[UNIF32_LATTICE_BASIS_II] THEN
  SUBGOAL_THEN `(ii * w) / w = ii` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[IM_II; REAL_LT_01]]);;

let UNIF32_LATTICE_G3_II = prove
 (`!w. ~(w = Cx(&0)) ==> lattice_g3 (ii * w) w = Cx(&0)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ii * w`; `w:complex`] LATTICE_G3_EISENSTEIN_E) THEN
  ASM_SIMP_TAC[UNIF32_LATTICE_BASIS_II] THEN
  SUBGOAL_THEN `(ii * w) / w = ii` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[IM_II; REAL_LT_01; EISENSTEIN_E_6_II; COMPLEX_MUL_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* The period of y^2 = x^3 - x: the positive real number w for which the     *)
(* lattice Z[i] w has g2 = 4 (and g3 = 0).                                   *)
(* ------------------------------------------------------------------------- *)

let tyz_period = new_definition
 `tyz_period = @w. &0 < w /\ lattice_g2 (ii * Cx w) (Cx w) = Cx(&4)`;;

let TYZ_PERIOD = prove
 (`&0 < tyz_period /\
   lattice_g2 (ii * Cx tyz_period) (Cx tyz_period) = Cx(&4) /\
   lattice_g3 (ii * Cx tyz_period) (Cx tyz_period) = Cx(&0)`,
  MATCH_MP_TAC(TAUT `(p ==> r) /\ p /\ q ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[UNIF32_LATTICE_G3_II; CX_INJ];
    ALL_TAC] THEN
  REWRITE_TAC[tyz_period] THEN CONV_TAC SELECT_CONV THEN
  X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC UNIF32_EISENSTEIN_E_4_II THEN
  EXISTS_TAC `pi * sqrt(sqrt(r / &3))` THEN
  SUBGOAL_THEN `&0 < sqrt(sqrt(r / &3))` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC SQRT_POS_LT) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; PI_POS] THEN
  SUBGOAL_THEN `sqrt(sqrt(r / &3)) pow 4 = r / &3` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_POW; SQRT_POW_2; SQRT_POS_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `Cx(pi * sqrt(sqrt(r / &3)))` UNIF32_LATTICE_G2_II) THEN
  ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ; REAL_LT_MUL; PI_POS] THEN
  DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[GSYM CX_DIV; GSYM CX_POW; GSYM CX_MUL; CX_INJ] THEN
  MP_TAC PI_POS THEN
  UNDISCH_TAC `sqrt(sqrt(r / &3)) pow 4 = r / &3` THEN
  UNDISCH_TAC `&0 < sqrt(sqrt(r / &3))` THEN
  UNDISCH_TAC `&1 <= r` THEN
  SPEC_TAC(`sqrt(sqrt(r / &3))`,`s:real`) THEN
  CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The lattice of A: y^2 = x^3 + 4 x is Z[i] a32_omega, where a32_omega is   *)
(* (1 + i) / 2 times the period: g2 = -16 and g3 = 0.                        *)
(* ------------------------------------------------------------------------- *)

let a32_omega = new_definition
 `a32_omega = Cx tyz_period * (Cx(&1) + ii) / Cx(&2)`;;

let UNIF32_A32_OMEGA_NZ = prove
 (`~(a32_omega = Cx(&0))`,
  REWRITE_TAC[a32_omega; COMPLEX_ENTIRE; CX_INJ] THEN
  MP_TAC(CONJUNCT1 TYZ_PERIOD) THEN
  SIMP_TAC[REAL_LT_IMP_NZ] THEN DISCH_TAC THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let A32_LATTICE = prove
 (`lattice_basis (ii * a32_omega) a32_omega /\
   lattice_g2 (ii * a32_omega) a32_omega = --Cx(&16) /\
   lattice_g3 (ii * a32_omega) a32_omega = Cx(&0) /\
   lattice_curve (ii * a32_omega) a32_omega = curve_a32`,
  MATCH_MP_TAC(TAUT `p /\ q /\ r /\ (q /\ r ==> s) ==> p /\ q /\ r /\ s`) THEN
  SIMP_TAC[UNIF32_LATTICE_BASIS_II; UNIF32_LATTICE_G3_II;
           UNIF32_A32_OMEGA_NZ] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    ASM_SIMP_TAC[lattice_curve; curve_a32; PAIR_EQ; UNIF32_LATTICE_G3_II;
                 UNIF32_A32_OMEGA_NZ] THEN
    CONV_TAC COMPLEX_FIELD] THEN
  SIMP_TAC[UNIF32_LATTICE_G2_II; UNIF32_A32_OMEGA_NZ] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2 TYZ_PERIOD)) THEN
  MP_TAC(CONJUNCT1 TYZ_PERIOD) THEN
  SIMP_TAC[UNIF32_LATTICE_G2_II; CX_INJ; REAL_LT_IMP_NZ] THEN
  DISCH_TAC THEN REWRITE_TAC[a32_omega] THEN
  SUBGOAL_THEN `~(Cx tyz_period = Cx(&0))` MP_TAC THENL
   [ASM_SIMP_TAC[CX_INJ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The uniformizing parameter: minus the Eichler integral of the newform     *)
(* F = eta(4 z)^2 eta(8 z)^2, that is, u(z) = - sum_{n >= 1} a(n) q^n / n.   *)
(* It is the primitive of - 2 pi i F that vanishes at the cusp at infinity.  *)
(* ------------------------------------------------------------------------- *)

let tyz_eichler = new_definition
 `tyz_eichler (z:complex) = --(eichler_integral tyz_form z)`;;

let UNIF32_TYZ_EICHLER_ETA = prove
 (`tyz_eichler = \z. --(eichler_integral tyz_form z)`,
  REWRITE_TAC[FUN_EQ_THM; tyz_eichler]);;

let TYZ_EICHLER_DERIVATIVE = prove
 (`!z:complex.
        z IN upper_halfplane
        ==> (tyz_eichler has_complex_derivative
             --(Cx(&2) * Cx pi * ii) * tyz_form z) (at z)`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TYZ_FORM_QSERIES THEN
  MP_TAC(ISPECL [`tyz_form`; `\n:num. Cx(a n)`; `&0`]
    HAS_COMPLEX_DERIVATIVE_EICHLER_INTEGRAL) THEN
  ASM_REWRITE_TAC[upper_halfplane; IN_ELIM_THM; COMPLEX_SUB_RZERO] THEN
  ASM_SMT_TAC[UNIF32_TYZ_EICHLER_ETA; HAS_COMPLEX_DERIVATIVE_NEG;
    COMPLEX_MUL_LNEG; COMPLEX_MUL_ASSOC]);;

let UNIF32_HOLOMORPHIC_ON_TYZ_EICHLER = prove
 (`tyz_eichler holomorphic_on upper_halfplane`,
  SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
  MESON_TAC[TYZ_EICHLER_DERIVATIVE]);;

let TYZ_EICHLER_LIM = prove
 (`(tyz_eichler --> Cx(&0)) at_im_posinfinity`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TYZ_FORM_QSERIES THEN
  MP_TAC(ISPECL [`tyz_form`; `\n:num. Cx(a n)`; `&0`]
    LIM_EICHLER_INTEGRAL) THEN
  ASM_SMT_TAC[LIM_NEG; UNIF32_TYZ_EICHLER_ETA; COMPLEX_NEG_0]);;

(* ------------------------------------------------------------------------- *)
(* Its series in the nome has real coefficients, which vanish unless the     *)
(* index is 1 modulo 4.                                                      *)
(* ------------------------------------------------------------------------- *)

let UNIF32_TYZ_EICHLER_QSERIES = prove
 (`?b:num->real.
        (!n. ~((n == 1) (mod 4)) ==> b n = &0) /\
        !z. &0 < Im z
            ==> ((\n. Cx(b n) * nome (&1) z pow n) sums tyz_eichler z)
                (from 0)`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TYZ_FORM_QSERIES THEN
  EXISTS_TAC `\n. if n = 0 then &0 else --(a n / &n)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`&1`; `tyz_form`; `\n:num. Cx(a n)`; `&0`]
      QCOEFFICIENT_UNIQUE) THEN
    ASM_SMT_TAC[TYZ_FORM_QCOEFFICIENT_MOD4; CX_INJ];
    MP_TAC(ISPECL [`tyz_form`; `\n:num. Cx(a n)`; `&0`]
      EICHLER_INTEGRAL_QSERIES) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SERIES_NEG) THEN
    ASM_SMT_TAC[tyz_eichler; FUN_EQ_THM; CX_NEG; CX_DIV;
      COMPLEX_MUL_LNEG]]);;

(* ------------------------------------------------------------------------- *)
(* The point (x,y) = (2 s^2 / (1 - t^2), 4 s / (1 - t^2)) of a point (s,t)   *)
(* of the Fermat quartic s^4 + t^4 = 1 with s nonzero lies on A, y is not    *)
(* zero, and 1 / x = s^2 / (2 (1 + t^2)).                                    *)
(* ------------------------------------------------------------------------- *)

let UNIF32_FERMAT_CURVE = prove
 (`!s t. s pow 4 + t pow 4 = Cx(&1) /\ ~(s = Cx(&0))
         ==> (Cx(&4) * s / (Cx(&1) - t pow 2)) pow 2 =
             (Cx(&2) * s pow 2 / (Cx(&1) - t pow 2)) pow 3 +
             Cx(&4) * (Cx(&2) * s pow 2 / (Cx(&1) - t pow 2)) /\
             ~(Cx(&4) * s / (Cx(&1) - t pow 2) = Cx(&0)) /\
             ~(s pow 2 / (Cx(&2) * (Cx(&1) + t pow 2)) = Cx(&0)) /\
             Cx(&2) * s pow 2 / (Cx(&1) - t pow 2) =
             inv(s pow 2 / (Cx(&2) * (Cx(&1) + t pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(&1) - t pow 2 = Cx(&0)) /\
                ~(Cx(&1) + t pow 2 = Cx(&0))`
  MP_TAC THENL
   [REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The first coordinate of the modular parametrization has a pole at the     *)
(* cusp at infinity: there s tends to 0 and t to 1.                          *)
(* ------------------------------------------------------------------------- *)

let UNIF32_X_POLE = prove
 (`!B. eventually
        (\z. B <= norm(Cx(&2) * fermat_s z pow 2 /
                       (Cx(&1) - fermat_t z pow 2)))
        at_im_posinfinity`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `((\z. fermat_s z pow 2 / (Cx(&2) * (Cx(&1) + fermat_t z pow 2)))
     --> Cx(&0)) at_im_posinfinity`
  MP_TAC THENL
   [SUBGOAL_THEN
     `Cx(&0) = Cx(&0) pow 2 / (Cx(&2) * (Cx(&1) + Cx(&1) pow 2))`
    SUBST1_TAC THENL [CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC LIM_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LIM_COMPLEX_POW THEN REWRITE_TAC[FERMAT_THETA_LIM];
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_ADD THEN
      ASM_SMT_TAC[LIM_CONST; LIM_COMPLEX_POW; FERMAT_THETA_LIM];
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[tendsto] THEN DISCH_THEN(MP_TAC o SPEC `inv(abs B + &1)`) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; dist; COMPLEX_SUB_RZERO;
    FERMAT_THETA_QUARTIC; UNIF32_FERMAT_CURVE; COMPLEX_NORM_INV; REAL_INV_INV;
    REAL_LE_INV2; COMPLEX_NORM_NZ; REAL_LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The uniformization. With x = 2 s^2 / (1 - t^2), y = 4 s / (1 - t^2) and   *)
(* u = tyz_eichler, the functions X = x and Y = 2 y on the upper half plane  *)
(* satisfy Y^2 = 4 X^3 + 16 X = 4 X^3 - g2 X - g3 and X' = Y u', Y has no    *)
(* zero, and at the cusp at infinity u tends to 0 and X to infinity: so      *)
(* X = wp(u) and Y = wp'(u) for the lattice of A.                            *)
(* ------------------------------------------------------------------------- *)

let X032_UNIFORMIZATION_WP = prove
 (`!z:complex.
        z IN upper_halfplane
        ==> ~(tyz_eichler z IN period_lattice (ii * a32_omega) a32_omega) /\
            Cx(&2) * fermat_s z pow 2 / (Cx(&1) - fermat_t z pow 2) =
            lattice_wp (ii * a32_omega) a32_omega (tyz_eichler z) /\
            Cx(&4) * fermat_s z / (Cx(&1) - fermat_t z pow 2) =
            lattice_wp_deriv (ii * a32_omega) a32_omega (tyz_eichler z) /
            Cx(&2)`,
  MP_TAC(ISPECL
   [`ii * a32_omega`; `a32_omega`; `upper_halfplane`;
    `\z. Cx(&2) * fermat_s z pow 2 / (Cx(&1) - fermat_t z pow 2)`;
    `\z. Cx(&2) * Cx(&4) * fermat_s z / (Cx(&1) - fermat_t z pow 2)`;
    `tyz_eichler`; `at_im_posinfinity`] LATTICE_WP_LIFT_NORMALIZED) THEN
  REWRITE_TAC[A32_LATTICE; OPEN_UPPER_HALFPLANE; CONNECTED_UPPER_HALFPLANE;
              TRIVIAL_LIMIT_AT_IM_POSINFINITY;
              EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE;
              UNIF32_HOLOMORPHIC_ON_TYZ_EICHLER;
              TYZ_EICHLER_LIM; UNIF32_X_POLE] THEN
  ANTS_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC COMPLEX_FIELD] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> ((\z. Cx(&2) * fermat_s z pow 2 / (Cx(&1) - fermat_t z pow 2))
             has_complex_derivative
             (Cx(&2) * Cx(&4) * fermat_s z / (Cx(&1) - fermat_t z pow 2)) *
             --(Cx(&2) * Cx pi * ii) * tyz_form z) (at z) /\
            ((\z. Cx(&2) * Cx(&4) * fermat_s z / (Cx(&1) - fermat_t z pow 2))
             has_complex_derivative
             Cx(&2) *
             --(Cx(&2) * Cx pi * ii) * tyz_form z *
             (Cx(&3) *
              (Cx(&2) * fermat_s z pow 2 / (Cx(&1) - fermat_t z pow 2))
              pow 2 +
              Cx(&4))) (at z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP X032_DIFFERENTIAL) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> MP_TAC th THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC COMPLEX_RING);
      ASM_SIMP_TAC[HAS_COMPLEX_DERIVATIVE_LMUL_AT]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
    ASM_MESON_TAC[];
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `z:complex` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP FERMAT_THETA_QUARTIC) THEN
    MP_TAC(SPECL [`fermat_s z`; `fermat_t z`] UNIF32_FERMAT_CURVE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    X_GEN_TAC `z:complex` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP FERMAT_THETA_QUARTIC) THEN
    MP_TAC(SPECL [`fermat_s z`; `fermat_t z`] UNIF32_FERMAT_CURVE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING;
    ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_DERIVATIVE; TYZ_EICHLER_DERIVATIVE]]);;

let X032_UNIFORMIZATION = prove
 (`!z:complex.
        z IN upper_halfplane
        ==> x032_point z =
            lattice_curve_point (ii * a32_omega) a32_omega (tyz_eichler z)`,
  ASM_SMT_TAC[X032_UNIFORMIZATION_WP; x032_point; lattice_curve_point]);;

(* ------------------------------------------------------------------------- *)
(* The periods. For g in Gamma_0(32) the points of z and g z are equal, so   *)
(* u(g z) - u(z) is in the lattice; it is continuous in z with values in a   *)
(* discrete set, hence constant (a continuous function on a connected set    *)
(* with values in a lattice is constant).                                    *)
(* ------------------------------------------------------------------------- *)

let UNIF32_LATTICE_VALUED_CONSTANT = prove
 (`!(w1:complex) (w2:complex) (f:real^N->complex) (s:real^N->bool).
        lattice_basis w1 w2 /\ connected s /\ f continuous_on s /\
        (!x. x IN s ==> f x IN period_lattice w1 w2)
        ==> ?l. !x. x IN s ==> f x = l`,
  ASM_SMT_TAC[CONTINUOUS_DISCRETE_RANGE_CONSTANT; PERIOD_LATTICE_DISCRETE;
    PERIOD_LATTICE_SUB; COMPLEX_SUB_0]);;

let TYZ_EICHLER_PERIODS = prove
 (`!g:int^2^2.
        g IN congruence_subgroup_0 32
        ==> ?l:complex.
                l IN period_lattice (ii * a32_omega) a32_omega /\
                !z. z IN upper_halfplane
                    ==> tyz_eichler(fractional_linear g z) =
                        tyz_eichler z + l`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(g:int^2^2) IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_CONGRUENCE_SUBGROUP_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> fractional_linear (g:int^2^2) z IN upper_halfplane`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE; IN_MODULAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> tyz_eichler(fractional_linear (g:int^2^2) z) - tyz_eichler z IN
            period_lattice (ii * a32_omega) a32_omega`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[LATTICE_CURVE_POINT_EQ; A32_LATTICE; X032_UNIFORMIZATION;
     x032_point; FERMAT_THETA_INVARIANT_32];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ii * a32_omega`; `a32_omega`;
    `\z. tyz_eichler(fractional_linear (g:int^2^2) z) - tyz_eichler z`;
    `upper_halfplane`] UNIF32_LATTICE_VALUED_CONSTANT) THEN
  ASM_REWRITE_TAC[A32_LATTICE; CONNECTED_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    ASM_SMT_TAC[UNIF32_HOLOMORPHIC_ON_TYZ_EICHLER; o_DEF;
      HOLOMORPHIC_ON_COMPOSE_GEN; HOLOMORPHIC_ON_FRACTIONAL_LINEAR_MODULAR];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `l:complex`) THEN EXISTS_TAC `l:complex` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `ii`) THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[upper_halfplane; IN_ELIM_THM; IM_II; REAL_LT_01];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Complex multiplication and complex conjugation: the nome of z + 1 / 4 is  *)
(* i times the nome of z, and i^n = i for n = 1 (mod 4); the coefficients    *)
(* are real.                                                                 *)
(* ------------------------------------------------------------------------- *)

let UNIF32_NOME_QUARTER = prove
 (`nome (&1) (Cx(&1 / &4)) = ii`,
  REWRITE_TAC[nome; COMPLEX_DIV_1] THEN
  SUBGOAL_THEN `Cx(&2) * Cx pi * ii * Cx(&1 / &4) = ii * Cx(pi / &2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[CEXP_EULER; GSYM CX_SIN; GSYM CX_COS; SIN_PI2; COS_PI2] THEN
    CONV_TAC COMPLEX_RING]);;

let UNIF32_II_POW = prove
 (`!n. (n == 1) (mod 4) ==> ii pow n = ii`,
  GEN_TAC THEN REWRITE_TAC[CONG] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `n = 4 * n DIV 4 + 1` SUBST1_TAC THENL
   [MP_TAC(SPECL [`n:num`; `4`] DIVISION) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_POW_ADD; GSYM COMPLEX_POW_POW; COMPLEX_POW_1] THEN
  SUBGOAL_THEN `ii pow 4 = Cx(&1)` SUBST1_TAC THENL
   [MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[COMPLEX_POW_ONE; COMPLEX_MUL_LID]]);;

let TYZ_EICHLER_QUARTER = prove
 (`!z:complex.
        z IN upper_halfplane
        ==> tyz_eichler(z + Cx(&1 / &4)) = ii * tyz_eichler z`,
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC UNIF32_TYZ_EICHLER_QSERIES THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  EXISTS_TAC `\n. Cx(b n) * nome (&1) (z + Cx(&1 / &4)) pow n` THEN
  EXISTS_TAC `from 0` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[IM_ADD; IM_CX; REAL_ADD_RID];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ii` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
  REWRITE_TAC[NOME_ADD; UNIF32_NOME_QUARTER; COMPLEX_POW_MUL] THEN
  ASM_CASES_TAC `(n == 1) (mod 4)` THEN
  ASM_SIMP_TAC[UNIF32_II_POW; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO] THEN
  CONV_TAC COMPLEX_RING);;

let TYZ_EICHLER_CNJ = prove
 (`!z:complex.
        z IN upper_halfplane
        ==> tyz_eichler(--cnj z) = cnj(tyz_eichler z)`,
  REWRITE_TAC[upper_halfplane; IN_ELIM_THM] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC UNIF32_TYZ_EICHLER_QSERIES THEN
  MP_TAC(ISPECL [`&1`; `tyz_eichler`; `\n:num. Cx(b n)`; `&0`]
    QSERIES_CNJ) THEN
  ASM_REWRITE_TAC[CNJ_CX] THEN ASM_SMT_TAC[CNJ_CNJ; SERIES_UNIQUE]);;
