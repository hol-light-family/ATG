(* ========================================================================= *)
(* The harmonic function zeta_hat o F on the upper half-plane, for the curve *)
(* A : y^2 = x^3 + 4 x of conductor 32: its two parts, its continuity and    *)
(* its pole at the cusp at infinity.                                         *)
(*                                                                           *)
(* Let F = eichler_integral tyz_form be the Eichler integral of the newform  *)
(* of level 32, u = tyz_eichler = -F the uniformizing parameter of           *)
(* Congruent/uniformization.ml, Lambda = Z[i] a32_omega the lattice of A     *)
(* with the basis (i a32_omega, a32_omega), w = tyz_period, and              *)
(* zeta_hat(v) = zeta(v) - s2 v - (pi / area) cnj(v) the completed zeta      *)
(* function of Lambda (Modular/weierstrass_zeta_hat.ml). The function        *)
(*                                                                           *)
(*   tyz_zeta_hat z = zeta_hat(F(z))                                         *)
(*                                                                           *)
(* of Congruent/heegnertraces.ml is studied on the upper half-plane.         *)
(*                                                                           *)
(*   A32_LATTICE_AREA: the area of a period parallelogram of Lambda is       *)
(*     |a32_omega|^2 = w^2 / 2.                                              *)
(*   TYZ_ZETA_HAT_EICHLER: for z in the upper half-plane,                    *)
(*       tyz_zeta_hat z = -(zeta(u) - s2 u) + cnj((2 pi / w^2) u),           *)
(*     u = tyz_eichler z. Indeed zeta is odd and u(z) is not a point of      *)
(*     Lambda (X032_UNIFORMIZATION_WP).                                      *)
(*   TYZ_ZETA_HAT_CONTINUOUS, TYZ_ZETA_HAT_CONTINUOUS_FRACTIONAL_LINEAR:     *)
(*     tyz_zeta_hat is continuous on the upper half-plane, and so is its     *)
(*     composition with every element of the modular group.                  *)
(*   TYZ_ZETA_HAT_SPLIT: tyz_zeta_hat = H1 + cnj(H2) on the upper half-plane *)
(*     with holomorphic functions H1 and H2, where the derivative of H2 is   *)
(*     -(4 pi^2 i / w^2) tyz_form: the function is harmonic, and its         *)
(*     antiholomorphic part is a multiple of the conjugate of the Eichler    *)
(*     integral of the cusp form. Here H1 = -(zeta o u - s2 u) and           *)
(*     H2 = (2 pi / w^2) u, with u' = -2 pi i tyz_form.                      *)
(*   TYZ_FORM_SLASH_BOUND: there is K with |(tyz_form |_2 g)(z)| Im z <= K   *)
(*     for all g in the modular group and all z in the upper half-plane,     *)
(*     because |tyz_form(z)| Im z is bounded (NF32_TYZ_FORM_BOUND) and       *)
(*     |(f |_2 g)(z)| Im z = |f(g z)| Im(g z).                               *)
(*   TYZ_ZETA_HAT_TRANSLATION: tyz_zeta_hat(z + n) = tyz_zeta_hat z for all  *)
(*     complex z and integers n: F is a function of the nome.                *)
(*   TYZ_ZETA_HAT_POLE: tyz_zeta_hat z - exp(-2 pi i z) tends to 0 as Im z   *)
(*     tends to infinity. The series of F in the nome q = exp(2 pi i z) is   *)
(*     the sum of the a(n) q^n / n, a(n) the coefficients of tyz_form, so it *)
(*     begins with q + 0 q^2 (a(2) = 0 by TYZ_FORM_QCOEFFICIENT_MOD4), and   *)
(*     zeta_hat(v) - 1 / v tends to 0 at the origin                          *)
(*     (LATTICE_ZETA_HAT_QSERIES_POLE).                                      *)
(*   TYZ_ZETA_HAT_POLE_BOUND: for every b > 0 the difference                 *)
(*     tyz_zeta_hat z - exp(-2 pi i z) is bounded on the half-plane          *)
(*     b <= Im z: it is continuous, has the period 1 and a limit at the cusp *)
(*     (BOUNDED_PERIODIC_HALFPLANE_LIM).                                     *)
(*                                                                           *)
(* Sources: C. Alfes, M. Griffin, K. Ono and L. Rolen, "Weierstrass mock     *)
(* modular forms and elliptic curves" (the function zeta_hat o F, its        *)
(* holomorphic part and its pole at the cusp); J. H. Bruinier and J. Funke,  *)
(* "On two geometric theta lifts" (harmonic functions with a holomorphic     *)
(* and an antiholomorphic part).                                             *)
(* ========================================================================= *)

needs "Congruent/heegnertraces.ml";;
needs "Congruent/uniformization.ml";;
needs "Congruent/newform32.ml";;
needs "Modular/weierstrass_zeta_hat_pole.ml";;
needs "Modular/halfplane_bounds.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The area of the lattice of A.                                             *)
(* ------------------------------------------------------------------------- *)

let A32_LATTICE_AREA = prove
 (`abs(Im(cnj(ii * a32_omega) * a32_omega)) = tyz_period pow 2 / &2`,
  SUBGOAL_THEN
   `cnj(ii * a32_omega) * a32_omega = --ii * Cx(tyz_period pow 2 / &2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[a32_omega; CNJ_MUL; CNJ_II; CNJ_DIV; CNJ_ADD; CNJ_CX;
                CX_DIV; CX_POW] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ASM_SMT_TAC[COMPLEX_MUL_LNEG; IM_NEG; IM_MUL_II; RE_CX; REAL_LE_POW_2]]);;

(* ------------------------------------------------------------------------- *)
(* The function in terms of the uniformizing parameter.                      *)
(* ------------------------------------------------------------------------- *)

let TYZ_ZETA_HAT_EICHLER = prove
 (`!z. z IN upper_halfplane
       ==> tyz_zeta_hat z =
           --(lattice_zeta (ii * a32_omega) a32_omega (tyz_eichler z) -
              lattice_s2 (ii * a32_omega) a32_omega * tyz_eichler z) +
           cnj(Cx(&2 * pi / tyz_period pow 2) * tyz_eichler z)`,
  GEN_TAC THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o MATCH_MP X032_UNIFORMIZATION_WP) THEN
  REWRITE_TAC[tyz_zeta_hat; lattice_zeta_hat; A32_LATTICE_AREA] THEN
  SUBGOAL_THEN `eichler_integral tyz_form z = --(tyz_eichler z)`
  SUBST1_TAC THENL [REWRITE_TAC[tyz_eichler; COMPLEX_NEG_NEG]; ALL_TAC] THEN
  ASM_SIMP_TAC[LATTICE_ZETA_NEG; A32_LATTICE; IN_DELETE; CNJ_MUL; CNJ_NEG;
    CNJ_CX] THEN
  SUBGOAL_THEN `pi / (tyz_period pow 2 / &2) = &2 * pi / tyz_period pow 2`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_INV_INV] THEN REAL_ARITH_TAC;
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* Continuity.                                                               *)
(* ------------------------------------------------------------------------- *)

let TYZ_ZETA_HAT_CONTINUOUS = prove
 (`tyz_zeta_hat continuous_on upper_halfplane`,
  SUBGOAL_THEN
   `tyz_zeta_hat =
    lattice_zeta_hat (ii * a32_omega) a32_omega o (\z. --(tyz_eichler z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; tyz_zeta_hat; tyz_eichler;
                COMPLEX_NEG_NEG];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_ON_NEG; HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
     UNIF32_HOLOMORPHIC_ON_TYZ_EICHLER];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC
     `(:complex) DIFF period_lattice (ii * a32_omega) a32_omega` THEN
    ASM_SIMP_TAC[LATTICE_ZETA_HAT_CONTINUOUS_ON; A32_LATTICE; SUBSET;
      FORALL_IN_IMAGE; IN_DIFF; IN_UNIV; PERIOD_LATTICE_NEG;
      X032_UNIFORMIZATION_WP]]);;

let TYZ_ZETA_HAT_CONTINUOUS_FRACTIONAL_LINEAR = prove
 (`!g. g IN group_carrier modular_group
       ==> (\z. tyz_zeta_hat(fractional_linear g z)) continuous_on
           upper_halfplane`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
               HOLOMORPHIC_ON_FRACTIONAL_LINEAR_MODULAR] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
  ASM_SIMP_TAC[TYZ_ZETA_HAT_CONTINUOUS; SUBSET; FORALL_IN_IMAGE;
    FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The holomorphic and the antiholomorphic part.                             *)
(* ------------------------------------------------------------------------- *)

let TYZ_ZETA_HAT_SPLIT = prove
 (`?H1 H2. H1 holomorphic_on upper_halfplane /\
           H2 holomorphic_on upper_halfplane /\
           (!z. z IN upper_halfplane
                ==> (H2 has_complex_derivative
                     --(Cx(&4) * Cx pi pow 2 * ii / Cx(tyz_period pow 2)) *
                     tyz_form z) (at z)) /\
           (!z. z IN upper_halfplane
                ==> tyz_zeta_hat z = H1 z + cnj(H2 z))`,
  EXISTS_TAC
   `\z. --(lattice_zeta (ii * a32_omega) a32_omega (tyz_eichler z) -
           lattice_s2 (ii * a32_omega) a32_omega * tyz_eichler z)` THEN
  EXISTS_TAC `\z. Cx(&2 * pi / tyz_period pow 2) * tyz_eichler z` THEN
  REWRITE_TAC[TYZ_ZETA_HAT_EICHLER] THEN
  MATCH_MP_TAC(TAUT `p /\ (r ==> q) /\ r ==> p /\ q /\ r`) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
      ASM_SMT_TAC[HOLOMORPHIC_ON_COMPOSE_GEN; HOLOMORPHIC_ON_LATTICE_ZETA;
        A32_LATTICE; UNIF32_HOLOMORPHIC_ON_TYZ_EICHLER;
          X032_UNIFORMIZATION_WP];
      ASM_SMT_TAC[HOLOMORPHIC_ON_MUL; HOLOMORPHIC_ON_CONST;
        UNIF32_HOLOMORPHIC_ON_TYZ_EICHLER]];
    SIMP_TAC[HOLOMORPHIC_ON_OPEN; OPEN_UPPER_HALFPLANE] THEN MESON_TAC[];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `Cx(&2 * pi / tyz_period pow 2)` o
      MATCH_MP HAS_COMPLEX_DERIVATIVE_LMUL_AT o
      MATCH_MP TYZ_EICHLER_DERIVATIVE) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[CX_MUL; CX_DIV; CX_POW; complex_div] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The cusp form along the modular group.                                    *)
(* ------------------------------------------------------------------------- *)

let TYZ_FORM_SLASH_BOUND = prove
 (`?K. &0 < K /\
       !g z. g IN group_carrier modular_group /\ z IN upper_halfplane
             ==> norm(modular_slash (&2) g tyz_form z) * Im z <= K`,
  X_CHOOSE_TAC `K:real` NF32_TYZ_FORM_BOUND THEN
  EXISTS_TAC `abs K + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear g z`) THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
    IM_FRACTIONAL_LINEAR_MODULAR; modular_slash; COMPLEX_ZPOW_NUM;
    COMPLEX_NORM_DIV; COMPLEX_NORM_POW] THEN
  ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The translations by integers.                                             *)
(* ------------------------------------------------------------------------- *)

let TYZ_ZETA_HAT_TRANSLATION = prove
 (`!z n. tyz_zeta_hat(z + Cx(real_of_int n)) = tyz_zeta_hat z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tyz_zeta_hat; eichler_integral] THEN
  MP_TAC(SPECL [`&1`; `z:complex`; `real_of_int n`]
    NOME_ADD_INTEGER_PERIOD) THEN
  REWRITE_TAC[INTEGER_REAL_OF_INT; REAL_MUL_RID] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The pole at the cusp at infinity: the series of the Eichler integral in   *)
(* the nome is q + 0 q^2 + ...                                               *)
(* ------------------------------------------------------------------------- *)

let ZS32_EICHLER_QSERIES = prove
 (`?e:num->complex.
        e 0 = Cx(&0) /\ e 1 = Cx(&1) /\ e 2 = Cx(&0) /\
        !z:complex.
            &0 < Im z
            ==> ((\n. e n * nome (&1) z pow n) sums
                 eichler_integral tyz_form z) (from 0)`,
  X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC TYZ_FORM_QSERIES THEN
  EXISTS_TAC `\n. if n = 0 then Cx(&0) else Cx((a:num->real) n) / Cx(&n)` THEN
  REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[COMPLEX_DIV_1] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`&1`; `tyz_form`; `\n:num. Cx(a n)`; `&0`]
      QCOEFFICIENT_UNIQUE) THEN
    ASM_SMT_TAC[TYZ_FORM_QCOEFFICIENT_MOD4; CONG; complex_div;
      COMPLEX_MUL_LZERO];
    MATCH_MP_TAC EICHLER_INTEGRAL_QSERIES THEN
    ASM_REWRITE_TAC[]]);;

let ZS32_INV_NOME = prove
 (`!z. inv(nome (&1) z) = cexp(--(Cx(&2) * Cx pi * ii * z))`,
  REWRITE_TAC[nome; COMPLEX_DIV_1; CEXP_NEG]);;

let TYZ_ZETA_HAT_POLE = prove
 (`((\z. tyz_zeta_hat z - cexp(--(Cx(&2) * Cx pi * ii * z))) --> Cx(&0))
   at_im_posinfinity`,
  X_CHOOSE_THEN `e:num->complex` STRIP_ASSUME_TAC ZS32_EICHLER_QSERIES THEN
  MP_TAC(ISPECL
   [`ii * a32_omega`; `a32_omega`; `&1`; `eichler_integral tyz_form`;
    `e:num->complex`; `&0`] LATTICE_ZETA_HAT_QSERIES_POLE) THEN
  ASM_REWRITE_TAC[A32_LATTICE; REAL_LT_01; ZS32_INV_NOME;
                  GSYM tyz_zeta_hat]);;

let TYZ_ZETA_HAT_POLE_BOUND = prove
 (`!b. &0 < b
       ==> ?C. &0 < C /\
               !z. b <= Im z
                   ==> norm(tyz_zeta_hat z -
                            cexp(--(Cx(&2) * Cx pi * ii * z))) <= C`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC BOUNDED_PERIODIC_HALFPLANE_LIM THEN MAP_EVERY EXISTS_TAC [`&1`;
    `Cx(&0)`] THEN ASM_REWRITE_TAC[REAL_LT_01; TYZ_ZETA_HAT_POLE;
      GSYM ZS32_INV_NOME] THEN
  ASM_SMT_TAC[CONTINUOUS_ON_SUB; TYZ_ZETA_HAT_CONTINUOUS;
    CONTINUOUS_ON_COMPLEX_INV; CONTINUOUS_ON_NOME; NOME_NZ; NOME_ADD_PERIOD;
    int_of_num_th; TYZ_ZETA_HAT_TRANSLATION]);;
