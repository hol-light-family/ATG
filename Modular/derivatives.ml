(* ========================================================================= *)
(* Derivatives of modular forms: the Serre derivative and Ramanujan's        *)
(* differential equations for E_4 and E_6.                                   *)
(*                                                                           *)
(* Write D f = f' / (2 pi i), the derivative q d/dq with respect to the nome *)
(* q = exp(2 pi i z); in HOL it is written out as                            *)
(* complex_derivative f z / (Cx(&2) * Cx pi * ii). No constant is defined.   *)
(*                                                                           *)
(* The derivative and the slash operator |_k = modular_slash k:              *)
(*   HAS_COMPLEX_DERIVATIVE_MODULAR_SLASH, COMPLEX_DERIVATIVE_MODULAR_SLASH: *)
(*   for a matrix g with the lower row (c,d) and positive determinant,       *)
(*   (f |_k g)' = det(g) (f' |_(k+2) g) - (k c / (c z + d)) (f |_k g);       *)
(*   COMPLEX_DERIVATIVE_MODULAR_FORMS_FRACTIONAL_LINEAR: for a form f of     *)
(*   weight k, f'(g z) = (c z + d)^(k+2) f'(z) + k c (c z + d)^(k+1) f(z);   *)
(*   LIM_COMPLEX_DERIVATIVE_MODULAR_SLASH: the derivative of f |_k g tends   *)
(*   to 0 at +i oo for every g in the modular group;                         *)
(*   EISENSTEIN_E_2_FRACTIONAL_LINEAR: for g in the modular group,           *)
(*   E_2(g z) = (c z + d)^2 E_2(z) - 6 i c (c z + d) / pi.                   *)
(*                                                                           *)
(* The Serre derivative D f - (k / 12) E_2 f of weight k, for any set G of   *)
(* matrices of the modular group:                                            *)
(*   MODULAR_SLASH_SERRE_DERIVATIVE: the slash of weight k + 2 of the Serre  *)
(*   derivative of f is the Serre derivative of f |_k g;                     *)
(*   SERRE_DERIVATIVE_MODULAR_FORMS: it maps modular_forms k G into          *)
(*   modular_forms (k + &2) G;                                               *)
(*   SERRE_DERIVATIVE_QSERIES, QCOEFFICIENT_SERRE_DERIVATIVE: its expansion, *)
(*   with the coefficients                                                   *)
(*   (n - k / 12) a(n) + 2 k sum_{1 <= i <= n} sigma_1(i) a(n - i).          *)
(*                                                                           *)
(* Ramanujan's differential equations for E_4 and E_6, on the upper          *)
(* half-plane:                                                               *)
(*   RAMANUJAN_EISENSTEIN_E_4:   D E_4 = (E_2 E_4 - E_6) / 3                 *)
(*   RAMANUJAN_EISENSTEIN_E_6:   D E_6 = (E_2 E_6 - E_4^2) / 2               *)
(*                                                                           *)
(* The general facts used here are in earlier files.                         *)
(* Multivariate/periodic_holomorphic.ml has the lemmas on series in the      *)
(* nome, for any period h > 0: QSERIES_COMPLEX_DERIVATIVE,                   *)
(* HAS_COMPLEX_DERIVATIVE_QSERIES and QCOEFFICIENT_COMPLEX_DERIVATIVE (if    *)
(* f(z) is the sum of the a(n) q^n, q = nome h z, for b < Im z, then there   *)
(* f' h / (2 pi i) is the sum of the n a(n) q^n, and                         *)
(* qcoefficient h f' n = (2 pi i n / h) a(n)), and                           *)
(* LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY (the derivative of a function    *)
(* that is holomorphic on a half-plane b < Im z and bounded at +i oo tends   *)
(* to 0 at +i oo). Multivariate/canal.ml has                                 *)
(* HAS_COMPLEX_DERIVATIVE_COMPLEX_ZPOW_AT (the derivative of an integer      *)
(* power of a function without zeros), Modular/modular_group.ml has          *)
(* HAS_COMPLEX_DERIVATIVE_AUTOMORPHY_FACTOR, and Modular/eisenstein.ml has   *)
(* QCOEFFICIENT_EISENSTEIN_E_2 (the coefficients of E_2, which are 1 and     *)
(* the -24 sigma_1(n)).                                                      *)
(*                                                                           *)
(* Method. A series in the nome is a power series composed with the nome, so *)
(* it is differentiated termwise (POWER_SERIES_AND_DERIVATIVE_0) with the    *)
(* chain rule. The slash operator is differentiated with the chain rule and  *)
(* the derivative of an integer power                                        *)
(* (HAS_COMPLEX_DERIVATIVE_COMPLEX_ZPOW_AT). For the discriminant, whose     *)
(* derivative is 2 pi i E_2 Delta (Modular/discriminant.ml), the resulting   *)
(* law for the derivative of a form of weight 12 is the law of E_2 under the *)
(* whole modular group. In the slash of the Serre derivative the term with   *)
(* k c / (c z + d) from the derivative of f cancels against the second term  *)
(* of the law of E_2, which is how the Serre derivative commutes with the    *)
(* slash operator. The slashes of a form are holomorphic and bounded at      *)
(* +i oo, so their derivatives tend to 0 there, by Cauchy's inequality on    *)
(* discs of large radius; this gives the conditions at the cusps, without    *)
(* expansions. The Serre derivatives of E_4 and E_6 are forms of weight 6    *)
(* and 8, hence multiples of E_6 and of E_8 = E_4^2                          *)
(* (MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM of Modular/level_one.ml), and the  *)
(* factor is the coefficient of index 0.                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 31 theorems of this file are kept.  *)

needs "Modular/level_one.ml";;
needs "Modular/klein_j.ml";;
needs "Algebra/matrix_modules.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The derivative and the slash operator. For an integer matrix g with the   *)
(* lower row (c,d) and positive determinant, and f holomorphic on the upper  *)
(* half-plane,                                                               *)
(*                                                                           *)
(*   (f |_k g)' = det(g) (f' |_(k+2) g) - (k c / (c z + d)) (f |_k g)        *)
(*                                                                           *)
(* where |_k is modular_slash k. So the derivative of a form of weight k     *)
(* satisfies f'(g z) = (c z + d)^(k+2) f'(z) + k c (c z + d)^(k+1) f(z): it  *)
(* is a form of weight k + 2 up to the second term. The derivative at a      *)
(* point of the upper half-plane depends only on the values there.           *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_DERIVATIVE_EQ_ON_UPPER_HALFPLANE = prove
 (`!f g z. (!w. w IN upper_halfplane ==> f w = g w) /\ z IN upper_halfplane
           ==> complex_derivative f z = complex_derivative g z`,
  ASM_SMT_TAC[HIGHER_COMPLEX_DERIVATIVE_TRANSFORM_OPEN; OPEN_UPPER_HALFPLANE;
    HIGHER_COMPLEX_DERIVATIVE_1]);;

let HAS_COMPLEX_DERIVATIVE_MODULAR_SLASH = prove
 (`!k g f z.
        &0 < ring_matrix_det integer_ring g /\
        f holomorphic_on upper_halfplane /\ z IN upper_halfplane
        ==> (modular_slash k g f has_complex_derivative
             Cx(real_of_int(ring_matrix_det integer_ring g)) *
             modular_slash (k + &2) g (complex_derivative f) z -
             Cx(real_of_int k) * Cx(real_of_int(g$2$1)) /
             automorphy_factor g z * modular_slash k g f z) (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[AUTOMORPHY_FACTOR_NONZERO; IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[modular_slash] THEN
  MP_TAC(ISPECL
   [`(f:complex->complex) o fractional_linear g`;
    `complex_derivative f (fractional_linear g z) *
     Cx(real_of_int(ring_matrix_det integer_ring g)) /
     automorphy_factor g z pow 2`;
    `\w. complex_zpow (automorphy_factor g w) k`;
    `Cx(real_of_int k) * complex_zpow (automorphy_factor g z) (k - &1) *
     Cx(real_of_int(g$2$1))`;
    `z:complex`] HAS_COMPLEX_DERIVATIVE_DIV_AT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[COMPLEX_DIFF_CHAIN_AT;
      HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR;
      HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE;
      HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UPPER_HALFPLANE;
      FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE;
      HAS_COMPLEX_DERIVATIVE_COMPLEX_ZPOW_AT;
        HAS_COMPLEX_DERIVATIVE_AUTOMORPHY_FACTOR; COMPLEX_ZPOW_EQ_0];
    ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  MATCH_MP_TAC(MESON[]
   `d = d' ==> (h has_complex_derivative d) net
               ==> (h has_complex_derivative d') net`) THEN
  ASM_SIMP_TAC[COMPLEX_ZPOW_ADD; COMPLEX_ZPOW_SUB;
    COMPLEX_ZPOW_1; COMPLEX_ZPOW_2] THEN
  SUBGOAL_THEN `~(complex_zpow (automorphy_factor g z) k = Cx(&0))`
  MP_TAC THENL [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(automorphy_factor g z = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let COMPLEX_DERIVATIVE_MODULAR_SLASH = prove
 (`!k g f z.
        g IN group_carrier modular_group /\
        f holomorphic_on upper_halfplane /\ z IN upper_halfplane
        ==> complex_derivative (modular_slash k g f) z =
            modular_slash (k + &2) g (complex_derivative f) z -
            Cx(real_of_int k) * Cx(real_of_int(g$2$1)) /
            automorphy_factor g z * modular_slash k g f z`,
  ASM_SMT_TAC[IN_MODULAR_GROUP; HAS_COMPLEX_DERIVATIVE_DERIVATIVE;
    HAS_COMPLEX_DERIVATIVE_MODULAR_SLASH; INT_LT_01; int_of_num_th;
    COMPLEX_MUL_LID]);;

let COMPLEX_DERIVATIVE_MODULAR_FORMS_FRACTIONAL_LINEAR = prove
 (`!k G f g z.
        G SUBSET group_carrier modular_group /\
        f IN modular_forms k G /\ g IN G /\ z IN upper_halfplane
        ==> complex_derivative f (fractional_linear g z) =
            complex_zpow (automorphy_factor g z) (k + &2) *
            complex_derivative f z +
            Cx(real_of_int k) * Cx(real_of_int(g$2$1)) *
            complex_zpow (automorphy_factor g z) (k + &1) * f z`,
  REWRITE_TAC[IN_MODULAR_FORMS; SUBSET] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL COMPLEX_DERIVATIVE_MODULAR_SLASH) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `complex_derivative (modular_slash k g f) z = complex_derivative f z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC COMPLEX_DERIVATIVE_EQ_ON_UPPER_HALFPLANE THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[modular_slash; COMPLEX_ZPOW_ADD; COMPLEX_ZPOW_1;
    COMPLEX_ZPOW_2] THEN
  SUBGOAL_THEN `~(complex_zpow (automorphy_factor g z) k = Cx(&0))`
  MP_TAC THENL [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(automorphy_factor g z = Cx(&0))` THEN
  CONV_TAC COMPLEX_FIELD);;

let LIM_COMPLEX_DERIVATIVE_MODULAR_SLASH = prove
 (`!k G f g.
        f IN modular_forms k G /\ g IN group_carrier modular_group
        ==> (complex_derivative (modular_slash k g f) --> Cx(&0))
            at_im_posinfinity`,
  ASM_SMT_TAC[IN_MODULAR_FORMS; IN_MODULAR_GROUP;
    LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY; upper_halfplane;
    HOLOMORPHIC_ON_MODULAR_SLASH]);;

(* ------------------------------------------------------------------------- *)
(* The transformation of E_2 under the whole modular group: for a matrix g   *)
(* with the lower row (c,d),                                                 *)
(*                                                                           *)
(*   E_2(g z) = (c z + d)^2 E_2(z) - 6 i c (c z + d) / pi.                   *)
(*                                                                           *)
(* (EISENSTEIN_E_2_INVERSION is the case of the matrix S.) This is read off  *)
(* from the derivative of the discriminant, which is 2 pi i E_2 Delta, and   *)
(* the transformation law of the derivative of a form of weight 12.          *)
(* ------------------------------------------------------------------------- *)

let EISENSTEIN_E_2_FRACTIONAL_LINEAR = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> eisenstein_e 2 (fractional_linear g z) =
             automorphy_factor g z pow 2 * eisenstein_e 2 z -
             Cx(&6) * ii * Cx(real_of_int(g$2$1)) * automorphy_factor g z /
             Cx pi`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&12:int`; `group_carrier modular_group`; `modular_discriminant`;
    `g:int^2^2`; `z:complex`]
   COMPLEX_DERIVATIVE_MODULAR_FORMS_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[SUBSET_REFL; MODULAR_DISCRIMINANT_MODULAR_FORM] THEN
  SUBGOAL_THEN
   `!w. w IN upper_halfplane
        ==> complex_derivative modular_discriminant w =
            Cx(&2) * Cx pi * ii * eisenstein_e 2 w * modular_discriminant w`
   (fun th -> ASM_SIMP_TAC[th; FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE])
  THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; HAS_COMPLEX_DERIVATIVE_DERIVATIVE;
     HAS_COMPLEX_DERIVATIVE_MODULAR_DISCRIMINANT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR] THEN
  CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[COMPLEX_ZPOW_NUM; int_of_num_th] THEN
  MP_TAC(SPEC_ALL MODULAR_DISCRIMINANT_NONZERO) THEN
  MP_TAC(SPEC_ALL AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC COMPLEX_POW_II_2 THEN MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN
  CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The Serre derivative D f - (k / 12) E_2 f of weight k, where              *)
(* D f = f' / (2 pi i) (it is written out; there is no constant for it).     *)
(* It commutes with the slash operator: the slash of weight k + 2 of the     *)
(* Serre derivative of f is the Serre derivative of the slash of weight k of *)
(* f, since the term with c in the derivative of the slash cancels against   *)
(* the one in the law of E_2. Hence it maps forms of weight k to forms of    *)
(* weight k + 2, for every set G of matrices of the modular group.           *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_SERRE_DERIVATIVE = prove
 (`!k g f z.
        g IN group_carrier modular_group /\
        f holomorphic_on upper_halfplane /\ z IN upper_halfplane
        ==> modular_slash (k + &2) g
              (\z. complex_derivative f z / (Cx(&2) * Cx pi * ii) -
                   Cx(real_of_int k / &12) * eisenstein_e 2 z * f z) z =
            complex_derivative (modular_slash k g f) z /
            (Cx(&2) * Cx pi * ii) -
            Cx(real_of_int k / &12) * eisenstein_e 2 z *
            modular_slash k g f z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[AUTOMORPHY_FACTOR_NONZERO_MODULAR]; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_DERIVATIVE_MODULAR_SLASH; modular_slash;
    EISENSTEIN_E_2_FRACTIONAL_LINEAR; COMPLEX_ZPOW_ADD; COMPLEX_ZPOW_2;
    CX_DIV] THEN
  SUBGOAL_THEN `~(complex_zpow (automorphy_factor g z) k = Cx(&0))`
  MP_TAC THENL [ASM_REWRITE_TAC[COMPLEX_ZPOW_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `~(automorphy_factor g z = Cx(&0))` THEN
  MP_TAC COMPLEX_POW_II_2 THEN MP_TAC(REWRITE_RULE[GSYM CX_INJ] PI_NZ) THEN
  CONV_TAC COMPLEX_FIELD);;

let SERRE_DERIVATIVE_MODULAR_FORMS = prove
 (`!k G f.
        G SUBSET group_carrier modular_group /\ f IN modular_forms k G
        ==> (\z. complex_derivative f z / (Cx(&2) * Cx pi * ii) -
                 Cx(real_of_int k / &12) * eisenstein_e 2 z * f z)
            IN modular_forms (k + &2) G`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [IN_MODULAR_FORMS]) THEN
  REWRITE_TAC[IN_MODULAR_FORMS] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_SUB; complex_div; HOLOMORPHIC_ON_MUL;
      HOLOMORPHIC_ON_CONST; ETA_AX; HOLOMORPHIC_COMPLEX_DERIVATIVE;
      OPEN_UPPER_HALFPLANE; HOLOMORPHIC_ON_EISENSTEIN_E];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[MODULAR_SLASH_SERRE_DERIVATIVE] THEN
    ASM_SMT_TAC[COMPLEX_DERIVATIVE_EQ_ON_UPPER_HALFPLANE];
    X_GEN_TAC `g:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`at_im_posinfinity`;
      `modular_slash (k + &2) g
        (\z. complex_derivative f z / (Cx(&2) * Cx pi * ii) -
             Cx(real_of_int k / &12) * eisenstein_e 2 z * f z)`;
      `\z. complex_derivative (modular_slash k g f) z /
           (Cx(&2) * Cx pi * ii) -
           Cx(real_of_int k / &12) * eisenstein_e 2 z *
           modular_slash k g f z`]
     EVENTUALLY_BOUNDED_EQ) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[EVENTUALLY_AT_IM_POSINFINITY_UPPER_HALFPLANE;
       EVENTUALLY_MONO; MODULAR_SLASH_SERRE_DERIVATIVE];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EVENTUALLY_BOUNDED_SUB THEN
    CONJ_TAC THENL
     [REWRITE_TAC[complex_div] THEN
      MATCH_MP_TAC EVENTUALLY_BOUNDED_COMPLEX_MUL THEN
      ASM_SMT_TAC[EVENTUALLY_BOUNDED_CONST; LIM_IMP_EVENTUALLY_BOUNDED;
        LIM_COMPLEX_DERIVATIVE_MODULAR_SLASH];
      ASM_SIMP_TAC[EVENTUALLY_BOUNDED_COMPLEX_MUL; EVENTUALLY_BOUNDED_CONST;
        EISENSTEIN_E_BOUNDED]]]);;

(* ------------------------------------------------------------------------- *)
(* The expansion of D f - c E_2 f for any function f with an expansion on    *)
(* the upper half-plane and any complex number c: the coefficient of q^n is  *)
(* (n - c) a(n) + 24 c sum_{1 <= i <= n} sigma_1(i) a(n - i). For c = k / 12 *)
(* these are the coefficients of the Serre derivative of weight k; the       *)
(* coefficient of index 0 is -(k / 12) a(0).                                 *)
(* ------------------------------------------------------------------------- *)

let SERRE_DERIVATIVE_QSERIES = prove
 (`!c f a.
        (!z. &0 < Im z ==> ((\n. a n * nome (&1) z pow n) sums f z) (from 0))
        ==> !z. &0 < Im z
                ==> ((\n. ((Cx(&n) - c) * a n +
                           Cx(&24) * c *
                           vsum (1..n)
                                (\i. Cx(&(divisor_sum 1 i)) * a (n - i))) *
                          nome (&1) z pow n)
                     sums complex_derivative f z / (Cx(&2) * Cx pi * ii) -
                          c * eisenstein_e 2 z * f z) (from 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`&1`; `eisenstein_e 2`; `f:complex->complex`;
    `qcoefficient (&1) (eisenstein_e 2)`; `a:num->complex`; `&0`]
   QSERIES_MUL) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [MATCH_MP_TAC QSERIES_QCOEFFICIENT THEN
    MESON_TAC[REAL_LT_01; EISENSTEIN_E_QSERIES];
    DISCH_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `c:complex` o MATCH_MP SERIES_COMPLEX_LMUL) THEN
  MP_TAC(ISPECL [`&1`; `f:complex->complex`; `a:num->complex`; `&0`]
    QSERIES_COMPLEX_DERIVATIVE) THEN
  ASM_REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SERIES_SUB) THEN
  REWRITE_TAC[complex_div; COMPLEX_MUL_LID; COMPLEX_MUL_ASSOC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] SUMS_EQ) THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum (0..n) (\i. qcoefficient (&1) (eisenstein_e 2) i * a (n - i)) =
    a n - Cx(&24) * vsum (1..n) (\i. Cx(&(divisor_sum 1 i)) * a (n - i))`
  SUBST1_TAC THENL
   [SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES; SUB_0;
      QCOEFFICIENT_EISENSTEIN_E_2; COMPLEX_MUL_LID;
      COMPLEX_RING `a - b * c:complex = a + --b * c`] THEN
    AP_TERM_TAC THEN ASM_SMT_TAC[VSUM_COMPLEX_LMUL; FINITE_NUMSEG;
      VSUM_EQ_NUMSEG; COMPLEX_MUL_ASSOC];
    CONV_TAC COMPLEX_RING]);;

let QCOEFFICIENT_SERRE_DERIVATIVE = prove
 (`!k G f n.
        sl2_t IN G /\ f IN modular_forms k G
        ==> qcoefficient (&1)
              (\z. complex_derivative f z / (Cx(&2) * Cx pi * ii) -
                   Cx(real_of_int k / &12) * eisenstein_e 2 z * f z) n =
            (Cx(&n) - Cx(real_of_int k / &12)) * qcoefficient (&1) f n +
            Cx(&2 * real_of_int k) *
            vsum (1..n) (\i. Cx(&(divisor_sum 1 i)) *
                             qcoefficient (&1) f (n - i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&1`;
    `\z. complex_derivative f z / (Cx(&2) * Cx pi * ii) -
         Cx(real_of_int k / &12) * eisenstein_e 2 z * f z`;
    `\n. (Cx(&n) - Cx(real_of_int k / &12)) * qcoefficient (&1) f n +
         Cx(&24) * Cx(real_of_int k / &12) *
         vsum (1..n) (\i. Cx(&(divisor_sum 1 i)) *
                          qcoefficient (&1) f (n - i))`;
    `&0`] QCOEFFICIENT_UNIQUE) THEN
  REWRITE_TAC[REAL_LT_01] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SERRE_DERIVATIVE_QSERIES; IN_UPPER_HALFPLANE;
      MODULAR_FORMS_QSERIES];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[CX_DIV; CX_MUL] THEN
    CONV_TAC COMPLEX_FIELD]);;

let QCOEFFICIENT_SERRE_DERIVATIVE_0 = prove
 (`!k G f.
        sl2_t IN G /\ f IN modular_forms k G
        ==> qcoefficient (&1)
              (\z. complex_derivative f z / (Cx(&2) * Cx pi * ii) -
                   Cx(real_of_int k / &12) * eisenstein_e 2 z * f z) 0 =
            --Cx(real_of_int k / &12) * qcoefficient (&1) f 0`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[QCOEFFICIENT_SERRE_DERIVATIVE; VSUM_CLAUSES_NUMSEG; ARITH;
    COMPLEX_VEC_0] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Ramanujan's differential equations for E_4 and E_6. With                  *)
(* D f = f' / (2 pi i),                                                      *)
(*                                                                           *)
(*   D E_4 = (E_2 E_4 - E_6) / 3                                             *)
(*   D E_6 = (E_2 E_6 - E_4^2) / 2                                           *)
(*                                                                           *)
(* The Serre derivatives of E_4 and E_6 are forms of weight 6 and 8, hence   *)
(* multiples of E_6 and E_4^2, and the factor is given by the coefficient    *)
(* of index 0.                                                               *)
(* ------------------------------------------------------------------------- *)

let RAMANUJAN_EISENSTEIN_E_4 = prove
 (`!z. z IN upper_halfplane
       ==> complex_derivative (eisenstein_e 4) z / (Cx(&2) * Cx pi * ii) =
           (eisenstein_e 2 z * eisenstein_e 4 z - eisenstein_e 6 z) / Cx(&3)`,
  MP_TAC(ISPECL
   [`&6:int`; `eisenstein_e 6`;
    `\z. complex_derivative (eisenstein_e 4) z / (Cx(&2) * Cx pi * ii) -
         Cx(real_of_int(&4) / &12) * eisenstein_e 2 z * eisenstein_e 4 z`]
   MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM) THEN
  MP_TAC(ISPECL
   [`&4:int`; `group_carrier modular_group`; `eisenstein_e 4`]
   QCOEFFICIENT_SERRE_DERIVATIVE_0) THEN
  MP_TAC(ISPECL
   [`&4:int`; `group_carrier modular_group`; `eisenstein_e 4`]
   SERRE_DERIVATIVE_MODULAR_FORMS) THEN
  SIMP_TAC[SUBSET_REFL; MODULAR_GROUP_GENERATORS; EISENSTEIN_E_MODULAR_FORM;
           QCOEFFICIENT_EISENSTEIN_E; ARITH] THEN
  CONV_TAC INT_REDUCE_CONV THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[int_of_num_th; CX_DIV] THEN
  CONV_TAC COMPLEX_FIELD);;

let RAMANUJAN_EISENSTEIN_E_6 = prove
 (`!z. z IN upper_halfplane
       ==> complex_derivative (eisenstein_e 6) z / (Cx(&2) * Cx pi * ii) =
           (eisenstein_e 2 z * eisenstein_e 6 z - eisenstein_e 4 z pow 2) /
           Cx(&2)`,
  MP_TAC(ISPECL
   [`&8:int`; `eisenstein_e 8`;
    `\z. complex_derivative (eisenstein_e 6) z / (Cx(&2) * Cx pi * ii) -
         Cx(real_of_int(&6) / &12) * eisenstein_e 2 z * eisenstein_e 6 z`]
   MODULAR_FORMS_LEVEL_ONE_CONSTANT_TERM) THEN
  MP_TAC(ISPECL
   [`&6:int`; `group_carrier modular_group`; `eisenstein_e 6`]
   QCOEFFICIENT_SERRE_DERIVATIVE_0) THEN
  MP_TAC(ISPECL
   [`&6:int`; `group_carrier modular_group`; `eisenstein_e 6`]
   SERRE_DERIVATIVE_MODULAR_FORMS) THEN
  SIMP_TAC[SUBSET_REFL; MODULAR_GROUP_GENERATORS; EISENSTEIN_E_MODULAR_FORM;
           QCOEFFICIENT_EISENSTEIN_E; ARITH] THEN
  CONV_TAC INT_REDUCE_CONV THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:complex` THEN
  ASM_CASES_TAC `z IN upper_halfplane` THEN
  ASM_SIMP_TAC[EISENSTEIN_E_8_EISENSTEIN_E_4; int_of_num_th; CX_DIV] THEN
  CONV_TAC COMPLEX_FIELD);;
