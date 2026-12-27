(* ========================================================================= *)
(* Green's theorem for the completed zeta function on X_0(32) against the    *)
(* theta kernel, and the independence of v of the Fourier coefficients of    *)
(* its theta lift.                                                           *)
(*                                                                           *)
(* Let Zs = tyz_zeta_hat be the harmonic function zeta_hat o F on the upper  *)
(* half-plane H (Congruent/heegnertraces.ml, Congruent/zetahat32.ml); it is  *)
(* invariant under G = Gamma_0(32). Let L be the modular group, D its        *)
(* standard fundamental domain, D_Y = {z in D | Im z <= Y} the cut domain,   *)
(* x.z = fractional_linear x z, and let R be a set of representatives of     *)
(* the cosets G x of G in L. The Laplacian is                                *)
(* Lap = hyperbolic_laplacian (&0) = -y^2 (d_x^2 + d_y^2), d/dz is           *)
(* wirtinger_dz, the measure is dx dy / y^2, and w = tyz_period.             *)
(*                                                                           *)
(*   TYZ_ZETA_HAT_SHADOW: Zs is continuously differentiable and harmonic:    *)
(*     its shadow 2 i cnj(d Zs / d cnj z) is the holomorphic function        *)
(*     (8 pi^2 / w^2) tyz_form, a multiple of the cusp form of level 32.     *)
(*   GREEN_GAMMA0_32_CUT: Green's identity on the cut domain. There is a     *)
(*     constant K such that for every R, every twice continuously            *)
(*     differentiable X on H that is invariant under G, and every Y >= 1:    *)
(*     if |X(x.z)| and |d/dz (X o x)(z)| are at most C exp(-e Y^2) for x in  *)
(*     R on the horocycle Im z = Y, then the sum over x in R of the          *)
(*     integrals over D_Y of Zs(x.z) (Lap X)(x.z) dx dy / y^2 has absolute   *)
(*     value at most K C exp(2 pi Y - e Y^2).                                *)
(*   HEEGNER_LIFT_COEFF_CONSTANT: for squarefree d0 = 7 (mod 8) the          *)
(*     coefficient heegner_lift_coeff d0 r h n v of Congruent/heegnerlift.ml *)
(*     (the integral over G\H of Zs against the sum km_coeff of the terms of *)
(*     discriminant -d0 n of the kernel, with the Gaussian parameter         *)
(*     t = pi v / (32 d0)) does not depend on v > 0.                         *)
(*                                                                           *)
(* Method. For a harmonic f and a twice continuously differentiable X, both  *)
(* invariant under a subgroup of finite index, Green's identity on the cut   *)
(* domain (MODULAR_QUOTIENT_GREEN_CUT of Modular/quotient_green.ml)          *)
(* expresses the sum over R of the integrals of f(x.z) (Lap X)(x.z) over D_Y *)
(* by the constant terms on the horocycle Im z = Y of the two functions      *)
(*     sum_x f(x.z) d/dz (X o x)(z),    sum_x (s |_2 x)(z) cnj(X(x.z)),      *)
(* s the shadow of f; so it is at most                                       *)
(* CARD R (2 A Q + B P) if |f(x.z)| <= A, |(s |_2 x)(z)| <= B,               *)
(* |X(x.z)| <= P and |d/dz (X o x)(z)| <= Q on that horocycle                *)
(* (HLG_GREEN_CUT_BOUND). For f = Zs the first bound is C1 exp(2 pi Y)       *)
(* (TYZ_ZETA_HAT_GROWTH_CUSPS: the function has a simple pole in the nome at *)
(* the cusp at infinity and is bounded at the other cusps), and the second   *)
(* is a constant, the shadow being a cusp form (HLG_SHADOW_SLASH_BOUND, from *)
(* TYZ_FORM_SLASH_BOUND).                                                    *)
(*                                                                           *)
(* The coefficient sums of the two kernels are linked by the heat equation   *)
(*     d/dt km_coeff W D t z = (1 / (4 pi t)) Lap(sg_coeff W D t)(z)         *)
(* (KM_HEAT of Modular/ternary_theta_heat.ml). On the compact cut domain one *)
(* may differentiate under the integral sign: for a continuous g on D_Y and  *)
(* a bounded weight W,                                                       *)
(*     d/dt int_{D_Y} g(z) km_coeff W D t (x.z) dx dy / y^2                  *)
(*       = (1 / (4 pi t)) int_{D_Y} g(z) Lap(sg_coeff W D t)(x.z) dx dy/y^2  *)
(* (HLG_KM_COEFF_CUT_DERIVATIVE; the Laplacians are bounded on compact sets  *)
(* by SG_COEFF_LAPLACIAN_BOUNDED). For the weight of level 32 the function   *)
(* X = sg_coeff W D t is invariant under G and, with its derivative d/dz, is *)
(* O(exp(-e Y^2)) along every x in L, uniformly for t in a compact interval  *)
(* (KM_COEFF_CUSP_ROUTE of Congruent/kmcusp.ml). So by Green's identity the  *)
(* derivative in t of the sum A_Y(t) over R of the integrals over D_Y of     *)
(* Zs(x.z) km_coeff W D t (x.z) is at most C exp(2 pi Y - e Y^2) on          *)
(* [t1,t2], hence |A_Y(t') - A_Y(t)| <= C exp(2 pi Y - e Y^2) (t' - t)       *)
(* (HLG_CUT_SUM_LIPSCHITZ, by the mean value inequality). As Y tends to      *)
(* infinity the right side tends to 0 (HLG_EXP_NULL) and A_Y(t) tends to     *)
(* the integral over G\H (MODULAR_QUOTIENT_INTEGRAL_CUT_LIMIT of             *)
(* Modular/quotient_integral.ml; HLG_LIFT_COEFF_CUT_LIMIT), which is         *)
(* therefore the same for t and t'. No primitive in t of the kernel and no   *)
(* integral over the whole quotient of a derivative is needed.               *)
(*                                                                           *)
(* Sources: J. H. Bruinier and J. Funke, "Traces of CM values of modular     *)
(* functions" (the lift of a harmonic function against the kernel of Kudla   *)
(* and Millson, and its holomorphy by Stokes' theorem on a truncated         *)
(* fundamental domain); J. H. Bruinier and J. Funke, "On two geometric theta *)
(* lifts" (the differential equation that links the kernel of Kudla and      *)
(* Millson to Siegel's theta function); S. Kudla and J. Millson, "The theta  *)
(* correspondence and harmonic forms I"; C. Alfes, M. Griffin, K. Ono and    *)
(* L. Rolen, "Weierstrass mock modular forms and elliptic curves" (the       *)
(* function zeta_hat o F and its shadow).                                    *)
(* ========================================================================= *)
(* Pruned for this repository: 19 of the 22 theorems of this file are kept.  *)

needs "Congruent/heegnerlift.ml";;
needs "Modular/quotient_green.ml";;
needs "Modular/ternary_theta_heat.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The function Zs is harmonic: it is H1 + cnj H2 with holomorphic H1, H2    *)
(* and H2' = -(4 pi^2 i / w^2) tyz_form, so that its shadow 2 i H2' is       *)
(* (8 pi^2 / w^2) tyz_form.                                                  *)
(* ------------------------------------------------------------------------- *)

let TYZ_ZETA_HAT_SHADOW = prove
 (`continuously_differentiable 1 upper_halfplane tyz_zeta_hat /\
   shadow_operator (&0) tyz_zeta_hat holomorphic_on upper_halfplane /\
   (!z. z IN upper_halfplane
        ==> shadow_operator (&0) tyz_zeta_hat z =
            Cx(&8 * pi pow 2 / tyz_period pow 2) * tyz_form z)`,
  X_CHOOSE_THEN `H1:complex->complex`
   (X_CHOOSE_THEN `H2:complex->complex` STRIP_ASSUME_TAC)
   TYZ_ZETA_HAT_SPLIT THEN
  MP_TAC(SPECL [`tyz_zeta_hat`; `H1:complex->complex`; `H2:complex->complex`]
    SHADOW_OPERATOR_HARMONIC_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `b /\ (b ==> a) ==> a /\ b`) THEN CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `complex_derivative H2 z =
      --(Cx(&4) * Cx pi pow 2 * ii / Cx(tyz_period pow 2)) * tyz_form z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN ASM_SIMP_TAC[];
      REWRITE_TAC[CX_DIV; CX_MUL; CX_POW; complex_div] THEN
      MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING];
    DISCH_THEN(fun th ->
      MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
      EXISTS_TAC
       `\z. Cx(&8 * pi pow 2 / tyz_period pow 2) * tyz_form z` THEN
      SIMP_TAC[th]) THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MP_TAC TYZ_FORM_CUSP THEN SIMP_TAC[IN_CUSP_FORMS]]);;

(* ------------------------------------------------------------------------- *)
(* Green's identity on the cut domain as a bound: a constant term on a       *)
(* horocycle is bounded by the function on it, and the two boundary terms of *)
(* MODULAR_QUOTIENT_GREEN_CUT are sums over the representatives of products. *)
(* ------------------------------------------------------------------------- *)

let HLG_HOROCYCLE_COEFFICIENT_BOUND = prove
 (`!f m y B.
        f continuous_on upper_halfplane /\ &0 < y /\
        (!z. Im z = y ==> norm(f z) <= B)
        ==> norm(horocycle_coefficient f m y) <= B`,
  ASM_SMT_TAC[HOROCYCLE_COEFFICIENT_BOUND; IM_ADD; IM_CX; IM_MUL_II; RE_CX]);;

let HLG_GREEN_CUT_BOUND = prove
 (`!G R f X Y A B P Q.
        G subgroup_of modular_group /\
        FINITE R /\ R SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN R /\ g IN right_coset modular_group G x) /\
        continuously_differentiable 1 upper_halfplane f /\
        shadow_operator (&0) f holomorphic_on upper_halfplane /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        continuously_differentiable 2 upper_halfplane X /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> X(fractional_linear g z) = X z) /\
        &1 <= Y /\
        (!x z. x IN R /\ Im z = Y
               ==> norm(f(fractional_linear x z)) <= A /\
                   norm(modular_slash (&2) x (shadow_operator (&0) f) z)
                   <= B /\
                   norm(X(fractional_linear x z)) <= P /\
                   norm(wirtinger_dz (\w. X(fractional_linear x w)) z) <= Q)
        ==> norm(vsum R
                  (\x. integral
                        {z | z IN modular_fundamental_domain /\ Im z <= Y}
                        (\z. (f(fractional_linear x z) *
                              hyperbolic_laplacian (&0) X
                                (fractional_linear x z)) /
                             Cx(Im z pow 2)))) <=
            &(CARD R) * (&2 * A * Q + B * P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `R:int^2^2->bool`; `f:complex->complex`;
    `X:complex->complex`; `Y:real`] MODULAR_QUOTIENT_GREEN_CUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(SPECL
   [`R:int^2^2->bool`; `f:complex->complex`; `X:complex->complex`]
   MODULAR_QUOTIENT_GREEN_BOUNDARY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH
   `N * (&2 * A * Q + B * P) = &2 * N * A * Q + N * B * P`] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:complex) <= x /\ norm(b:complex) <= y
    ==> norm(a + b) <= x + y`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NEG; COMPLEX_NORM_CX; COMPLEX_NORM_II;
              COMPLEX_NORM_CNJ; REAL_ABS_NUM; REAL_MUL_RID] THEN
  ASM_SMT_TAC[HLG_HOROCYCLE_COEFFICIENT_BOUND;
    VSUM_NORM_BOUND; COMPLEX_NORM_MUL; COMPLEX_NORM_CNJ; REAL_LE_MUL2;
    NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* The case of Zs: |Zs(x.z)| <= C1 exp(2 pi Im z) for Im z >= 1 and all x in *)
(* the modular group, and the shadow of Zs is a multiple of a cusp form of   *)
(* weight 2, so that |(shadow |_2 x)(z)| Im z is bounded. The number of      *)
(* representatives is the index of Gamma_0(32).                              *)
(* ------------------------------------------------------------------------- *)

let HLG_SHADOW_SLASH_BOUND = prove
 (`?B. &0 <= B /\
       !x z. x IN group_carrier modular_group /\ &1 <= Im z
             ==> norm(modular_slash (&2) x
                        (shadow_operator (&0) tyz_zeta_hat) z) <= B`,
  X_CHOOSE_THEN `K:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sl"))
   TYZ_FORM_SLASH_BOUND THEN
  ABBREV_TAC `c = &8 * pi pow 2 / tyz_period pow 2` THEN
  SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_POW_2];
    ALL_TAC] THEN
  EXISTS_TAC `c * K` THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `modular_slash (&2) x (shadow_operator (&0) tyz_zeta_hat) z =
    Cx c * modular_slash (&2) x tyz_form z`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`&2:int`; `x:int^2^2`; `\z. Cx c * tyz_form z`;
                  `shadow_operator (&0) tyz_zeta_hat`; `z:complex`]
      MODULAR_SLASH_EQ) THEN
    ASM_SIMP_TAC[TYZ_ZETA_HAT_SHADOW; MODULAR_SLASH_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; real_abs] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  ASM_SMT_TAC[REAL_MUL_RID; REAL_LE_LMUL; NORM_POS_LE]);;

let GREEN_GAMMA0_32_CUT = prove
 (`?K. &0 < K /\
       !R X C e Y.
         FINITE R /\ R SUBSET group_carrier modular_group /\
         (!g. g IN group_carrier modular_group
              ==> ?!x. x IN R /\
                       g IN right_coset modular_group
                              (congruence_subgroup_0 32) x) /\
         continuously_differentiable 2 upper_halfplane X /\
         (!g z. g IN congruence_subgroup_0 32 /\ z IN upper_halfplane
                ==> X(fractional_linear g z) = X z) /\
         (!x z. x IN R /\ Im z = Y
                ==> norm(X(fractional_linear x z)) <=
                    C * exp(--(e * Y pow 2)) /\
                    norm(wirtinger_dz (\w. X(fractional_linear x w)) z) <=
                    C * exp(--(e * Y pow 2))) /\
         &1 <= Y
         ==> norm(vsum R
                   (\x. integral
                         {z | z IN modular_fundamental_domain /\ Im z <= Y}
                         (\z. (tyz_zeta_hat(fractional_linear x z) *
                               hyperbolic_laplacian (&0) X
                                 (fractional_linear x z)) /
                              Cx(Im z pow 2)))) <=
             K * C * exp(&2 * pi * Y - e * Y pow 2)`,
  X_CHOOSE_THEN `C1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "zs"))
   (MATCH_MP TYZ_ZETA_HAT_GROWTH_CUSPS (REAL_ARITH `&0 < &1`)) THEN
  X_CHOOSE_THEN `B:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sl"))
   HLG_SHADOW_SLASH_BOUND THEN
  ABBREV_TAC
   `N = CARD(group_cosets modular_group (congruence_subgroup_0 32))` THEN
  EXISTS_TAC `&N * (&2 * C1 + B) + &1` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN INTRO_TAC "fin sub reps smooth inv bound ge" THEN
  SUBGOAL_THEN `CARD(R:int^2^2->bool) = N` ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`modular_group`; `congruence_subgroup_0 32`; `R:int^2^2->bool`]
     RIGHT_COSET_REPRESENTATIVES_IMAGE) THEN
    ASM_SMT_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; CARD_IMAGE_INJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [USE_THEN "reps" (MP_TAC o SPEC `sl2_t:int^2^2`) THEN
    REWRITE_TAC[MODULAR_GROUP_GENERATORS; EXISTS_UNIQUE_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x0:int^2^2` STRIP_ASSUME_TAC o CONJUNCT1) THEN
    USE_THEN "bound" (MP_TAC o SPECL [`x0:int^2^2`; `ii * Cx Y`]) THEN
    REWRITE_TAC[IM_MUL_II; RE_CX] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NORM_ARITH
     `norm(a:complex) <= b /\ c ==> &0 <= b`)) THEN
    ASM_SMT_TAC[REAL_EXP_POS_LT; REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`congruence_subgroup_0 32`; `R:int^2^2->bool`; `tyz_zeta_hat`;
    `X:complex->complex`; `Y:real`; `C1 * exp(&2 * pi * Y)`; `B:real`;
    `C * exp(--(e * Y pow 2))`; `C * exp(--(e * Y pow 2))`]
   HLG_GREEN_CUT_BOUND) THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; TYZ_ZETA_HAT_SHADOW;
                  TYZ_ZETA_HAT_INVARIANT] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  REWRITE_TAC[real_sub; REAL_EXP_ADD; GSYM REAL_MUL_LNEG] THEN
  REWRITE_TAC[REAL_MUL_LNEG] THEN
  SUBGOAL_THEN `&1 <= exp(&2 * pi * Y)` MP_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X; REAL_LE_MUL; PI_POS];
    ALL_TAC] THEN
  MP_TAC(SPEC `--(e * Y pow 2)` REAL_EXP_POS_LT) THEN
  SPEC_TAC(`exp(--(e * Y pow 2))`,`E2:real`) THEN
  SPEC_TAC(`exp(&2 * pi * Y)`,`E1:real`) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= &N * B * C * E2 * (E1 - &1) /\ &0 <= C * E1 * E2`
  MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integrals over the cut domain: a continuous function on the cut domain is *)
(* absolutely integrable for dx dy / y^2; the sums km_coeff W D t are        *)
(* continuous on the upper half-plane; the derivative of a finite sum.       *)
(* ------------------------------------------------------------------------- *)

let HLG_ABSOLUTELY_INTEGRABLE_CUT = prove
 (`!(f:complex->complex) Y.
        f continuous_on {z | z IN modular_fundamental_domain /\ Im z <= Y}
        ==> (\z. f z / Cx(Im z pow 2)) absolutely_integrable_on
            {z | z IN modular_fundamental_domain /\ Im z <= Y}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:complex->complex`;
    `{z | z IN modular_fundamental_domain /\ Im z <= Y}`]
   COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[MQI_ABSOLUTELY_INTEGRABLE_BOUNDED; LEBESGUE_MEASURABLE_COMPACT;
    COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE;
    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
    ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
    MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA]);;

let HLG_KM_COEFF_CONTINUOUS = prove
 (`!W B D t.
        (!q. norm(W q) <= B) /\ &0 < t
        ==> km_coeff W D t continuous_on upper_halfplane`,
  MATCH_ACCEPT_TAC KMLIM_COEFF_CONTINUOUS);;

let HLG_HAS_VECTOR_DERIVATIVE_VSUM = prove
 (`!(f:A->real^1->real^N) f' net s.
        FINITE s /\
        (!a. a IN s ==> ((f a) has_vector_derivative (f' a)) net)
        ==> ((\x. vsum s (\a. f a x)) has_vector_derivative (vsum s f')) net`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_vector_derivative] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_DERIVATIVE_VSUM) THEN
  REWRITE_TAC[VSUM_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* Differentiation under the integral sign on the cut domain, with the heat  *)
(* equation d/dt km_coeff W D t = (1 / (4 pi t)) Lap(sg_coeff W D t). On the *)
(* interval (t/2, 2t) the derivatives of the integrands are bounded by a     *)
(* constant: g is bounded on the compact cut domain, 1 / y^2 <= 4 there, and *)
(* the Laplacians are bounded on the compact image of the cut domain under   *)
(* x, uniformly in the parameter.                                            *)
(* ------------------------------------------------------------------------- *)

let HLG_KM_COEFF_CUT_DERIVATIVE = prove
 (`!g W B D x Y t.
        g continuous_on {z | z IN modular_fundamental_domain /\ Im z <= Y} /\
        (!q. norm(W q) <= B) /\
        x IN group_carrier modular_group /\ &0 < t
        ==> ((\u. integral
                   {z | z IN modular_fundamental_domain /\ Im z <= Y}
                   (\z. (g z * km_coeff W D (drop u) (fractional_linear x z)) /
                        Cx(Im z pow 2)))
             has_vector_derivative
             Cx(inv(&4 * pi * t)) *
             integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
               (\z. (g z *
                     hyperbolic_laplacian (&0) (sg_coeff W D t)
                       (fractional_linear x z)) /
                    Cx(Im z pow 2)))
            (at(lift t))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `k = {z | z IN modular_fundamental_domain /\ Im z <= Y}` THEN
  SUBGOAL_THEN
   `compact(k:complex->bool) /\ k SUBSET upper_halfplane /\
    (!z. z IN k ==> &1 / &2 <= Im z)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    SIMP_TAC[COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE; IN_ELIM_THM;
      MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF] THEN
    MP_TAC MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN k ==> fractional_linear x z IN upper_halfplane`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:complex->complex`; `k:complex->bool`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bg:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL
   [`W:int#int#int->complex`; `B:real`; `D:int`; `t / &2`; `&2 * t`;
    `IMAGE (fractional_linear x) k`] SG_COEFF_LAPLACIAN_BOUNDED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[COMPACT_CONTINUOUS_IMAGE; CONTINUOUS_ON_SUBSET;
      HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
      HOLOMORPHIC_ON_FRACTIONAL_LINEAR_MODULAR];
    DISCH_THEN(X_CHOOSE_TAC `M:real`)] THEN
  MP_TAC(ISPECL
   [`\u z. (g z * km_coeff W D (drop u) (fractional_linear x z)) /
           Cx(Im z pow 2)`;
    `\u z. Cx(inv(&4 * pi * drop u)) *
           ((g z * hyperbolic_laplacian (&0) (sg_coeff W D (drop u))
                     (fractional_linear x z)) /
            Cx(Im z pow 2))`;
    `interval(lift(t / &2),lift(&2 * t))`; `k:complex->bool`;
    `\z:complex. lift(inv(&2 * pi * t) * (Bg * M) * &4)`; `lift t`]
   HAS_VECTOR_DERIVATIVE_INTEGRAL) THEN
  REWRITE_TAC[OPEN_INTERVAL; IN_INTERVAL_1; LIFT_DROP] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`u:real^1`; `z:complex`] THEN STRIP_TAC THEN
      REWRITE_TAC[complex_div] THEN
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
       [COMPLEX_RING
         `(c:complex) * ((a * h) * i) = (a * (c * h)) * i`] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_RMUL THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_COMPLEX_LMUL THEN
      ASM_SMT_TAC[KM_HEAT; LIFT_DROP];
      X_GEN_TAC `u:real^1` THEN STRIP_TAC THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MP_TAC(ISPECL
       [`\z. g z * km_coeff W D (drop u) (fractional_linear x z)`;
        `Y:real`] HLG_ABSOLUTELY_INTEGRABLE_CUT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_SMT_TAC[MQI_CONTINUOUS_ON_TRANSLATE; HLG_KM_COEFF_CONTINUOUS];
      ASM_SMT_TAC[INTEGRABLE_ON_CONST; MEASURABLE_COMPACT];
      MAP_EVERY X_GEN_TAC [`u:real^1`; `z:complex`] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
                  REAL_ABS_POW; REAL_POW2_ABS; REAL_ABS_INV; real_div] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC[REAL_LE_INV_EQ; REAL_ABS_POS] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
         [ASM_SMT_TAC[REAL_LT_MUL; PI_POS];
          MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= abs b`) THEN
          REWRITE_TAC[REAL_ARITH
           `&2 * pi * t <= &4 * pi * u <=> &0 <= pi * (&2 * u - t)`] THEN
          ASM_SMT_TAC[REAL_LE_MUL; PI_POS]];
        ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_LE_INV_EQ; REAL_LE_POW_2];
        MATCH_MP_TAC REAL_LE_MUL2 THEN
        SIMP_TAC[REAL_LE_MUL; NORM_POS_LE; REAL_LE_INV_EQ; REAL_LE_POW_2] THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE; FUN_IN_IMAGE];
          TRANS_TAC REAL_LE_TRANS `inv((&1 / &2) pow 2)` THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
             [CONV_TAC REAL_RAT_REDUCE_CONV;
              MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[] THEN
              CONV_TAC REAL_RAT_REDUCE_CONV];
            CONV_TAC REAL_RAT_REDUCE_CONV]]];
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  MP_TAC(ISPECL
   [`\z. g z * hyperbolic_laplacian (&0) (sg_coeff W D t)
                 (fractional_linear x z)`;
    `Y:real`] HLG_ABSOLUTELY_INTEGRABLE_CUT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `upper_halfplane` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MQI_CONTINUOUS_ON_TRANSLATE THEN
  ASM_SMT_TAC[CONTINUOUS_ON_HYPERBOLIC_LAPLACIAN; SG_COEFF_SMOOTH]);;

(* ------------------------------------------------------------------------- *)
(* Auxiliary facts: exp(a y - e y^2) <= exp((a + 1)^2 / (4 e)) / y for       *)
(* y > 0, so that it tends to 0 along y = n + 1; the mean value inequality   *)
(* for a function of one real variable with a bounded derivative;            *)
(* d0 = 7 (mod 8) is odd and not 0 or 1; the sums km_coeff and sg_coeff with *)
(* the weight of level 32 are invariant under Gamma_0(32); the Gaussian      *)
(* parameter pi v / (32 d0) is positive.                                     *)
(* ------------------------------------------------------------------------- *)

let HLG_EXP_DECAY = prove
 (`!a e y.
        &0 < e /\ &0 < y
        ==> exp(a * y - e * y pow 2) <=
            exp((a + &1) pow 2 / (&4 * e)) * inv y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a * y - e * y pow 2 = ((a + &1) * y - e * y pow 2) + --y`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  REWRITE_TAC[REAL_EXP_POS_LE] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`&1`; `a + &1`; `e:real`; `y:real`] MQI_EXP_BOUND) THEN
    ASM_REWRITE_TAC[REAL_MUL_LID; REAL_ABS_NUM];
    ASM_SMT_TAC[REAL_EXP_NEG; REAL_LE_INV2; REAL_EXP_LE_X]]);;

let HLG_EXP_NULL = prove
 (`!a e c.
        &0 < e
        ==> ((\n. lift(c * exp(a * (&n + &1) - e * (&n + &1) pow 2)))
             --> vec 0) sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_NULL_COMPARISON THEN
  EXISTS_TAC
   `\n. (abs c * exp((a + &1) pow 2 / (&4 * e))) * inv(&n + &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN
    REWRITE_TAC[NORM_LIFT; REAL_ABS_MUL; REAL_ABS_EXP;
                GSYM REAL_MUL_ASSOC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; HLG_EXP_DECAY];
    ASM_SIMP_TAC[LIFT_CMUL; LIM_NULL_CMUL; SEQ_HARMONIC_OFFSET]]);;

let HLG_VECTOR_DERIVATIVE_BOUND = prove
 (`!(f:real^1->real^N) f' a b B.
        drop a <= drop b /\
        (!u. u IN interval[a,b]
             ==> (f has_vector_derivative f' u) (at u) /\ norm(f' u) <= B)
        ==> norm(f b - f a) <= B * (drop b - drop a)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:real^1->real^N`; `f':real^1->real^N`; `interval[a:real^1,b]`; `B:real`]
   VECTOR_DIFFERENTIABLE_BOUND) THEN
  ASM_SIMP_TAC[CONVEX_INTERVAL; HAS_VECTOR_DERIVATIVE_AT_WITHIN] THEN
  DISCH_THEN(MP_TAC o SPECL [`b:real^1`; `a:real^1`]) THEN
  ASM_SIMP_TAC[IN_INTERVAL_1; REAL_LE_REFL; NORM_1; DROP_SUB;
    REAL_ARITH `a <= b ==> abs(b - a) = b - a`]);;

let HLG_CONG_7_MOD_8 = prove
 (`!d0. (d0 == 7) (mod 8) ==> ODD d0 /\ ~(d0 = 0) /\ ~(d0 = 1)`,
  SIMP_TAC[HTL_7_MOD_8]);;

let HLG_KM_WEIGHT_INVARIANT = prove
 (`!d0 r h D t g z.
        ODD d0 /\ squarefree d0 /\
        g IN congruence_subgroup_0 32 /\ z IN upper_halfplane
        ==> km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t
                     (fractional_linear g z) =
            km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t z /\
            sg_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t
                     (fractional_linear g z) =
            sg_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; SUBGROUP_OF_IMP_SUBSET;
                  SUBGROUP_OF_CONGRUENCE_SUBGROUP_0];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\q. Cx(real_of_int(km_weight d0 r h q))`; `D:int`; `t:real`;
    `g:int^2^2`; `z:complex`] SG_COEFF_SUBST) THEN
  MP_TAC(ISPECL
   [`\q. Cx(real_of_int(km_weight d0 r h q))`; `D:int`; `t:real`;
    `g:int^2^2`; `z:complex`] KM_COEFF_SUBST) THEN
  ASM_SIMP_TAC[KM_WEIGHT_SUBST]);;

let HLG_PARAMETER_POS = prove
 (`!d0 v. ~(d0 = 0) /\ &0 < v ==> &0 < pi * v / (&32 * &d0)`,
  ASM_SMT_TAC[REAL_LT_MUL; PI_POS; REAL_LT_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient of the lift is the limit of the sums over a set of        *)
(* representatives of the integrals over the cut domains D_(N+1).            *)
(* ------------------------------------------------------------------------- *)

let HLG_LIFT_COEFF_CUT_LIMIT = prove
 (`!d0 r h n v R.
        squarefree d0 /\ (d0 == 7) (mod 8) /\ &0 < v /\
        FINITE R /\ R SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN R /\
                      g IN right_coset modular_group
                             (congruence_subgroup_0 32) x)
        ==> ((\N. vsum R
                   (\x. integral
                         {z | z IN modular_fundamental_domain /\
                              Im z <= &N + &1}
                         (\z. (tyz_zeta_hat(fractional_linear x z) *
                               km_coeff
                                (\q. Cx(real_of_int(km_weight d0 r h q)))
                                (--(&d0 * n)) (pi * v / (&32 * &d0))
                                (fractional_linear x z)) /
                              Cx(Im z pow 2))))
             --> heegner_lift_coeff d0 r h n v) sequentially`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HLG_CONG_7_MOD_8) THEN
  REWRITE_TAC[heegner_lift_coeff] THEN
  MATCH_MP_TAC MODULAR_QUOTIENT_INTEGRAL_CUT_LIMIT THEN
  ASM_REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[TYZ_ZETA_HAT_INVARIANT; HLG_KM_WEIGHT_INVARIANT];
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC HEEGNER_LIFT_COEFF_INTEGRABLE THEN
    ASM_SIMP_TAC[HLG_PARAMETER_POS] THEN ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The sums over the representatives of the integrals over a cut domain are  *)
(* Lipschitz in the Gaussian parameter t on [t1,t2], with a constant         *)
(* C exp(2 pi Y - e Y^2) that does not depend on h and on the set of         *)
(* representatives: the derivative in t is (1 / (4 pi t)) times the sum of   *)
(* the integrals of Zs(x.z) Lap(sg_coeff W D t)(x.z), which Green's identity *)
(* bounds by the decay of sg_coeff W D t and of its derivative d/dz along    *)
(* the modular group.                                                        *)
(* ------------------------------------------------------------------------- *)

let HLG_CUT_SUM_LIPSCHITZ = prove
 (`!d0 r D t1 t2.
        squarefree d0 /\ (d0 == 7) (mod 8) /\ &0 < t1 /\ t1 <= t2
        ==> ?C e. &0 < e /\
                  !h R Y t t'.
                     FINITE R /\ R SUBSET group_carrier modular_group /\
                     (!g. g IN group_carrier modular_group
                          ==> ?!x. x IN R /\
                                   g IN right_coset modular_group
                                          (congruence_subgroup_0 32) x) /\
                     &1 <= Y /\ t1 <= t /\ t <= t' /\ t' <= t2
                     ==> norm(vsum R
                               (\x. integral
                                     {z | z IN modular_fundamental_domain /\
                                          Im z <= Y}
                                     (\z. (tyz_zeta_hat
                                            (fractional_linear x z) *
                                           km_coeff
                                            (\q. Cx(real_of_int
                                                     (km_weight d0 r h q)))
                                            D t' (fractional_linear x z)) /
                                          Cx(Im z pow 2))) -
                              vsum R
                               (\x. integral
                                     {z | z IN modular_fundamental_domain /\
                                          Im z <= Y}
                                     (\z. (tyz_zeta_hat
                                            (fractional_linear x z) *
                                           km_coeff
                                            (\q. Cx(real_of_int
                                                     (km_weight d0 r h q)))
                                            D t (fractional_linear x z)) /
                                          Cx(Im z pow 2)))) <=
                         C * exp(&2 * pi * Y - e * Y pow 2) * (t' - t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HLG_CONG_7_MOD_8) THEN
  X_CHOOSE_THEN `K:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "green"))
    GREEN_GAMMA0_32_CUT THEN
  MP_TAC(SPEC_ALL KM_COEFF_CUSP_ROUTE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `e:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cusp")))) THEN
  MAP_EVERY EXISTS_TAC [`inv(&4 * pi * t1) * K * C`; `e:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\u. vsum R
          (\x. integral
                {z | z IN modular_fundamental_domain /\ Im z <= Y}
                (\z. (tyz_zeta_hat(fractional_linear x z) *
                      km_coeff (\q. Cx(real_of_int(km_weight d0 r h q)))
                               D (drop u) (fractional_linear x z)) /
                     Cx(Im z pow 2)))`;
    `\u. Cx(inv(&4 * pi * drop u)) *
         vsum R
          (\x. integral
                {z | z IN modular_fundamental_domain /\ Im z <= Y}
                (\z. (tyz_zeta_hat(fractional_linear x z) *
                      hyperbolic_laplacian (&0)
                       (sg_coeff (\q. Cx(real_of_int(km_weight d0 r h q)))
                                 D (drop u))
                       (fractional_linear x z)) /
                     Cx(Im z pow 2)))`;
    `lift t`; `lift t'`;
    `(inv(&4 * pi * t1) * K * C) * exp(&2 * pi * Y - e * Y pow 2)`]
   HLG_VECTOR_DERIVATIVE_BOUND) THEN
  REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1; GSYM REAL_MUL_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `u:real^1` THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
    MATCH_MP_TAC HLG_HAS_VECTOR_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\z. tyz_zeta_hat(fractional_linear x z)`;
      `\q. Cx(real_of_int(km_weight d0 r h q))`; `&1`; `D:int`;
      `x:int^2^2`; `Y:real`; `drop u`] HLG_KM_COEFF_CUT_DERIVATIVE) THEN
    ASM_SMT_TAC[LIFT_DROP; KM_WEIGHT_BOUND; CONTINUOUS_ON_SUBSET;
      TYZ_ZETA_HAT_CONTINUOUS_FRACTIONAL_LINEAR;
      MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_LE_INV_EQ; REAL_ABS_POS; NORM_POS_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [ASM_SMT_TAC[REAL_LT_MUL; PI_POS];
        MATCH_MP_TAC(REAL_ARITH `a <= b ==> a <= abs b`) THEN
        REWRITE_TAC[REAL_ARITH
         `&4 * pi * t1 <= &4 * pi * u <=> &0 <= pi * (u - t1)`] THEN
        ASM_SMT_TAC[REAL_LE_MUL; PI_POS]];
      USE_THEN "green" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC[SG_COEFF_SMOOTH; KM_WEIGHT_BOUND];
        ASM_SIMP_TAC[HLG_KM_WEIGHT_INVARIANT];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        REMOVE_THEN "cusp" (MP_TAC o SPECL
         [`h:int`; `x:int^2^2`; `drop u`; `z:complex`]) THEN
        ASM_SMT_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* The independence of v: the difference of the coefficients at v <= v' is   *)
(* the limit of the differences of the sums over the cut domains D_(N+1),    *)
(* which are at most C (t' - t) exp(2 pi (N + 1) - e (N + 1)^2).             *)
(* ------------------------------------------------------------------------- *)

let HLG_LIFT_COEFF_CONSTANT_LE = prove
 (`!d0 r h n v v'.
        squarefree d0 /\ (d0 == 7) (mod 8) /\ &0 < v /\ v <= v'
        ==> heegner_lift_coeff d0 r h n v = heegner_lift_coeff d0 r h n v'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HLG_CONG_7_MOD_8) THEN
  MP_TAC(SPEC `congruence_subgroup_0 32`
    MODULAR_COSET_REPRESENTATIVES_EXIST) THEN
  SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
    FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0; ARITH_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `R:int^2^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < v'` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `pi * v / (&32 * &d0) <= pi * v' / (&32 * &d0)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; PI_POS_LE; REAL_LE_DIV2_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`d0:num`; `r:int`; `--(&d0 * n):int`; `pi * v / (&32 * &d0)`;
    `pi * v' / (&32 * &d0)`] HLG_CUT_SUM_LIPSCHITZ) THEN
  ASM_SIMP_TAC[HLG_PARAMETER_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `e:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lip")))) THEN
  ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ONCE_REWRITE_TAC[GSYM VECTOR_SUB_EQ] THEN
  MP_TAC(CONJ
   (SPECL [`d0:num`; `r:int`; `h:int`; `n:int`; `v':real`;
           `R:int^2^2->bool`] HLG_LIFT_COEFF_CUT_LIMIT)
   (SPEC_ALL HLG_LIFT_COEFF_CUT_LIMIT)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE
   [TRIVIAL_LIMIT_SEQUENTIALLY; IMP_CONJ] (ISPEC `sequentially` LIM_UNIQUE)) o
   MATCH_MP LIM_SUB) THEN
  MATCH_MP_TAC LIM_NULL_COMPARISON THEN
  EXISTS_TAC
   `\N. (C * (pi * v' / (&32 * &d0) - pi * v / (&32 * &d0))) *
        exp((&2 * pi) * (&N + &1) - e * (&N + &1) pow 2)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `N:num` THEN
    REWRITE_TAC[] THEN
    REMOVE_THEN "lip" (MP_TAC o SPECL
     [`h:int`; `R:int^2^2->bool`; `&N + &1`; `pi * v / (&32 * &d0)`;
      `pi * v' / (&32 * &d0)`]) THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC HLG_EXP_NULL THEN ASM_REWRITE_TAC[]]);;

let HEEGNER_LIFT_COEFF_CONSTANT = prove
 (`!d0 r h n v v'.
        squarefree d0 /\ (d0 == 7) (mod 8) /\ &0 < v /\ &0 < v'
        ==> heegner_lift_coeff d0 r h n v = heegner_lift_coeff d0 r h n v'`,
  REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `v <= v' \/ v' <= v`) THENL
   [ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC HLG_LIFT_COEFF_CONSTANT_LE THEN ASM_REWRITE_TAC[]);;
