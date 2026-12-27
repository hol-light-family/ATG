(* ========================================================================= *)
(* The theta lift of the completed zeta function on X_0(32): the integral of *)
(* tyz_zeta_hat against the theta kernel of level 32 over the quotient of    *)
(* the upper half-plane by Gamma_0(32), its transformation laws and its      *)
(* Fourier coefficients.                                                     *)
(*                                                                           *)
(* Let d0 be squarefree with d0 = 7 (mod 8), r an integer, and for an        *)
(* integer h let theta_km d0 r h w z be the theta kernel of Kudla-Millson    *)
(* type of Congruent/kmkernel.ml: the kernel theta_km_gen of scale 128 d0    *)
(* whose weight km_weight d0 r h is the genus character of -d0 on the forms  *)
(* (a,b,c) with 32 | a and b = r h (mod 64), and 0 on the other forms. It is *)
(* invariant under G = congruence_subgroup_0 32 in the variable z. With the  *)
(* integral over the quotient of the upper half-plane by G for the measure   *)
(* dx dy / y^2 (modular_quotient_integral of Modular/quotient_integral.ml),  *)
(*                                                                           *)
(*   heegner_theta_lift d0 r h w    the integral of                          *)
(*                          tyz_zeta_hat z * theta_km d0 r h w z             *)
(*   heegner_lift_coeff d0 r h n v  the integral of tyz_zeta_hat z times the *)
(*                          sum km_coeff of the weight km_weight d0 r h over *)
(*                          the forms of discriminant -d0 n, with the        *)
(*                          Gaussian parameter pi v / (32 d0)                *)
(*                                                                           *)
(* Along every element of the modular group the function tyz_zeta_hat grows  *)
(* at most like exp(2 pi y), while the kernel and its sums over the forms of *)
(* one discriminant decay like exp(-e y^2): the integrals converge           *)
(* absolutely.                                                               *)
(*                                                                           *)
(* Main results (d0 squarefree, d0 = 7 (mod 8), w in the upper half-plane):  *)
(*   HEEGNER_THETA_LIFT_INTEGRABLE, HEEGNER_LIFT_COEFF_INTEGRABLE: the       *)
(*     translates of the two integrands by the elements of the modular group *)
(*     are absolutely integrable over the standard fundamental domain.       *)
(*   HEEGNER_LIFT_COEFF_REPRESENTATIVES: heegner_lift_coeff is the sum of    *)
(*     the integrals of these translates over any set of representatives of  *)
(*     the cosets G x.                                                       *)
(*   HEEGNER_THETA_LIFT_CONTINUOUS: the lift is continuous in w.             *)
(*   HEEGNER_THETA_LIFT_AUTOMORPHIC: if r^2 = -d0 (mod 128), the lift has    *)
(*     the period 64 in h and the two laws of a vector valued form of weight *)
(*     3/2 for the Weil representation of Z/64 with the form x^2 / 128       *)
(*     (dweil_automorphic 32 (&3) of Modular/weil_representation.ml).        *)
(*   HEEGNER_THETA_LIFT_PERIODIC: then it has the period 128 in w.           *)
(*   HEEGNER_THETA_LIFT_FOURIER: then the n-th Fourier coefficient of        *)
(*     w |-> heegner_theta_lift d0 r h (128 w) on the horocycle Im w = y is  *)
(*     exp(-2 pi n y) heegner_lift_coeff d0 r h n (128 y); so                *)
(*     heegner_lift_coeff d0 r h n v is the coefficient of e(n w / 128),     *)
(*     e(x) = exp(2 pi i x), of the lift at the height v = Im w.             *)
(*                                                                           *)
(* Method. The laws of the kernel in w (THETA_KM_PERIODIC,                   *)
(* THETA_KM_TRANSLATION of Congruent/kmkernel.ml and THETA_KM_INVERSION of   *)
(* Congruent/kmslaw.ml) are integrated against tyz_zeta_hat: the operators T *)
(* and S of the Weil representation are finite linear combinations with      *)
(* constant coefficients, and these commute with the integral                *)
(* (HTL_LIFT_LMUL, HTL_LIFT_VSUM). Continuity in w and the exchange of the   *)
(* integral over the quotient with the integral over a horocycle are         *)
(* MODULAR_QUOTIENT_INTEGRAL_CONTINUOUS_ON and                               *)
(* MODULAR_QUOTIENT_INTEGRAL_HOROCYCLE_COEFFICIENT, under the bound          *)
(* C exp(2 pi y - e y^2) for the integrand along the modular group that      *)
(* holds uniformly for Im w in a compact interval (HTL_THETA_BOUND, from     *)
(* TYZ_ZETA_HAT_GROWTH_CUSPS of Congruent/zetahatcusps.ml and KM_CUSP of     *)
(* Congruent/kmcusp.ml). The Fourier coefficients of the kernel in w are     *)
(* those of THETA_KM_GEN_HOROCYCLE_COEFFICIENT                               *)
(* (Modular/ternary_theta_fourier.ml) for the scale m = 128 d0 and k = d0:   *)
(* the weight vanishes on the forms whose discriminant is not divisible by   *)
(* d0 (KM_WEIGHT_DISC), m / k = 128, and 4 pi y / d0 = pi (128 y) / (32 d0). *)
(*                                                                           *)
(* Sources: J. H. Bruinier and J. Funke, Traces of CM values of modular      *)
(* functions (Journal fuer die reine und angewandte Mathematik 594, 2006),   *)
(* sections 3 and 4, for the theta lift and its Fourier expansion; C. Alfes  *)
(* and S. Ehlen, Twisted traces of CM values of weak Maass forms (Journal of *)
(* Number Theory 133, 2013), for the twisted vector valued lift; C. Alfes,   *)
(* M. Griffin, K. Ono and L. Rolen, Weierstrass mock modular forms and       *)
(* elliptic curves (Research in Number Theory 1, 2015), for the function     *)
(* tyz_zeta_hat and its lift.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 21 of the 22 theorems of this file are kept.  *)

needs "Modular/quotient_integral.ml";;
needs "Modular/ternary_theta_fourier.ml";;
needs "Congruent/kmkernel.ml";;
needs "Congruent/kmcusp.ml";;
needs "Congruent/kmslaw.ml";;
needs "Congruent/heegnertraces.ml";;
needs "Congruent/zetahat32.ml";;
needs "Congruent/zetahatcusps.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The definitions.                                                          *)
(* ------------------------------------------------------------------------- *)

let heegner_theta_lift = new_definition
 `heegner_theta_lift (d0:num) (r:int) (h:int) (w:complex) =
        modular_quotient_integral (congruence_subgroup_0 32)
          (\z. tyz_zeta_hat z * theta_km d0 r h w z)`;;

let heegner_lift_coeff = new_definition
 `heegner_lift_coeff (d0:num) (r:int) (h:int) (n:int) (v:real) =
        modular_quotient_integral (congruence_subgroup_0 32)
          (\z. tyz_zeta_hat z *
               km_coeff (\q. Cx(real_of_int(km_weight d0 r h q)))
                        (--(&d0 * n)) (pi * v / (&32 * &d0)) z)`;;

(* ------------------------------------------------------------------------- *)
(* Numbers d = 7 (mod 8).                                                    *)
(* ------------------------------------------------------------------------- *)

let HTL_7_MOD_8 = prove
 (`!d. (d == 7) (mod 8)
       ==> ODD d /\ ~(d = 0) /\ ~(d = 1) /\ (d == 3) (mod 4)`,
  ASM_SMT_TAC[HTRACE_7_MOD_8; KMSLAW_3_MOD_4; CONG]);;

(* ------------------------------------------------------------------------- *)
(* Continuity. A jointly continuous function of two variables composed with  *)
(* two continuous maps; the kernel in each variable, and the sums over the   *)
(* forms of one discriminant in z.                                           *)
(* ------------------------------------------------------------------------- *)

let HTL_CONTINUOUS_ON_PCROSS_COMPOSE = prove
 (`!(f:real^M->real^N->real^P) (a:real^Q->real^M) (b:real^Q->real^N) s t u.
        (\p. f (fstcart p) (sndcart p)) continuous_on (s PCROSS t) /\
        a continuous_on u /\ b continuous_on u /\
        (!x. x IN u ==> a x IN s /\ b x IN t)
        ==> (\x. f (a x) (b x)) continuous_on u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^Q. (f:real^M->real^N->real^P) (a x) (b x)) =
    (\p. f (fstcart p) (sndcart p)) o (\x. pastecart (a x) (b x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_PASTECART] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `(s:real^M->bool) PCROSS (t:real^N->bool)` THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS]);;

let HTL_THETA_KM_CONTINUOUS = prove
 (`!d0 r h. ~(d0 = 0)
            ==> (\p. theta_km d0 r h (fstcart p) (sndcart p)) continuous_on
                (upper_halfplane PCROSS upper_halfplane)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[theta_km] THEN
  ASM_SMT_TAC[THETA_KM_GEN_CONTINUOUS; KM_WEIGHT_BOUND]);;

let HTL_THETA_KM_CONTINUOUS_Z = prove
 (`!d0 r h w. ~(d0 = 0) /\ w IN upper_halfplane
              ==> theta_km d0 r h w continuous_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`theta_km d0 r h`; `\z:complex. (w:complex)`; `\z:complex. z`;
    `upper_halfplane`; `upper_halfplane`; `upper_halfplane`]
   HTL_CONTINUOUS_ON_PCROSS_COMPOSE) THEN
  ASM_SIMP_TAC[HTL_THETA_KM_CONTINUOUS; CONTINUOUS_ON_CONST;
               CONTINUOUS_ON_ID; ETA_AX]);;

let HTL_THETA_KM_CONTINUOUS_W = prove
 (`!d0 r h z. ~(d0 = 0) /\ z IN upper_halfplane
              ==> (\w. theta_km d0 r h w z) continuous_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`theta_km d0 r h`; `\w:complex. w`; `\w:complex. (z:complex)`;
    `upper_halfplane`; `upper_halfplane`; `upper_halfplane`]
   HTL_CONTINUOUS_ON_PCROSS_COMPOSE) THEN
  ASM_SIMP_TAC[HTL_THETA_KM_CONTINUOUS; CONTINUOUS_ON_CONST;
               CONTINUOUS_ON_ID]);;

let HTL_KM_COEFF_CONTINUOUS_Z = prove
 (`!d0 r h D t.
        &0 < t
        ==> km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t
            continuous_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(u:real^1) z.
        km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D (drop u) z`;
    `\z:complex. lift t`; `\z:complex. z`; `{u:real^1 | &0 < drop u}`;
    `upper_halfplane`; `upper_halfplane`]
   HTL_CONTINUOUS_ON_PCROSS_COMPOSE) THEN
  ASM_REWRITE_TAC[LIFT_DROP; IN_ELIM_THM; CONTINUOUS_ON_CONST;
                  CONTINUOUS_ON_ID; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC KM_COEFF_CONTINUOUS THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[KM_WEIGHT_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* The bounds along the modular group on the standard fundamental domain,    *)
(* where 1/2 <= y: the function tyz_zeta_hat is at most C1 exp(2 pi y), the  *)
(* kernel and its coefficient sums are at most C2 exp(-e y^2), uniformly for *)
(* Im w and for the Gaussian parameter in a compact interval.                *)
(* ------------------------------------------------------------------------- *)

let HTL_THETA_BOUND = prove
 (`!d0 r v1 v2.
        squarefree d0 /\ (d0 == 7) (mod 8) /\ &0 < v1 /\ v1 <= v2
        ==> ?C e. &0 < e /\
                  !h w x z.
                     v1 <= Im w /\ Im w <= v2 /\
                     x IN group_carrier modular_group /\
                     z IN modular_fundamental_domain
                     ==> norm(tyz_zeta_hat(fractional_linear x z) *
                              theta_km d0 r h w (fractional_linear x z)) <=
                         C * exp((&2 * pi) * Im z - e * Im z pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTL_7_MOD_8) THEN
  MP_TAC(SPEC `&1 / &2` TYZ_ZETA_HAT_GROWTH_CUSPS) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL KM_CUSP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real`
   (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`C1 * C2:real`; `e:real`] THEN
  ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF; COMPLEX_NORM_MUL; real_sub;
    REAL_EXP_ADD; REAL_LE_MUL2; NORM_POS_LE; REAL_MUL_ASSOC]);;

let HTL_COEFF_BOUND = prove
 (`!d0 r D t1 t2.
        squarefree d0 /\ (d0 == 7) (mod 8) /\ &0 < t1 /\ t1 <= t2
        ==> ?C e. &0 < e /\
                  !h t x z.
                     t1 <= t /\ t <= t2 /\
                     x IN group_carrier modular_group /\
                     z IN modular_fundamental_domain
                     ==> norm(tyz_zeta_hat(fractional_linear x z) *
                              km_coeff
                               (\q. Cx(real_of_int(km_weight d0 r h q)))
                               D t (fractional_linear x z)) <=
                         C * exp((&2 * pi) * Im z - e * Im z pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTL_7_MOD_8) THEN
  MP_TAC(SPEC `&1 / &2` TYZ_ZETA_HAT_GROWTH_CUSPS) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL KM_COEFF_CUSP_ROUTE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real`
   (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`C1 * C2:real`; `e:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; real_sub; REAL_EXP_ADD] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `(c1 * c2) * e1 * e2 = (c1 * e1) * (c2 * e2):real`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE;
    GSYM REAL_MUL_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* The integrals converge absolutely.                                        *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_THETA_LIFT_INTEGRABLE = prove
 (`!d0 r h w x.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        w IN upper_halfplane /\ x IN group_carrier modular_group
        ==> (\z. (tyz_zeta_hat(fractional_linear x z) *
                  theta_km d0 r h w (fractional_linear x z)) /
                 Cx(Im z pow 2))
            absolutely_integrable_on modular_fundamental_domain`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTL_7_MOD_8) THEN
  MP_TAC(SPECL [`d0:num`; `r:int`; `Im w`; `Im w`] HTL_THETA_BOUND) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; GSYM IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real`
   (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`\z. tyz_zeta_hat z * theta_km d0 r h w z`; `x:int^2^2`; `C:real`;
    `&2 * pi`; `e:real`] MQI_ABSOLUTELY_INTEGRABLE_TRANSLATE) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; CONTINUOUS_ON_COMPLEX_MUL;
    TYZ_ZETA_HAT_CONTINUOUS; HTL_THETA_KM_CONTINUOUS_Z; ETA_AX]);;

let HEEGNER_LIFT_COEFF_INTEGRABLE = prove
 (`!d0 r h D t x.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        &0 < t /\ x IN group_carrier modular_group
        ==> (\z. (tyz_zeta_hat(fractional_linear x z) *
                  km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t
                           (fractional_linear x z)) /
                 Cx(Im z pow 2))
            absolutely_integrable_on modular_fundamental_domain`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d0:num`; `r:int`; `D:int`; `t:real`; `t:real`]
    HTL_COEFF_BOUND) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real`
   (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`\z. tyz_zeta_hat z *
         km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t z`;
    `x:int^2^2`; `C:real`; `&2 * pi`; `e:real`]
   MQI_ABSOLUTELY_INTEGRABLE_TRANSLATE) THEN
  ASM_SIMP_TAC[REAL_LE_REFL; CONTINUOUS_ON_COMPLEX_MUL;
    TYZ_ZETA_HAT_CONTINUOUS; HTL_KM_COEFF_CONTINUOUS_Z; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The coefficient as a sum over a set of representatives of the cosets of   *)
(* Gamma_0(32): its integrand is invariant under Gamma_0(32), since the      *)
(* weight is invariant under the substitutions of Gamma_0(32).               *)
(* ------------------------------------------------------------------------- *)

let HTL_KM_COEFF_INVARIANT = prove
 (`!d0 r h D t g z.
        ODD d0 /\ squarefree d0 /\
        g IN congruence_subgroup_0 32 /\ z IN upper_halfplane
        ==> km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t
                     (fractional_linear g z) =
            km_coeff (\q. Cx(real_of_int(km_weight d0 r h q))) D t z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `g IN group_carrier modular_group` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; SUBGROUP_OF_IMP_SUBSET;
                  SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\q. Cx(real_of_int(km_weight d0 r h q))`; `D:int`; `t:real`;
    `g:int^2^2`; `z:complex`] KM_COEFF_SUBST) THEN
  ASM_SIMP_TAC[KM_WEIGHT_SUBST]);;

let HEEGNER_LIFT_COEFF_REPRESENTATIVES = prove
 (`!d0 r h n v R.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        FINITE R /\ R SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN R /\
                      g IN right_coset modular_group
                             (congruence_subgroup_0 32) x)
        ==> heegner_lift_coeff d0 r h n v =
            vsum R
             (\x. integral modular_fundamental_domain
                   (\z. (tyz_zeta_hat(fractional_linear x z) *
                         km_coeff (\q. Cx(real_of_int(km_weight d0 r h q)))
                                  (--(&d0 * n)) (pi * v / (&32 * &d0))
                                  (fractional_linear x z)) /
                        Cx(Im z pow 2)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTL_7_MOD_8) THEN
  REWRITE_TAC[heegner_lift_coeff] THEN
  MATCH_MP_TAC MODULAR_QUOTIENT_INTEGRAL_REPRESENTATIVES THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0; TYZ_ZETA_HAT_INVARIANT;
    HTL_KM_COEFF_INVARIANT]);;

(* ------------------------------------------------------------------------- *)
(* Finite linear combinations with constant coefficients commute with the    *)
(* integral over the quotient; for the lift, in the index h.                 *)
(* ------------------------------------------------------------------------- *)

let HTL_QUOTIENT_INTEGRAL_COMBINATION = prove
 (`!G (k:A->bool) (c:A->complex) (f:A->complex->complex).
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ FINITE k /\
        (!i x. i IN k /\ x IN group_carrier modular_group
               ==> (\z. f i (fractional_linear x z) / Cx(Im z pow 2))
                   integrable_on modular_fundamental_domain)
        ==> modular_quotient_integral G (\z. vsum k (\i. c i * f i z)) =
            vsum k (\i. c i * modular_quotient_integral G (f i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`G:int^2^2->bool`; `k:A->bool`;
    `\(i:A) (z:complex). (c:A->complex) i * f i z`]
   MODULAR_QUOTIENT_INTEGRAL_VSUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC INTEGRABLE_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[GSYM complex_div];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[VSUM_EQ; MODULAR_QUOTIENT_INTEGRAL_LMUL]);;

let HTL_LIFT_VSUM = prove
 (`!d0 r w (k:A->bool) (c:A->complex) (j:A->int).
        squarefree d0 /\ (d0 == 7) (mod 8) /\ w IN upper_halfplane /\
        FINITE k
        ==> modular_quotient_integral (congruence_subgroup_0 32)
              (\z. vsum k (\i. c i * (tyz_zeta_hat z *
                                      theta_km d0 r (j i) w z))) =
            vsum k (\i. c i * heegner_theta_lift d0 r (j i) w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[heegner_theta_lift] THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_0 32`; `k:A->bool`; `c:A->complex`;
    `\(i:A) z. tyz_zeta_hat z * theta_km d0 r (j i) w z`]
   HTL_QUOTIENT_INTEGRAL_COMBINATION) THEN
  ASM_SMT_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
    FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
      ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; HEEGNER_THETA_LIFT_INTEGRABLE]);;

let HTL_LIFT_LMUL = prove
 (`!d0 r h w c.
        squarefree d0 /\ (d0 == 7) (mod 8) /\ w IN upper_halfplane
        ==> modular_quotient_integral (congruence_subgroup_0 32)
              (\z. c * (tyz_zeta_hat z * theta_km d0 r h w z)) =
            c * heegner_theta_lift d0 r h w`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[heegner_theta_lift;
    MODULAR_QUOTIENT_INTEGRAL_LMUL; SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
    FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0;
      ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; HEEGNER_THETA_LIFT_INTEGRABLE]);;

(* ------------------------------------------------------------------------- *)
(* The lift is continuous: near a point w0 the heights Im w stay in the      *)
(* interval from Im w0 / 2 to 2 Im w0, where the integrand is dominated.     *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_THETA_LIFT_CONTINUOUS = prove
 (`!d0 r h. squarefree d0 /\ (d0 == 7) (mod 8)
            ==> heegner_theta_lift d0 r h continuous_on upper_halfplane`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTL_7_MOD_8) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UPPER_HALFPLANE] THEN
  X_GEN_TAC `w0:complex` THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_TAC THEN
  ABBREV_TAC `s = {w | Im w > Im w0 / &2} INTER {w | Im w < &2 * Im w0}` THEN
  SUBGOAL_THEN `open(s:complex->bool) /\ w0 IN s` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN
    SIMP_TAC[OPEN_INTER; OPEN_HALFSPACE_IM_GT; OPEN_HALFSPACE_IM_LT; IN_INTER;
      IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `heegner_theta_lift d0 r h continuous_on s` MP_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT]] THEN
  SUBGOAL_THEN
   `!w. w IN s
        ==> Im w0 / &2 <= Im w /\ Im w <= &2 * Im w0 /\ w IN upper_halfplane`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`d0:num`; `r:int`; `Im w0 / &2`; `&2 * Im w0`]
    HTL_THETA_BOUND) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real`
   (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_0 32`;
    `\w z. tyz_zeta_hat z * theta_km d0 r h w z`; `s:complex->bool`;
    `C:real`; `&2 * pi`; `e:real`]
   MODULAR_QUOTIENT_INTEGRAL_CONTINUOUS_ON) THEN
  REWRITE_TAC[GSYM heegner_theta_lift; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
               FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0; ARITH_EQ] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[HTL_THETA_KM_CONTINUOUS_W; SUBSET];
    ASM_SIMP_TAC[CONTINUOUS_ON_COMPLEX_MUL; TYZ_ZETA_HAT_CONTINUOUS;
      HTL_THETA_KM_CONTINUOUS_Z; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* The laws of the lift: it has the period 64 in h, and                      *)
(* transforms under w -> w + 1 and w -> -1 / w by the operators T and S of   *)
(* the Weil representation with the weight 3/2; so it has the period 128 in  *)
(* w.                                                                        *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_THETA_LIFT_AUTOMORPHIC = prove
 (`!d0 r. squarefree d0 /\ (d0 == 7) (mod 8) /\
          (r pow 2 == -- &d0) (mod &128)
          ==> dweil_automorphic 32 (&3) (heegner_theta_lift d0 r)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTL_7_MOD_8) THEN
  REWRITE_TAC[dweil_automorphic; COMPLEX_ZPOW_NUM] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; heegner_theta_lift] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[THETA_KM_PERIODIC];
    MAP_EVERY X_GEN_TAC [`h:int`; `w:complex`] THEN DISCH_TAC THEN
    REWRITE_TAC[dweil_t] THEN
    GEN_REWRITE_TAC LAND_CONV [heegner_theta_lift] THEN
    TRANS_TAC EQ_TRANS
     `modular_quotient_integral (congruence_subgroup_0 32)
        (\z. cexp(Cx(&2) * Cx pi * ii *
                  Cx(real_of_int(h pow 2) / &(4 * 32))) *
             (tyz_zeta_hat z * theta_km d0 r h w z))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_QUOTIENT_INTEGRAL_EQ THEN
      REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[THETA_KM_TRANSLATION; dweil_t] THEN
      CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC HTL_LIFT_LMUL THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`h:int`; `w:complex`] THEN DISCH_TAC THEN
    REWRITE_TAC[dweil_s] THEN
    GEN_REWRITE_TAC LAND_CONV [heegner_theta_lift] THEN
    ABBREV_TAC
     `K = cexp(--(Cx pi * ii / Cx(&4))) / Cx(sqrt(&(2 * 32)))` THEN
    TRANS_TAC EQ_TRANS
     `modular_quotient_integral (congruence_subgroup_0 32)
        (\z. vsum (0..2 * 32 - 1)
               (\j. (csqrt w pow 3 * K *
                     cexp(--(Cx(&2) * Cx pi * ii *
                             Cx(real_of_int(&j * h) / &(2 * 32))))) *
                    (tyz_zeta_hat z * theta_km d0 r (&j) w z)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC MODULAR_QUOTIENT_INTEGRAL_EQ THEN
      REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[THETA_KM_INVERSION; dweil_s; GSYM VSUM_COMPLEX_LMUL;
        FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[HTL_LIFT_VSUM; FINITE_NUMSEG; GSYM VSUM_COMPLEX_LMUL] THEN
      MATCH_MP_TAC VSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC COMPLEX_RING]]);;

let HEEGNER_THETA_LIFT_PERIODIC = prove
 (`!d0 r h w. squarefree d0 /\ (d0 == 7) (mod 8) /\
              (r pow 2 == -- &d0) (mod &128) /\ w IN upper_halfplane
              ==> heegner_theta_lift d0 r h (w + Cx(&128)) =
                  heegner_theta_lift d0 r h w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`32`; `&3:int`; `heegner_theta_lift d0 r`; `h:int`; `&128:int`;
    `w:complex`] DWEIL_AUTOMORPHIC_TRANSLATION) THEN
  ASM_SMT_TAC[HEEGNER_THETA_LIFT_AUTOMORPHIC; CEXP_2PI_II_INT;
    COMPLEX_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The Fourier coefficients of the lift: the integral over the quotient is   *)
(* exchanged with the integral over the horocycle, and the coefficients of   *)
(* the kernel are those of the general kernel of scale 128 d0 whose weight   *)
(* lives on the discriminants divisible by d0.                               *)
(* ------------------------------------------------------------------------- *)

let HEEGNER_THETA_LIFT_FOURIER = prove
 (`!d0 r h n y.
        squarefree d0 /\ (d0 == 7) (mod 8) /\
        (r pow 2 == -- &d0) (mod &128) /\ &0 < y
        ==> horocycle_coefficient
              (\w. heegner_theta_lift d0 r h (Cx(&128) * w)) n y =
            Cx(exp(--(&2 * pi * real_of_int n * y))) *
            heegner_lift_coeff d0 r h n (&128 * y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HTL_7_MOD_8) THEN
  REWRITE_TAC[heegner_theta_lift; heegner_lift_coeff] THEN
  MP_TAC(SPECL [`d0:num`; `r:int`; `&128 * y`; `&128 * y`]
    HTL_THETA_BOUND) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real`
   (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL
   [`congruence_subgroup_0 32`;
    `\w z. tyz_zeta_hat z * theta_km d0 r h (Cx(&128) * w) z`;
    `n:int`; `y:real`; `C:real`; `&2 * pi`; `e:real`]
   MODULAR_QUOTIENT_INTEGRAL_HOROCYCLE_COEFFICIENT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0; ARITH_EQ] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART] THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `upper_halfplane` THEN
        ASM_SIMP_TAC[TYZ_ZETA_HAT_CONTINUOUS; SUBSET; FORALL_IN_IMAGE;
          FORALL_PASTECART; PASTECART_IN_PCROSS; SNDCART_PASTECART];
        MP_TAC(ISPECL
         [`theta_km d0 r h`;
          `\p:real^(2,2)finite_sum. Cx(&128) * fstcart p`;
          `\p:real^(2,2)finite_sum. sndcart p`;
          `upper_halfplane`; `upper_halfplane`;
          `upper_halfplane PCROSS upper_halfplane`]
         HTL_CONTINUOUS_ON_PCROSS_COMPOSE) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[HTL_THETA_KM_CONTINUOUS; CONTINUOUS_ON_COMPLEX_LMUL;
                     LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; LINEAR_SNDCART;
                     ETA_AX] THEN
        REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS;
                    FSTCART_PASTECART; SNDCART_PASTECART;
                    IN_UPPER_HALFPLANE; IM_MUL_CX] THEN
        ASM_SMT_TAC[]];
      ASM_SMT_TAC[IM_MUL_CX]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&0 < &d0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LT; LT_NZ]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `modular_quotient_integral (congruence_subgroup_0 32)
      (\z. Cx(exp(--(&2 * pi * real_of_int n * y))) *
           (tyz_zeta_hat z *
            km_coeff (\q. Cx(real_of_int(km_weight d0 r h q)))
                     (--(&d0 * n)) (pi * (&128 * y) / (&32 * &d0)) z))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC MODULAR_QUOTIENT_INTEGRAL_EQ THEN
    REWRITE_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0] THEN
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\w. theta_km d0 r h (Cx(&128) * w) z`; `tyz_zeta_hat z`; `n:int`;
      `y:real`] HOROCYCLE_COEFFICIENT_LMUL) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`theta_km d0 r h`; `\w:complex. Cx(&128) * w`;
        `\w:complex. (z:complex)`; `upper_halfplane`; `upper_halfplane`;
        `upper_halfplane`] HTL_CONTINUOUS_ON_PCROSS_COMPOSE) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[HTL_THETA_KM_CONTINUOUS; CONTINUOUS_ON_COMPLEX_LMUL;
                   CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST] THEN
      ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_MUL_CX];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL
     [`&128 * &d0`; `d0:num`; `\q. Cx(real_of_int(km_weight d0 r h q))`;
      `&1`; `n:int`; `y:real`; `z:complex`]
     THETA_KM_GEN_HOROCYCLE_COEFFICIENT) THEN
    ASM_SIMP_TAC[KM_WEIGHT_BOUND; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
    ANTS_TAC THENL
     [X_GEN_TAC `q:int#int#int` THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL KM_WEIGHT_DISC) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SMT_TAC[];
        DISCH_THEN(X_CHOOSE_THEN `d:int` (SUBST1_TAC o CONJUNCT1)) THEN
        CONV_TAC INTEGER_RULE];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `(&128 * &d0) / &d0 = &128 /\
      &4 * pi * y / &d0 = pi * (&128 * y) / (&32 * &d0)`
     (fun th -> REWRITE_TAC[th; GSYM theta_km])
    THENL
     [UNDISCH_TAC `&0 < &d0` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING;
    MATCH_MP_TAC MODULAR_QUOTIENT_INTEGRAL_LMUL THEN
    ASM_SIMP_TAC[SUBGROUP_OF_CONGRUENCE_SUBGROUP_0;
                 FINITE_GROUP_COSETS_CONGRUENCE_SUBGROUP_0; ARITH_EQ] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC HEEGNER_LIFT_COEFF_INTEGRABLE THEN ASM_SMT_TAC[REAL_LT_MUL;
      PI_POS; REAL_LT_DIV]]);;
