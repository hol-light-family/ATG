(* ========================================================================= *)
(* Integrals over the standard fundamental domain of the coefficient sums    *)
(* of the theta kernel of Kudla and Millson, and their limits for a large    *)
(* Gaussian parameter.                                                       *)
(*                                                                           *)
(* For a weight W on the integral binary quadratic forms q = (a,b,c), an     *)
(* integer D and t > 0, km_coeff W D t z (Modular/ternary_theta.ml) is the   *)
(* sum over the forms of discriminant D of W q * km_schwartz t q z: the      *)
(* part of discriminant D of the theta kernel of Kudla and Millson with the  *)
(* weight W and the Gaussian parameter t. Below, F is the standard           *)
(* fundamental domain modular_fundamental_domain of the modular group, s is  *)
(* a Lebesgue measurable subset of F, f is a continuous function on the      *)
(* upper half-plane, z = x + i y, the weight is bounded by 1, and the        *)
(* integrals are those of                                                    *)
(*                                                                           *)
(*   (f z * km_coeff W D t z) / Cx(Im z pow 2)                               *)
(*                                                                           *)
(* over s: the integrals of f km_coeff W D t for the invariant measure       *)
(* dx dy / y^2.                                                              *)
(*                                                                           *)
(* KM_COEFF_INTEGRABLE_FUNDAMENTAL_DOMAIN: if |f(z)| <= C exp(a y) on s and  *)
(* W(0,b,c) has a period N in c, the integrand is absolutely integrable      *)
(* over s. Indeed the coefficient sum is continuous and O(exp(-e y^2)) on F  *)
(* for some e > 0 (KM_COEFF_CONTINUOUS, KM_COEFF_CUSP), so the product with  *)
(* f is bounded on s, and F has finite hyperbolic area.                      *)
(*                                                                           *)
(* KM_COEFF_INTEGRAL_LIMIT_LARGE_A: if |f(z)| <= C exp(a y) on s, the        *)
(* weight vanishes on the forms with a = 0, and D >= 0, then the integral    *)
(* tends to 0 as t tends to +oo. By KM_COEFF_LARGE_A the coefficient sum is  *)
(* at most K y^2 exp(-y^2 / 8) exp(-(t - 1) / 32) for t >= 1 and y >= 1/2    *)
(* (KMLIM_LARGE_A: for D >= 1 through the factor exp(-t D), for D = 0        *)
(* through exp(-t y^2 / 8) and y^2 >= 1/4), and y^2 exp(a y - y^2 / 8) is    *)
(* at most 4 exp(2 (a + 1)^2) (KMLIM_GAUSS_SUP). So the integral is          *)
(* O(exp(-t / 32)).                                                          *)
(*                                                                           *)
(* KM_COEFF_INTEGRAL_LIMIT_DEGENERATE: if |f| <= C on s, the weight is       *)
(* supported on the forms with a = 0, has a period N in c there and          *)
(* vanishes at the zero form, and D >= 0, then the integral tends to 0 as t  *)
(* tends to +oo. For D >= 1 the coefficient sum is at most K N exp(-t D)     *)
(* (KM_COEFF_DEGENERATE_BOUND), so the integral is O(exp(-t)). For D = 0     *)
(* the coefficient sum is at most K N everywhere and at most                 *)
(* K' exp(-t / (2 y^2)) for y^2 <= t (KM_COEFF_DEGENERATE_ZERO). Given       *)
(* e > 0, choose Y >= 1 with C K N / Y < e / 2: the part of F above the      *)
(* height Y has the hyperbolic area 1 / Y                                    *)
(* (MODULAR_FUNDAMENTAL_DOMAIN_TAIL_AREA), so the integral over the part of  *)
(* s above Y is less than e / 2 for all t; and the integral over the part    *)
(* of s below Y is at most C K' (pi / 3) exp(-t / (2 Y^2)) for t >= Y^2      *)
(* (KMLIM_DEGENERATE_BOUND_INTEGRAL, KMLIM_DEGENERATE_ZERO_INTEGRAL).        *)
(*                                                                           *)
(* The bounds of integrals come from KMLIM_INTEGRAL_BOUND: if |g| <= B on a  *)
(* measurable subset s of a set u on which 1 / y^2 is integrable, then the   *)
(* integral of g dx dy / y^2 over s is at most B times the hyperbolic area   *)
(* of u; the area of F is pi / 3 (MODULAR_FUNDAMENTAL_DOMAIN_AREA of         *)
(* Modular/petersson.ml).                                                    *)
(*                                                                           *)
(* Sources: S. Kudla and J. Millson, The theta correspondence and harmonic   *)
(* forms I (Mathematische Annalen 274, 1986), for the function; J. H.        *)
(* Bruinier and J. Funke, Traces of CM values of modular functions (Journal  *)
(* fuer die reine und angewandte Mathematik 594, 2006), for the kernel, its  *)
(* behaviour at the cusp and the integrals of its coefficient sums against   *)
(* functions of exponential growth.                                          *)
(* ========================================================================= *)

needs "Modular/ternary_theta_sums.ml";;
needs "Modular/ternary_theta_cusp.ml";;
needs "Modular/ternary_theta_large.ml";;
needs "Modular/quotient_integral.ml";;
needs "Modular/halfstrip_integrals.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Two elementary bounds: B exp(-l t) is small for large t, and              *)
(* y^2 exp(a y - y^2 / 8) is bounded on y >= 0.                              *)
(* ------------------------------------------------------------------------- *)

let KMLIM_EXP_SMALL = prove
 (`!B l e. &0 < l /\ &0 < e
           ==> ?b. &1 <= b /\ !t. b <= t ==> B * exp(--(l * t)) < e`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `&1 + abs B / (l * e)` THEN
  SUBGOAL_THEN `&0 <= abs B / (l * e)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LE_MUL; REAL_LT_IMP_LE; REAL_ABS_POS];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SIMP_TAC[REAL_EXP_NEG; GSYM real_div; REAL_LT_LDIV_EQ; REAL_EXP_POS_LT] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs B <= e * (l * t) /\ e * (l * t) < e * x ==> B < e * x`) THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `abs B = (l * e) * (abs B / (l * e))` SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM REAL_DIV_LMUL; REAL_LT_MUL; REAL_LT_IMP_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `e * l * t:real = (l * e) * t`] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ASM_SMT_TAC[REAL_LT_LMUL; REAL_EXP_LE_X]]);;

let KMLIM_GAUSS_SUP = prove
 (`!a y. &0 <= y
         ==> y pow 2 * exp(a * y) * exp(--(y pow 2 / &8)) <=
             &4 * exp(&2 * (a + &1) pow 2)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `(&4 * exp y) * exp(a * y) * exp(--(y pow 2 / &8))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE] THEN
    MP_TAC(SPEC `y / &2` REAL_EXP_LE_X) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`2`; `&1 + y / &2`; `exp(y / &2)`] REAL_POW_LE2) THEN
    ASM_SMT_TAC[REAL_EXP_N];
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_EXP_ADD] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS; REAL_EXP_MONO_LE] THEN
    MP_TAC(SPEC `y - &4 * (a + &1)` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integrals for dx dy / y^2 are bounded by a bound of the function times    *)
(* the hyperbolic area; a measurable set cut at a height.                    *)
(* ------------------------------------------------------------------------- *)

let KMLIM_INTEGRAL_BOUND = prove
 (`!(f:complex->complex) s u B.
        (\z. f z / Cx(Im z pow 2)) integrable_on s /\
        lebesgue_measurable s /\ s SUBSET u /\
        (\z. lift(inv(Im z pow 2))) absolutely_integrable_on u /\
        &0 <= B /\ (!z. z IN s ==> norm(f z) <= B)
        ==> norm(integral s (\z. f z / Cx(Im z pow 2))) <=
            B * drop(integral u (\z. lift(inv(Im z pow 2))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:complex. lift(inv(Im z pow 2))) absolutely_integrable_on s`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `drop(integral s (\z:complex. B % lift(inv(Im z pow 2))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    ASM_SIMP_TAC[INTEGRABLE_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    ASM_SMT_TAC[DROP_CMUL; LIFT_DROP; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
      real_div; REAL_LE_RMUL; REAL_LE_INV_EQ;
      REAL_LE_POW_2];
    ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
                 DROP_CMUL; REAL_LE_LMUL; INTEGRAL_SUBSET_DROP_LE; LIFT_DROP;
                 REAL_LE_INV_EQ; REAL_LE_POW_2]]);;

let KMLIM_MEASURABLE_CUT = prove
 (`!s Y. lebesgue_measurable s
         ==> lebesgue_measurable {z | z IN s /\ Im z < Y} /\
             lebesgue_measurable {z | z IN s /\ Y <= Im z}`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `{z | z IN s /\ Im z < Y} = s INTER {z | Im z < Y}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; OPEN_HALFSPACE_IM_LT];
    SUBGOAL_THEN `{z | z IN s /\ Y <= Im z} = s INTER {z | Im z >= Y}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_ge]; ALL_TAC] THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_CLOSED; CLOSED_HALFSPACE_IM_GE]]);;

let KMLIM_INTEGRAL_CUT = prove
 (`!(h:complex->complex) s Y.
        lebesgue_measurable s /\ h absolutely_integrable_on s
        ==> integral s h =
            integral {z | z IN s /\ Im z < Y} h +
            integral {z | z IN s /\ Y <= Im z} h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `s = {z | z IN s /\ Im z < Y} UNION {z | z IN s /\ Y <= Im z}`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
  THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
      ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
      KMLIM_MEASURABLE_CUT];
    ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
      ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
      KMLIM_MEASURABLE_CUT];
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{}:complex->bool` THEN
    ASM_SMT_TAC[NEGLIGIBLE_EMPTY]]);;

(* ------------------------------------------------------------------------- *)
(* The integrals converge absolutely.                                        *)
(* ------------------------------------------------------------------------- *)

let KM_COEFF_INTEGRABLE_FUNDAMENTAL_DOMAIN = prove
 (`!f a C N W D t s.
        f continuous_on upper_halfplane /\
        (!z. z IN s ==> norm(f z) <= C * exp(a * Im z)) /\
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\ &0 < t /\
        lebesgue_measurable s /\ s SUBSET modular_fundamental_domain
        ==> (\z. (f z * km_coeff W D t z) / Cx(Im z pow 2))
            absolutely_integrable_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`N:num`; `D:int`; `t:real`; `t:real`] KM_COEFF_CUSP) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` (X_CHOOSE_THEN `e:real`
   (CONJUNCTS_THEN2 ASSUME_TAC
     (MP_TAC o SPECL [`W:int#int#int->complex`; `t:real`])))) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `s SUBSET upper_halfplane` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS;
                  MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MATCH_MP_TAC MQI_ABSOLUTELY_INTEGRABLE_BOUNDED THEN
  EXISTS_TAC `abs(C * K) * exp(a pow 2 / (&4 * e))` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
                 MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    ASM_MESON_TAC[KMLIM_COEFF_CONTINUOUS];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    TRANS_TAC REAL_LE_TRANS
     `(C * exp(a * Im z)) * (K * exp(--(e * Im z pow 2)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE;
       MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF];
      REWRITE_TAC[REAL_ARITH
       `(C * x) * (K * y):real = (C * K) * (x * y)`; GSYM REAL_EXP_ADD] THEN
      ASM_SMT_TAC[real_sub; MQI_EXP_BOUND]]]);;

(* ------------------------------------------------------------------------- *)
(* A weight that vanishes on the forms with a = 0.                           *)
(* ------------------------------------------------------------------------- *)

let KMLIM_LARGE_A = prove
 (`!D. &0 <= D
       ==> ?K. &0 <= K /\
               !W t z.
                  (!q. norm(W q) <= &1) /\ (!b c. W(&0,b,c) = Cx(&0)) /\
                  &1 <= t /\ &1 / &2 <= Im z
                  ==> norm(km_coeff W D t z) <=
                      K * Im z pow 2 * exp(--(Im z pow 2 / &8)) *
                      exp(--((t - &1) / &32))`,
  let lemma = prove
   (`!K a x y. &0 <= a /\ x <= y ==> K * a * exp x <= abs K * a * exp y`,
    REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `abs K * a * exp x` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_MUL; REAL_EXP_POS_LE];
      ASM_SIMP_TAC[REAL_LE_LMUL; REAL_ABS_POS; REAL_EXP_MONO_LE]]) in
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_TAC `K:real` (SPEC `D:int` KM_COEFF_LARGE_A) THEN
  EXISTS_TAC `abs K` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`W:int#int#int->complex`; `t:real`; `z:complex`]) THEN
  ASM_REWRITE_TAC[GSYM REAL_EXP_ADD] THEN
  SUBGOAL_THEN `&1 / &4 <= Im z pow 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1 / &2`; `Im z`; `&1 / &2`; `Im z`] REAL_LE_MUL2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (INT_ARITH `&0 <= (D:int) ==> D = &0 \/ &1 <= D`))
  THENL
   [ASM_REWRITE_TAC[int_of_num_th; REAL_LE_POW_2] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    MATCH_MP_TAC lemma THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPECL [`t - &1`; `Im z pow 2 - &1 / &4`] REAL_LE_MUL) THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    MATCH_MP_TAC lemma THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[int_le; int_of_num_th]) THEN
    MP_TAC(SPECL [`t:real`; `&1`; `real_of_int D`] REAL_LE_LMUL) THEN
    MP_TAC(SPEC `Im z` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC]);;

let KM_COEFF_INTEGRAL_LIMIT_LARGE_A = prove
 (`!f a C W D s.
        f continuous_on upper_halfplane /\
        (!z. z IN s ==> norm(f z) <= C * exp(a * Im z)) /\
        (!q. norm(W q) <= &1) /\ (!b c. W(&0,b,c) = Cx(&0)) /\ &0 <= D /\
        lebesgue_measurable s /\ s SUBSET modular_fundamental_domain
        ==> ((\t. integral s
                    (\z. (f z * km_coeff W D t z) / Cx(Im z pow 2)))
             --> Cx(&0)) at_posinfinity`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC o
    MATCH_MP KMLIM_LARGE_A) THEN
  SUBGOAL_THEN
   `!t. &1 <= t
        ==> norm(integral s
                  (\z. (f z * km_coeff W D t z) / Cx(Im z pow 2))) <=
            (abs C * K * &4 * exp(&2 * (a + &1) pow 2) * exp(&1 / &32) *
             pi / &3) * exp(--(&1 / &32 * t))`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\z. (f:complex->complex) z * km_coeff W D t z`; `s:complex->bool`;
      `modular_fundamental_domain`;
      `abs C * K * &4 * exp(&2 * (a + &1) pow 2) *
       exp(--((t - &1) / &32))`]
     KMLIM_INTEGRAL_BOUND) THEN
    REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_AREA;
                MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA; LIFT_DROP] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        MATCH_MP_TAC KM_COEFF_INTEGRABLE_FUNDAMENTAL_DOMAIN THEN
        MAP_EVERY EXISTS_TAC [`a:real`; `C:real`; `1`] THEN
        ASM_REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC;
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_REWRITE_TAC[REAL_ABS_POS; REAL_EXP_POS_LE; REAL_POS];
        X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_NORM_MUL] THEN
        TRANS_TAC REAL_LE_TRANS
         `(abs C * exp(a * Im z)) *
          (K * Im z pow 2 * exp(--(Im z pow 2 / &8)) *
           exp(--((t - &1) / &32)))` THEN
        CONJ_TAC THENL
         [ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE; REAL_LE_TRANS; REAL_LE_RMUL;
           REAL_EXP_POS_LE; MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF];
          ALL_TAC] THEN
        MATCH_MP_TAC(REAL_ARITH
         `(c * k * e) * (y * x * g) <= (c * k * e) * (&4 * m)
          ==> (c * x) * (k * y * g * e) <= c * k * &4 * m * e`) THEN
        ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL; REAL_EXP_POS_LE;
          KMLIM_GAUSS_SUP; MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF]];
      SUBGOAL_THEN
       `exp(--((t - &1) / &32)) = exp(&1 / &32) * exp(--(&1 / &32 * t))`
      SUBST1_TAC THENL
       [ASM_SMT_TAC[REAL_EXP_ADD];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  REWRITE_TAC[LIM_AT_POSINFINITY; GSYM COMPLEX_VEC_0; DIST_0; real_ge] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL
   [`abs C * K * &4 * exp(&2 * (a + &1) pow 2) * exp(&1 / &32) * pi / &3`;
    `&1 / &32`; `e:real`] KMLIM_EXP_SMALL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A weight that is supported on the forms with a = 0 and has a period in c  *)
(* there: the two bounds of the integral over a measurable part of the       *)
(* fundamental domain, and the limit.                                        *)
(* ------------------------------------------------------------------------- *)

let KMLIM_DEGENERATE_BOUND_INTEGRAL = prove
 (`?K. &0 <= K /\
       !f C N W D t s u.
          f continuous_on upper_halfplane /\
          (!z. z IN s ==> norm(f z) <= C) /\
          ~(N = 0) /\ (!q. norm(W q) <= &1) /\
          (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
          (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\ &0 < t /\
          lebesgue_measurable s /\ s SUBSET u /\
          lebesgue_measurable u /\ u SUBSET modular_fundamental_domain
          ==> norm(integral s
                    (\z. (f z * km_coeff W D t z) / Cx(Im z pow 2))) <=
              abs C * K * &N * exp(--(t * real_of_int D)) *
              drop(integral u (\z. lift(inv(Im z pow 2))))`,
  X_CHOOSE_TAC `K:real` KM_COEFF_DEGENERATE_BOUND THEN
  EXISTS_TAC `abs K` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s SUBSET modular_fundamental_domain` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z * km_coeff W D t z`; `s:complex->bool`;
    `u:complex->bool`; `abs C * abs K * &N * exp(--(t * real_of_int D))`]
   KMLIM_INTEGRAL_BOUND) THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC KM_COEFF_INTEGRABLE_FUNDAMENTAL_DOMAIN THEN
    MAP_EVERY EXISTS_TAC [`&0`; `C:real`; `N:num`] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_RID];
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
                 MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA];
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_EXP_POS_LE; REAL_ABS_POS];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN ASM_SMT_TAC[REAL_LE_MUL2; NORM_POS_LE;
      REAL_LE_TRANS; IN_MODULAR_FUNDAMENTAL_DOMAIN; REAL_LE_RMUL; REAL_LE_MUL;
      REAL_EXP_POS_LE; REAL_ABS_LE]]);;

let KMLIM_DEGENERATE_ZERO_INTEGRAL = prove
 (`?K. &0 <= K /\
       !f C N W t s Y.
          f continuous_on upper_halfplane /\
          (!z. z IN s ==> norm(f z) <= C) /\
          ~(N = 0) /\ (!q. norm(W q) <= &1) /\
          (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
          (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
          W(&0,&0,&0) = Cx(&0) /\ &0 < Y /\ Y pow 2 <= t /\
          lebesgue_measurable s /\ s SUBSET modular_fundamental_domain /\
          (!z. z IN s ==> Im z < Y)
          ==> norm(integral s
                    (\z. (f z * km_coeff W (&0) t z) / Cx(Im z pow 2))) <=
              abs C * K * exp(--(t / (&2 * Y pow 2))) * pi / &3`,
  X_CHOOSE_TAC `K:real` KM_COEFF_DEGENERATE_ZERO THEN
  EXISTS_TAC `abs K` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Y pow 2 /\ &0 < t` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < y /\ y <= t ==> &0 < y /\ &0 < t`) THEN
    ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. (f:complex->complex) z * km_coeff W (&0) t z`; `s:complex->bool`;
    `modular_fundamental_domain`;
    `abs C * abs K * exp(--(t / (&2 * Y pow 2)))`]
   KMLIM_INTEGRAL_BOUND) THEN
  REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_AREA; LIFT_DROP;
    MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA; GSYM REAL_MUL_ASSOC] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC KM_COEFF_INTEGRABLE_FUNDAMENTAL_DOMAIN THEN
    MAP_EVERY EXISTS_TAC [`&0`; `C:real`; `N:num`] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_RID];
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE; REAL_ABS_POS];
    X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < Im z pow 2 /\ Im z pow 2 <= Y pow 2`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_POW_LT; REAL_POW_LE2; IN_MODULAR_FUNDAMENTAL_DOMAIN];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `K * exp(--(t / (&2 * Im z pow 2)))` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `abs K * exp(--(t / (&2 * Im z pow 2)))` THEN
    ASM_SMT_TAC[REAL_EXP_POS_LE; REAL_LE_LMUL; REAL_EXP_MONO_LE; REAL_LE_NEG2;
      real_div; REAL_LE_INV2]]);;

let KM_COEFF_INTEGRAL_LIMIT_DEGENERATE = prove
 (`!f C N W D s.
        f continuous_on upper_halfplane /\
        (!z. z IN s ==> norm(f z) <= C) /\
        ~(N = 0) /\ (!q. norm(W q) <= &1) /\
        (!a b c. ~(a = &0) ==> W(a,b,c) = Cx(&0)) /\
        (!b c. W(&0,b,c + &N) = W(&0,b,c)) /\
        W(&0,&0,&0) = Cx(&0) /\ &0 <= D /\
        lebesgue_measurable s /\ s SUBSET modular_fundamental_domain
        ==> ((\t. integral s
                    (\z. (f z * km_coeff W D t z) / Cx(Im z pow 2)))
             --> Cx(&0)) at_posinfinity`,
  X_CHOOSE_THEN `Kb:real` STRIP_ASSUME_TAC
    KMLIM_DEGENERATE_BOUND_INTEGRAL THEN
  X_CHOOSE_THEN `Kz:real` STRIP_ASSUME_TAC
    KMLIM_DEGENERATE_ZERO_INTEGRAL THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LIM_AT_POSINFINITY; GSYM COMPLEX_VEC_0; DIST_0; real_ge] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP
   (INT_ARITH `&0 <= (D:int) ==> D = &0 \/ &1 <= D`))
  THENL
   [UNDISCH_THEN `D:int = &0` SUBST_ALL_TAC;
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[int_le; int_of_num_th]) THEN
    MP_TAC(SPECL [`abs C * Kb * &N * pi / &3`; `&1`; `e:real`]
      KMLIM_EXP_SMALL) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN STRIP_TAC THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> y < e ==> x < e`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`f:complex->complex`; `C:real`; `N:num`; `W:int#int#int->complex`;
      `D:int`; `t:real`; `s:complex->bool`; `modular_fundamental_domain`]) THEN
    ASM_REWRITE_TAC[SUBSET_REFL; MODULAR_FUNDAMENTAL_DOMAIN_AREA; LIFT_DROP;
                    LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
    MATCH_MP_TAC(REAL_ARITH
     `(c * k * n * p) * x <= (c * k * n * p) * y
      ==> c * k * n * x * p <= (c * k * n * p) * y`) THEN
    ASM_SMT_TAC[REAL_LE_MUL; PI_POS_LE;
      REAL_EXP_MONO_LE; REAL_LE_NEG2; REAL_LE_RMUL]] THEN
  ABBREV_TAC `Y = &1 + &2 * (abs C * Kb * &N) / e` THEN
  SUBGOAL_THEN `&0 <= abs C * Kb * &N` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= Y /\ (abs C * Kb * &N) * inv Y < e / &2`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "Y" THEN ASM_SIMP_TAC[REAL_LE_ADDR; REAL_LE_DIV; REAL_LE_MUL;
        REAL_LT_IMP_LE; REAL_POS];
      DISCH_TAC THEN ASM_SIMP_TAC[GSYM real_div; REAL_LT_LDIV_EQ;
        REAL_ARITH `&1 <= y ==> &0 < y`] THEN
      EXPAND_TAC "Y" THEN
      MATCH_MP_TAC(REAL_ARITH
       `e / &2 * (&2 * b / e) = b /\ &0 < e
        ==> b < e / &2 * (&1 + &2 * b / e)`) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < e` THEN
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Y /\ &0 < Y pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`abs C * Kz * pi / &3`; `inv(&2 * Y pow 2)`; `e / &2`]
   KMLIM_EXP_SMALL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(b:real) + Y pow 2` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `b <= t /\ Y pow 2 <= t /\ &0 < t` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. ((f:complex->complex) z * km_coeff W (&0) t z) / Cx(Im z pow 2)`;
    `s:complex->bool`; `Y:real`] KMLIM_INTEGRAL_CUT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC KM_COEFF_INTEGRABLE_FUNDAMENTAL_DOMAIN THEN
    MAP_EVERY EXISTS_TAC [`&0`; `C:real`; `N:num`] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_EXP_0; REAL_MUL_RID];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPEC_ALL KMLIM_MEASURABLE_CUT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:complex) < e / &2 /\ norm(y:complex) < e / &2
    ==> norm(x + y) < e`) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> y < e ==> x < e`) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`f:complex->complex`; `C:real`; `N:num`; `W:int#int#int->complex`;
      `t:real`; `{z:complex | z IN s /\ Im z < Y}`; `Y:real`]) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_MUL_AC];
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`f:complex->complex`; `C:real`; `N:num`; `W:int#int#int->complex`;
      `&0:int`; `t:real`; `{z:complex | z IN s /\ Y <= Im z}`;
      `{z | z IN modular_fundamental_domain /\ Y <= Im z}`]) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; MODULAR_FUNDAMENTAL_DOMAIN_TAIL_AREA; LIFT_DROP;
      int_of_num_th; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0; REAL_MUL_LID] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM SET_TAC[];
        ASM_SIMP_TAC[KMLIM_MEASURABLE_CUT;
                     LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN];
        SET_TAC[]];
      ASM_REAL_ARITH_TAC]]);;
