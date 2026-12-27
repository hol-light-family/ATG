(* ========================================================================= *)
(* The integral over the quotient of the upper half-plane by a subgroup of   *)
(* finite index of the modular group.                                        *)
(*                                                                           *)
(* For a subgroup G of finite index of the modular group and a function f    *)
(* on the upper half-plane H that is invariant under G,                      *)
(*                                                                           *)
(*   modular_quotient_integral G f =                                         *)
(*     vsum (group_cosets modular_group G)                                   *)
(*          (\s. integral modular_fundamental_domain                         *)
(*                 (\z. f(fractional_linear (@x. x IN s) z) /                *)
(*                      Cx(Im z pow 2)))                                     *)
(*                                                                           *)
(* is the integral of f over the quotient of H by G for the invariant        *)
(* measure dx dy / y^2: the sum, over the cosets G x, of the integrals of    *)
(* f o x over the standard fundamental domain D of the modular group. The    *)
(* translates x(D) tile a fundamental domain of G; if -I is not in G, the    *)
(* matrices x and -x lie in different cosets and give the same translate,    *)
(* so that every tile is then counted twice.                                 *)
(* Below, L is group_carrier modular_group, D is modular_fundamental_domain, *)
(* x.z is fractional_linear x z, "G of finite index" is                      *)
(* G subgroup_of modular_group /\ FINITE(group_cosets modular_group G), the  *)
(* cut domain D_Y is {z | z IN D /\ Im z <= Y}, and "f dx dy / y^2 is        *)
(* integrable over D" is                                                     *)
(* (\z. f z / Cx(Im z pow 2)) integrable_on modular_fundamental_domain.      *)
(*                                                                           *)
(* Main results:                                                             *)
(*   MODULAR_QUOTIENT_INTEGRAL_REPRESENTATIVES, _EQ: for a function f that   *)
(*     is invariant under G the integral is the sum of the integrals of      *)
(*     f o x over D, x in any set r of representatives of the cosets G x; it *)
(*     depends only on the values of f on H.                                 *)
(*   MODULAR_QUOTIENT_INTEGRAL_LMUL, _SUB, _VSUM: the integral is linear on  *)
(*     the functions all of whose translates f o x, x in L, are integrable   *)
(*     over D.                                                               *)
(*   ABSOLUTELY_INTEGRABLE_MODULAR_FUNDAMENTAL_DOMAIN_DECAY: a continuous    *)
(*     function on D with |f(z)| <= C exp(a y - e y^2), e > 0, is absolutely *)
(*     integrable over D for dx dy / y^2. More generally, so is a bounded    *)
(*     continuous function on a measurable set of finite hyperbolic area     *)
(*     (MQI_ABSOLUTELY_INTEGRABLE_BOUNDED); for the translates of a          *)
(*     continuous function on H: MQI_ABSOLUTELY_INTEGRABLE_TRANSLATE.        *)
(*   MODULAR_QUOTIENT_INTEGRAL_CUT_LIMIT: if f is invariant under G and its  *)
(*     translates are absolutely integrable over D, the sums over r of the   *)
(*     integrals of f o x over the cut domains D_(n+1) tend to the integral  *)
(*     (for one function on D: MQI_CUT_LIMIT).                               *)
(*   MODULAR_QUOTIENT_INTEGRAL_CONTINUOUS_ON: the integral of F p is         *)
(*     continuous in the parameter p in s if F p z is continuous in each     *)
(*     variable and |F p (x.z)| <= C exp(a y - e y^2) for p in s, x in L     *)
(*     and z in D.                                                           *)
(*   MODULAR_QUOTIENT_INTEGRAL_HOROCYCLE_COEFFICIENT: Fubini's theorem for   *)
(*     a Fourier coefficient. If F w z is jointly continuous on H x H and    *)
(*     |F w (x.z)| <= C exp(a y - e y^2) for w on the horocycle Im w = v,    *)
(*     x in L and z in D, then the Fourier coefficient on that horocycle     *)
(*     (horocycle_coefficient of Modular/horocycle_coefficients.ml) of the   *)
(*     function w |-> integral of F w is the integral of the Fourier         *)
(*     coefficients of the functions w |-> F w z. For one translate:         *)
(*     MQI_HOROCYCLE_FUBINI.                                                 *)
(*                                                                           *)
(* A general fact proved on the way:                                         *)
(*   MQI_FUBINI: let f be continuous on s x t, s of finite measure and t     *)
(*     Lebesgue measurable, with |f(x,y)| <= g(y) for a function g that is   *)
(*     integrable over t. Then all sections of f are absolutely integrable,  *)
(*     the two partial integrals are integrable, and the two iterated        *)
(*     integrals agree.                                                      *)
(*                                                                           *)
(* Method. The terms of the sum do not depend on the elements chosen in the  *)
(* cosets, since y.z = g.(x.z) for y = g x (MQI_RIGHT_COSET). The function   *)
(* exp(a y - e y^2) is bounded by exp(a^2 / (4 e)) (MQI_EXP_BOUND), and D    *)
(* has finite hyperbolic area (MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA of     *)
(* Modular/petersson.ml), so that B / y^2 is an integrable majorant on D     *)
(* for every bound B: this gives the integrability, the limit over the cut   *)
(* domains (dominated convergence) and the continuity in a parameter         *)
(* (CONTINUOUS_ON_INTEGRAL_PARAMETER). For Fubini's theorem the function,    *)
(* extended by 0 outside s x t, is measurable; the integral over t of the    *)
(* norms of its sections is a bounded continuous function on s, hence        *)
(* integrable, so the function is absolutely integrable on the product by    *)
(* Tonelli's theorem (FUBINI_TONELLI), and FUBINI_INTEGRAL_SWAP exchanges    *)
(* the integrals. It is applied, for each coset, to the function             *)
(* F (u + i v) (x.z) exp(-2 pi i n u) / y^2 on [0,1] x D.                    *)
(*                                                                           *)
(* Sources: T. Miyake, Modular Forms (fundamental domains of subgroups of    *)
(* finite index and the invariant measure); F. Diamond and J. Shurman, A     *)
(* First Course in Modular Forms (the integral over a modular curve as a     *)
(* sum over coset representatives); W. Rudin, Real and Complex Analysis      *)
(* (the theorems of Fubini and Tonelli).                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 22 theorems of this file are kept.  *)

needs "Modular/hecke_adjoint.ml";;
needs "Modular/subgroup_forms.ml";;
needs "Modular/horocycle_coefficients.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The integral over the quotient: the sum over the cosets G x of the        *)
(* integrals of f o x over the fundamental domain, for dx dy / y^2. For a    *)
(* function that is invariant under G the terms do not depend on the         *)
(* elements x chosen in the cosets.                                          *)
(* ------------------------------------------------------------------------- *)

let modular_quotient_integral = new_definition
 `modular_quotient_integral (G:int^2^2->bool) (f:complex->complex) =
        vsum (group_cosets modular_group G)
             (\s. integral modular_fundamental_domain
                    (\z. f(fractional_linear (@x. x IN s) z) /
                         Cx(Im z pow 2)))`;;

let MQI_RIGHT_COSET = prove
 (`!G (f:complex->A) x y z.
        G SUBSET group_carrier modular_group /\
        (!g w. g IN G /\ w IN upper_halfplane
               ==> f(fractional_linear g w) = f w) /\
        x IN group_carrier modular_group /\
        y IN right_coset modular_group G x /\ z IN upper_halfplane
        ==> f(fractional_linear y z) = f(fractional_linear x z)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[right_coset; group_setmul; IN_ELIM_THM; IN_SING; SUBSET] THEN
  ASM_SMT_TAC[MODULAR_GROUP_MUL; FRACTIONAL_LINEAR_MUL_POS; IN_MODULAR_GROUP;
    FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]);;

let MQI_COSET_SELECT = prove
 (`!G c. G subgroup_of modular_group /\
         c IN group_cosets modular_group G
         ==> (@x. x IN c) IN group_carrier modular_group`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GROUP_COSETS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `x:int^2^2` (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
  ASM_SIMP_TAC[RIGHT_COSET_REPRESENTATIVE]);;

let MODULAR_QUOTIENT_INTEGRAL_REPRESENTATIVES = prove
 (`!G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z)
        ==> modular_quotient_integral G f =
            vsum r (\x. integral modular_fundamental_domain
                          (\z. f(fractional_linear x z) / Cx(Im z pow 2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_quotient_integral] THEN
  MP_TAC(ISPECL [`modular_group`; `G:int^2^2->bool`; `r:int^2^2->bool`]
    RIGHT_COSET_REPRESENTATIVES_IMAGE) THEN
  ASM_SMT_TAC[VSUM_IMAGE; VSUM_EQ; o_THM; INTEGRAL_EQ; MQI_RIGHT_COSET;
    SUBGROUP_OF_IMP_SUBSET; IN_RIGHT_COSET_SELF;
      MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]);;

let MODULAR_QUOTIENT_INTEGRAL_EQ = prove
 (`!G f f'.
        G subgroup_of modular_group /\
        (!z. z IN upper_halfplane ==> f z = f' z)
        ==> modular_quotient_integral G f = modular_quotient_integral G f'`,
  ASM_SMT_TAC[modular_quotient_integral; VSUM_EQ; INTEGRAL_EQ;
    FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE; MQI_COSET_SELECT;
      MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* Linearity, for functions whose translates are integrable.                 *)
(* ------------------------------------------------------------------------- *)

let MODULAR_QUOTIENT_INTEGRAL_LMUL = prove
 (`!G f c.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        (!x. x IN group_carrier modular_group
             ==> (\z. f(fractional_linear x z) / Cx(Im z pow 2))
                 integrable_on modular_fundamental_domain)
        ==> modular_quotient_integral G (\z. c * f z) =
            c * modular_quotient_integral G f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_quotient_integral] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:int^2^2->bool` THEN DISCH_TAC THEN
  REWRITE_TAC[complex_div; GSYM COMPLEX_MUL_ASSOC] THEN
  REWRITE_TAC[GSYM complex_div] THEN
  ASM_SMT_TAC[INTEGRAL_COMPLEX_LMUL; MQI_COSET_SELECT]);;

let MODULAR_QUOTIENT_INTEGRAL_SUB = prove
 (`!G f1 f2.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        (!x. x IN group_carrier modular_group
             ==> (\z. f1(fractional_linear x z) / Cx(Im z pow 2))
                 integrable_on modular_fundamental_domain) /\
        (!x. x IN group_carrier modular_group
             ==> (\z. f2(fractional_linear x z) / Cx(Im z pow 2))
                 integrable_on modular_fundamental_domain)
        ==> modular_quotient_integral G (\z. f1 z - f2 z) =
            modular_quotient_integral G f1 - modular_quotient_integral G f2`,
  ASM_SIMP_TAC[modular_quotient_integral; VSUM_SUB; complex_div;
    COMPLEX_SUB_RDISTRIB; INTEGRAL_SUB; MQI_COSET_SELECT]);;

let MODULAR_QUOTIENT_INTEGRAL_VSUM = prove
 (`!G (k:A->bool) (f:A->complex->complex).
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\ FINITE k /\
        (!i x. i IN k /\ x IN group_carrier modular_group
               ==> (\z. f i (fractional_linear x z) / Cx(Im z pow 2))
                   integrable_on modular_fundamental_domain)
        ==> modular_quotient_integral G (\z. vsum k (\i. f i z)) =
            vsum k (\i. modular_quotient_integral G (f i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_quotient_integral] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VSUM_SWAP o rand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `s:int^2^2->bool` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[complex_div; GSYM VSUM_COMPLEX_RMUL] THEN
  REWRITE_TAC[GSYM complex_div] THEN
  ASM_SIMP_TAC[INTEGRAL_VSUM; MQI_COSET_SELECT]);;

(* ------------------------------------------------------------------------- *)
(* Integrability for dx dy / y^2: bounded continuous functions on sets of    *)
(* finite hyperbolic area, and functions on the fundamental domain that are  *)
(* O(exp(a y - e y^2)) with e > 0; such a bound is at most                   *)
(* |C| exp(a^2 / (4 e)).                                                     *)
(* ------------------------------------------------------------------------- *)

let MQI_EXP_BOUND = prove
 (`!C a e y.
        &0 < e
        ==> C * exp(a * y - e * y pow 2) <= abs C * exp(a pow 2 / (&4 * e))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs C * exp(a * y - e * y pow 2)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE];
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_EXP_MONO_LE; REAL_LE_RDIV_EQ;
      REAL_ARITH `&0 < e ==> &0 < &4 * e`] THEN
    MP_TAC(SPEC `a - &2 * e * y` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;

let MQI_ABSOLUTELY_INTEGRABLE_BOUNDED = prove
 (`!(f:complex->complex) s B.
        lebesgue_measurable s /\ s SUBSET upper_halfplane /\
        (\z. lift(inv(Im z pow 2))) absolutely_integrable_on s /\
        f continuous_on s /\
        (!z. z IN s ==> norm(f z) <= B)
        ==> (\z. f z / Cx(Im z pow 2)) absolutely_integrable_on s`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\z:complex. B % lift(inv(Im z pow 2))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[CX_POW] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
      REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_CX_IM];
      ASM_SMT_TAC[CX_INJ; REAL_POW_EQ_0; IN_UPPER_HALFPLANE]];
    ASM_SIMP_TAC[INTEGRABLE_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    ASM_SMT_TAC[DROP_CMUL; LIFT_DROP; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
      real_div; REAL_LE_RMUL; REAL_LE_INV_EQ;
      REAL_LE_POW_2]]);;

let ABSOLUTELY_INTEGRABLE_MODULAR_FUNDAMENTAL_DOMAIN_DECAY = prove
 (`!(f:complex->complex) C a e.
        f continuous_on modular_fundamental_domain /\ &0 < e /\
        (!z. z IN modular_fundamental_domain
             ==> norm(f z) <= C * exp(a * Im z - e * Im z pow 2))
        ==> (\z. f z / Cx(Im z pow 2)) absolutely_integrable_on
            modular_fundamental_domain`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MQI_ABSOLUTELY_INTEGRABLE_BOUNDED THEN
  EXISTS_TAC `abs C * exp(a pow 2 / (&4 * e))` THEN
  ASM_SMT_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN;
    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE;
    MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA; MQI_EXP_BOUND]);;

let MQI_CONTINUOUS_ON_TRANSLATE = prove
 (`!(f:complex->real^N) x.
        f continuous_on upper_halfplane /\
        x IN group_carrier modular_group
        ==> (\z. f(fractional_linear x z)) continuous_on upper_halfplane`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE_GEN THEN
  ASM_SMT_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; ETA_AX;
    HOLOMORPHIC_ON_FRACTIONAL_LINEAR_MODULAR;
    FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]);;

let MQI_ABSOLUTELY_INTEGRABLE_TRANSLATE = prove
 (`!(f:complex->complex) x C a e.
        f continuous_on upper_halfplane /\
        x IN group_carrier modular_group /\ &0 < e /\
        (!z. z IN modular_fundamental_domain
             ==> norm(f(fractional_linear x z)) <=
                 C * exp(a * Im z - e * Im z pow 2))
        ==> (\z. f(fractional_linear x z) / Cx(Im z pow 2))
            absolutely_integrable_on modular_fundamental_domain`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MODULAR_FUNDAMENTAL_DOMAIN_DECAY THEN
  ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; MQI_CONTINUOUS_ON_TRANSLATE;
    MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The integrals over the cut domains tend to the integral (dominated        *)
(* convergence).                                                             *)
(* ------------------------------------------------------------------------- *)

let MQI_CUT_LIMIT = prove
 (`!g:complex->real^N.
        g absolutely_integrable_on modular_fundamental_domain
        ==> ((\n. integral {z | z IN modular_fundamental_domain /\
                                Im z <= &n + &1} g)
             --> integral modular_fundamental_domain g) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\n z. if z IN {z | z IN modular_fundamental_domain /\ Im z <= &n + &1}
           then (g:complex->real^N) z else vec 0`;
    `\z. if z IN modular_fundamental_domain
         then (g:complex->real^N) z else vec 0`;
    `\z. if z IN modular_fundamental_domain
         then lift(norm((g:complex->real^N) z)) else vec 0`;
    `(:complex)`] DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[INTEGRAL_RESTRICT_UNIV; INTEGRABLE_RESTRICT_UNIV] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  REWRITE_TAC[IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
      ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
      LEBESGUE_MEASURABLE_COMPACT; COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE];
    ASM_SMT_TAC[absolutely_integrable_on];
    ASM_SMT_TAC[LIFT_DROP; DROP_VEC; NORM_0; NORM_POS_LE];
    ASM_SMT_TAC[LIM_EVENTUALLY;
      EVENTUALLY_SEQUENTIALLY; REAL_ARCH_SIMPLE]]);;

let MODULAR_QUOTIENT_INTEGRAL_CUT_LIMIT = prove
 (`!G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        (!x. x IN r
             ==> (\z. f(fractional_linear x z) / Cx(Im z pow 2))
                 absolutely_integrable_on modular_fundamental_domain)
        ==> ((\n. vsum r
                   (\x. integral
                          {z | z IN modular_fundamental_domain /\
                               Im z <= &n + &1}
                          (\z. f(fractional_linear x z) / Cx(Im z pow 2))))
             --> modular_quotient_integral G f) sequentially`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_QUOTIENT_INTEGRAL_REPRESENTATIVES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC LIM_VSUM THEN ASM_SMT_TAC[MQI_CUT_LIMIT]);;

(* ------------------------------------------------------------------------- *)
(* Continuity in a parameter.                                                *)
(* ------------------------------------------------------------------------- *)

let MODULAR_QUOTIENT_INTEGRAL_CONTINUOUS_ON = prove
 (`!G (F:real^N->complex->complex) s C a e.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        (!z. z IN upper_halfplane ==> (\p. F p z) continuous_on s) /\
        (!p. p IN s ==> F p continuous_on upper_halfplane) /\
        &0 < e /\
        (!p x z. p IN s /\ x IN group_carrier modular_group /\
                 z IN modular_fundamental_domain
                 ==> norm(F p (fractional_linear x z)) <=
                     C * exp(a * Im z - e * Im z pow 2))
        ==> (\p. modular_quotient_integral G (F p)) continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[modular_quotient_integral] THEN
  MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `c:int^2^2->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(@x:int^2^2. x IN c) IN group_carrier modular_group`
  MP_TAC THENL
   [ASM_SIMP_TAC[MQI_COSET_SELECT];
    ALL_TAC] THEN
  SPEC_TAC(`@x:int^2^2. x IN c`,`x:int^2^2`) THEN
  X_GEN_TAC `x:int^2^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_INTEGRAL_PARAMETER THEN
  EXISTS_TAC
   `\z:complex. (abs C * exp(a pow 2 / (&4 * e))) % lift(inv(Im z pow 2))` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    REWRITE_TAC[complex_div] THEN
    ASM_SMT_TAC[CONTINUOUS_ON_COMPLEX_RMUL;
      FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
        MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    X_GEN_TAC `p:real^N` THEN DISCH_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC MQI_ABSOLUTELY_INTEGRABLE_TRANSLATE THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `a:real`; `e:real`] THEN
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[INTEGRABLE_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
      MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA];
    MAP_EVERY X_GEN_TAC [`p:real^N`; `z:complex`] THEN STRIP_TAC THEN
    REWRITE_TAC[DROP_CMUL; LIFT_DROP; COMPLEX_NORM_DIV; COMPLEX_NORM_CX;
      REAL_ABS_POW; REAL_POW2_ABS; real_div] THEN ASM_SMT_TAC[REAL_LE_RMUL;
      REAL_LE_INV_EQ; REAL_LE_POW_2; MQI_EXP_BOUND]]);;

(* ------------------------------------------------------------------------- *)
(* Fubini's theorem for a continuous function on a product s x t, s of       *)
(* finite measure, that is dominated by an integrable function of the second *)
(* variable.                                                                 *)
(* ------------------------------------------------------------------------- *)

let MQI_FUBINI = prove
 (`!(f:real^(M,N)finite_sum->real^P) s t g.
        measurable s /\ lebesgue_measurable t /\
        f continuous_on (s PCROSS t) /\ g integrable_on t /\
        (!x y. x IN s /\ y IN t ==> norm(f(pastecart x y)) <= drop(g y))
        ==> (!x. x IN s
                 ==> (\y. f(pastecart x y)) absolutely_integrable_on t) /\
            (!y. y IN t
                 ==> (\x. f(pastecart x y)) absolutely_integrable_on s) /\
            (\x. integral t (\y. f(pastecart x y))) integrable_on s /\
            (\y. integral s (\x. f(pastecart x y))) integrable_on t /\
            integral s (\x. integral t (\y. f(pastecart x y))) =
            integral t (\y. integral s (\x. f(pastecart x y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!x. x IN s
         ==> (\y. (f:real^(M,N)finite_sum->real^P)(pastecart x y))
             continuous_on t) /\
    (!y. y IN t
         ==> (\x. (f:real^(M,N)finite_sum->real^P)(pastecart x y))
             continuous_on s)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE_GEN THEN
    EXISTS_TAC `(s:real^M->bool) PCROSS (t:real^N->bool)` THEN
    ASM_SIMP_TAC[CONTINUOUS_ON_PASTECART; CONTINUOUS_ON_CONST;
                 CONTINUOUS_ON_ID; PASTECART_IN_PCROSS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN s
         ==> (\y. (f:real^(M,N)finite_sum->real^P)(pastecart x y))
             absolutely_integrable_on t) /\
    (!y. y IN t
         ==> (\x. (f:real^(M,N)finite_sum->real^P)(pastecart x y))
             absolutely_integrable_on s)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE;
      CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
      MEASURABLE_IMP_LEBESGUE_MEASURABLE; INTEGRABLE_ON_CONST];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\x. integral t
          (\y. lift(norm((f:real^(M,N)finite_sum->real^P)(pastecart x y)))))
    integrable_on s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
    EXISTS_TAC `\x:real^M. integral t (g:real^N->real^1)` THEN
    ASM_REWRITE_TAC[INTEGRABLE_ON_CONST] THEN CONJ_TAC THENL
     [MATCH_MP_TAC
       CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      ASM_SIMP_TAC[MEASURABLE_IMP_LEBESGUE_MEASURABLE] THEN
      MATCH_MP_TAC CONTINUOUS_ON_INTEGRAL_PARAMETER THEN
      ASM_SMT_TAC[NORM_LIFT; REAL_ABS_NORM; CONTINUOUS_ON_LIFT_NORM_COMPOSE;
        ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; ABSOLUTELY_INTEGRABLE_NORM];
      ASM_SMT_TAC[INTEGRAL_NORM_BOUND_INTEGRAL; NORM_LIFT; REAL_ABS_NORM;
        ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; ABSOLUTELY_INTEGRABLE_NORM]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p. if p IN (s:real^M->bool) PCROSS (t:real^N->bool)
         then (f:real^(M,N)finite_sum->real^P) p else vec 0)
    absolutely_integrable_on (:real^(M,N)finite_sum)`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) FUBINI_TONELLI o snd) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[MEASURABLE_ON_UNIV;
       CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET;
       LEBESGUE_MEASURABLE_PCROSS; MEASURABLE_IMP_LEBESGUE_MEASURABLE];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[PASTECART_IN_PCROSS] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `!x. (\y. if x IN s /\ y IN t
                 then (f:real^(M,N)finite_sum->real^P)(pastecart x y)
                 else vec 0)
            absolutely_integrable_on (:real^N)`
       (fun th -> REWRITE_TAC[th; EMPTY_GSPEC; NEGLIGIBLE_EMPTY]) THEN
      X_GEN_TAC `x:real^M` THEN ASM_CASES_TAC `(x:real^M) IN s` THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_0;
        ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV];
      SUBGOAL_THEN
       `(\x. integral (:real^N)
              (\y. lift(norm(if x IN s /\ y IN t
                             then (f:real^(M,N)finite_sum->real^P)
                                  (pastecart x y)
                             else vec 0)))) =
        (\x. if x IN s
             then integral t (\y. lift(norm(f(pastecart x y))))
             else vec 0)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^M` THEN
        ASM_CASES_TAC `(x:real^M) IN s` THEN
        ASM_REWRITE_TAC[NORM_0; LIFT_NUM; INTEGRAL_0] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM INTEGRAL_RESTRICT_UNIV] THEN
        AP_TERM_TAC THEN ASM_SMT_TAC[NORM_0; LIFT_NUM];
        ASM_REWRITE_TAC[INTEGRABLE_RESTRICT_UNIV]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. integral (:real^N)
          (\y. if x IN s /\ y IN t
               then (f:real^(M,N)finite_sum->real^P)(pastecart x y)
               else vec 0) =
         if x IN s then integral t (\y. f(pastecart x y)) else vec 0) /\
    (!y. integral (:real^M)
          (\x. if x IN s /\ y IN t
               then (f:real^(M,N)finite_sum->real^P)(pastecart x y)
               else vec 0) =
         if y IN t then integral s (\x. f(pastecart x y)) else vec 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_RESTRICT_UNIV; INTEGRAL_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(MATCH_MP FUBINI_INTEGRAL_SWAP th) THEN
    MP_TAC(CONJUNCT2(MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE_ALT th)) THEN
    MP_TAC(CONJUNCT2(MATCH_MP FUBINI_ABSOLUTELY_INTEGRABLE th))) THEN
  ASM_REWRITE_TAC[PASTECART_IN_PCROSS; HAS_INTEGRAL_RESTRICT_UNIV;
                  INTEGRAL_RESTRICT_UNIV] THEN
  MESON_TAC[integrable_on]);;

(* ------------------------------------------------------------------------- *)
(* Fubini's theorem for a Fourier coefficient on a horocycle: first for the  *)
(* integral of one translate over the fundamental domain, the product being  *)
(* the unit interval times the fundamental domain.                           *)
(* ------------------------------------------------------------------------- *)

let MQI_CONTINUOUS_ON_PCROSS = prove
 (`!(f:complex->complex->complex) x y s t.
        (\p. f (fstcart p) (sndcart p)) continuous_on
        (upper_halfplane PCROSS upper_halfplane) /\
        x IN group_carrier modular_group /\ &0 < y /\
        t SUBSET upper_halfplane
        ==> (\p:real^(1,2)finite_sum.
               f (Cx(drop(fstcart p)) + ii * Cx y)
                 (fractional_linear x (sndcart p)))
            continuous_on (s PCROSS t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\p:real^(1,2)finite_sum.
        pastecart (Cx(drop(fstcart p)) + ii * Cx y)
                  (fractional_linear x (sndcart p))`;
    `\p. (f:complex->complex->complex) (fstcart p) (sndcart p)`;
    `(s:real^1->bool) PCROSS (t:complex->bool)`;
    `upper_halfplane PCROSS upper_halfplane`] CONTINUOUS_ON_COMPOSE_GEN) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FORALL_IN_PCROSS; PASTECART_IN_PCROSS; FSTCART_PASTECART;
                  SNDCART_PASTECART] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN CONJ_TAC THENL
     [SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST;
        CONTINUOUS_ON_CX_DROP; LINEAR_CONTINUOUS_ON; LINEAR_FSTCART];
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE_GEN THEN
      EXISTS_TAC `upper_halfplane` THEN
      ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART;
        HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; FORALL_IN_PCROSS;
        HOLOMORPHIC_ON_FRACTIONAL_LINEAR_MODULAR; SNDCART_PASTECART] THEN
      ASM SET_TAC[]];
    ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
      FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]]);;

let MQI_HOROCYCLE_FUBINI = prove
 (`!(f:complex->complex->complex) x n y C a e.
        (\p. f (fstcart p) (sndcart p)) continuous_on
        (upper_halfplane PCROSS upper_halfplane) /\
        x IN group_carrier modular_group /\ &0 < y /\ &0 < e /\
        (!w z. Im w = y /\ z IN modular_fundamental_domain
               ==> norm(f w (fractional_linear x z)) <=
                   C * exp(a * Im z - e * Im z pow 2))
        ==> (\u. integral modular_fundamental_domain
                   (\z. f (Cx(drop u) + ii * Cx y) (fractional_linear x z) /
                        Cx(Im z pow 2)) *
                 cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int n) *
                         Cx(drop u))))
            integrable_on interval[vec 0,vec 1] /\
            horocycle_coefficient
             (\w. integral modular_fundamental_domain
                    (\z. f w (fractional_linear x z) / Cx(Im z pow 2))) n y =
            integral modular_fundamental_domain
             (\z. horocycle_coefficient (\w. f w (fractional_linear x z)) n y /
                  Cx(Im z pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[horocycle_coefficient] THEN
  MP_TAC(ISPECL
   [`\p:real^(1,2)finite_sum.
        ((f:complex->complex->complex) (Cx(drop(fstcart p)) + ii * Cx y)
           (fractional_linear x (sndcart p)) /
         Cx(Im(sndcart p) pow 2)) *
        cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int n) *
                Cx(drop(fstcart p))))`;
    `interval[vec 0:real^1,vec 1]`;
    `modular_fundamental_domain`;
    `\z:complex. (abs C * exp(a pow 2 / (&4 * e))) % lift(inv(Im z pow 2))`]
   MQI_FUBINI) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; MEASURABLE_INTERVAL;
              LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC MQI_CONTINUOUS_ON_PCROSS THEN
          ASM_REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
          REWRITE_TAC[CX_POW] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
          SUBGOAL_THEN
           `(\p:real^(1,2)finite_sum. Cx(Im(sndcart p))) =
            (Cx o Im) o sndcart`
          SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
          ASM_SMT_TAC[CONTINUOUS_ON_COMPOSE; LINEAR_CONTINUOUS_ON;
            LINEAR_SNDCART; CONTINUOUS_ON_CX_IM];
          REWRITE_TAC[FORALL_IN_PCROSS; SNDCART_PASTECART; CX_INJ;
                      REAL_POW_EQ_0; ARITH_EQ] THEN
          ASM_SMT_TAC[IN_UPPER_HALFPLANE;
            MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE]];
        ASM_SMT_TAC[o_DEF; CONTINUOUS_ON_COMPOSE; LINEAR_CONTINUOUS_ON;
          LINEAR_FSTCART; CONTINUOUS_ON_CEXP_2PI_II_INT]];
      ASM_SMT_TAC[INTEGRABLE_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
        MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA];
      MAP_EVERY X_GEN_TAC [`u:real^1`; `z:complex`] THEN STRIP_TAC THEN
      REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP_2PI_II_INT; REAL_MUL_RID;
        DROP_CMUL; LIFT_DROP; COMPLEX_NORM_DIV; COMPLEX_NORM_CX; REAL_ABS_POW;
        REAL_POW2_ABS; real_div] THEN ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_INV_EQ;
        REAL_LE_POW_2; MQI_EXP_BOUND; IM_ADD; IM_CX; IM_MUL_II;
        RE_CX]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "S1") (CONJUNCTS_THEN2
   (LABEL_TAC "S2") (CONJUNCTS_THEN2 (LABEL_TAC "I1") (CONJUNCTS_THEN2
     (LABEL_TAC "I2") (LABEL_TAC "SW"))))) THEN
  SUBGOAL_THEN
   `!u. u IN interval[vec 0:real^1,vec 1]
        ==> integral modular_fundamental_domain
             (\z. ((f:complex->complex->complex) (Cx(drop u) + ii * Cx y)
                     (fractional_linear x z) / Cx(Im z pow 2)) *
                  cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int n) *
                          Cx(drop u)))) =
            integral modular_fundamental_domain
             (\z. f (Cx(drop u) + ii * Cx y) (fractional_linear x z) /
                  Cx(Im z pow 2)) *
            cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int n) * Cx(drop u)))`
  (LABEL_TAC "K1") THENL
   [X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_COMPLEX_RMUL THEN
    REMOVE_THEN "S1" (MP_TAC o SPEC `u:real^1`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
    REWRITE_TAC[INTEGRABLE_COMPLEX_RMUL_EQ; CEXP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. z IN modular_fundamental_domain
        ==> integral (interval[vec 0:real^1,vec 1])
             (\u. ((f:complex->complex->complex) (Cx(drop u) + ii * Cx y)
                     (fractional_linear x z) / Cx(Im z pow 2)) *
                  cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int n) *
                          Cx(drop u)))) =
            integral (interval[vec 0,vec 1])
             (\u. f (Cx(drop u) + ii * Cx y) (fractional_linear x z) *
                  cexp(--(Cx(&2) * Cx pi * ii * Cx(real_of_int n) *
                          Cx(drop u)))) /
            Cx(Im z pow 2)`
  (LABEL_TAC "K2") THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_UPPER_HALFPLANE; SUBSET;
        MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
      ALL_TAC] THEN
    REMOVE_THEN "S2" (MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
    ASM_SIMP_TAC[complex_div; SIMPLE_COMPLEX_ARITH `(a / c) * e = (a * e) * inv
      c`; INTEGRABLE_COMPLEX_RMUL_EQ; COMPLEX_INV_EQ_0; CX_INJ; REAL_POW_EQ_0;
      REAL_LT_IMP_NZ; INTEGRAL_COMPLEX_RMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[INTEGRABLE_EQ; INTEGRAL_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Fubini's theorem for the integral over the quotient: the Fourier          *)
(* coefficient of the integral is the integral of the Fourier coefficients.  *)
(* ------------------------------------------------------------------------- *)

let MODULAR_QUOTIENT_INTEGRAL_HOROCYCLE_COEFFICIENT = prove
 (`!G (F:complex->complex->complex) n y C a e.
        G subgroup_of modular_group /\
        FINITE(group_cosets modular_group G) /\
        (\p. F (fstcart p) (sndcart p)) continuous_on
        (upper_halfplane PCROSS upper_halfplane) /\
        &0 < y /\ &0 < e /\
        (!w x z. Im w = y /\ x IN group_carrier modular_group /\
                 z IN modular_fundamental_domain
                 ==> norm(F w (fractional_linear x z)) <=
                     C * exp(a * Im z - e * Im z pow 2))
        ==> horocycle_coefficient
              (\w. modular_quotient_integral G (F w)) n y =
            modular_quotient_integral G
              (\z. horocycle_coefficient (\w. F w z) n y)`,
  MAP_EVERY X_GEN_TAC
   [`G:int^2^2->bool`; `f:complex->complex->complex`; `n:int`; `y:real`;
    `C:real`; `a:real`; `e:real`] THEN
  STRIP_TAC THEN
  MP_TAC(GEN `c:int^2^2->bool` (ISPECL
   [`f:complex->complex->complex`; `@x:int^2^2. x IN c`; `n:int`; `y:real`;
    `C:real`; `a:real`; `e:real`] MQI_HOROCYCLE_FUBINI)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[modular_quotient_integral] THEN
  GEN_REWRITE_TAC LAND_CONV [horocycle_coefficient] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_VSUM o lhand o snd) THEN
  ASM_SMT_TAC[VSUM_EQ; horocycle_coefficient; MQI_COSET_SELECT]);;
