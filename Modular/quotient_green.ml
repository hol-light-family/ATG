(* ========================================================================= *)
(* Green's identity on a fundamental domain of a subgroup of finite index of *)
(* the modular group, cut off at a height in its cusps, for a harmonic       *)
(* function and a twice continuously differentiable function.                *)
(*                                                                           *)
(* Let G be a subgroup of finite index of the modular group, f a harmonic    *)
(* function on the upper half-plane H and X a twice continuously             *)
(* differentiable function on H, both invariant under G. Let Delta be the    *)
(* Laplacian -y^2 (d^2/dx^2 + d^2/dy^2), which is hyperbolic_laplacian (&0)  *)
(* of Modular/horocycle_coefficients.ml, and dmu = dx dy / y^2 the           *)
(* invariant measure. The translates x(D) of the standard fundamental        *)
(* domain D of the modular group by representatives x of the cosets G x      *)
(* tile a fundamental domain of G (twice if -I is not in G, as in            *)
(* Modular/quotient_integral.ml). The integral of f Delta X dmu over these   *)
(* tiles, each cut off at the height Y in its cusp, is a combination of the  *)
(* constant terms at the height Y of two functions of weight 2 for the       *)
(* modular group, exactly and without any condition at the cusps.            *)
(*                                                                           *)
(* Notation: L is group_carrier modular_group, x.z is                        *)
(* fractional_linear x z, D is modular_fundamental_domain, the cut domain    *)
(* D_Y is {z | z IN D /\ Im z <= Y}, and y = Im z. G is a subgroup of the    *)
(* modular group, G subgroup_of modular_group; it has finite index when it   *)
(* has a set r of representatives of the cosets G x, that is,                *)
(*   FINITE r /\ r SUBSET group_carrier modular_group /\                     *)
(*   !g. g IN group_carrier modular_group                                    *)
(*       ==> ?!x. x IN r /\ g IN right_coset modular_group G x.              *)
(* d/dz and d/dzbar are wirtinger_dz and wirtinger_dbar of 100/green.ml;     *)
(* h |_2 x is modular_slash (&2) x h; c_0(h)(Y) is                           *)
(* horocycle_coefficient h (&0) Y, the constant term of h on the horocycle   *)
(* of height Y; xi_0 f is shadow_operator (&0) f = 2 i cnj(df/dzbar) of      *)
(* Modular/harmonic_weight_one.ml. "f is harmonic" is written in the terms   *)
(* of Modular/maass_holomorphic.ml:                                          *)
(*   continuously_differentiable 1 upper_halfplane f /\                      *)
(*   shadow_operator (&0) f holomorphic_on upper_halfplane,                  *)
(* that is, f is continuously differentiable and df/dzbar is                 *)
(* antiholomorphic.                                                          *)
(*                                                                           *)
(* Main results:                                                             *)
(*   MODULAR_QUOTIENT_GREEN_CUT: let f be harmonic and X twice continuously  *)
(*     differentiable on H, both invariant under G, r a set of               *)
(*     representatives of the cosets G x, and Y >= 1. For every x in r the   *)
(*     function f(x.z) (Delta X)(x.z) / y^2 is integrable over D_Y, and the  *)
(*     sum over x in r of its integrals over D_Y is                          *)
(*       - 2 i c_0(A)(Y) + cnj(c_0(B)(Y)),                                   *)
(*     where A(z) is the sum over x in r of f(x.z) d/dz(X o x)(z) and B(z)   *)
(*     the sum over x in r of (xi_0 f |_2 x)(z) cnj(X(x.z)).                 *)
(*   MODULAR_QUOTIENT_GREEN_BOUNDARY: the functions A and B are continuous   *)
(*     on H, for every finite subset r of L (no invariance is needed).       *)
(*   SHADOW_OPERATOR_HARMONIC_SPLIT: a function f = H1 + cnj H2 with H1 and  *)
(*     H2 holomorphic on H is harmonic in the sense above, and               *)
(*     xi_0 f = 2 i H2'.                                                     *)
(*   WIRTINGER_DZ_TRANSFORM_WITHIN_OPEN, WIRTINGER_DZ_HOLOMORPHIC_COMPOSE,   *)
(*   WIRTINGER_DZ_FRACTIONAL_LINEAR: d/dz is local; the chain rule           *)
(*     d/dz (f o g) = (df/dz o g) g' for a holomorphic inner function g;     *)
(*     for x in L, d/dz (X o x) = (dX/dz) |_2 x.                             *)
(*   CONTINUOUSLY_DIFFERENTIABLE_WIRTINGER_DZ: dX/dz is continuously         *)
(*     differentiable if X is twice continuously differentiable on an open   *)
(*     set (for n + 1 and n derivatives:                                     *)
(*     MQG_CONTINUOUSLY_DIFFERENTIABLE_WIRTINGER_DZ).                        *)
(*   HYPERBOLIC_LAPLACIAN_WIRTINGER: Delta X = - 4 y^2 d/dzbar (dX/dz) for   *)
(*     a twice continuously differentiable X.                                *)
(*   CONTINUOUS_ON_HYPERBOLIC_LAPLACIAN: the Laplacian of weight k of a      *)
(*     twice continuously differentiable function is continuous.             *)
(*                                                                           *)
(* Lemmas of general use: MQG_TRACE_GREEN_CUT (Green's theorem for a         *)
(* function h of weight 2 for G: the sum over x in r of the integrals over   *)
(* D_Y of d/dzbar (h |_2 x) is (i / 2) c_0(sum over x in r of h |_2 x)(Y));  *)
(* MQG_FRECHET_DERIVATIVE_WIRTINGER_DZ (the derivative of dX/dz in terms of  *)
(* the second derivatives of X); MQG_CONTINUOUSLY_DIFFERENTIABLE_TRACE       *)
(* (a sum of translates h |_k x of an n times continuously differentiable    *)
(* function is n times continuously differentiable).                         *)
(*                                                                           *)
(* Method. Let s = xi_0 f, so that df/dzbar = (i / 2) cnj(s), and put        *)
(* h_a = f dX/dz and h_b = s cnj(X). Since s is holomorphic,                 *)
(*   d/dzbar h_a = (i / 2) cnj(s) dX/dz + f d/dzbar (dX/dz),                 *)
(*   d/dzbar h_b = s cnj(dX/dz),                                             *)
(* and with Delta X = - 4 y^2 d/dzbar (dX/dz) this gives                     *)
(*   f Delta X / y^2 = - 4 d/dzbar h_a + 2 i cnj(d/dzbar h_b).               *)
(* For x in L with the lower row (c, d),                                     *)
(*   d/dzbar (h |_2 x)(z) = (d/dzbar h)(x.z) / |c z + d|^4 and               *)
(*   Im(x.z)^2 / Im(z)^2 = 1 / |c z + d|^4,                                  *)
(* so that (MQG_GREEN_INTEGRAND)                                             *)
(*   f(x.z) (Delta X)(x.z) / Im(z)^2 =                                       *)
(*   - 4 d/dzbar (h_a |_2 x)(z) + 2 i cnj(d/dzbar (h_b |_2 x)(z)).           *)
(* If f and X are invariant under G, then h_a and h_b have the weight 2 for  *)
(* G (MQG_WEIGHT_TWO), because d/dz (X o g) = (dX/dz) |_2 g and              *)
(* xi_0 f |_2 g = xi_0 f for g in G. The sum u of the translates h |_2 x,    *)
(* x in r, of a function h of weight 2 for G has the weight 2 for the        *)
(* modular group (MODULAR_SLASH_TRACE_INVARIANT of                           *)
(* Modular/maass_holomorphic.ml), and for such a function Green's theorem    *)
(* on the cut domain reads 2 i integral over D_Y of du/dzbar = - c_0(u)(Y)   *)
(* (COMPLEX_GREEN_MODULAR_CUT_DOMAIN_INVARIANT of the same file): the        *)
(* vertical sides of D_Y cancel, the arc of the unit circle contributes      *)
(* nothing, and the top side gives the constant term. Summing the pointwise  *)
(* identity over r and integrating over D_Y gives the identity on the cut    *)
(* domain.                                                                   *)
(*                                                                           *)
(* Sources: J. H. Bruinier and J. Funke, On two geometric theta lifts, Duke  *)
(* Math. J. 125 (2004) (the operator xi_k and Stokes' theorem on a           *)
(* fundamental domain cut off at the cusps); H. Iwaniec, Spectral Methods    *)
(* of Automorphic Forms (Green's formula for the hyperbolic Laplacian on a   *)
(* fundamental domain); T. Miyake, Modular Forms (fundamental domains of     *)
(* subgroups of finite index of the modular group).                          *)
(* ========================================================================= *)
(* Pruned for this repository: 20 of the 25 theorems of this file are kept.  *)

needs "Modular/quotient_integral.ml";;
needs "Modular/maass_holomorphic.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Harmonic functions: a sum of a holomorphic and an antiholomorphic         *)
(* function is continuously differentiable with a holomorphic shadow of      *)
(* weight 0, twice i times the derivative of the antiholomorphic part.       *)
(* ------------------------------------------------------------------------- *)

let SHADOW_OPERATOR_HARMONIC_SPLIT = prove
 (`!f H1 H2.
        H1 holomorphic_on upper_halfplane /\
        H2 holomorphic_on upper_halfplane /\
        (!z. z IN upper_halfplane ==> f z = H1 z + cnj(H2 z))
        ==> continuously_differentiable 1 upper_halfplane f /\
            (!z. z IN upper_halfplane
                 ==> shadow_operator (&0) f z =
                     Cx(&2) * ii * complex_derivative H2 z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ THEN
    ASM_SMT_TAC[OPEN_UPPER_HALFPLANE; CONTINUOUSLY_DIFFERENTIABLE_ADD;
      CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC;
      CONTINUOUSLY_DIFFERENTIABLE_CNJ];
    ALL_TAC] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `shadow_operator (&0) (\z. H1 z + cnj(H2 z)) z` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SHADOW_OPERATOR_EQ; OPEN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  REWRITE_TAC[shadow_operator; REAL_ZPOW_0; COMPLEX_MUL_LID] THEN
  MP_TAC(ISPECL
   [`H1:complex->complex`; `\z. cnj((H2:complex->complex) z)`; `z:complex`]
   WIRTINGER_DBAR_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE;
     DIFFERENTIABLE_CHAIN_AT; o_DEF; DIFFERENTIABLE_LINEAR; LINEAR_CNJ;
       HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UPPER_HALFPLANE];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[WIRTINGER_DBAR_COMPLEX_DIFFERENTIABLE;
               WIRTINGER_DBAR_CNJ_WIRTINGER_DZ;
               COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE;
               WIRTINGER_DZ_COMPLEX_DERIVATIVE; CNJ_CNJ; COMPLEX_ADD_LID;
                 HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT; OPEN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The derivative d/dz: it depends only on the function near the point; the  *)
(* chain rule for a holomorphic inner function; for a matrix x of the        *)
(* modular group d/dz (X o x) is the translate of weight 2 of dX/dz; and     *)
(* dX/dz is n times continuously differentiable if X is n + 1 times          *)
(* continuously differentiable on an open set, with the derivative given by  *)
(* the second derivatives of X.                                              *)
(* ------------------------------------------------------------------------- *)

let WIRTINGER_DZ_TRANSFORM_WITHIN_OPEN = prove
 (`!f g s z.
        open s /\ z IN s /\ (!w. w IN s ==> f w = g w)
        ==> wirtinger_dz f z = wirtinger_dz g z`,
  ASM_SMT_TAC[WIRTINGER_DZ_FRECHET;
    FRECHET_DERIVATIVE_TRANSFORM_WITHIN_OPEN]);;

let WIRTINGER_DZ_HOLOMORPHIC_COMPOSE = prove
 (`!f g g' z.
        (g has_complex_derivative g') (at z) /\
        f differentiable (at(g z))
        ==> wirtinger_dz (\w. f(g w)) z = wirtinger_dz f (g z) * g'`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [WIRTINGER_DZ_FRECHET] THEN
  ASM_SIMP_TAC[FRECHET_DERIVATIVE_HOLOMORPHIC_COMPOSE; CNJ_MUL; CNJ_II;
               FRECHET_DERIVATIVE_WIRTINGER; CNJ_CX] THEN
  CONV_TAC COMPLEX_RING);;

let WIRTINGER_DZ_FRACTIONAL_LINEAR = prove
 (`!X x z.
        x IN group_carrier modular_group /\ z IN upper_halfplane /\
        X differentiable (at(fractional_linear x z))
        ==> wirtinger_dz (\w. X(fractional_linear x w)) z =
            modular_slash (&2) x (wirtinger_dz X) z`,
  ASM_SMT_TAC[WIRTINGER_DZ_HOLOMORPHIC_COMPOSE;
    HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR_MODULAR; MODULAR_SLASH;
    COMPLEX_ZPOW_2; COMPLEX_POW_2; complex_div]);;

let MQG_CONTINUOUSLY_DIFFERENTIABLE_WIRTINGER_DZ = prove
 (`!n s (X:complex->complex).
        open s /\ continuously_differentiable (SUC n) s X
        ==> continuously_differentiable n s (wirtinger_dz X)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[WIRTINGER_DZ_FRECHET; complex_div] THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_SUB;
    CONTINUOUSLY_DIFFERENTIABLE_CONST;
    CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE;
    CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_LMUL]);;

let CONTINUOUSLY_DIFFERENTIABLE_WIRTINGER_DZ = prove
 (`!s (X:complex->complex).
        open s /\ continuously_differentiable 2 s X
        ==> continuously_differentiable 1 s (wirtinger_dz X)`,
  REWRITE_TAC[TWO; MQG_CONTINUOUSLY_DIFFERENTIABLE_WIRTINGER_DZ]);;

let HAS_DERIVATIVE_COMPLEX_LMUL = prove
 (`!(f:real^N->complex) f' c z.
        (f has_derivative f') (at z)
        ==> ((\x. c * f x) has_derivative (\h. c * f' h)) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`f:real^N->complex`; `\u:complex. c * u`; `f':real^N->complex`;
    `\u:complex. c * u`; `z:real^N`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[o_DEF; HAS_DERIVATIVE_COMPLEX_CMUL]);;

let MQG_FRECHET_DERIVATIVE_WIRTINGER_DZ = prove
 (`!X z h.
        (\w. frechet_derivative X (at w) (Cx(&1))) differentiable (at z) /\
        (\w. frechet_derivative X (at w) ii) differentiable (at z)
        ==> frechet_derivative (wirtinger_dz X) (at z) h =
            (frechet_derivative
              (\w. frechet_derivative X (at w) (Cx(&1))) (at z) h -
             ii * frechet_derivative
                   (\w. frechet_derivative X (at w) ii) (at z) h) /
            Cx(&2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(wirtinger_dz X has_derivative
     (\h. inv(Cx(&2)) *
          (frechet_derivative
            (\w. frechet_derivative X (at w) (Cx(&1))) (at z) h -
           ii * frechet_derivative
                 (\w. frechet_derivative X (at w) ii) (at z) h))) (at z)`
   (fun th -> REWRITE_TAC[GSYM(MATCH_MP FRECHET_DERIVATIVE_AT th)] THEN
              CONV_TAC COMPLEX_FIELD) THEN
  SUBGOAL_THEN
   `wirtinger_dz X =
    \w. inv(Cx(&2)) *
        ((\w. frechet_derivative X (at w) (Cx(&1))) w -
         ii * (\w. frechet_derivative X (at w) ii) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; WIRTINGER_DZ_FRECHET] THEN GEN_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_COMPLEX_LMUL THEN
  MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC HAS_DERIVATIVE_COMPLEX_LMUL] THEN
  ASM_REWRITE_TAC[ETA_AX; GSYM FRECHET_DERIVATIVE_WORKS]);;

(* ------------------------------------------------------------------------- *)
(* The Laplacian of weight 0 is - 4 y^2 d/dzbar d/dz (by the symmetry of the *)
(* second derivative), and the Laplacian of any weight of a twice            *)
(* continuously differentiable function is continuous.                       *)
(* ------------------------------------------------------------------------- *)

let HYPERBOLIC_LAPLACIAN_WIRTINGER = prove
 (`!s X z.
        open s /\ continuously_differentiable 2 s X /\ z IN s
        ==> hyperbolic_laplacian (&0) X z =
            --(Cx(&4) * Cx(Im z pow 2)) *
            wirtinger_dbar (wirtinger_dz X) z`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [CONTINUOUSLY_DIFFERENTIABLE_2]) THEN
  ASM_SIMP_TAC[hyperbolic_laplacian; WIRTINGER_DBAR_FRECHET;
    MQG_FRECHET_DERIVATIVE_WIRTINGER_DZ] THEN
  MP_TAC(ISPECL
   [`X:complex->complex`; `s:complex->bool`; `z:complex`; `Cx(&1)`; `ii`]
   CONTINUOUSLY_DIFFERENTIABLE_2_SYMMETRIC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              COMPLEX_ADD_RID] THEN
  ABBREV_TAC
   `c = frechet_derivative
         (\w. frechet_derivative (X:complex->complex) (at w) ii) (at z)
         (Cx(&1))` THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

let CONTINUOUS_ON_HYPERBOLIC_LAPLACIAN = prove
 (`!k s X. continuously_differentiable 2 s X
           ==> hyperbolic_laplacian k X continuous_on s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [CONTINUOUSLY_DIFFERENTIABLE_2]) THEN
  SUBGOAL_THEN
   `(\z. frechet_derivative (X:complex->complex) (at z) (Cx(&1)))
    continuous_on s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON;
      CONTINUOUSLY_DIFFERENTIABLE_FRECHET_DERIVATIVE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM ETA_AX] THEN
  REWRITE_TAC[hyperbolic_laplacian; CX_POW; CX_MUL] THEN
  REPEAT((MATCH_MP_TAC CONTINUOUS_ON_ADD ORELSE
          MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL) THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[CONTINUOUS_ON_NEG; CONTINUOUS_ON_COMPLEX_POW;
    CONTINUOUS_ON_CONST; REWRITE_RULE[o_DEF] CONTINUOUS_ON_CX_IM]);;

(* ------------------------------------------------------------------------- *)
(* Green's theorem for a function h of weight 2 for G. The sum u of the      *)
(* translates h |_2 x over representatives x of the cosets G x has the       *)
(* weight 2 for the modular group, so 2 i times the integral of du/dzbar     *)
(* over the cut domain is minus the constant term of u at the height Y; and  *)
(* du/dzbar is the sum of the d/dzbar (h |_2 x).                             *)
(* ------------------------------------------------------------------------- *)

let MQG_CONTINUOUSLY_DIFFERENTIABLE_TRACE = prove
 (`!n k r h.
        FINITE r /\ r SUBSET group_carrier modular_group /\
        continuously_differentiable n upper_halfplane h
        ==> continuously_differentiable n upper_halfplane
              (\z. vsum r (\x. modular_slash k x h z))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_VSUM THEN
  ASM_SMT_TAC[OPEN_UPPER_HALFPLANE; ETA_AX;
    CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH; IN_MODULAR_GROUP]);;

let MQG_TRACE_GREEN_CUT = prove
 (`!G r h Y.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        continuously_differentiable 1 upper_halfplane h /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash (&2) g h z = h z) /\
        &1 <= Y
        ==> (!x. x IN r
                 ==> wirtinger_dbar (modular_slash (&2) x h) integrable_on
                     {z | z IN modular_fundamental_domain /\ Im z <= Y}) /\
            vsum r
             (\x. integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
                           (wirtinger_dbar (modular_slash (&2) x h))) =
            ii / Cx(&2) *
            horocycle_coefficient
             (\z. vsum r (\x. modular_slash (&2) x h z)) (&0) Y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN r
        ==> continuously_differentiable 1 upper_halfplane
              (modular_slash (&2) x h)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_MODULAR_SLASH; IN_MODULAR_GROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN r
        ==> wirtinger_dbar (modular_slash (&2) x h) integrable_on
            {z | z IN modular_fundamental_domain /\ Im z <= Y}`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[COMPLEX_GREEN_MODULAR_CUT_DOMAIN];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = \z. vsum r (\x. modular_slash (&2) x h z)` THEN
  SUBGOAL_THEN
   `continuously_differentiable 1 upper_halfplane (u:complex->complex)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MQG_CONTINUOUSLY_DIFFERENTIABLE_TRACE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
          ==> modular_slash (&2) g u z = u z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_SLASH_TRACE_INVARIANT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`u:complex->complex`; `Y:real`]
    COMPLEX_GREEN_MODULAR_CUT_DOMAIN_INVARIANT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_t`; `z:complex`]) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; MODULAR_SLASH_T];
      FIRST_X_ASSUM(MP_TAC o SPECL [`sl2_s`; `z:complex`]) THEN
      ASM_REWRITE_TAC[MODULAR_GROUP_GENERATORS; MODULAR_SLASH_S;
                      COMPLEX_ZPOW_2] THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP UPPER_HALFPLANE_NONZERO) THEN
      CONV_TAC COMPLEX_FIELD];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN
   `integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
             (wirtinger_dbar u) =
    vsum r
     (\x. integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
                   (wirtinger_dbar (modular_slash (&2) x h)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM INTEGRAL_VSUM] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `z:complex` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    EXPAND_TAC "u" THEN
    MP_TAC(ISPECL
     [`\x w. modular_slash (&2) x h w`; `r:int^2^2->bool`; `z:complex`]
     WIRTINGER_DBAR_VSUM) THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT;
      MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
    ALL_TAC] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The two boundary functions. For f continuously differentiable with the    *)
(* holomorphic shadow s = xi_0 f and X twice continuously differentiable,    *)
(* the functions h_a = f dX/dz and h_b = s cnj(X) are continuously           *)
(* differentiable; their translates of weight 2 by x are                     *)
(* f(x.z) d/dz(X o x)(z) and (s |_2 x)(z) cnj(X(x.z)), so the sums of these  *)
(* over a finite set of matrices are continuous; and h_a, h_b have the       *)
(* weight 2 for G if f and X are invariant under G.                          *)
(* ------------------------------------------------------------------------- *)

let MQG_SLASH_MUL_WIRTINGER_DZ = prove
 (`!f X x z.
        x IN group_carrier modular_group /\ z IN upper_halfplane /\
        X differentiable (at(fractional_linear x z))
        ==> modular_slash (&2) x (\w. f w * wirtinger_dz X w) z =
            f(fractional_linear x z) *
            wirtinger_dz (\w. X(fractional_linear x w)) z`,
  SIMP_TAC[WIRTINGER_DZ_FRACTIONAL_LINEAR; MODULAR_SLASH; complex_div;
    COMPLEX_MUL_ASSOC]);;

let MQG_SLASH_MUL_CNJ = prove
 (`!s X x z.
        modular_slash (&2) x (\w. s w * cnj(X w)) z =
        modular_slash (&2) x s z * cnj(X(fractional_linear x z))`,
  REWRITE_TAC[MODULAR_SLASH; complex_div] THEN REPEAT GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let MQG_CONTINUOUSLY_DIFFERENTIABLE_MUL = prove
 (`!f s X.
        continuously_differentiable 1 upper_halfplane f /\
        s holomorphic_on upper_halfplane /\
        continuously_differentiable 2 upper_halfplane X
        ==> continuously_differentiable 1 upper_halfplane
              (\w. f w * wirtinger_dz X w) /\
            continuously_differentiable 1 upper_halfplane
              (\w. s w * cnj(X w))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_COMPLEX_MUL THEN
  ASM_SIMP_TAC[OPEN_UPPER_HALFPLANE; ETA_AX;
               CONTINUOUSLY_DIFFERENTIABLE_WIRTINGER_DZ;
               CONTINUOUSLY_DIFFERENTIABLE_HOLOMORPHIC] THEN
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_CNJ; OPEN_UPPER_HALFPLANE;
    CONTINUOUSLY_DIFFERENTIABLE_MONO]);;

let MQG_TRACE_EQ = prove
 (`!r f s X z.
        r SUBSET group_carrier modular_group /\
        continuously_differentiable 2 upper_halfplane X /\
        z IN upper_halfplane
        ==> vsum r (\x. modular_slash (&2) x
                          (\w. f w * wirtinger_dz X w) z) =
            vsum r (\x. f(fractional_linear x z) *
                        wirtinger_dz (\w. X(fractional_linear x w)) z) /\
            vsum r (\x. modular_slash (&2) x (\w. s w * cnj(X w)) z) =
            vsum r (\x. modular_slash (&2) x s z *
                        cnj(X(fractional_linear x z)))`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[MQG_SLASH_MUL_CNJ; VSUM_EQ;
    MQG_SLASH_MUL_WIRTINGER_DZ;
    CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT;
    FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]);;

let MODULAR_QUOTIENT_GREEN_BOUNDARY = prove
 (`!r f X.
        FINITE r /\ r SUBSET group_carrier modular_group /\
        continuously_differentiable 1 upper_halfplane f /\
        shadow_operator (&0) f holomorphic_on upper_halfplane /\
        continuously_differentiable 2 upper_halfplane X
        ==> (\z. vsum r
                  (\x. f(fractional_linear x z) *
                       wirtinger_dz (\w. X(fractional_linear x w)) z))
            continuous_on upper_halfplane /\
            (\z. vsum r
                  (\x. modular_slash (&2) x (shadow_operator (&0) f) z *
                       cnj(X(fractional_linear x z))))
            continuous_on upper_halfplane`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`f:complex->complex`; `shadow_operator (&0) f`; `X:complex->complex`]
   MQG_CONTINUOUSLY_DIFFERENTIABLE_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_EQ THENL
   [EXISTS_TAC
     `\z. vsum r (\x. modular_slash (&2) x
                        (\w. f w * wirtinger_dz X w) z)`;
    EXISTS_TAC
     `\z. vsum r (\x. modular_slash (&2) x
                        (\w. shadow_operator (&0) f w * cnj(X w)) z)`] THEN
  ASM_SIMP_TAC[MQG_TRACE_EQ; ETA_AX] THEN
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON;
    MQG_CONTINUOUSLY_DIFFERENTIABLE_TRACE]);;

let MQG_WEIGHT_TWO = prove
 (`!G f X.
        G SUBSET group_carrier modular_group /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        continuously_differentiable 2 upper_halfplane X /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> X(fractional_linear g z) = X z)
        ==> (!g z. g IN G /\ z IN upper_halfplane
                   ==> modular_slash (&2) g (\w. f w * wirtinger_dz X w) z =
                       f z * wirtinger_dz X z) /\
            (!g z. g IN G /\ z IN upper_halfplane
                   ==> modular_slash (&2) g
                         (\w. shadow_operator (&0) f w * cnj(X w)) z =
                       shadow_operator (&0) f z * cnj(X z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g z. g IN G /\ z IN upper_halfplane
          ==> modular_slash (&0) g f z = f z`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[MODULAR_SLASH; COMPLEX_ZPOW_0; COMPLEX_DIV_1]; ALL_TAC] THEN
  MP_TAC(SPECL [`&0:int`; `G:int^2^2->bool`; `f:complex->complex`]
    MODULAR_SLASH_SHADOW_OPERATOR_INVARIANT) THEN
  ASM_REWRITE_TAC[INT_SUB_RZERO] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[MQG_SLASH_MUL_CNJ; ETA_AX] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`f:complex->complex`; `X:complex->complex`; `g:int^2^2`; `z:complex`]
   MQG_SLASH_MUL_WIRTINGER_DZ) THEN
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT;
    FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE;
    WIRTINGER_DZ_TRANSFORM_WITHIN_OPEN; OPEN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The integrand. With df/dzbar = (i / 2) cnj(s),                            *)
(*   d/dzbar h_a = (i / 2) cnj(s) dX/dz + f d/dzbar (dX/dz),                 *)
(*   d/dzbar h_b = s cnj(dX/dz),                                             *)
(* and Delta X = - 4 y^2 d/dzbar (dX/dz), so that                            *)
(*   f Delta X / y^2 = - 4 d/dzbar h_a + 2 i cnj(d/dzbar h_b);               *)
(* at x.z this is the same identity for the translates h_a |_2 x, h_b |_2 x  *)
(* at z, since d/dzbar (h |_2 x)(z) = (d/dzbar h)(x.z) / |c z + d|^4 and     *)
(* Im(x.z)^2 / Im(z)^2 = 1 / |c z + d|^4 for the lower row (c, d) of x.      *)
(* ------------------------------------------------------------------------- *)

let MQG_GREEN_INTEGRAND = prove
 (`!f X x z.
        continuously_differentiable 1 upper_halfplane f /\
        shadow_operator (&0) f holomorphic_on upper_halfplane /\
        continuously_differentiable 2 upper_halfplane X /\
        x IN group_carrier modular_group /\ z IN upper_halfplane
        ==> (f(fractional_linear x z) *
             hyperbolic_laplacian (&0) X (fractional_linear x z)) /
            Cx(Im z pow 2) =
            --Cx(&4) *
            wirtinger_dbar
             (modular_slash (&2) x (\w. f w * wirtinger_dz X w)) z +
            Cx(&2) * ii *
            cnj(wirtinger_dbar
                 (modular_slash (&2) x
                   (\w. shadow_operator (&0) f w * cnj(X w))) z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [IN_MODULAR_GROUP]) THEN
  ABBREV_TAC `w = fractional_linear x z` THEN
  SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
   [ASM_SMT_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `f differentiable (at w) /\ X differentiable (at w) /\
    wirtinger_dz X differentiable (at w) /\
    (\w. f w * wirtinger_dz X w) differentiable (at w) /\
    (\w. shadow_operator (&0) f w * cnj(X w)) differentiable (at w) /\
    shadow_operator (&0) f complex_differentiable (at w)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_WIRTINGER_DZ;
      OPEN_UPPER_HALFPLANE; CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT;
      MQG_CONTINUOUSLY_DIFFERENTIABLE_MUL;
      HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w. cnj((X:complex->complex) w)) differentiable (at w)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`X:complex->complex`; `cnj`; `w:complex`]
      DIFFERENTIABLE_CHAIN_AT) THEN
    ASM_SIMP_TAC[o_DEF; DIFFERENTIABLE_LINEAR; LINEAR_CNJ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[WIRTINGER_DBAR_MODULAR_SLASH; INT_LT_01; WIRTINGER_DBAR_MUL;
    WIRTINGER_DBAR_COMPLEX_DIFFERENTIABLE; ETA_AX; COMPLEX_MUL_LZERO;
    COMPLEX_DIFFERENTIABLE_IMP_DIFFERENTIABLE; COMPLEX_ADD_LID] THEN
  ASM_SIMP_TAC[WIRTINGER_DBAR_CNJ_WIRTINGER_DZ; HYPERBOLIC_LAPLACIAN_WIRTINGER;
    OPEN_UPPER_HALFPLANE; shadow_operator; REAL_ZPOW_0; COMPLEX_MUL_LID] THEN
  SUBGOAL_THEN
   `Cx(Im w) =
    Cx(Im z) / (automorphy_factor x z * cnj(automorphy_factor x z))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_FRACTIONAL_LINEAR_MODULAR; COMPLEX_MUL_CNJ; CX_DIV; CX_POW];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CX_POW; CNJ_MUL; CNJ_DIV; CNJ_CNJ; CNJ_II; CNJ_CX;
                  CNJ_POW; COMPLEX_ZPOW_2; int_of_num_th] THEN
  SUBGOAL_THEN
   `~(automorphy_factor x z = Cx(&0)) /\
    ~(cnj(automorphy_factor x z) = Cx(&0)) /\ ~(Cx(Im z) = Cx(&0))`
  MP_TAC THENL
   [ASM_SMT_TAC[CNJ_EQ_0; CX_INJ; IN_UPPER_HALFPLANE;
     AUTOMORPHY_FACTOR_NONZERO];
    ALL_TAC] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;

(* ------------------------------------------------------------------------- *)
(* Green's identity on the cut domain, for a set of representatives of the   *)
(* cosets G x.                                                               *)
(* ------------------------------------------------------------------------- *)

let MODULAR_QUOTIENT_GREEN_CUT = prove
 (`!G r f X Y.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        continuously_differentiable 1 upper_halfplane f /\
        shadow_operator (&0) f holomorphic_on upper_halfplane /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> f(fractional_linear g z) = f z) /\
        continuously_differentiable 2 upper_halfplane X /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> X(fractional_linear g z) = X z) /\
        &1 <= Y
        ==> (!x. x IN r
                 ==> (\z. (f(fractional_linear x z) *
                           hyperbolic_laplacian (&0) X
                             (fractional_linear x z)) /
                          Cx(Im z pow 2))
                     integrable_on
                     {z | z IN modular_fundamental_domain /\ Im z <= Y}) /\
            vsum r
             (\x. integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
                   (\z. (f(fractional_linear x z) *
                         hyperbolic_laplacian (&0) X
                           (fractional_linear x z)) /
                        Cx(Im z pow 2))) =
            --(Cx(&2) * ii) *
            horocycle_coefficient
             (\z. vsum r
                   (\x. f(fractional_linear x z) *
                        wirtinger_dz (\w. X(fractional_linear x w)) z))
             (&0) Y +
            cnj(horocycle_coefficient
                 (\z. vsum r
                       (\x. modular_slash (&2) x (shadow_operator (&0) f) z *
                            cnj(X(fractional_linear x z))))
                 (&0) Y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP SUBGROUP_OF_IMP_SUBSET) THEN
  SUBGOAL_THEN `&0 < Y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL
   [`f:complex->complex`; `shadow_operator (&0) f`; `X:complex->complex`]
   MQG_CONTINUOUSLY_DIFFERENTIABLE_MUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL MQG_WEIGHT_TWO) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `r:int^2^2->bool`;
    `\w. (f:complex->complex) w * wirtinger_dz X w`; `Y:real`]
   MQG_TRACE_GREEN_CUT) THEN
  MP_TAC(SPECL
   [`G:int^2^2->bool`; `r:int^2^2->bool`;
    `\w. shadow_operator (&0) f w * cnj((X:complex->complex) w)`; `Y:real`]
   MQG_TRACE_GREEN_CUT) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ha = \w. (f:complex->complex) w * wirtinger_dz X w` THEN
  ABBREV_TAC
   `hb = \w. shadow_operator (&0) f w * cnj((X:complex->complex) w)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN r
        ==> ((\z. (f(fractional_linear x z) *
                   hyperbolic_laplacian (&0) X (fractional_linear x z)) /
                  Cx(Im z pow 2))
             has_integral
             (--Cx(&4) *
              integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
                       (wirtinger_dbar (modular_slash (&2) x ha)) +
              Cx(&2) * ii *
              cnj(integral
                   {z | z IN modular_fundamental_domain /\ Im z <= Y}
                   (wirtinger_dbar (modular_slash (&2) x hb)))))
            {z | z IN modular_fundamental_domain /\ Im z <= Y}`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
    EXISTS_TAC
     `\z. --Cx(&4) * wirtinger_dbar (modular_slash (&2) x ha) z +
          Cx(&2) * ii * cnj(wirtinger_dbar (modular_slash (&2) x hb) z)` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[MQG_GREEN_INTEGRAND;
       MODULAR_FUNDAMENTAL_DOMAIN_SUBSET_UPPER_HALFPLANE];
      MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THEN
      REPEAT(MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL) THEN
      ASM_SIMP_TAC[HAS_INTEGRAL_CNJ_EQ; GSYM HAS_INTEGRAL_INTEGRAL; ETA_AX]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[integrable_on];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `vsum r
     (\x. --Cx(&4) *
          integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
                   (wirtinger_dbar (modular_slash (&2) x ha)) +
          Cx(&2) * ii *
          cnj(integral
               {z | z IN modular_fundamental_domain /\ Im z <= Y}
               (wirtinger_dbar (modular_slash (&2) x hb))))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[VSUM_EQ; INTEGRAL_UNIQUE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_ADD; VSUM_COMPLEX_LMUL; GSYM CNJ_VSUM] THEN
  SUBGOAL_THEN
   `horocycle_coefficient
     (\z. vsum r (\x. modular_slash (&2) x ha z)) (&0) Y =
    horocycle_coefficient
     (\z. vsum r
           (\x. f(fractional_linear x z) *
                wirtinger_dz (\w. X(fractional_linear x w)) z)) (&0) Y /\
    horocycle_coefficient
     (\z. vsum r (\x. modular_slash (&2) x hb z)) (&0) Y =
    horocycle_coefficient
     (\z. vsum r
           (\x. modular_slash (&2) x (shadow_operator (&0) f) z *
                cnj(X(fractional_linear x z)))) (&0) Y`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC HOROCYCLE_COEFFICIENT_EQ THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL
     [`r:int^2^2->bool`; `f:complex->complex`; `shadow_operator (&0) f`;
      `X:complex->complex`; `Cx t + ii * Cx Y`] MQG_TRACE_EQ) THEN
    ASM_SIMP_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
      REAL_ADD_LID];
    ALL_TAC] THEN
  REWRITE_TAC[CNJ_MUL; CNJ_DIV; CNJ_II; CNJ_CX] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD);;
