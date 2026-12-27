(* ========================================================================= *)
(* Functions on the upper half-plane of at most exponential growth in the    *)
(* height.                                                                   *)
(*                                                                           *)
(* The height of a point z of the upper half-plane is                        *)
(*                                                                           *)
(*   (norm z pow 2 + &1) / Im z,                                             *)
(*                                                                           *)
(* that is, 2 cosh of the hyperbolic distance from z to i. It is at least    *)
(* Im z and at least 1 / Im z, so that it is large exactly near the boundary *)
(* of the half-plane, the point at infinity included. One constant is        *)
(* defined:                                                                  *)
(*                                                                           *)
(*   halfplane_growth f <=> there are real numbers B and c such that         *)
(*                          |f(z)| <= B exp(c (|z|^2 + 1) / Im z)            *)
(*                          for all z in the upper half-plane.               *)
(*                                                                           *)
(* The functions with this property form a ring, and the ring is mapped to   *)
(* itself by the substitution of g z = fractional_linear g z for every       *)
(* integral matrix g of positive determinant, because such a substitution    *)
(* multiplies the height at most by a constant (a bound near the cusp +i oo  *)
(* alone would not be preserved). A function of period 1 with the property   *)
(* has at most a pole at +i oo.                                              *)
(*                                                                           *)
(* The class:                                                                *)
(*   HALFPLANE_HEIGHT_BOUNDS: the height is positive, at least Im z and at   *)
(*     least 1 / Im z.                                                       *)
(*   HALFPLANE_GROWTH_EXP_MONO, HALFPLANE_GROWTH_EXP_GE_1: with h the height *)
(*     of z, B exp(c h) increases with B >= 0 and with c, and exp(c h) >= 1  *)
(*     for c >= 0.                                                           *)
(*   HALFPLANE_GROWTH_POS: B and c can be taken positive.                    *)
(*   HALFPLANE_GROWTH_CONST, HALFPLANE_GROWTH_ADD, HALFPLANE_GROWTH_SUB,     *)
(*     HALFPLANE_GROWTH_NEG, HALFPLANE_GROWTH_MUL, HALFPLANE_GROWTH_POW,     *)
(*     HALFPLANE_GROWTH_VSUM: constants, sums, differences, products, powers *)
(*     and finite sums.                                                      *)
(*   HALFPLANE_GROWTH_EQ, HALFPLANE_GROWTH_BOUND: the property depends only  *)
(*     on the values on the upper half-plane, and it passes from f to every  *)
(*     g with |g| <= a + b |f| there.                                        *)
(*                                                                           *)
(* Substitutions:                                                            *)
(*   HALFPLANE_HEIGHT_LINEAR_FORM: |a z + b|^2 <= (a^2 + b^2) (|z|^2 + 1)    *)
(*     for real a and b.                                                     *)
(*   HALFPLANE_HEIGHT_FRACTIONAL_LINEAR: for an integral matrix g with the   *)
(*     rows (a,b), (c,d) and determinant D > 0, the height of g z, which is  *)
(*     (|a z + b|^2 + |c z + d|^2) / (D Im z), is at most                    *)
(*     (a^2 + b^2 + c^2 + d^2) / D times the height of z.                    *)
(*   HALFPLANE_HEIGHT_AFFINE: the height of a z + b, for real a > 0 and b,   *)
(*     is at most (a^2 + b^2 + 1) / a times the height of z.                 *)
(*   HALFPLANE_GROWTH_COMPOSE: if a map m of the upper half-plane to itself  *)
(*     multiplies the height at most by a constant, then f o m has the       *)
(*     property when f has it. Hence                                         *)
(*   HALFPLANE_GROWTH_FRACTIONAL_LINEAR, HALFPLANE_GROWTH_AFFINE: the cases  *)
(*     m z = g z and m z = a z + b.                                          *)
(*                                                                           *)
(* Modular functions:                                                        *)
(*   HALFPLANE_GROWTH_PERIODIC_POLE: if f has the property and the period    *)
(*     1, then nome (&1) z pow m * f z is bounded at +i oo for some m.       *)
(*   HALFPLANE_GROWTH_INV_IM_POW: every f with a bound of the form           *)
(*     |f(z)| <= C max(1, (Im z)^-k) has the property.                       *)
(*   MODULAR_ORBIT_IM_LE_HEIGHT: for g in the modular group, Im(g z) is at   *)
(*     most the height of z.                                                 *)
(*   MODULAR_DISCRIMINANT_LOWER_BOUND: on the fundamental domain,            *)
(*     |Delta(z)| >= c exp(-2 pi Im z) with a constant c > 0.                *)
(*   HALFPLANE_GROWTH_MODULAR_DISCRIMINANT: Delta and 1 / Delta have the     *)
(*     property; the bound for 1 / Delta at z comes from the lower bound for *)
(*     Delta at the point of the fundamental domain in the orbit of z.       *)
(*   HALFPLANE_GROWTH_KLEIN_J: j = E_4^3 / Delta has the property.           *)
(*                                                                           *)
(* Sources: for the hyperbolic distance, A. F. Beardon, "The Geometry of     *)
(* Discrete Groups", chapter 7; for the bound C max(1, (Im z)^-k) of a       *)
(* modular form of weight k, T. Miyake, "Modular Forms", chapter 2; for      *)
(* Delta and the fundamental domain, J.-P. Serre, "A Course in Arithmetic",  *)
(* chapter VII.                                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 27 of the 29 theorems of this file are kept.  *)

needs "Modular/subgroup_forms.ml";;
needs "Modular/klein_j.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The growth condition, and the height (norm z pow 2 + &1) / Im z.          *)
(* ------------------------------------------------------------------------- *)

let halfplane_growth = new_definition
 `halfplane_growth (f:complex->complex) <=>
        ?B c. !z. z IN upper_halfplane
                  ==> norm(f z) <= B * exp(c * (norm z pow 2 + &1) / Im z)`;;

let HALFPLANE_HEIGHT_BOUNDS = prove
 (`!z. z IN upper_halfplane
       ==> &0 < (norm z pow 2 + &1) / Im z /\
           Im z <= (norm z pow 2 + &1) / Im z /\
           inv(Im z) <= (norm z pow 2 + &1) / Im z`,
  ASM_SMT_TAC[IN_UPPER_HALFPLANE; REAL_LE_RDIV_EQ;
    REAL_MUL_LINV; COMPLEX_SQNORM;
    REAL_LE_POW_2]);;

let HALFPLANE_GROWTH_EXP_MONO = prove
 (`!b b' c c' z.
        z IN upper_halfplane /\ &0 <= b /\ b <= b' /\ c <= c'
        ==> b * exp(c * (norm z pow 2 + &1) / Im z) <=
            b' * exp(c' * (norm z pow 2 + &1) / Im z)`,
  ASM_SMT_TAC[REAL_LE_MUL2; REAL_EXP_POS_LE; REAL_EXP_MONO_LE; REAL_LE_RMUL;
    HALFPLANE_HEIGHT_BOUNDS]);;

let HALFPLANE_GROWTH_EXP_GE_1 = prove
 (`!c z. z IN upper_halfplane /\ &0 <= c
         ==> &1 <= exp(c * (norm z pow 2 + &1) / Im z)`,
  ASM_SMT_TAC[REAL_EXP_LE_X; REAL_LE_MUL;
    HALFPLANE_HEIGHT_BOUNDS]);;

let HALFPLANE_GROWTH_POS = prove
 (`!f. halfplane_growth f <=>
       ?B c. &0 < B /\ &0 < c /\
             !z. z IN upper_halfplane
                 ==> norm(f z) <= B * exp(c * (norm z pow 2 + &1) / Im z)`,
  GEN_TAC THEN REWRITE_TAC[halfplane_growth] THEN EQ_TAC THENL
   [ALL_TAC; MESON_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` (X_CHOOSE_TAC `c:real`)) THEN
  MAP_EVERY EXISTS_TAC [`abs B + &1:real`; `abs c + &1:real`] THEN
  REPEAT(CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `b * e <= abs b * e /\ abs b * e <= b' * e'
    ==> n <= b * e ==> n <= b' * e'`) THEN
  ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE; HALFPLANE_GROWTH_EXP_MONO]);;

(* ------------------------------------------------------------------------- *)
(* The functions with the property form a ring.                              *)
(* ------------------------------------------------------------------------- *)

let HALFPLANE_GROWTH_CONST = prove
 (`!c. halfplane_growth (\z. c)`,
  ASM_SMT_TAC[halfplane_growth; REAL_EXP_0]);;

let HALFPLANE_GROWTH_EQ = prove
 (`!f g. halfplane_growth f /\ (!z. z IN upper_halfplane ==> g z = f z)
         ==> halfplane_growth g`,
  REWRITE_TAC[halfplane_growth] THEN MESON_TAC[]);;

let HALFPLANE_GROWTH_BOUND = prove
 (`!f g a b. halfplane_growth f /\
             (!z. z IN upper_halfplane ==> norm(g z) <= a + b * norm(f z))
             ==> halfplane_growth g`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [HALFPLANE_GROWTH_POS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[halfplane_growth] THEN
  MAP_EVERY EXISTS_TAC [`abs a + abs b * B:real`; `c:real`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL HALFPLANE_GROWTH_EXP_GE_1) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  SPEC_TAC(`exp(c * (norm(z:complex) pow 2 + &1) / Im z)`,`e:real`) THEN
  GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `b * norm((f:complex->complex) z) <= abs b * B * e /\
    abs a <= abs a * e`
  MP_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `abs b * norm((f:complex->complex) z)` THEN
      ASM_SMT_TAC[NORM_POS_LE; REAL_LE_LMUL];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ASM_SMT_TAC[]]);;

let HALFPLANE_GROWTH_ADD = prove
 (`!f g. halfplane_growth f /\ halfplane_growth g
         ==> halfplane_growth (\z. f z + g z)`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [HALFPLANE_GROWTH_POS] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; LEFT_IMP_EXISTS_THM;
    RIGHT_AND_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`B1:real`; `c1:real`; `B2:real`; `c2:real`] THEN
  STRIP_TAC THEN REWRITE_TAC[halfplane_growth] THEN
  MAP_EVERY EXISTS_TAC [`B1 + B2:real`; `c1 + c2:real`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:complex) <= a /\ norm(y:complex) <= b
    ==> norm(x + y) <= a + b`) THEN
  ASM_SMT_TAC[REAL_LE_TRANS; HALFPLANE_GROWTH_EXP_MONO]);;

let HALFPLANE_GROWTH_NEG = prove
 (`!f. halfplane_growth f ==> halfplane_growth (\z. --(f z))`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HALFPLANE_GROWTH_BOUND THEN
  MAP_EVERY EXISTS_TAC [`f:complex->complex`; `&0`; `&1`] THEN
  ASM_REWRITE_TAC[NORM_NEG] THEN REAL_ARITH_TAC);;

let HALFPLANE_GROWTH_SUB = prove
 (`!f g. halfplane_growth f /\ halfplane_growth g
         ==> halfplane_growth (\z. f z - g z)`,
  ASM_SIMP_TAC[complex_sub; HALFPLANE_GROWTH_ADD; HALFPLANE_GROWTH_NEG]);;

let HALFPLANE_GROWTH_MUL = prove
 (`!f g. halfplane_growth f /\ halfplane_growth g
         ==> halfplane_growth (\z. f z * g z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[halfplane_growth; LEFT_AND_EXISTS_THM;
    LEFT_IMP_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`B1:real`; `c1:real`; `B2:real`; `c2:real`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`B1 * B2:real`; `c1 + c2:real`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; REAL_ADD_RDISTRIB; REAL_EXP_ADD] THEN
  ONCE_REWRITE_TAC[REAL_ARITH
   `(b1 * b2) * e1 * e2:real = (b1 * e1) * (b2 * e2)`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE]);;

let HALFPLANE_GROWTH_POW = prove
 (`!f n. halfplane_growth f ==> halfplane_growth (\z. f z pow n)`,
  GEN_TAC THEN REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[complex_pow; HALFPLANE_GROWTH_CONST] THEN
  ASM_SMT_TAC[HALFPLANE_GROWTH_MUL]);;

let HALFPLANE_GROWTH_VSUM = prove
 (`!f k:A->bool.
        FINITE k /\ (!i. i IN k ==> halfplane_growth (f i))
        ==> halfplane_growth (\z. vsum k (\i. f i z))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; HALFPLANE_GROWTH_CONST] THEN
  ASM_SMT_TAC[HALFPLANE_GROWTH_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The height of the image of z under an integral matrix of positive         *)
(* determinant, and under z |-> a z + b with a > 0 and b real: it is at most *)
(* a constant times the height of z. Both follow from the inequality         *)
(* |a z + b|^2 <= (a^2 + b^2) (|z|^2 + 1) of Cauchy and Schwarz.             *)
(* ------------------------------------------------------------------------- *)

let HALFPLANE_HEIGHT_LINEAR_FORM = prove
 (`!a b z. norm(Cx a * z + Cx b) pow 2 <=
           (a pow 2 + b pow 2) * (norm z pow 2 + &1)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[COMPLEX_SQNORM; RE_ADD; IM_ADD; RE_MUL_CX; IM_MUL_CX;
              RE_CX; IM_CX; REAL_ADD_RID] THEN
  MP_TAC(SPEC `a - b * Re z` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `b * Im z` REAL_LE_POW_2) THEN
  REAL_ARITH_TAC);;

let HALFPLANE_HEIGHT_FRACTIONAL_LINEAR = prove
 (`!g z. &0 < ring_matrix_det integer_ring g /\ z IN upper_halfplane
         ==> (norm(fractional_linear g z) pow 2 + &1) /
             Im(fractional_linear g z) <=
             real_of_int(g$1$1 pow 2 + g$1$2 pow 2 +
                         g$2$1 pow 2 + g$2$2 pow 2) /
             real_of_int(ring_matrix_det integer_ring g) *
             (norm z pow 2 + &1) / Im z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(automorphy_factor g z = Cx(&0))` ASSUME_TAC THENL
   [ASM_SMT_TAC[AUTOMORPHY_FACTOR_NONZERO; IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  REWRITE_TAC[IM_FRACTIONAL_LINEAR; FRACTIONAL_LINEAR_AUTOMORPHY_FACTOR;
    COMPLEX_NORM_DIV; REAL_POW_DIV; int_add_th; int_pow_th] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a + b + c + d:real = (a + b) + (c + d)`] THEN
  MP_TAC(ISPECL [`real_of_int((g:int^2^2)$1$1)`;
                 `real_of_int((g:int^2^2)$1$2)`; `z:complex`]
    HALFPLANE_HEIGHT_LINEAR_FORM) THEN
  MP_TAC(ISPECL [`real_of_int((g:int^2^2)$2$1)`;
                 `real_of_int((g:int^2^2)$2$2)`; `z:complex`]
    HALFPLANE_HEIGHT_LINEAR_FORM) THEN
  REWRITE_TAC[GSYM automorphy_factor] THEN
  SUBGOAL_THEN `&0 < norm(automorphy_factor g z) pow 2` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; COMPLEX_NORM_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < real_of_int(ring_matrix_det integer_ring (g:int^2^2))`
  MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
  UNDISCH_TAC `z IN upper_halfplane` THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE] THEN
  SPEC_TAC(`norm(automorphy_factor g z) pow 2`,`n:real`) THEN
  SPEC_TAC(`norm(Cx(real_of_int((g:int^2^2)$1$1)) * z +
                 Cx(real_of_int(g$1$2))) pow 2`,`p:real`) THEN
  SPEC_TAC(`real_of_int(ring_matrix_det integer_ring (g:int^2^2))`,
           `d:real`) THEN
  SPEC_TAC(`norm(z:complex) pow 2 + &1`,`s:real`) THEN
  SPEC_TAC(`Im z`,`y:real`) THEN
  SPEC_TAC(`real_of_int((g:int^2^2)$1$1) pow 2 +
            real_of_int(g$1$2) pow 2`,`u:real`) THEN
  SPEC_TAC(`real_of_int((g:int^2^2)$2$1) pow 2 +
            real_of_int(g$2$2) pow 2`,`v:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LT_MUL;
    REAL_FIELD `&0 < n /\ &0 < d /\ &0 < y
                ==> (p / n + &1) / (d * y / n) = (p + n) / (d * y)`;
    REAL_FIELD `&0 < d /\ &0 < y ==> c / d * s / y = (c * s) / (d * y)`] THEN
  ASM_REAL_ARITH_TAC);;

let HALFPLANE_HEIGHT_AFFINE = prove
 (`!a b z. &0 < a /\ z IN upper_halfplane
           ==> Cx a * z + Cx b IN upper_halfplane /\
               (norm(Cx a * z + Cx b) pow 2 + &1) / Im(Cx a * z + Cx b) <=
               (a pow 2 + b pow 2 + &1) / a * (norm z pow 2 + &1) / Im z`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
  MP_TAC(SPEC_ALL HALFPLANE_HEIGHT_LINEAR_FORM) THEN
  SUBGOAL_THEN `&1 <= norm(z:complex) pow 2 + &1` MP_TAC THENL
   [REWRITE_TAC[REAL_LE_ADDL; REAL_LE_POW_2]; ALL_TAC] THEN
  SPEC_TAC(`norm(Cx a * z + Cx b) pow 2`,`p:real`) THEN
  SPEC_TAC(`norm(z:complex) pow 2 + &1`,`s:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LT_MUL; REAL_FIELD
   `&0 < a /\ &0 < y ==> c / a * s / y = (c * s) / (a * y)`] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Substitution of a map that multiplies the height at most by a constant.   *)
(* ------------------------------------------------------------------------- *)

let HALFPLANE_GROWTH_COMPOSE = prove
 (`!f m k.
        halfplane_growth f /\
        (!z. z IN upper_halfplane
             ==> m z IN upper_halfplane /\
                 (norm(m z) pow 2 + &1) / Im(m z) <=
                 k * (norm z pow 2 + &1) / Im z)
        ==> halfplane_growth (\z. f(m z))`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [HALFPLANE_GROWTH_POS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "m")) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[halfplane_growth] THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `c * k:real`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  REMOVE_THEN "m" (MP_TAC o SPEC `z:complex`) THEN ASM_SMT_TAC[REAL_LE_TRANS;
    REAL_LE_LMUL; REAL_EXP_MONO_LE; REAL_MUL_ASSOC]);;

let HALFPLANE_GROWTH_FRACTIONAL_LINEAR = prove
 (`!f g. halfplane_growth f /\ &0 < ring_matrix_det integer_ring g
         ==> halfplane_growth (\z. f(fractional_linear g z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HALFPLANE_GROWTH_COMPOSE THEN
  EXISTS_TAC
   `real_of_int((g:int^2^2)$1$1 pow 2 + g$1$2 pow 2 +
                g$2$1 pow 2 + g$2$2 pow 2) /
    real_of_int(ring_matrix_det integer_ring g)` THEN
  ASM_SIMP_TAC[FRACTIONAL_LINEAR_IN_UPPER_HALFPLANE;
               HALFPLANE_HEIGHT_FRACTIONAL_LINEAR]);;

let HALFPLANE_GROWTH_AFFINE = prove
 (`!f a b. halfplane_growth f /\ &0 < a
           ==> halfplane_growth (\z. f(Cx a * z + Cx b))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[]
   (ISPECL [`f:complex->complex`; `\z. Cx a * z + Cx b`]
      HALFPLANE_GROWTH_COMPOSE)) THEN
  EXISTS_TAC `(a pow 2 + b pow 2 + &1) / a:real` THEN
  ASM_SIMP_TAC[HALFPLANE_HEIGHT_AFFINE]);;

(* ------------------------------------------------------------------------- *)
(* A function of period 1 with the property has at most a pole at +i oo:     *)
(* for Im z >= 1 and the integer n nearest to Re z, the height of z - n is   *)
(* at most 3 Im z, so that |f(z)| = |f(z - n)| <= B exp(3 c Im z), while     *)
(* |nome (&1) z pow m| = exp(-2 pi m Im z).                                  *)
(* ------------------------------------------------------------------------- *)

let HALFPLANE_GROWTH_PERIODIC_POLE = prove
 (`!f. halfplane_growth f /\
       (!z. z IN upper_halfplane ==> f(z + Cx(&1)) = f z)
       ==> ?m B. eventually (\z. norm(nome (&1) z pow m * f z) <= B)
                            at_im_posinfinity`,
  GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [HALFPLANE_GROWTH_POS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (ASSUME_TAC o MATCH_MP PERIODIC_UPPER_HALFPLANE_INTEGER)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_TAC `m:num` (SPEC `c:real` REAL_ARCH_SIMPLE) THEN
  MAP_EVERY EXISTS_TAC [`m:num`; `B:real`] THEN
  REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN EXISTS_TAC `&1` THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC (SPEC `Re z` INTEGER_ROUND) THEN
  ABBREV_TAC `w = z - Cx n` THEN
  SUBGOAL_THEN `Im w = Im z /\ Re w = Re z - n` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IM_SUB; RE_SUB; IM_CX; RE_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN `w IN upper_halfplane` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:complex->complex) z = f w` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`w:complex`; `int_of_real n`]) THEN
    ASM_SIMP_TAC[REAL_OF_INT_OF_REAL] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN EXPAND_TAC "w" THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; NORM_NOME; REAL_DIV_1;
              GSYM REAL_EXP_N] THEN
  TRANS_TAC REAL_LE_TRANS
   `exp(&m * --(&2 * pi * Im z)) * B * exp(c * &3 * Im z)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS
     `B * exp(c * (norm(w:complex) pow 2 + &1) / Im w)` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; COMPLEX_SQNORM;
      REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= y ==> &0 < y`] THEN
    MP_TAC(ISPECL [`Re z - n`; `&1 / &2`] REAL_LE_SQUARE_ABS) THEN
    MP_TAC(ISPECL [`&1`; `Im z`] REAL_LE_SQUARE_ABS) THEN
    ASM_REAL_ARITH_TAC;
    ONCE_REWRITE_TAC[REAL_ARITH `e1 * B * e2:real = B * (e1 * e2)`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE;
      GSYM REAL_EXP_ADD] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN
     `c * &3 * Im z <= &m * &3 * Im z /\
      &m * &3 * Im z <= &m * &2 * pi * Im z`
    MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_MUL_ASSOC;
      PI_APPROX_32]]);;

(* ------------------------------------------------------------------------- *)
(* Functions that are bounded by C max(1, (Im z)^-k), as modular forms of    *)
(* weight k >= 0 are: they have the property, since 1 / Im z is at most the  *)
(* height.                                                                   *)
(* ------------------------------------------------------------------------- *)

let HALFPLANE_GROWTH_INV_IM_POW = prove
 (`!f k C.
        (!z. z IN upper_halfplane
             ==> norm(f z) <= C * max (&1) (inv(Im z) pow k))
        ==> halfplane_growth f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[halfplane_growth] THEN
  MAP_EVERY EXISTS_TAC [`abs C`; `&k`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH
   `c * m <= abs c * m /\ abs c * m <= abs c * e
    ==> n <= c * m ==> n <= abs c * e`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS]] THEN
  ASM_SMT_TAC[REAL_MAX_LE; HALFPLANE_GROWTH_EXP_GE_1; REAL_EXP_N;
    REAL_POW_LE2; HALFPLANE_HEIGHT_BOUNDS; IN_UPPER_HALFPLANE; REAL_LE_INV_EQ;
    REAL_EXP_LE_X]);;

(* ------------------------------------------------------------------------- *)
(* The imaginary parts in an orbit of the modular group are at most the      *)
(* height: Im(g z) = Im z / |c z + d|^2 and |c z + d| >= min(1, Im z).       *)
(* ------------------------------------------------------------------------- *)

let MODULAR_ORBIT_IM_LE_HEIGHT = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> Im(fractional_linear g z) <= (norm z pow 2 + &1) / Im z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_UPPER_HALFPLANE] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[IM_FRACTIONAL_LINEAR_MODULAR] THEN
  MP_TAC(SPEC_ALL NORM_AUTOMORPHY_FACTOR_LOWER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`norm(automorphy_factor g z)`,`n:real`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < n` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a / b * c:real = (a * c) / b`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; COMPLEX_SQNORM] THEN
  ASM_CASES_TAC `Im z <= &1` THENL
   [TRANS_TAC REAL_LE_TRANS `&1 * Im z pow 2` THEN ASM_SMT_TAC[REAL_LE_MUL2;
     REAL_LE_POW_2; REAL_POW_LE2];
    TRANS_TAC REAL_LE_TRANS `Im z pow 2 * &1 pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    CONJ_TAC THENL
     [MP_TAC(SPEC `Re z` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* A lower bound for the discriminant on the fundamental domain: where Im z  *)
(* is large because Delta(z) / nome (&1) z tends to 1 at +i oo, and on the   *)
(* rest, a compact set, because Delta is continuous without zeros.           *)
(* ------------------------------------------------------------------------- *)

let MODULAR_DISCRIMINANT_LOWER_BOUND = prove
 (`?c. &0 < c /\
       !z. z IN modular_fundamental_domain
           ==> c * exp(--(&2 * pi * Im z)) <= norm(modular_discriminant z)`,
  MP_TAC LIM_MODULAR_DISCRIMINANT_DIV_NOME THEN
  REWRITE_TAC[tendsto; EVENTUALLY_AT_IM_POSINFINITY] THEN
  DISCH_THEN(MP_TAC o SPEC `&1 / &2`) THEN
  CONV_TAC(LAND_CONV(LAND_CONV REAL_RAT_REDUCE_CONV)) THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN
  SUBGOAL_THEN
   `!z. b <= Im z
        ==> &1 / &2 * exp(--(&2 * pi * Im z)) <=
            norm(modular_discriminant z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (NORM_ARITH
     `dist(a:complex,b) < &1 / &2
      ==> norm b = &1 ==> &1 / &2 <= norm a`)) THEN
    ASM_SMT_TAC[COMPLEX_NORM_CX; COMPLEX_NORM_DIV; NORM_NOME;
      REAL_LE_RDIV_EQ; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `{z | z IN modular_fundamental_domain /\ Im z <= b} = {}`
  THENL
   [EXISTS_TAC `&1 / &2` THEN CONV_TAC(LAND_CONV REAL_RAT_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o MATCH_MP (SET_RULE
     `{x:complex | P x /\ Q x} = {} ==> !x. P x ==> ~Q x`)) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. norm(modular_discriminant z)`;
    `{z | z IN modular_fundamental_domain /\ Im z <= b}`]
   CONTINUOUS_ATTAINS_INF) THEN
  ASM_REWRITE_TAC[COMPACT_MODULAR_FUNDAMENTAL_DOMAIN_IM_LE; o_DEF] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `upper_halfplane` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON;
      HOLOMORPHIC_ON_MODULAR_DISCRIMINANT; SUBSET; IN_ELIM_THM;
      modular_fundamental_domain; IN_UPPER_HALFPLANE];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (&1 / &2) (norm(modular_discriminant w))` THEN
  REWRITE_TAC[REAL_LT_MIN; COMPLEX_NORM_NZ; MODULAR_DISCRIMINANT_NONZERO] THEN
  CONV_TAC(LAND_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  DISJ_CASES_TAC(REAL_ARITH `Im z <= b \/ b <= Im z`) THENL
   [TRANS_TAC REAL_LE_TRANS `norm(modular_discriminant w)` THEN
    ASM_SIMP_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `norm(modular_discriminant w) * &1` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_MUL_RID; REAL_LE_REFL]] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_MIN; NORM_POS_LE] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC[REAL_ARITH `min a b <= b`] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_POS; PI_POS_LE] THEN
    UNDISCH_TAC `z IN modular_fundamental_domain` THEN
    REWRITE_TAC[modular_fundamental_domain; IN_ELIM_THM] THEN
    REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `&1 / &2 * exp(--(&2 * pi * Im z))` THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_EXP_POS_LE]]);;

let HALFPLANE_GROWTH_MODULAR_DISCRIMINANT_LEMMA_1 = prove
 (`!c x y n:real.
      &0 < c /\ &0 < x /\ &0 < n /\ c * inv x <= (&64 * y) * n
      ==> inv n <= &64 / c * x * y`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `inv n = &1 / n`] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  TRANS_TAC REAL_LE_TRANS `(c * inv x) * (x / c):real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < c` THEN
    UNDISCH_TAC `&0 < x` THEN CONV_TAC REAL_FIELD;
    TRANS_TAC REAL_LE_TRANS `((&64 * y) * n) * (x / c)` THEN
    ASM_SMT_TAC[REAL_LE_RMUL; REAL_LE_DIV]]);;

(* ------------------------------------------------------------------------- *)
(* The discriminant and its inverse. For z in the upper half-plane take g in *)
(* the modular group with w = g z in the fundamental domain. Then            *)
(* Delta(w) = (c z + d)^12 Delta(z), |c z + d|^2 = Im z / Im w <= 2 Im z,    *)
(* and Im w is at most the height h of z, so that                            *)
(* 1 / |Delta(z)| <= (2 h)^6 exp(2 pi h) / c <= (64 / c) exp((2 pi + 6) h).  *)
(* ------------------------------------------------------------------------- *)

let HALFPLANE_GROWTH_MODULAR_DISCRIMINANT = prove
 (`halfplane_growth modular_discriminant /\
   halfplane_growth (\z. inv(modular_discriminant z))`,
  CONJ_TAC THENL
   [ASM_SMT_TAC[MODULAR_FORMS_GROWTH; MODULAR_DISCRIMINANT_MODULAR_FORM;
     HALFPLANE_GROWTH_INV_IM_POW];
    ALL_TAC] THEN
  X_CHOOSE_THEN `c0:real` STRIP_ASSUME_TAC
    MODULAR_DISCRIMINANT_LOWER_BOUND THEN
  REWRITE_TAC[halfplane_growth] THEN
  MAP_EVERY EXISTS_TAC [`&64 / c0`; `&2 * pi + &6`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP HALFPLANE_HEIGHT_BOUNDS) THEN
  MP_TAC(SPEC_ALL MODULAR_DISCRIMINANT_FRACTIONAL_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[COMPLEX_NORM_MUL; COMPLEX_NORM_POW] o
    AP_TERM `norm:complex->real`) THEN
  MP_TAC(SPEC_ALL AUTOMORPHY_FACTOR_NONZERO_MODULAR) THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_NORM_NZ] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL MODULAR_ORBIT_IM_LE_HEIGHT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `norm(automorphy_factor g z) pow 2 <= &2 * Im z`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF;
     IM_FRACTIONAL_LINEAR_MODULAR; REAL_LE_RDIV_EQ; REAL_POW_LT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `fractional_linear g z`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_INV; REAL_ADD_RDISTRIB; REAL_EXP_ADD;
              GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC HALFPLANE_GROWTH_MODULAR_DISCRIMINANT_LEMMA_1 THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT; COMPLEX_NORM_NZ;
                  MODULAR_DISCRIMINANT_NONZERO; GSYM REAL_EXP_NEG] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(automorphy_factor g z) pow 12 * norm(modular_discriminant z)` THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `c0 * exp(--(&2 * pi * Im(fractional_linear g z)))` THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_EXP_MONO_LE; REAL_LE_NEG2;
      PI_POS_LE];
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    TRANS_TAC REAL_LE_TRANS
     `(&2 * exp((norm(z:complex) pow 2 + &1) / Im z)) pow 6` THEN
    CONJ_TAC THENL
     [SUBST1_TAC(ARITH_RULE `12 = 2 * 6`) THEN
      REWRITE_TAC[GSYM REAL_POW_POW] THEN ASM_SMT_TAC[REAL_POW_LE2;
        REAL_LE_POW_2; REAL_EXP_LE_X];
      ASM_SMT_TAC[REAL_EXP_N]]]);;

(* ------------------------------------------------------------------------- *)
(* The modular invariant j = E_4^3 / Delta.                                  *)
(* ------------------------------------------------------------------------- *)

let HALFPLANE_GROWTH_KLEIN_J = prove
 (`halfplane_growth klein_j`,
  MATCH_MP_TAC HALFPLANE_GROWTH_EQ THEN
  EXISTS_TAC `\z. eisenstein_e 4 z pow 3 * inv(modular_discriminant z)` THEN
  REWRITE_TAC[klein_j; complex_div] THEN
  MATCH_MP_TAC HALFPLANE_GROWTH_MUL THEN
  REWRITE_TAC[HALFPLANE_GROWTH_MODULAR_DISCRIMINANT] THEN
  MATCH_MP_TAC HALFPLANE_GROWTH_POW THEN
  MP_TAC(SPEC `4` EISENSTEIN_E_MODULAR_FORM) THEN
  ASM_SMT_TAC[MODULAR_FORMS_GROWTH; HALFPLANE_GROWTH_INV_IM_POW]);;
