(* ========================================================================= *)
(* The harmonic function Zs = tyz_zeta_hat at the cusps of Gamma_0(32): it   *)
(* is bounded along every element of the modular group outside Gamma_0(32),  *)
(* and it grows at most like exp(2 pi Im z) along the modular group.         *)
(*                                                                           *)
(* Notation: w = tyz_period, Lambda = period_lattice (ii * a32_omega)        *)
(* a32_omega = Z[i] w (1 + i) / 2, u = tyz_eichler (the uniformizing         *)
(* parameter of the curve y^2 = x^3 + 4 x by X_0(32)), zeta_hat =            *)
(* lattice_zeta_hat (ii * a32_omega) a32_omega, so that Zs z = zeta_hat(-u   *)
(* z); W z = -1 / (32 z) is the Fricke involution and R_m is the matrix      *)
(* [1,0;m,1], R_m z = z / (m z + 1).                                         *)
(*                                                                           *)
(* The lattice. w (x + i y) lies in Lambda exactly when x + y and x - y are  *)
(* integers (A32_LATTICE_MEMBER), so none of the seven numbers               *)
(*                                                                           *)
(*   w/4, -w/4, i w/4, -i w/4, (1 + i) w/4, (1 - i) w/4, w/2                 *)
(*                                                                           *)
(* is a period (A32_LATTICE_NONPERIODS).                                     *)
(*                                                                           *)
(* The parameter along R_m. From u(z + 1/4) = i u(z) and u(W z) = -u(z) -    *)
(* w/4 and the identities                                                    *)
(*                                                                           *)
(*   R_m z = 1/m + W((m^2 z + m) / 32)   (m <> 0),                           *)
(*   R_m z = W(W z - m/32)                                                   *)
(*                                                                           *)
(* (FRACTIONAL_LINEAR_LOWER_FRICKE, FRACTIONAL_LINEAR_LOWER_FRICKE_FRICKE)   *)
(* the function u(R_m z) is, for m = 1, 2, 4, -4, a constant plus a unit     *)
(* times u((m^2 z + m) / 32), and for m = 8, -8, 16 a constant plus a unit   *)
(* times u(z): TYZ_EICHLER_CUSPS. As u tends to 0 at the cusp at infinity    *)
(* and zeta_hat is continuous off Lambda, Zs(R_m z) tends to the value of    *)
(* zeta_hat at the corresponding one of the seven numbers above              *)
(* (TYZ_ZETA_HAT_CUSP_VALUES).                                               *)
(*                                                                           *)
(* The cusps. For coprime integers c, d with c not divisible by 32 there is  *)
(* m in {1, 2, 4, -4, 8, -8, 16} with gcd(m c, 32) | m d - c                 *)
(* (GAMMA0_32_CUSP_ARITH: write c = 2^k c' with c' odd; m = 2^k, or -2^k     *)
(* for k = 2, 3 and d = -c' mod 4). By the criterion for two elements of the *)
(* modular group to give the same cusp of Gamma_0(n)                         *)
(* (CONGRUENCE_SUBGROUP_0_SAME_CUSP_TRANSLATION) every s of the modular      *)
(* group outside Gamma_0(32) is x R_m T^j with x in Gamma_0(32) and T^j a    *)
(* translation (GAMMA0_32_CUSP_FORM), so s z = x (R_m (z + j)) on the upper  *)
(* half-plane (GAMMA0_32_CUSP_ACTION).                                       *)
(*                                                                           *)
(* The bounds. Zs(g (z + 32)) = Zs(g z) for every g of the modular group,    *)
(* because g T^32 g^-1 lies in Gamma_0(32) and Zs is invariant under         *)
(* Gamma_0(32) (TYZ_ZETA_HAT_FRACTIONAL_LINEAR_PERIODIC). A continuous       *)
(* periodic function on the upper half-plane with a limit at the cusp is     *)
(* bounded on every half-plane b <= Im z, b > 0: so is z |-> Zs(R_m z)       *)
(* (ZS_CUSP_BOUNDED), and with the decomposition s = x R_m T^j:              *)
(*                                                                           *)
(*   TYZ_ZETA_HAT_BOUNDED_CUSPS                                              *)
(*   |- !b. &0 < b                                                           *)
(*          ==> ?C. &0 < C /\                                                *)
(*                  !g z. g IN group_carrier modular_group /\                *)
(*                        ~(g IN congruence_subgroup_0 32) /\ b <= Im z      *)
(*                        ==> norm(tyz_zeta_hat(fractional_linear g z)) <= C *)
(*                                                                           *)
(* with one constant for all g. Together with the pole of Zs at the          *)
(* cusp at infinity, Zs(z) - exp(-2 pi i z) bounded on b <= Im z, this gives *)
(* |Zs(g z)| <= C exp(2 pi Im z) for all g of the modular group and b <= Im  *)
(* z (TYZ_ZETA_HAT_GROWTH_CUSPS); moving z to the standard fundamental       *)
(* domain, |Zs(z)| <= C exp(2 pi max(Im z, 1 / Im z)) on the upper           *)
(* half-plane (TYZ_ZETA_HAT_GROWTH), and Zs has the growth property          *)
(* halfplane_growth of Modular/halfplane_growth.ml                           *)
(* (TYZ_ZETA_HAT_HALFPLANE_GROWTH).                                          *)
(*                                                                           *)
(* Sources: F. Diamond and J. Shurman, "A First Course in Modular Forms",    *)
(* section 3.8 (the cusps of Gamma_0(N)); T. Miyake, "Modular Forms",        *)
(* chapter 4 (the cusps of the congruence subgroups, the Fricke involution); *)
(* C. Alfes, M. Griffin, K. Ono and L. Rolen, "Weierstrass mock modular      *)
(* forms and elliptic curves" (the function zeta_hat o F on X_0(N) and its   *)
(* behaviour at the cusps); J. H. Bruinier and J. Funke, "On two geometric   *)
(* theta lifts" (the growth conditions at the cusps for harmonic functions   *)
(* on modular curves).                                                       *)
(* ========================================================================= *)
(* Pruned for this repository: 30 of the 31 theorems of this file are kept.  *)

needs "Congruent/zetahat32.ml";;
needs "Congruent/uniformization_cusp.ml";;
needs "Modular/congruence.ml";;
needs "Modular/halfplane_growth.ml";;

prioritize_num();;
prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The lattice of the curve in the coordinates of the period: w (x + i y) is *)
(* a period exactly when x + y and x - y are integers.                       *)
(* ------------------------------------------------------------------------- *)

let A32_LATTICE_MEMBER = prove
 (`!x y. Cx tyz_period * (Cx x + ii * Cx y) IN
         period_lattice (ii * a32_omega) a32_omega <=>
         integer(x + y) /\ integer(x - y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_PERIOD_LATTICE; LATTICE_POINT; a32_omega] THEN
  SUBGOAL_THEN
   `!m n. Cx(real_of_int m) * ii * Cx tyz_period * (Cx(&1) + ii) / Cx(&2) +
          Cx(real_of_int n) * Cx tyz_period * (Cx(&1) + ii) / Cx(&2) =
          Cx tyz_period *
          (Cx((real_of_int n - real_of_int m) / &2) +
           ii * Cx((real_of_int n + real_of_int m) / &2))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[CX_DIV; CX_ADD; CX_SUB] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SIMP_TAC[COMPLEX_EQ_MUL_LCANCEL; CX_INJ; REAL_LT_IMP_NZ; TYZ_PERIOD;
    GSYM COMPLEX_TRAD; COMPLEX_EQ; RE; IM] THEN EQ_TAC THENL
   [ASM_SMT_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT];
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`int_of_real(y - x)`; `int_of_real(x + y)`] THEN
    ASM_SMT_TAC[INTEGER_CLOSED; REAL_OF_INT_OF_REAL]]);;

let ZC32_NOT_INTEGER = prove
 (`!x. &0 < abs x /\ abs x < &1 ==> ~integer x`,
  ASM_SMT_TAC[REAL_ABS_INTEGER_LEMMA]);;

let A32_LATTICE_NONPERIODS = prove
 (`~(Cx(tyz_period / &4) IN period_lattice (ii * a32_omega) a32_omega) /\
   ~(--Cx(tyz_period / &4) IN period_lattice (ii * a32_omega) a32_omega) /\
   ~(ii * Cx(tyz_period / &4) IN
     period_lattice (ii * a32_omega) a32_omega) /\
   ~(--(ii * Cx(tyz_period / &4)) IN
     period_lattice (ii * a32_omega) a32_omega) /\
   ~((Cx(&1) + ii) * Cx(tyz_period / &4) IN
     period_lattice (ii * a32_omega) a32_omega) /\
   ~((Cx(&1) - ii) * Cx(tyz_period / &4) IN
     period_lattice (ii * a32_omega) a32_omega) /\
   ~(Cx(tyz_period / &2) IN period_lattice (ii * a32_omega) a32_omega)`,
  SUBGOAL_THEN
   `Cx(tyz_period / &4) =
    Cx tyz_period * (Cx(&1 / &4) + ii * Cx(&0)) /\
    --Cx(tyz_period / &4) =
    Cx tyz_period * (Cx(--(&1 / &4)) + ii * Cx(&0)) /\
    ii * Cx(tyz_period / &4) =
    Cx tyz_period * (Cx(&0) + ii * Cx(&1 / &4)) /\
    --(ii * Cx(tyz_period / &4)) =
    Cx tyz_period * (Cx(&0) + ii * Cx(--(&1 / &4))) /\
    (Cx(&1) + ii) * Cx(tyz_period / &4) =
    Cx tyz_period * (Cx(&1 / &4) + ii * Cx(&1 / &4)) /\
    (Cx(&1) - ii) * Cx(tyz_period / &4) =
    Cx tyz_period * (Cx(&1 / &4) + ii * Cx(--(&1 / &4))) /\
    Cx(tyz_period / &2) =
    Cx tyz_period * (Cx(&1 / &2) + ii * Cx(&0))`
   (fun th -> REWRITE_TAC[th])
  THENL
   [REWRITE_TAC[CX_DIV; CX_NEG] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SMT_TAC[A32_LATTICE_MEMBER; ZC32_NOT_INTEGER]);;

(* ------------------------------------------------------------------------- *)
(* The translations of the parameter by 1, 1/2, -1/4 and -1/2.               *)
(* ------------------------------------------------------------------------- *)

let ZC32_UPPER_HALFPLANE_SHIFT = prove
 (`!z a. z IN upper_halfplane
         ==> z + Cx a IN upper_halfplane /\ z - Cx a IN upper_halfplane`,
  REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_SUB; IM_CX] THEN
  REAL_ARITH_TAC);;

let TYZ_EICHLER_SHIFTS = prove
 (`!z. z IN upper_halfplane
       ==> tyz_eichler(z + Cx(&1)) = tyz_eichler z /\
           tyz_eichler(z + Cx(&1 / &2)) = --(tyz_eichler z) /\
           tyz_eichler(z - Cx(&1 / &4)) = --(ii * tyz_eichler z) /\
           tyz_eichler(z - Cx(&1 / &2)) = --(tyz_eichler z)`,
  SUBGOAL_THEN
   `!z. z IN upper_halfplane
        ==> tyz_eichler(z + Cx(&1 / &2)) = --(tyz_eichler z)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `z + Cx(&1 / &2) = (z + Cx(&1 / &4)) + Cx(&1 / &4)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[TYZ_EICHLER_QUARTER; ZC32_UPPER_HALFPLANE_SHIFT] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `z + Cx(&1) = (z + Cx(&1 / &2)) + Cx(&1 / &2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_DIV] THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[ZC32_UPPER_HALFPLANE_SHIFT; COMPLEX_NEG_NEG];
    MP_TAC(SPEC `z - Cx(&1 / &4)` TYZ_EICHLER_QUARTER) THEN
    ASM_SIMP_TAC[ZC32_UPPER_HALFPLANE_SHIFT; COMPLEX_SUB_ADD] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING;
    FIRST_X_ASSUM(MP_TAC o SPEC `z - Cx(&1 / &2)`) THEN
    ASM_SIMP_TAC[ZC32_UPPER_HALFPLANE_SHIFT; COMPLEX_SUB_ADD] THEN
    CONV_TAC COMPLEX_RING]);;

(* ------------------------------------------------------------------------- *)
(* The map R_m z = z / (m z + 1) in terms of W z = -1 / (32 z):              *)
(* R_m z = 1/m + W((m^2 z + m) / 32) for m <> 0, and R_m z = W(W z - m/32).  *)
(* ------------------------------------------------------------------------- *)

let ZC32_LOWER_NZ = prove
 (`!r z. z IN upper_halfplane
         ==> ~(z = Cx(&0)) /\ ~(Cx r * z + Cx(&1) = Cx(&0))`,
  ASM_SMT_TAC[IN_UPPER_HALFPLANE; RE_ADD; IM_ADD; RE_MUL_CX;
    IM_MUL_CX; RE_CX; IM_CX; REAL_ENTIRE]);;

let FRACTIONAL_LINEAR_LOWER_FRICKE = prove
 (`!m z. z IN upper_halfplane /\ ~(m = &0)
         ==> fractional_linear (ring_mat2 (&1) (&0) m (&1)) z =
             Cx(&1 / real_of_int m) +
             --inv(Cx(&32) * (Cx(real_of_int m pow 2 / &32) * z +
                              Cx(real_of_int m / &32)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_eq; int_of_num_th] THEN
  STRIP_TAC THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; CX_DIV; CX_POW] THEN
  MP_TAC(SPECL [`real_of_int m`; `z:complex`] ZC32_LOWER_NZ) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(real_of_int m = &0)` THEN REWRITE_TAC[GSYM CX_INJ] THEN
  SPEC_TAC(`Cx(real_of_int m)`,`c:complex`) THEN GEN_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let FRACTIONAL_LINEAR_LOWER_FRICKE_FRICKE = prove
 (`!m z. z IN upper_halfplane
         ==> fractional_linear (ring_mat2 (&1) (&0) m (&1)) z =
             --inv(Cx(&32) *
                   (--inv(Cx(&32) * z) - Cx(real_of_int m / &32)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[FRACTIONAL_LINEAR_MAT2; int_of_num_th; CX_DIV] THEN
  MP_TAC(SPECL [`real_of_int m`; `z:complex`] ZC32_LOWER_NZ) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`Cx(real_of_int m)`,`c:complex`) THEN GEN_TAC THEN
  CONV_TAC COMPLEX_FIELD);;

let ZC32_AFFINE_UPPER_HALFPLANE = prove
 (`!a b z. &0 < a /\ z IN upper_halfplane
           ==> Cx a * z + Cx b IN upper_halfplane`,
  SIMP_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_MUL_CX; IM_CX; REAL_ADD_RID;
    REAL_LT_MUL]);;

let ZC32_LOWER_FORMS = prove
 (`!z. z IN upper_halfplane
       ==> fractional_linear (ring_mat2 (&1) (&0) (&1) (&1)) z =
           --inv(Cx(&32) * (Cx(&1 / &32) * z + Cx(&1 / &32))) + Cx(&1) /\
           fractional_linear (ring_mat2 (&1) (&0) (&2) (&1)) z =
           --inv(Cx(&32) * (Cx(&1 / &8) * z + Cx(&1 / &16))) +
           Cx(&1 / &2) /\
           fractional_linear (ring_mat2 (&1) (&0) (&4) (&1)) z =
           --inv(Cx(&32) * (Cx(&1 / &2) * z + Cx(&1 / &8))) +
           Cx(&1 / &4) /\
           fractional_linear (ring_mat2 (&1) (&0) (-- &4) (&1)) z =
           --inv(Cx(&32) * (Cx(&1 / &2) * z + Cx(--(&1 / &8)))) -
           Cx(&1 / &4) /\
           fractional_linear (ring_mat2 (&1) (&0) (&8) (&1)) z =
           --inv(Cx(&32) * (--inv(Cx(&32) * z) - Cx(&1 / &4))) /\
           fractional_linear (ring_mat2 (&1) (&0) (-- &8) (&1)) z =
           --inv(Cx(&32) * (--inv(Cx(&32) * z) + Cx(&1 / &4))) /\
           fractional_linear (ring_mat2 (&1) (&0) (&16) (&1)) z =
           --inv(Cx(&32) * (--inv(Cx(&32) * z) - Cx(&1 / &2)))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(GEN `m:int` (SPEC_ALL FRACTIONAL_LINEAR_LOWER_FRICKE)) THEN
  MP_TAC(GEN `m:int` (SPEC_ALL FRACTIONAL_LINEAR_LOWER_FRICKE_FRICKE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    REWRITE_TAC[SPEC `&8:int` th; SPEC `-- &8:int` th; SPEC `&16:int` th])
  THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `&1:int` th) THEN MP_TAC(SPEC `&2:int` th) THEN
    MP_TAC(SPEC `&4:int` th) THEN MP_TAC(SPEC `-- &4:int` th)) THEN
  REWRITE_TAC[INT_ARITH
   `~(-- &4:int = &0) /\ ~(&4:int = &0) /\ ~(&2:int = &0) /\
    ~(&1:int = &0)`] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[int_of_num_th; int_neg_th] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[REAL_ARITH `-- &1 / &4 = --(&1 / &4)`; CX_NEG;
              COMPLEX_SUB_RNEG] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The parameter along the seven matrices R_m, m = 1, 2, 4, -4, 8, -8, 16,   *)
(* from its laws under z |-> z + 1/4 and under the Fricke involution W.      *)
(* ------------------------------------------------------------------------- *)

let ZC32_EICHLER_FRICKE_SHIFT = prove
 (`!z. z IN upper_halfplane
       ==> tyz_eichler(--inv(Cx(&32) * z) + Cx(&1)) =
           --(tyz_eichler z) - Cx(tyz_period / &4) /\
           tyz_eichler(--inv(Cx(&32) * z) + Cx(&1 / &2)) =
           tyz_eichler z + Cx(tyz_period / &4) /\
           tyz_eichler(--inv(Cx(&32) * z) + Cx(&1 / &4)) =
           --(ii * (tyz_eichler z + Cx(tyz_period / &4))) /\
           tyz_eichler(--inv(Cx(&32) * z) - Cx(&1 / &4)) =
           ii * (tyz_eichler z + Cx(tyz_period / &4))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP32_FRICKE_IN_UPPER_HALFPLANE) THEN
  ASM_SIMP_TAC[TYZ_EICHLER_SHIFTS; TYZ_EICHLER_QUARTER;
               TYZ_EICHLER_FRICKE] THEN
  CONV_TAC COMPLEX_RING);;

let ZC32_EICHLER_FRICKE_FRICKE = prove
 (`!z. z IN upper_halfplane
       ==> tyz_eichler
            (--inv(Cx(&32) * (--inv(Cx(&32) * z) - Cx(&1 / &4)))) =
           --(ii * tyz_eichler z) - (Cx(&1) + ii) * Cx(tyz_period / &4) /\
           tyz_eichler
            (--inv(Cx(&32) * (--inv(Cx(&32) * z) + Cx(&1 / &4)))) =
           ii * tyz_eichler z - (Cx(&1) - ii) * Cx(tyz_period / &4) /\
           tyz_eichler
            (--inv(Cx(&32) * (--inv(Cx(&32) * z) - Cx(&1 / &2)))) =
           --(tyz_eichler z) - Cx(tyz_period / &2)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP CUSP32_FRICKE_IN_UPPER_HALFPLANE) THEN
  ASM_SIMP_TAC[TYZ_EICHLER_FRICKE; ZC32_UPPER_HALFPLANE_SHIFT;
    TYZ_EICHLER_SHIFTS; TYZ_EICHLER_QUARTER; CX_DIV] THEN
  CONV_TAC COMPLEX_FIELD);;

let TYZ_EICHLER_CUSPS = prove
 (`!z. z IN upper_halfplane
       ==> tyz_eichler(fractional_linear (ring_mat2 (&1) (&0) (&1) (&1)) z) =
           --(tyz_eichler(Cx(&1 / &32) * z + Cx(&1 / &32))) -
           Cx(tyz_period / &4) /\
           tyz_eichler(fractional_linear (ring_mat2 (&1) (&0) (&2) (&1)) z) =
           tyz_eichler(Cx(&1 / &8) * z + Cx(&1 / &16)) +
           Cx(tyz_period / &4) /\
           tyz_eichler(fractional_linear (ring_mat2 (&1) (&0) (&4) (&1)) z) =
           --(ii * (tyz_eichler(Cx(&1 / &2) * z + Cx(&1 / &8)) +
                    Cx(tyz_period / &4))) /\
           tyz_eichler
            (fractional_linear (ring_mat2 (&1) (&0) (-- &4) (&1)) z) =
           ii * (tyz_eichler(Cx(&1 / &2) * z + Cx(--(&1 / &8))) +
                 Cx(tyz_period / &4)) /\
           tyz_eichler(fractional_linear (ring_mat2 (&1) (&0) (&8) (&1)) z) =
           --(ii * tyz_eichler z) - (Cx(&1) + ii) * Cx(tyz_period / &4) /\
           tyz_eichler
            (fractional_linear (ring_mat2 (&1) (&0) (-- &8) (&1)) z) =
           ii * tyz_eichler z - (Cx(&1) - ii) * Cx(tyz_period / &4) /\
           tyz_eichler(fractional_linear (ring_mat2 (&1) (&0) (&16) (&1)) z) =
           --(tyz_eichler z) - Cx(tyz_period / &2)`,
  GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[ZC32_LOWER_FORMS;
    ZC32_EICHLER_FRICKE_SHIFT; ZC32_EICHLER_FRICKE_FRICKE;
    ZC32_AFFINE_UPPER_HALFPLANE; REAL_ARITH `&0 < &1 / &32 /\ &0 < &1 / &8 /\
    &0 < &1 / &2`]);;

(* ------------------------------------------------------------------------- *)
(* The limits of Zs along the seven matrices: the parameter tends to 0 at    *)
(* the cusp at infinity, and zeta_hat is continuous off the lattice.         *)
(* ------------------------------------------------------------------------- *)

let ZS_CUSP_LIM = prove
 (`!c e a b.
        ~(c IN period_lattice (ii * a32_omega) a32_omega) /\ &0 < a
        ==> ((\z. lattice_zeta_hat (ii * a32_omega) a32_omega
                    (c + e * tyz_eichler(Cx a * z + b))) -->
             lattice_zeta_hat (ii * a32_omega) a32_omega c)
            at_im_posinfinity`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LIM_CONTINUOUS_FUNCTION THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LATTICE_ZETA_HAT_CONTINUOUS_AT; A32_LATTICE];
    SUBGOAL_THEN
     `((\z. c + e * tyz_eichler(Cx a * z + b)) --> c + e * Cx(&0))
      at_im_posinfinity`
    MP_TAC THENL
     [ASM_SIMP_TAC[LIM_ADD; LIM_CONST; LIM_COMPLEX_LMUL;
        LIM_AT_IM_POSINFINITY_AFFINE; TYZ_EICHLER_LIM];
      REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID]]]);;

let ZC32_ZETA_HAT_EICHLER = prove
 (`!z. tyz_zeta_hat z =
       lattice_zeta_hat (ii * a32_omega) a32_omega (--(tyz_eichler z))`,
  REWRITE_TAC[tyz_zeta_hat; tyz_eichler; COMPLEX_NEG_NEG]);;

let TYZ_ZETA_HAT_CUSP_VALUES = prove
 (`((\z. tyz_zeta_hat(fractional_linear (ring_mat2 (&1) (&0) (&1) (&1)) z))
    --> lattice_zeta_hat (ii * a32_omega) a32_omega (Cx(tyz_period / &4)))
   at_im_posinfinity /\
   ((\z. tyz_zeta_hat(fractional_linear (ring_mat2 (&1) (&0) (&2) (&1)) z))
    --> lattice_zeta_hat (ii * a32_omega) a32_omega
          (--Cx(tyz_period / &4)))
   at_im_posinfinity /\
   ((\z. tyz_zeta_hat(fractional_linear (ring_mat2 (&1) (&0) (&4) (&1)) z))
    --> lattice_zeta_hat (ii * a32_omega) a32_omega
          (ii * Cx(tyz_period / &4)))
   at_im_posinfinity /\
   ((\z. tyz_zeta_hat
           (fractional_linear (ring_mat2 (&1) (&0) (-- &4) (&1)) z))
    --> lattice_zeta_hat (ii * a32_omega) a32_omega
          (--(ii * Cx(tyz_period / &4))))
   at_im_posinfinity /\
   ((\z. tyz_zeta_hat(fractional_linear (ring_mat2 (&1) (&0) (&8) (&1)) z))
    --> lattice_zeta_hat (ii * a32_omega) a32_omega
          ((Cx(&1) + ii) * Cx(tyz_period / &4)))
   at_im_posinfinity /\
   ((\z. tyz_zeta_hat
           (fractional_linear (ring_mat2 (&1) (&0) (-- &8) (&1)) z))
    --> lattice_zeta_hat (ii * a32_omega) a32_omega
          ((Cx(&1) - ii) * Cx(tyz_period / &4)))
   at_im_posinfinity /\
   ((\z. tyz_zeta_hat(fractional_linear (ring_mat2 (&1) (&0) (&16) (&1)) z))
    --> lattice_zeta_hat (ii * a32_omega) a32_omega (Cx(tyz_period / &2)))
   at_im_posinfinity`,
  let tac e a b =
    W(fun (_,w) ->
      let c = rand(rand(rator w)) in
      MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
      EXISTS_TAC(vsubst
       [c,`c:complex`; e,`e:complex`; a,`a:real`; b,`b:complex`]
       `\z. lattice_zeta_hat (ii * a32_omega) a32_omega
                (c + e * tyz_eichler(Cx a * z + b))`)) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EVENTUALLY_AT_IM_POSINFINITY] THEN EXISTS_TAC `&1` THEN
      X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
      SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
       [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_SIMP_TAC[ZC32_ZETA_HAT_EICHLER; TYZ_EICHLER_CUSPS] THEN
      AP_TERM_TAC THEN REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_ADD_RID] THEN
      CONV_TAC COMPLEX_RING;
      MATCH_MP_TAC ZS_CUSP_LIM THEN REWRITE_TAC[A32_LATTICE_NONPERIODS] THEN
      REAL_ARITH_TAC] in
  REPEAT CONJ_TAC THENL
   [tac `Cx(&1)` `&1 / &32` `Cx(&1 / &32)`;
    tac `--Cx(&1)` `&1 / &8` `Cx(&1 / &16)`;
    tac `ii` `&1 / &2` `Cx(&1 / &8)`;
    tac `--ii` `&1 / &2` `Cx(--(&1 / &8))`;
    tac `ii` `&1` `Cx(&0)`;
    tac `--ii` `&1` `Cx(&0)`;
    tac `Cx(&1)` `&1` `Cx(&0)`]);;

(* ------------------------------------------------------------------------- *)
(* The cusps of Gamma_0(32). For coprime c, d with c not divisible by 32,    *)
(* write c = 2^k c' with c' odd, k <= 4 (then d is odd if k >= 1). The       *)
(* number m = 2^k for k = 0, 1, 4, and m = 2^k or -2^k for k = 2, 3          *)
(* according as d = c' or d = -c' (mod 4), satisfies gcd(m c, 32) | m d - c: *)
(* in each case m d - c is an explicit combination of m c and 32.            *)
(* ------------------------------------------------------------------------- *)

let ZC32_INT_PARITY = prove
 (`!n:int. (?m. n = &2 * m) \/ (?m. n = &2 * m + &1)`,
  ASM_SMT_TAC[INT_DIVISION]);;

let ZC32_ODD_COPRIME_32 = prove
 (`!e:int. coprime(&2 * e + &1,&32)`,
  GEN_TAC THEN
  SUBGOAL_THEN `(&32:int) = &2 pow 5` SUBST1_TAC THENL
   [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[INT_COPRIME_RPOW] THEN DISJ1_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!e x t:int. x = t * e + &1 ==> coprime(x,t)`) THEN
  EXISTS_TAC `e:int` THEN REFL_TAC);;

let ZC32_GCD_LINCOMB = prove
 (`!a b x:int. (?p q. x = a * p + b * q) ==> gcd(a,b) divides x`,
  CONV_TAC INTEGER_RULE);;

let GAMMA0_32_CUSP_ARITH = prove
 (`!c d:int.
        coprime(c,d) /\ ~((&32:int) divides c)
        ==> ?m. (m = &1 \/ m = &2 \/ m = &4 \/ m = -- &4 \/ m = &8 \/
                 m = -- &8 \/ m = &16) /\
                gcd(m * c,&32) divides m * d - c`,
  let split v w =
    DISJ_CASES_THEN (X_CHOOSE_THEN w SUBST_ALL_TAC)
     (SPEC v ZC32_INT_PARITY)
  and bezout v =
    MP_TAC(SPEC v ZC32_ODD_COPRIME_32) THEN REWRITE_TAC[int_coprime] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:int` (X_CHOOSE_THEN `v:int` ASSUME_TAC))
  and finish m p q =
    EXISTS_TAC m THEN REWRITE_TAC[] THEN MATCH_MP_TAC ZC32_GCD_LINCOMB THEN
    MAP_EVERY EXISTS_TAC [p; q] THEN POP_ASSUM MP_TAC THEN
    CONV_TAC INT_RING in
  let half v =
    DISJ_CASES_THEN (X_CHOOSE_THEN `t:int` ASSUME_TAC)
     (SPEC (mk_binop `(-):int->int->int` `f:int` v) ZC32_INT_PARITY) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN split `c:int` `c1:int` THENL
   [ALL_TAC;
    bezout `c1:int` THEN
    finish `&1:int` `(d - (&2 * c1 + &1)) * u:int`
           `(d - (&2 * c1 + &1)) * v:int`] THEN
  SUBGOAL_THEN `?f:int. d = &2 * f + &1`
   (X_CHOOSE_THEN `f:int` SUBST_ALL_TAC)
  THENL
   [MP_TAC(SPEC `d:int` ZC32_INT_PARITY) THEN
    MATCH_MP_TAC(TAUT `~p ==> p \/ q ==> q`) THEN
    DISCH_THEN(X_CHOOSE_THEN `f:int` SUBST_ALL_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (INTEGER_RULE
     `!a b t:int. coprime(t * a,t * b) ==> t divides &1`)) THEN
    REWRITE_TAC[INT_DIVIDES_ONE] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  split `c1:int` `c2:int` THENL
   [ALL_TAC;
    bezout `c2:int` THEN
    finish `&2:int` `(f - c2) * u:int` `&4 * (f - c2) * v:int`] THEN
  split `c2:int` `c3:int` THENL
   [ALL_TAC;
    half `c3:int` THENL
     [finish `&4:int` `t:int` `--(t * c3):int`;
      finish `-- &4:int` `c3 + t + &1:int` `c3 * (c3 + t + &1):int`]] THEN
  split `c3:int` `c4:int` THENL
   [ALL_TAC;
    half `c4:int` THENL
     [finish `&8:int` `&0:int` `t:int`;
      finish `-- &8:int` `&0:int` `--(c4 + t + &1):int`]] THEN
  split `c4:int` `c5:int` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
    REWRITE_TAC[int_divides] THEN EXISTS_TAC `c5:int` THEN INT_ARITH_TAC;
    ASSUME_TAC TRUTH THEN
    finish `&16:int` `&0:int` `f - c5:int`]);;

(* ------------------------------------------------------------------------- *)
(* Every element of the modular group outside Gamma_0(32) is x R_m T^j with  *)
(* x in Gamma_0(32), R_m = [1,0;m,1] for one of the seven m, and a           *)
(* translation T^j = [1,j;0,1].                                              *)
(* ------------------------------------------------------------------------- *)

let GAMMA0_32_CUSP_FORM = prove
 (`!s. s IN group_carrier modular_group /\ ~(s IN congruence_subgroup_0 32)
       ==> ?x m j.
               x IN congruence_subgroup_0 32 /\
               (m = &1 \/ m = &2 \/ m = &4 \/ m = -- &4 \/ m = &8 \/
                m = -- &8 \/ m = &16) /\
               s = group_mul modular_group x
                     (group_mul modular_group (ring_mat2 (&1) (&0) m (&1))
                                              (ring_mat2 (&1) j (&0) (&1)))`,
  REWRITE_TAC[FORALL_RING_MAT2] THEN
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [IN_CONGRUENCE_SUBGROUP_0] THEN
  REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL GAMMA0_32_CUSP_ARITH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `a * d - b * c:int = &1` THEN
    MAP_EVERY SPEC_TAC
     [`d:int`,`d:int`; `c:int`,`c:int`; `b:int`,`b:int`; `a:int`,`a:int`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int`
   (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN EXISTS_TAC `m:int` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL
   [`32`; `ring_mat2 (&1) (&0) m (&1):int^2^2`; `ring_mat2 a b c d:int^2^2`]
   CONGRUENCE_SUBGROUP_0_SAME_CUSP_TRANSLATION) THEN
  ASM_REWRITE_TAC[IN_MODULAR_GROUP_MAT2; RING_MAT2_COMPONENT] THEN
  ANTS_TAC THENL [INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[INT_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* The same decomposition for the action on the upper half-plane.            *)
(* ------------------------------------------------------------------------- *)

let ZC32_FRACTIONAL_LINEAR_MUL = prove
 (`!g h z. g IN group_carrier modular_group /\
           h IN group_carrier modular_group /\ z IN upper_halfplane
           ==> fractional_linear (group_mul modular_group g h) z =
               fractional_linear g (fractional_linear h z)`,
  ASM_SMT_TAC[GROUP_ACTION_FRACTIONAL_LINEAR; group_action]);;

let GAMMA0_32_CUSP_ACTION = prove
 (`!s. s IN group_carrier modular_group /\ ~(s IN congruence_subgroup_0 32)
       ==> ?x m j.
               x IN congruence_subgroup_0 32 /\
               (m = &1 \/ m = &2 \/ m = &4 \/ m = -- &4 \/ m = &8 \/
                m = -- &8 \/ m = &16) /\
               !z. z IN upper_halfplane
                   ==> fractional_linear s z =
                       fractional_linear x
                        (fractional_linear (ring_mat2 (&1) (&0) m (&1))
                           (z + Cx(real_of_int j)))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP GAMMA0_32_CUSP_FORM) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `x:int^2^2` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:int` THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[IN_MODULAR_GROUP_MAT2;
    IN_CONGRUENCE_SUBGROUP_0; ZC32_FRACTIONAL_LINEAR_MUL; GROUP_MUL;
    FRACTIONAL_LINEAR_TRANSLATION]);;

(* ------------------------------------------------------------------------- *)
(* Zs along any element g of the modular group has the period 32: the        *)
(* conjugate g T^32 g^-1 lies in Gamma_0(32).                                *)
(* ------------------------------------------------------------------------- *)

let TYZ_ZETA_HAT_FRACTIONAL_LINEAR_PERIODIC = prove
 (`!g z. g IN group_carrier modular_group /\ z IN upper_halfplane
         ==> tyz_zeta_hat(fractional_linear g (z + Cx(&32))) =
             tyz_zeta_hat(fractional_linear g z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `t:int^2^2 = ring_mat2 (&1) (&32) (&0) (&1)` THEN
  SUBGOAL_THEN `t IN group_carrier modular_group` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[MODULAR_GROUP_TRANSLATION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `group_conjugation modular_group g t IN congruence_subgroup_0 32`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[CONGRUENCE_SUBGROUP_0_CONJUGATION_TRANSLATION; int_divides];
    ALL_TAC] THEN
  SUBGOAL_THEN `z + Cx(&32) = fractional_linear t z` SUBST1_TAC THENL
   [EXPAND_TAC "t" THEN
    REWRITE_TAC[FRACTIONAL_LINEAR_TRANSLATION; int_of_num_th];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `fractional_linear g (fractional_linear t z) =
    fractional_linear (group_conjugation modular_group g t)
                      (fractional_linear g z)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `fractional_linear (group_mul modular_group g t) z` THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[ZC32_FRACTIONAL_LINEAR_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN
     `group_mul modular_group g t =
      group_mul modular_group (group_conjugation modular_group g t) g`
    SUBST1_TAC THENL
     [REWRITE_TAC[group_conjugation] THEN GROUP_TAC;
      ASM_SIMP_TAC[ZC32_FRACTIONAL_LINEAR_MUL; GROUP_CONJUGATION]];
    MATCH_MP_TAC TYZ_ZETA_HAT_INVARIANT THEN
    ASM_SIMP_TAC[FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE]]);;

(* ------------------------------------------------------------------------- *)
(* Zs is bounded along each of the seven matrices R_m on every half-plane    *)
(* b <= Im z, b > 0: a continuous function of period 32 with a limit at the  *)
(* cusp.                                                                     *)
(* ------------------------------------------------------------------------- *)

let ZC32_CUSP_LIMIT = prove
 (`!m. m = &1 \/ m = &2 \/ m = &4 \/ m = -- &4 \/ m = &8 \/ m = -- &8 \/
       m = &16
       ==> ?l. ((\z. tyz_zeta_hat
                       (fractional_linear (ring_mat2 (&1) (&0) m (&1)) z))
                --> l) at_im_posinfinity`,
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  MESON_TAC[TYZ_ZETA_HAT_CUSP_VALUES]);;

let ZS_CUSP_BOUNDED = prove
 (`!m b. (m = &1 \/ m = &2 \/ m = &4 \/ m = -- &4 \/ m = &8 \/
          m = -- &8 \/ m = &16) /\ &0 < b
         ==> ?C. &0 < C /\
                 !z. b <= Im z
                     ==> norm(tyz_zeta_hat
                               (fractional_linear
                                  (ring_mat2 (&1) (&0) m (&1)) z)) <= C`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_TAC `l:complex` o MATCH_MP ZC32_CUSP_LIMIT) THEN
  ASM_SMT_TAC[BOUNDED_PERIODIC_HALFPLANE_LIM; IN_MODULAR_GROUP_MAT2;
    TYZ_ZETA_HAT_CONTINUOUS_FRACTIONAL_LINEAR;
    TYZ_ZETA_HAT_FRACTIONAL_LINEAR_PERIODIC]);;

(* ------------------------------------------------------------------------- *)
(* Zs along every element of the modular group outside Gamma_0(32): it is    *)
(* bounded on b <= Im z, with one constant for all elements. For             *)
(* s = x R_m T^j: Zs(s z) = Zs(R_m (z + j)).                                 *)
(* ------------------------------------------------------------------------- *)

let TYZ_ZETA_HAT_BOUNDED_CUSPS = prove
 (`!b. &0 < b
       ==> ?C. &0 < C /\
               !g z. g IN group_carrier modular_group /\
                     ~(g IN congruence_subgroup_0 32) /\ b <= Im z
                     ==> norm(tyz_zeta_hat(fractional_linear g z)) <= C`,
  GEN_TAC THEN DISCH_TAC THEN
  MAP_EVERY (fun (m,c) ->
    MP_TAC(SPECL [m; `b:real`] ZS_CUSP_BOUNDED) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN c STRIP_ASSUME_TAC))
   [`&1:int`,`C1:real`; `&2:int`,`C2:real`; `&4:int`,`C3:real`;
    `-- &4:int`,`C4:real`; `&8:int`,`C5:real`; `-- &8:int`,`C6:real`;
    `&16:int`,`C7:real`] THEN
  EXISTS_TAC `C1 + C2 + C3 + C4 + C5 + C6 + C7:real` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `g:int^2^2` GAMMA0_32_CUSP_ACTION) THEN
  ASM_SIMP_TAC[IN_UPPER_HALFPLANE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int^2^2` (X_CHOOSE_THEN `m:int`
   (X_CHOOSE_THEN `j:int` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `z:complex`)))))) THEN
  ASM_SMT_TAC[TYZ_ZETA_HAT_INVARIANT; ZC32_UPPER_HALFPLANE_SHIFT;
    FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE; IN_MODULAR_GROUP_MAT2;
    IM_ADD; IM_CX; IN_UPPER_HALFPLANE]);;

(* ------------------------------------------------------------------------- *)
(* The growth along the modular group: for g in Gamma_0(32) the pole of Zs   *)
(* at the cusp at infinity, |Zs(z) - exp(-2 pi i z)| bounded on b <= Im z,   *)
(* and |exp(-2 pi i z)| = exp(2 pi Im z); for the other g the bound above.   *)
(* ------------------------------------------------------------------------- *)

let TYZ_ZETA_HAT_GROWTH_CUSPS = prove
 (`!b. &0 < b
       ==> ?C. &0 < C /\
               !g z. g IN group_carrier modular_group /\ b <= Im z
                     ==> norm(tyz_zeta_hat(fractional_linear g z)) <=
                         C * exp(&2 * pi * Im z)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `b:real` TYZ_ZETA_HAT_BOUNDED_CUSPS) THEN
  MP_TAC(SPEC `b:real` TYZ_ZETA_HAT_POLE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C3:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `C4:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&1 + C3 + C4` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `z IN upper_halfplane` ASSUME_TAC THENL
   [REWRITE_TAC[IN_UPPER_HALFPLANE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= exp(&2 * pi * Im z)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_LE_X; REAL_LE_MUL;
     PI_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `C3 <= C3 * exp(&2 * pi * Im z) /\ C4 <= C4 * exp(&2 * pi * Im z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  ASM_CASES_TAC `g IN congruence_subgroup_0 32` THENL
   [ASM_SIMP_TAC[TYZ_ZETA_HAT_INVARIANT] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `--(Cx(&2) * Cx pi * ii * z)` NORM_CEXP) THEN
    REWRITE_TAC[RE_NEG; RE_MUL_CX; RE_MUL_II; REAL_MUL_RNEG;
                REAL_NEG_NEG] THEN
    MP_TAC(ISPECL
     [`tyz_zeta_hat z`; `cexp(--(Cx(&2) * Cx pi * ii * z))`]
     (NORM_ARITH `!a e:complex. norm a <= norm(a - e) + norm e`)) THEN
    ASM_REAL_ARITH_TAC;
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The growth on the upper half-plane: z = g^-1 (g z) with g z in the        *)
(* standard fundamental domain, where 1/2 <= Im(g z) <= max(Im z, 1 / Im z). *)
(* ------------------------------------------------------------------------- *)

let TYZ_ZETA_HAT_GROWTH = prove
 (`?C. &0 < C /\
       !z. z IN upper_halfplane
           ==> norm(tyz_zeta_hat z) <=
               C * exp(&2 * pi * max (Im z) (inv(Im z)))`,
  MP_TAC(SPEC `&1 / &2` TYZ_ZETA_HAT_GROWTH_CUSPS) THEN
  CONV_TAC(LAND_CONV(LAND_CONV REAL_RAT_REDUCE_CONV)) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `g:int^2^2` STRIP_ASSUME_TAC o
    MATCH_MP MODULAR_FUNDAMENTAL_DOMAIN_EXISTS) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`group_inv modular_group g`; `fractional_linear g z`]) THEN
  ASM_SIMP_TAC[GROUP_INV; FRACTIONAL_LINEAR_MODULAR_INV;
               MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_LE_LMUL; PI_POS_LE;
    IM_FRACTIONAL_LINEAR_MODULAR_LE_MAX]);;

(* ------------------------------------------------------------------------- *)
(* Zs has at most exponential growth in the height (|z|^2 + 1) / Im z.       *)
(* ------------------------------------------------------------------------- *)

let TYZ_ZETA_HAT_HALFPLANE_GROWTH = prove
 (`halfplane_growth tyz_zeta_hat`,
  REWRITE_TAC[halfplane_growth] THEN
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC TYZ_ZETA_HAT_GROWTH THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `&2 * pi`] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  ASM_SMT_TAC[REAL_EXP_MONO_LE; REAL_MUL_ASSOC; REAL_LE_LMUL;
    PI_POS_LE; HALFPLANE_HEIGHT_BOUNDS]);;
