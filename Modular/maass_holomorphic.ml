(* ========================================================================= *)
(* Green's theorem on the fundamental domain of the modular group cut at a   *)
(* height, and functions of weight k for a subgroup of the modular group:    *)
(* the trace over the cosets and the shadow operator.                        *)
(*                                                                           *)
(* Notation: G is a subgroup of the modular group; H is the upper half-plane *)
(* and y = Im z; xi_k f is shadow_operator k f = 2 i y^k cnj(dbar f) of      *)
(* Modular/harmonic_weight_one.ml, with dbar f = wirtinger_dbar f of         *)
(* 100/green.ml; f |_k g is modular_slash k g f, and                         *)
(* "f has the weight k for G" is                                             *)
(*   !g z. g IN G /\ z IN upper_halfplane ==> modular_slash k g f z = f z;   *)
(* "continuously differentiable" is continuously_differentiable 1            *)
(* upper_halfplane f of Modular/horocycle_coefficients.ml.                   *)
(*                                                                           *)
(* Main results:                                                             *)
(*   COMPLEX_GREEN_MODULAR_CUT_DOMAIN, _INVARIANT: Green's theorem on        *)
(*     D_Y = {z | z IN modular_fundamental_domain /\ Im z <= Y}, the         *)
(*     fundamental domain cut at the height Y >= 1. For h continuously       *)
(*     differentiable on H, dbar h is integrable over D_Y, and 2 i times     *)
(*     its integral is the integral of h dz over the right side, the top     *)
(*     side and the left side of D_Y minus that over the arc of the unit     *)
(*     circle from exp(pi i / 3) to exp(2 pi i / 3). If h(z + 1) = h(z)      *)
(*     and h(-1/z) = z^2 h(z) on H (h has the weight 2 for the modular       *)
(*     group), this is - horocycle_coefficient h (&0) Y, minus the           *)
(*     constant term of h at the height Y.                                   *)
(*   MODULAR_SLASH_TRACE_INVARIANT: the sum of the f |_k x over              *)
(*     representatives x of the cosets of G has the weight k for the         *)
(*     modular group if f has the weight k for G, holomorphic or not.        *)
(*   MODULAR_SLASH_SHADOW_OPERATOR_INVARIANT: if f is continuously           *)
(*     differentiable on H and has the weight k for G, then xi_k f has the   *)
(*     weight 2 - k for G.                                                   *)
(*                                                                           *)
(* General lemmas, in the first section: SQRT_3_DIV_2,                       *)
(* COMPLEX_NORM_1_BOUNDS, CEXP_II_PI3.                                       *)
(*                                                                           *)
(* Method. Green's theorem (COMPLEX_GREEN of 100/green.ml, which has the     *)
(* winding number on the whole plane and needs no simple path) is applied    *)
(* to two closed paths around convex sets: the boundary of the rectangle     *)
(* -1/2 <= Re z <= 1/2, sqrt 3 / 2 <= Im z <= Y and the boundary of the cap  *)
(* |z| <= 1, Im z >= sqrt 3 / 2, a chord and an arc of the unit circle. D_Y  *)
(* is the rectangle without the cap, the winding numbers are 1 inside and 0  *)
(* outside (WINDING_NUMBER_RECTANGLE of Multivariate/cauchy.ml; for the      *)
(* cap WINDING_NUMBER_EQ_1 with WINDING_NUMBER_LT_1 for the arc;             *)
(* WINDING_NUMBER_ZERO_OUTSIDE), and the two integrals over the chord        *)
(* cancel. On the boundary of D_Y the vertical sides cancel since            *)
(* h(z + 1) = h(z), the integral over the arc vanishes since z |-> -1/z      *)
(* reverses the arc and leaves h dz invariant                                *)
(* (PATH_INTEGRAL_UNIT_ARC_INVERSION), and the top side gives minus the      *)
(* constant term of h.                                                       *)
(*                                                                           *)
(* Reference: J. H. Bruinier and J. Funke, On two geometric theta lifts,     *)
(* Duke Math. J. 125 (2004), section 3 (the operator xi_k).                  *)
(* ========================================================================= *)
(* Pruned for this repository: 13 of the 51 theorems of this file are kept.  *)

needs "Modular/harmonic_weight_one.ml";;
needs "Modular/horocycle_decay.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* Elementary facts: sqrt 3 / 2; a complex number compared with the unit     *)
(* circle in terms of its real and imaginary parts; exp(pi i / 3) and        *)
(* exp(2 pi i / 3).                                                          *)
(* ------------------------------------------------------------------------- *)

let SQRT_3_DIV_2 = prove
 (`&0 < sqrt(&3) / &2 /\ sqrt(&3) / &2 < &1 /\
   (sqrt(&3) / &2) pow 2 = &3 / &4`,
  SUBGOAL_THEN `&0 < sqrt(&3) /\ sqrt(&3) pow 2 = &3` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_OF_NUM_LT; REAL_POS; ARITH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_POW_DIV] THEN
  ASM_SMT_TAC[REAL_LT_SQUARE_ABS]);;

let COMPLEX_NORM_1_BOUNDS = prove
 (`!z. (&1 <= norm z <=> &1 <= Re z pow 2 + Im z pow 2) /\
       (norm z <= &1 <=> Re z pow 2 + Im z pow 2 <= &1) /\
       (&1 < norm z <=> &1 < Re z pow 2 + Im z pow 2) /\
       (norm z < &1 <=> Re z pow 2 + Im z pow 2 < &1) /\
       (norm z = &1 <=> Re z pow 2 + Im z pow 2 = &1)`,
  GEN_TAC THEN REWRITE_TAC[GSYM COMPLEX_SQNORM] THEN
  ASM_SMT_TAC[REAL_LT_SQUARE_ABS; REAL_ABS_NORM]);;

let CEXP_II_PI3 = prove
 (`cexp(ii * Cx(pi / &3)) = Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2) /\
   cexp(ii * Cx(&2 * pi / &3)) = Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)`,
  REWRITE_TAC[REAL_ARITH `&2 * pi / &3 = pi - pi / &3`] THEN
  ASM_SMT_TAC[CEXP_EULER; CX_COS; CX_SIN; COS_SUB; SIN_SUB; COS_PI3; SIN_PI3;
    COS_PI; SIN_PI]);;

(* ------------------------------------------------------------------------- *)
(* Forms on subgroups: the trace over representatives of the cosets G x      *)
(* of a function of weight k for G, holomorphic or not, has the weight k     *)
(* for the modular group.                                                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_TRACE_INVARIANT = prove
 (`!k G r f.
        G subgroup_of modular_group /\
        FINITE r /\ r SUBSET group_carrier modular_group /\
        (!g. g IN group_carrier modular_group
             ==> ?!x. x IN r /\ g IN right_coset modular_group G x) /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g z. g IN group_carrier modular_group /\ z IN upper_halfplane
                  ==> modular_slash k g
                        (\z. vsum r (\x. modular_slash k x f z)) z =
                      vsum r (\x. modular_slash k x f z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[MODULAR_SLASH_VSUM; ETA_AX] THEN
  MP_TAC(SPECL
   [`k:int`; `group_carrier modular_group`; `G:int^2^2->bool`;
    `r:int^2^2->bool`; `f:complex->complex`; `g:int^2^2`]
   MODULAR_SLASH_COSET_PERMUTES) THEN
  ASM_SIMP_TAC[CARRIER_SUBGROUP_OF; SUBGROUP_OF_IMP_SUBSET] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:int^2^2->int^2^2` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS
   `vsum r ((\x. modular_slash k x f z) o (p:int^2^2->int^2^2))` THEN
  ASM_SMT_TAC[VSUM_EQ; o_THM; VSUM_BIJECTION; PERMUTES_ALT]);;

(* ========================================================================= *)
(* The shadow operator of weight k.                                          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The shadow of a translate f |_k g is the translate of weight 2 - k of     *)
(* the shadow (SHADOW_OPERATOR_MODULAR_SLASH of                              *)
(* Modular/harmonic_weight_one.ml), so the shadow of a function of weight k  *)
(* for G has the weight 2 - k for G.                                         *)
(* ------------------------------------------------------------------------- *)

let MODULAR_SLASH_SHADOW_OPERATOR_INVARIANT = prove
 (`!k G f.
        G SUBSET group_carrier modular_group /\
        continuously_differentiable 1 upper_halfplane f /\
        (!g z. g IN G /\ z IN upper_halfplane
               ==> modular_slash k g f z = f z)
        ==> !g z. g IN G /\ z IN upper_halfplane
                  ==> modular_slash (&2 - k) g (shadow_operator k f) z =
                      shadow_operator k f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL SHADOW_OPERATOR_MODULAR_SLASH) THEN
  ASM_SMT_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_DIFFERENTIABLE_AT;
    FRACTIONAL_LINEAR_MODULAR_IN_UPPER_HALFPLANE; SHADOW_OPERATOR_EQ;
    OPEN_UPPER_HALFPLANE]);;

(* ========================================================================= *)
(* Green's theorem on the cut fundamental domain.                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The cap |z| <= 1, Im z >= sqrt 3 / 2 below the fundamental domain: its    *)
(* bounds, the arc of the unit circle from exp(pi i / 3) to                  *)
(* exp(2 pi i / 3), the closed path made of the chord and the arc, and its   *)
(* winding numbers: 1 in the open cap, 0 outside the cap.                    *)
(* ------------------------------------------------------------------------- *)

let MODULAR_CAP_BOUNDS = prove
 (`(!z. abs(Re z) <= &1 / &2 /\ &1 <= norm z /\ &0 < Im z
        ==> sqrt(&3) / &2 <= Im z) /\
   (!z. norm z <= &1 /\ sqrt(&3) / &2 <= Im z
        ==> abs(Re z) <= &1 / &2 /\ Im z <= &1)`,
  REWRITE_TAC[COMPLEX_NORM_1_BOUNDS] THEN STRIP_ASSUME_TAC SQRT_3_DIV_2 THEN
  CONJ_TAC THEN X_GEN_TAC `z:complex` THEN
  MP_TAC(SPECL [`sqrt(&3) / &2`; `Im z`] REAL_LE_SQUARE_ABS) THEN
  MP_TAC(SPECL [`Re z`; `&1 / &2`] REAL_LE_SQUARE_ABS) THEN
  MP_TAC(SPECL [`Im z`; `&1`] REAL_LE_SQUARE_ABS) THEN
  ASM_SMT_TAC[REAL_LE_POW_2]);;

let PATH_IMAGE_MODULAR_ARC = prove
 (`!z. z IN path_image(partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3))
       ==> norm z = &1 /\ abs(Re z) <= &1 / &2 /\ sqrt(&3) / &2 <= Im z`,
  SIMP_TAC[PATH_IMAGE_PARTCIRCLEPATH; REAL_POS; PI_POS;
    REAL_ARITH `&0 < p ==> p / &3 <= &2 * p / &3`; FORALL_IN_GSPEC;
    COMPLEX_ADD_LID; COMPLEX_MUL_LID] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT
   `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  REWRITE_TAC[NORM_CEXP_II] THEN CONJ_TAC THENL
   [REWRITE_TAC[RE_CEXP; RE_MUL_II; IM_MUL_II; IM_CX; RE_CX; REAL_NEG_0;
                REAL_EXP_0; REAL_MUL_LID] THEN
    MP_TAC(SPECL [`pi / &3`; `x:real`] COS_MONO_LE) THEN
    MP_TAC(SPECL [`x:real`; `&2 * pi / &3`] COS_MONO_LE) THEN
    REWRITE_TAC[REAL_ARITH `&2 * pi / &3 = pi - pi / &3`] THEN
    ASM_SMT_TAC[COS_SUB; COS_PI3; COS_PI; SIN_PI];
    ASM_SMT_TAC[MODULAR_CAP_BOUNDS; NORM_CEXP_II; IM_CEXP; RE_MUL_II;
      IM_MUL_II; IM_CX; RE_CX; REAL_EXP_0; SIN_POS_PI; PI_POS]]);;

let MODULAR_CAP_PATH = prove
 (`valid_path
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) /\
   rectifiable_path
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) /\
   pathfinish
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) =
   pathstart
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) /\
   path_image
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) SUBSET
   {z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z} /\
   convex {z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z}`,
  SUBGOAL_THEN
   `pathfinish
     (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
               Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2))) =
    pathstart(partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3))`
  ASSUME_TAC THENL
   [REWRITE_TAC[PATHFINISH_LINEPATH; PATHSTART_PARTCIRCLEPATH;
                CEXP_II_PI3] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `convex {z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z}`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `{z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z} =
      cball(Cx(&0),&1) INTER {z | Im z >= sqrt(&3) / &2}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; IN_CBALL; dist;
                  COMPLEX_SUB_LZERO; NORM_NEG; real_ge];
      SIMP_TAC[CONVEX_INTER; CONVEX_CBALL; CONVEX_HALFSPACE_IM_GE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VALID_PATH_JOIN; VALID_PATH_LINEPATH; VALID_PATH_PARTCIRCLEPATH;
    RECTIFIABLE_PATH_JOIN; RECTIFIABLE_PATH_LINEPATH;
    RECTIFIABLE_PATH_PARTCIRCLEPATH; PATHSTART_JOIN; PATHFINISH_JOIN;
    PATH_IMAGE_JOIN; PATHSTART_LINEPATH; PATHFINISH_PARTCIRCLEPATH;
    CEXP_II_PI3] THEN
  CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[UNION_SUBSET; PATH_IMAGE_LINEPATH] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SEGMENT_SUBSET_CONVEX THEN ASM_REWRITE_TAC[IN_ELIM_THM;
      COMPLEX_NORM_1_BOUNDS; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II;
      IM_MUL_II; REAL_ADD_LID; REAL_ADD_RID; REAL_NEG_0; REAL_LE_REFL;
      SQRT_3_DIV_2] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_SMT_TAC[PATH_IMAGE_MODULAR_ARC]]);;

let WINDING_NUMBER_MODULAR_CAP = prove
 (`(!z. norm z < &1 /\ sqrt(&3) / &2 < Im z
        ==> winding_number
             (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                       Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
              partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3),z) = Cx(&1)) /\
   (!z. ~(norm z <= &1 /\ sqrt(&3) / &2 <= Im z)
        ==> winding_number
             (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                       Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
              partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3),z) = Cx(&0))`,
  STRIP_ASSUME_TAC MODULAR_CAP_PATH THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[WINDING_NUMBER_ZERO_OUTSIDE; VALID_PATH_IMP_PATH]] THEN
  X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
  ABBREV_TAC
   `c = linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                 Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2))` THEN
  ABBREV_TAC `a = partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)` THEN
  SUBGOAL_THEN
   `~(z IN path_image(c:real^1->complex)) /\
    ~(z IN path_image(a:real^1->complex))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[PATH_IMAGE_LINEPATH; IN_SEGMENT_RE_IM; IM_ADD; IM_CX;
     IM_MUL_II; RE_CX; PATH_IMAGE_MODULAR_ARC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `path(c:real^1->complex) /\ path(a:real^1->complex) /\ valid_path a /\
    pathfinish c = pathstart a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["c"; "a"] THEN
    REWRITE_TAC[PATH_LINEPATH; PATH_PARTCIRCLEPATH;
                VALID_PATH_PARTCIRCLEPATH; PATHFINISH_LINEPATH;
                PATHSTART_PARTCIRCLEPATH; CEXP_II_PI3] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC WINDING_NUMBER_EQ_1 THEN
  ASM_SIMP_TAC[PATH_IMAGE_JOIN; IN_UNION; WINDING_NUMBER_JOIN; RE_ADD] THEN
  SUBGOAL_THEN
   `&0 < Re(winding_number(c,z)) /\
    abs(Re(winding_number(c,z))) < &1 / &2 /\
    &0 < Re(winding_number(a,z)) /\
    Re(winding_number(a,z)) < &1`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC WINDING_NUMBER_LINEPATH_POS_LT THEN
    REWRITE_TAC[COMPLEX_RING `(a + ii * s) - (b + ii * s) = a - b`;
                GSYM CX_SUB] THEN
    ASM_SMT_TAC[COMPLEX_MUL_LID; IM_CNJ; IM_SUB; IM_ADD; IM_CX; IM_MUL_II;
      RE_CX];
    ASM_SMT_TAC[WINDING_NUMBER_LT_HALF_LINEPATH; PATH_IMAGE_LINEPATH];
    ASM_SMT_TAC[WINDING_NUMBER_PARTCIRCLEPATH_POS_LT; COMPLEX_SUB_RZERO;
      PI_POS];
    MATCH_MP_TAC WINDING_NUMBER_LT_1 THEN EXISTS_TAC `z - ii` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC II_NZ THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN EXPAND_TAC "a" THEN
    DISCH_THEN(MP_TAC o MATCH_MP PATH_IMAGE_MODULAR_ARC) THEN
    REWRITE_TAC[COMPLEX_RING `z + t * ((z - ii) - z) = z - ii * t`] THEN
    UNDISCH_TAC `norm(z:complex) < &1` THEN
    REWRITE_TAC[COMPLEX_NORM_1_BOUNDS; RE_SUB; IM_SUB; RE_MUL_II; IM_MUL_II;
                RE_CX; IM_CX; REAL_NEG_0; REAL_SUB_RZERO] THEN
    STRIP_ASSUME_TAC SQRT_3_DIV_2 THEN
    DISCH_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`Im z - t`; `Im z`] REAL_LT_SQUARE_ABS) THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental domain cut at the height Y >= 1 is the rectangle          *)
(* -1/2 <= Re z <= 1/2, sqrt 3 / 2 <= Im z <= Y without the cap: off the     *)
(* four lines and the unit circle, the winding number of the boundary of     *)
(* the rectangle minus that of the boundary of the cap is the indicator      *)
(* function of the cut domain. Green's theorem for both paths gives          *)
(* Green's theorem on the cut domain, for functions that are continuously    *)
(* differentiable on the upper half-plane.                                   *)
(* ------------------------------------------------------------------------- *)

let WINDING_NUMBER_MODULAR_CUT_DOMAIN = prove
 (`!Y z. &1 <= Y /\
         ~(Re z = --(&1 / &2)) /\ ~(Re z = &1 / &2) /\
         ~(Im z = sqrt(&3) / &2) /\ ~(Im z = Y) /\ ~(norm z = &1)
         ==> winding_number
              (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                        Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
               linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
                        Cx(&1 / &2) + ii * Cx Y) ++
               linepath(Cx(&1 / &2) + ii * Cx Y,
                        Cx(--(&1 / &2)) + ii * Cx Y) ++
               linepath(Cx(--(&1 / &2)) + ii * Cx Y,
                        Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2)),z) -
             winding_number
              (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                        Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
               partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3),z) =
             if z IN modular_fundamental_domain /\ Im z <= Y
             then Cx(&1) else Cx(&0)`,
  REPEAT STRIP_TAC THEN
  STRIP_ASSUME_TAC SQRT_3_DIV_2 THEN
  REWRITE_TAC[IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
  ASM_CASES_TAC
   `--(&1 / &2) < Re z /\ Re z < &1 / &2 /\
    sqrt(&3) / &2 < Im z /\ Im z < Y`
  THENL
   [FIRST_ASSUM(SUBST1_TAC o MATCH_MP WINDING_NUMBER_RECTANGLE) THEN
    FIRST_X_ASSUM STRIP_ASSUME_TAC THEN
    ASM_CASES_TAC `norm(z:complex) < &1` THENL
     [MP_TAC(SPEC `z:complex` (CONJUNCT1 WINDING_NUMBER_MODULAR_CAP)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[REAL_ARITH `x < &1 ==> ~(&1 <= x)`] THEN
      CONV_TAC COMPLEX_RING;
      MP_TAC(SPEC `z:complex` (CONJUNCT2 WINDING_NUMBER_MODULAR_CAP)) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       `&0 < Im z /\ abs(Re z) <= &1 / &2 /\ &1 <= norm z /\ Im z <= Y`
       (fun th -> REWRITE_TAC[th])
      THENL [ASM_REAL_ARITH_TAC; CONV_TAC COMPLEX_RING]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`--(&1 / &2)`; `&1 / &2`; `sqrt(&3) / &2`; `Y:real`]
    RECTANGLE_PATH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
     linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx Y) ++
     linepath(Cx(&1 / &2) + ii * Cx Y,
              Cx(--(&1 / &2)) + ii * Cx Y) ++
     linepath(Cx(--(&1 / &2)) + ii * Cx Y,
              Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2))`;
    `interval[Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx Y]`; `z:complex`]
   WINDING_NUMBER_ZERO_OUTSIDE) THEN
  ASM_SIMP_TAC[VALID_PATH_IMP_PATH; CONVEX_INTERVAL; IN_INTERVAL_CX_II] THEN
  ANTS_TAC THENL [ASM SET_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~(norm z <= &1 /\ sqrt(&3) / &2 <= Im z)` ASSUME_TAC THENL
   [ASM_SMT_TAC[MODULAR_CAP_BOUNDS];
    ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o
    MATCH_MP (CONJUNCT2 WINDING_NUMBER_MODULAR_CAP)) THEN
  COND_CASES_TAC THENL [ALL_TAC; CONV_TAC COMPLEX_RING] THEN
  ASM_SMT_TAC[MODULAR_CAP_BOUNDS]);;

let COMPLEX_GREEN_MODULAR_CUT_DOMAIN = prove
 (`!h Y.
        continuously_differentiable 1 upper_halfplane h /\ &1 <= Y
        ==> wirtinger_dbar h integrable_on
            {z | z IN modular_fundamental_domain /\ Im z <= Y} /\
            path_integral
             (linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
                       Cx(&1 / &2) + ii * Cx Y)) h +
            path_integral
             (linepath(Cx(&1 / &2) + ii * Cx Y,
                       Cx(--(&1 / &2)) + ii * Cx Y)) h +
            path_integral
             (linepath(Cx(--(&1 / &2)) + ii * Cx Y,
                       Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2))) h -
            path_integral
             (partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)) h =
            Cx(&2) * ii *
            integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
                     (wirtinger_dbar h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  STRIP_ASSUME_TAC SQRT_3_DIV_2 THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
   [MATCH_MP CONTINUOUSLY_DIFFERENTIABLE_1_OPEN OPEN_UPPER_HALFPLANE]) THEN
  MP_TAC(SPECL [`--(&1 / &2)`; `&1 / &2`; `sqrt(&3) / &2`; `Y:real`]
    RECTANGLE_PATH) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  STRIP_ASSUME_TAC MODULAR_CAP_PATH THEN
  SUBGOAL_THEN
   `interval[Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
             Cx(&1 / &2) + ii * Cx Y] SUBSET upper_halfplane /\
    {z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z} SUBSET upper_halfplane`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_INTERVAL_CX_II; IN_UPPER_HALFPLANE;
                IN_ELIM_THM] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `r = linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                 Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
        linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
                 Cx(&1 / &2) + ii * Cx Y) ++
        linepath(Cx(&1 / &2) + ii * Cx Y,
                 Cx(--(&1 / &2)) + ii * Cx Y) ++
        linepath(Cx(--(&1 / &2)) + ii * Cx Y,
                 Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2))` THEN
  ABBREV_TAC
   `c = linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                 Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2)) ++
        partcirclepath(Cx(&0),&1,pi / &3,&2 * pi / &3)` THEN
  MP_TAC(ISPECL
   [`h:complex->complex`; `r:real^1->complex`; `upper_halfplane`]
   COMPLEX_GREEN) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_CONTINUOUS_RECTIFIABLE_VALID_PATH THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "r" THEN
      SIMP_TAC[RECTIFIABLE_PATH_JOIN; RECTIFIABLE_PATH_LINEPATH;
               PATHSTART_JOIN; PATHFINISH_JOIN; PATHSTART_LINEPATH;
               PATHFINISH_LINEPATH];
      REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
       [TRANS_TAC SUBSET_TRANS
         `interval[Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
                   Cx(&1 / &2) + ii * Cx Y]` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INSIDE_SUBSET_CONVEX THEN
        REWRITE_TAC[CONVEX_INTERVAL] THEN ASM SET_TAC[];
        ASM SET_TAC[]]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`h:complex->complex`; `c:real^1->complex`; `upper_halfplane`]
   COMPLEX_GREEN) THEN
  ASM_REWRITE_TAC[OPEN_UPPER_HALFPLANE] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_CONTINUOUS_RECTIFIABLE_VALID_PATH THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[UNION_SUBSET] THEN CONJ_TAC THENL
       [TRANS_TAC SUBSET_TRANS
         `{z | norm z <= &1 /\ sqrt(&3) / &2 <= Im z}` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INSIDE_SUBSET_CONVEX THEN
        ASM_REWRITE_TAC[];
        ASM SET_TAC[]]];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(wirtinger_dbar h has_integral
     (integral (:complex) (\z. winding_number(r,z) * wirtinger_dbar h z) -
      integral (:complex) (\z. winding_number(c,z) * wirtinger_dbar h z)))
    {z | z IN modular_fundamental_domain /\ Im z <= Y}`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM HAS_INTEGRAL_RESTRICT_UNIV] THEN
    MATCH_MP_TAC HAS_INTEGRAL_SPIKE THEN
    EXISTS_TAC
     `\z. winding_number(r,z) * wirtinger_dbar h z -
          winding_number(c,z) * wirtinger_dbar h z` THEN
    EXISTS_TAC
     `{z | Re z = --(&1 / &2)} UNION {z | Re z = &1 / &2} UNION
      {z | Im z = sqrt(&3) / &2} UNION {z | Im z = Y} UNION
      {z:complex | norm z = &1}` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN
      REWRITE_TAC[RE_DEF; IM_DEF; NEGLIGIBLE_STANDARD_HYPERPLANE] THEN
      SUBGOAL_THEN `{z:complex | norm z = &1} = sphere(Cx(&0),&1)`
      SUBST1_TAC THENL
       [REWRITE_TAC[sphere; dist; COMPLEX_SUB_LZERO; NORM_NEG];
        REWRITE_TAC[NEGLIGIBLE_SPHERE]];
      X_GEN_TAC `z:complex` THEN
      REWRITE_TAC[IN_DIFF; IN_UNIV; IN_UNION; IN_ELIM_THM; DE_MORGAN_THM] THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`Y:real`; `z:complex`]
        WINDING_NUMBER_MODULAR_CUT_DOMAIN) THEN
      ASM_REWRITE_TAC[GSYM COMPLEX_SUB_RDISTRIB] THEN
      DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_LZERO; COMPLEX_VEC_0];
      MATCH_MP_TAC HAS_INTEGRAL_SUB THEN
      ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SMT_TAC[HAS_INTEGRAL_INTEGRABLE]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[COMPLEX_SUB_LDISTRIB] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check
   (fun th -> is_eq(concl th) && free_in `Cx(&2)` (rand(concl th))))) THEN
  MAP_EVERY UNDISCH_TAC
   [`h path_integrable_on (c:real^1->complex)`;
    `h path_integrable_on (r:real^1->complex)`] THEN
  MAP_EVERY EXPAND_TAC ["r"; "c"] THEN
  SIMP_TAC[PATH_INTEGRAL_JOIN; PATH_INTEGRABLE_JOIN; VALID_PATH_JOIN;
               VALID_PATH_LINEPATH; VALID_PATH_PARTCIRCLEPATH;
               PATHSTART_JOIN; PATHFINISH_JOIN; PATHSTART_LINEPATH;
               PATHFINISH_LINEPATH] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Functions of weight 2 for the modular group. If h(-1/z) = z^2 h(z),       *)
(* the integral of h over the arc of the unit circle from the angle t to     *)
(* the angle pi - t vanishes, since z |-> -1/z reverses the arc and leaves   *)
(* h dz invariant. With h(z + 1) = h(z) the integrals over the vertical      *)
(* sides cancel, and Green's theorem says that 2 i times the integral of     *)
(* dbar h over the cut domain is minus the constant term of h at the         *)
(* height Y.                                                                 *)
(* ------------------------------------------------------------------------- *)

let PATH_INTEGRAL_UNIT_ARC_INVERSION = prove
 (`!h t. &0 < t /\ t <= pi / &2 /\
         h continuous_on upper_halfplane /\
         (!z. z IN upper_halfplane ==> h(--inv z) = z pow 2 * h z)
         ==> path_integral (partcirclepath(Cx(&0),&1,t,pi - t)) h = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN interval[vec 0:real^1,vec 1]
        ==> linepath(Cx t,Cx(pi - t)) x =
            Cx((&1 - drop x) * t + drop x * (pi - t)) /\
            linepath(Cx(pi - t),Cx t) x =
            Cx(pi - ((&1 - drop x) * t + drop x * (pi - t))) /\
            &0 < (&1 - drop x) * t + drop x * (pi - t) /\
            (&1 - drop x) * t + drop x * (pi - t) < pi`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN
    STRIP_TAC THEN
    REWRITE_TAC[linepath; COMPLEX_CMUL; GSYM CX_MUL; GSYM CX_ADD; CX_INJ] THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= drop x * (pi - &2 * t) /\
                  drop x * (pi - &2 * t) <= &1 * (pi - &2 * t)`
    MP_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_RMUL];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `path_image(partcirclepath(Cx(&0),&1,t,pi - t)) SUBSET upper_halfplane`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `t <= pi - t` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[PATH_IMAGE_PARTCIRCLEPATH; REAL_POS] THEN
    ASM_SMT_TAC[IN_UPPER_HALFPLANE; COMPLEX_ADD_LID;
      COMPLEX_MUL_LID; IM_CEXP; RE_MUL_II; IM_MUL_II; IM_CX; RE_CX; REAL_EXP_0;
      SIN_POS_PI];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`h:complex->complex`; `partcirclepath(Cx(&0),&1,t,pi - t)`]
   PATH_INTEGRAL_REVERSEPATH) THEN
  REWRITE_TAC[VALID_PATH_PARTCIRCLEPATH] THEN ANTS_TAC THENL
   [MATCH_MP_TAC PATH_INTEGRABLE_CONTINUOUS_PARTCIRCLEPATH THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `reversepath(partcirclepath(Cx(&0),&1,t,pi - t)) =
    partcirclepath(Cx(&0),&1,pi - t,t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[partcirclepath; GSYM(ISPECL [`Cx t`;
      `Cx(pi - t)`] REVERSEPATH_LINEPATH); reversepath];
    ALL_TAC] THEN
  MATCH_MP_TAC(COMPLEX_RING `a = b ==> a = --b ==> b = Cx(&0)`) THEN
  REWRITE_TAC[PATH_INTEGRAL_INTEGRAL; VECTOR_DERIVATIVE_PARTCIRCLEPATH] THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^1`) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `a = (&1 - drop x) * t + drop x * (pi - t)` THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[partcirclepath; COMPLEX_ADD_LID; COMPLEX_MUL_LID] THEN
  REWRITE_TAC[CX_SUB; COMPLEX_SUB_LDISTRIB; CEXP_SUB; CEXP_II_PI] THEN
  ABBREV_TAC `e = cexp(ii * Cx a)` THEN
  SUBGOAL_THEN `~(e = Cx(&0)) /\ e IN upper_halfplane` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_UPPER_HALFPLANE; IM_CEXP; RE_MUL_II; IM_MUL_II;
     IM_CX; RE_CX; REAL_EXP_0; SIN_POS_PI];
    ALL_TAC] THEN
  SUBGOAL_THEN `--Cx(&1) / e = --inv e` SUBST1_TAC THENL
   [UNDISCH_TAC `~(e = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  UNDISCH_TAC `~(e = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD);;

let COMPLEX_GREEN_MODULAR_CUT_DOMAIN_INVARIANT = prove
 (`!h Y.
        continuously_differentiable 1 upper_halfplane h /\
        (!z. z IN upper_halfplane ==> h(z + Cx(&1)) = h z) /\
        (!z. z IN upper_halfplane ==> h(--inv z) = z pow 2 * h z) /\
        &1 <= Y
        ==> wirtinger_dbar h integrable_on
            {z | z IN modular_fundamental_domain /\ Im z <= Y} /\
            Cx(&2) * ii *
            integral {z | z IN modular_fundamental_domain /\ Im z <= Y}
                     (wirtinger_dbar h) =
            --horocycle_coefficient h (&0) Y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL COMPLEX_GREEN_MODULAR_CUT_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  STRIP_ASSUME_TAC SQRT_3_DIV_2 THEN
  SUBGOAL_THEN `(h:complex->complex) continuous_on upper_halfplane`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:complex->complex`; `pi / &3`]
    PATH_INTEGRAL_UNIT_ARC_INVERSION) THEN
  ASM_REWRITE_TAC[REAL_ARITH `pi - pi / &3 = &2 * pi / &3`] THEN
  ANTS_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `(\t. (h:complex->complex)(Cx(&1 / &2) + ii * Cx(drop t)))
    integrable_on interval[lift(sqrt(&3) / &2),lift Y]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_VERTICAL_LINE THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `J = integral
         (interval[lift(sqrt(&3) / &2),lift Y])
         (\t. (h:complex->complex)(Cx(&1 / &2) + ii * Cx(drop t)))` THEN
  SUBGOAL_THEN
   `(h has_path_integral ii * J)
    (linepath(Cx(&1 / &2) + ii * Cx(sqrt(&3) / &2),
              Cx(&1 / &2) + ii * Cx Y)) /\
    (h has_path_integral ii * J)
    (linepath(Cx(--(&1 / &2)) + ii * Cx(sqrt(&3) / &2),
              Cx(--(&1 / &2)) + ii * Cx Y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC HAS_PATH_INTEGRAL_VERTICAL_LINEPATH THEN
    (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THENL
     [EXPAND_TAC "J" THEN ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL];
      MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
      EXISTS_TAC `\t. (h:complex->complex)(Cx(&1 / &2) + ii * Cx(drop t))` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `t:real^1` THEN
        REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `Cx(--(&1 / &2)) + ii * Cx(drop t)` o
          check (free_in `Cx(&1)` o concl)) THEN
        REWRITE_TAC[IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II; RE_CX;
                    REAL_ADD_LID] THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
        REWRITE_TAC[COMPLEX_RING `(a + ii * t) + b = (a + b) + ii * t`;
                    GSYM CX_ADD] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV;
        EXPAND_TAC "J" THEN ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL]]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_REVERSE_LINEPATH) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
  MP_TAC(ISPECL
   [`h:complex->complex`; `Cx(&1 / &2) + ii * Cx Y`;
    `Cx(--(&1 / &2)) + ii * Cx Y`] PATH_INTEGRAL_REVERSE_LINEPATH) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[CONTINUOUS_ON_SUBSET; SEGMENT_SUBSET_CONVEX;
     CONVEX_UPPER_HALFPLANE; IN_UPPER_HALFPLANE; IM_ADD; IM_CX; IM_MUL_II;
     RE_CX];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `path_integral
     (linepath(Cx(--(&1 / &2)) + ii * Cx Y,Cx(&1 / &2) + ii * Cx Y)) h =
    horocycle_coefficient (\z. h(z + Cx(--(&1 / &2)))) (&0) Y`
  SUBST1_TAC THENL
   [REWRITE_TAC[PATH_INTEGRAL_INTEGRAL; horocycle_coefficient;
                VECTOR_DERIVATIVE_LINEPATH_AT] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[linepath; COMPLEX_CMUL; int_of_num_th; COMPLEX_MUL_LZERO;
                COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0] THEN
    BINOP_TAC THENL [AP_TERM_TAC; ALL_TAC] THEN
    ASM_SMT_TAC[COMPLEX_EQ; RE_ADD; IM_ADD; RE_SUB; IM_SUB; RE_MUL_CX;
      IM_MUL_CX; RE_CX; IM_CX];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`h:complex->complex`; `--(&1 / &2)`; `&0:int`; `Y:real`]
   HOROCYCLE_COEFFICIENT_TRANSLATION) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[int_of_num_th; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
              CEXP_0] THEN
  CONV_TAC COMPLEX_RING);;
