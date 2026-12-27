(* ========================================================================= *)
(* The hyperbolic area element dx dy / y^2 on the upper half-plane: its      *)
(* invariance under integer matrices of nonzero determinant, and the area    *)
(* pi / 3 of the standard fundamental domain of the modular group.           *)
(*                                                                           *)
(* The integrals are those of Multivariate/integration.ml over subsets of    *)
(* complex = real^2. Below, D is modular_fundamental_domain, and g z is      *)
(* fractional_linear g z.                                                    *)
(*                                                                           *)
(* Main results:                                                             *)
(*   HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE_GEN: the area element     *)
(*     dx dy / y^2 is invariant under every integer matrix g of nonzero      *)
(*     determinant. For a measurable subset s of the upper half-plane and a  *)
(*     vector-valued function h,                                             *)
(*     h(g z) / Im(z)^2 is absolutely integrable over s iff h(w) / Im(w)^2   *)
(*     is so over the image g(s), and the integrals are equal. This is the   *)
(*     change of variables formula: the real Jacobian of z |-> g z is        *)
(*     |det g / (c z + d)^2|^2, by DET_MATRIX_COMPLEX_MUL.                   *)
(*   MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA: 1 / y^2 is integrable over D    *)
(*     (ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP: over every strip           *)
(*     a <= Re z <= b, c <= Im z with c > 0).                                *)
(*   MODULAR_FUNDAMENTAL_DOMAIN_AREA: the hyperbolic area of D, the integral *)
(*     of dx dy / y^2, is pi / 3                                             *)
(*     (MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA: the change of variables       *)
(*     w |-> Re w + i / Im w turns dx dy / y^2 into the Lebesgue measure     *)
(*     and D into the region |Re w| <= 1/2, 0 < Im w,                        *)
(*     (Im w)^2 (1 - (Re w)^2) <= 1, whose closure is compact of measure     *)
(*     pi / 3).                                                              *)
(*                                                                           *)
(* The general facts used here are in Modular/modular_action.ml: the maps    *)
(* z |-> g z are injective and complex differentiable on the upper           *)
(* half-plane (FRACTIONAL_LINEAR_INJECTIVE,                                  *)
(* HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR), and D is measurable            *)
(* (LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 14 of the 56 theorems of this file are kept.  *)

needs "Modular/modular_forms.ml";;
needs "Modular/modular_action.ml";;

prioritize_num();;
prioritize_real();;
prioritize_complex();;

(* ------------------------------------------------------------------------- *)
(* The hyperbolic area element dx dy / y^2 is invariant: the real Jacobian   *)
(* of z |-> g z is |det g / (c z + d)^2|^2, and Im(g z)^2 is                 *)
(* (det g)^2 Im(z)^2 / |c z + d|^4.                                          *)
(* ------------------------------------------------------------------------- *)

let HAS_ABSOLUTE_INTEGRAL_FRACTIONAL_LINEAR_IMAGE_GEN = prove
 (`!g (h:complex->real^N) s b.
        ~(ring_matrix_det integer_ring g = &0) /\
        lebesgue_measurable s /\ s SUBSET upper_halfplane
        ==> ((\z. inv(Im z pow 2) % h(fractional_linear g z))
             absolutely_integrable_on s /\
             integral s (\z. inv(Im z pow 2) % h(fractional_linear g z)) =
             b <=>
             (\w. inv(Im w pow 2) % h w)
             absolutely_integrable_on IMAGE (fractional_linear g) s /\
             integral (IMAGE (fractional_linear g) s)
                      (\w. inv(Im w pow 2) % h w) = b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\w. inv(Im w pow 2) % (h:complex->real^N) w`;
    `fractional_linear g`;
    `\z w. Cx(real_of_int(ring_matrix_det integer_ring (g:int^2^2))) /
           automorphy_factor g z pow 2 * w`;
    `s:complex->bool`; `b:real^N`]
    HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_DERIVATIVE_AT_WITHIN; has_complex_derivative;
      HAS_COMPLEX_DERIVATIVE_FRACTIONAL_LINEAR; AUTOMORPHY_FACTOR_NONZERO;
      IN_UPPER_HALFPLANE; FRACTIONAL_LINEAR_INJECTIVE];
    ALL_TAC] THEN
  REWRITE_TAC[DET_MATRIX_COMPLEX_MUL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `!z. z IN s
        ==> abs(norm(Cx(real_of_int(ring_matrix_det integer_ring
                                      (g:int^2^2))) /
                     automorphy_factor g z pow 2) pow 2) %
            inv(Im(fractional_linear g z) pow 2) %
            (h:complex->real^N)(fractional_linear g z) =
            inv(Im z pow 2) % h(fractional_linear g z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < Im z` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM IN_UPPER_HALFPLANE] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `~(real_of_int(ring_matrix_det integer_ring (g:int^2^2)) = &0)`
    ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_OF_INT_CLAUSES]; ALL_TAC] THEN
    SUBGOAL_THEN `~(norm(automorphy_factor g z) = &0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[COMPLEX_NORM_ZERO; AUTOMORPHY_FACTOR_NONZERO];
      ALL_TAC] THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[IM_FRACTIONAL_LINEAR; COMPLEX_NORM_DIV; COMPLEX_NORM_POW;
                COMPLEX_NORM_CX; REAL_ABS_POW; REAL_POW_DIV;
                  REAL_POW2_ABS] THEN
    UNDISCH_TAC `~(norm(automorphy_factor g z) = &0)` THEN
    UNDISCH_TAC
     `~(real_of_int(ring_matrix_det integer_ring (g:int^2^2)) = &0)` THEN
    UNDISCH_TAC `&0 < Im z` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_EQ; INTEGRAL_EQ]);;

let ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP_LEMMA1 = prove
 (`!w. &0 < Im w
       ==> ((\w. Cx(Re w) + ii * inv(Cx(Im w))) has_derivative
            (\h. Cx(Re h) + (ii * --inv(Cx(Im w) pow 2)) * Cx(Im h)))
           (at w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THENL
   [ASM_SMT_TAC[o_DEF; HAS_DERIVATIVE_LINEAR; LINEAR_CX_RE];
    SUBGOAL_THEN
     `(\w. ii * inv(Cx(Im w))) = (\z. ii * inv z) o (Cx o Im) /\
      (\h. (ii * --inv(Cx(Im w) pow 2)) * Cx(Im h)) =
      (\z. (ii * --inv(Cx(Im w) pow 2)) * z) o (Cx o Im)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_CX_IM];
      REWRITE_TAC[GSYM has_complex_derivative; o_THM] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
      ASM_SMT_TAC[HAS_COMPLEX_DERIVATIVE_INV_BASIC; CX_INJ]]]);;

let ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP_LEMMA2 = prove
 (`!t. det(matrix(\h. Cx(Re h) + (ii * --inv(Cx t pow 2)) * Cx(Im h))) =
       --inv(t pow 2)`,
  GEN_TAC THEN
  SIMP_TAC[matrix; DET_2; LAMBDA_BETA; DIMINDEX_2; ARITH;
           COMPLEX_BASIS] THEN
  REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF] THEN
  REWRITE_TAC[RE_CX; IM_CX; RE_II; IM_II; COMPLEX_MUL_RZERO;
              COMPLEX_MUL_RID; COMPLEX_ADD_RID; COMPLEX_ADD_LID] THEN
  ASM_SMT_TAC[CX_POW; CX_INV; CX_NEG; IM_MUL_II; RE_CX]);;

(* ------------------------------------------------------------------------- *)
(* The fundamental domain has finite hyperbolic area: 1 / y^2 is integrable  *)
(* over every strip a <= Re z <= b, c <= Im z with c > 0, by the             *)
(* substitution z = x + i / t from a bounded box. The substitution maps a    *)
(* measurable set r of the upper half-plane onto a set over which the        *)
(* integral of 1 / y^2 is the measure of r.                                  *)
(* ------------------------------------------------------------------------- *)

let ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_IMAGE = prove
 (`!r. measurable r /\ (!w. w IN r ==> &0 < Im w)
       ==> (\z. lift(inv(Im z pow 2))) absolutely_integrable_on
           IMAGE (\w. Cx(Re w) + ii * inv(Cx(Im w))) r /\
           integral (IMAGE (\w. Cx(Re w) + ii * inv(Cx(Im w))) r)
                    (\z. lift(inv(Im z pow 2))) = lift(measure r)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\z:complex. lift(inv(Im z pow 2))`;
    `\w. Cx(Re w) + ii * inv(Cx(Im w))`;
    `\w h. Cx(Re h) + (ii * --inv(Cx(Im w) pow 2)) * Cx(Im h)`;
    `r:complex->bool`; `lift(measure(r:complex->bool))`]
   HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[MEASURABLE_IMP_LEBESGUE_MEASURABLE; HAS_DERIVATIVE_AT_WITHIN;
     ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP_LEMMA1; CX_INV; RE_ADD; IM_ADD;
     RE_CX; IM_CX; IM_MUL_II; REAL_INV_INV; COMPLEX_EQ];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP_LEMMA2] THEN
  SUBGOAL_THEN
   `!x. x IN r
        ==> abs(--inv(Im x pow 2)) %
            lift(inv(Im(Cx(Re x) + ii * inv(Cx(Im x))) pow 2)) = lift(&1)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM CX_INV; IM_ADD; IM_CX; IM_MUL_II; RE_CX; REAL_ADD_LID;
      REAL_POW_INV; REAL_INV_INV; REAL_ABS_NEG; REAL_ABS_INV; REAL_ABS_POW;
      REAL_POW2_ABS; GSYM LIFT_CMUL] THEN
    ASM_SMT_TAC[REAL_MUL_LINV; REAL_POW_EQ_0];
    ASM_SIMP_TAC[MEASURE_INTEGRAL; LIFT_DROP; GSYM LIFT_NUM] THEN
    ASM_SMT_TAC[ABSOLUTELY_INTEGRABLE_EQ; ABSOLUTELY_INTEGRABLE_ON_CONST;
      INTEGRAL_EQ]]);;

let ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP = prove
 (`!a b c. &0 < c
           ==> (\z. lift(inv(Im z pow 2))) absolutely_integrable_on
               {z | a <= Re z /\ Re z <= b /\ c <= Im z}`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `r = {w | a <= Re w /\ Re w <= b /\ &0 < Im w /\ Im w <= inv c}` THEN
  SUBGOAL_THEN `lebesgue_measurable(r:complex->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `r = {w | Re w >= a} INTER {w | Re w <= b} INTER
          {w | Im w > &0} INTER {w | Im w <= inv c}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[LEBESGUE_MEASURABLE_INTER; LEBESGUE_MEASURABLE_CLOSED;
        CLOSED_HALFSPACE_RE_GE; CLOSED_HALFSPACE_RE_LE;
        LEBESGUE_MEASURABLE_OPEN; OPEN_HALFSPACE_IM_GT;
        CLOSED_HALFSPACE_IM_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `measurable(r:complex->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_LEBESGUE_MEASURABLE_SUBSET THEN
    EXISTS_TAC `cball(vec 0:complex,abs a + abs b + inv c)` THEN
    ASM_REWRITE_TAC[MEASURABLE_CBALL] THEN
    EXPAND_TAC "r" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    ASM_SMT_TAC[COMPLEX_NORM_LE_RE_IM];
    ALL_TAC] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
  EXISTS_TAC `IMAGE (\w. Cx(Re w) + ii * inv(Cx(Im w))) r` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC_ALL ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "r" THEN SIMP_TAC[IN_ELIM_THM];
      SIMP_TAC[]];
    REWRITE_TAC[SUBSET; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN STRIP_TAC THEN
    EXISTS_TAC `Cx(Re z) + ii * Cx(inv(Im z))` THEN
    EXPAND_TAC "r" THEN REWRITE_TAC[IN_ELIM_THM; RE_ADD; IM_ADD; RE_CX;
      IM_CX; RE_MUL_II; IM_MUL_II; REAL_NEG_0; REAL_ADD_RID;
      REAL_ADD_LID] THEN
    ASM_SMT_TAC[CX_INV; REAL_INV_INV; COMPLEX_EXPAND; REAL_LT_INV_EQ;
      REAL_LE_INV2];
    SUBGOAL_THEN
     `{z | a <= Re z /\ Re z <= b /\ c <= Im z} =
      {z | Re z >= a} INTER {z | Re z <= b} INTER {z | Im z >= c}`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[];
      ASM_SMT_TAC[LEBESGUE_MEASURABLE_CLOSED; CLOSED_INTER;
        CLOSED_HALFSPACE_RE_GE; CLOSED_HALFSPACE_RE_LE;
        CLOSED_HALFSPACE_IM_GE]]]);;

let MODULAR_FUNDAMENTAL_DOMAIN_FINITE_AREA = prove
 (`(\z. lift(inv(Im z pow 2))) absolutely_integrable_on
   modular_fundamental_domain`,
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
  EXISTS_TAC
   `{z | --(&1 / &2) <= Re z /\ Re z <= &1 / &2 /\ &1 / &2 <= Im z}` THEN
  REWRITE_TAC[LEBESGUE_MEASURABLE_MODULAR_FUNDAMENTAL_DOMAIN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_STRIP THEN
    CONV_TAC REAL_RAT_REDUCE_CONV;
    ASM_SMT_TAC[MODULAR_FUNDAMENTAL_DOMAIN_IM_HALF;
      IN_MODULAR_FUNDAMENTAL_DOMAIN]]);;

(* ------------------------------------------------------------------------- *)
(* The hyperbolic area.                                                      *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA1 = prove
 (`((\t. if abs t <= &1 / &2 then inv(sqrt(&1 - t pow 2)) else &0)
    has_real_integral pi / &3) (:real)`,
  SUBGOAL_THEN
   `!t. abs t <= &1 / &2 <=> t IN real_interval[--(&1 / &2),&1 / &2]`
   (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
  MP_TAC(ISPECL
   [`asn`; `\x. inv(sqrt(&1 - x pow 2))`; `--(&1 / &2)`; `&1 / &2`]
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ASM_SMT_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; HAS_REAL_DERIVATIVE_ASN];
    ALL_TAC] THEN
  ASM_SMT_TAC[SIN_PI6; ASN_SIN; PI_POS; ASN_NEG]);;

let MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA2 = prove
 (`!u c. &0 <= u /\ &0 < c
         ==> (u pow 2 * c <= &1 <=> u <= inv(sqrt c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c = sqrt c pow 2`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV) [th])
  THENL [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN
  SUBGOAL_THEN `&0 <= u * sqrt c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; SQRT_POS_LT]; ALL_TAC] THEN
  MP_TAC(SPECL [`u * sqrt c`; `&1`] REAL_LE_SQUARE_ABS) THEN
  REWRITE_TAC[REAL_POW_ONE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`u:real`; `&1`; `sqrt c`] REAL_LE_RDIV_EQ) THEN
  ASM_SIMP_TAC[real_div; REAL_MUL_LID; SQRT_POS_LT] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REAL_ARITH_TAC);;

let MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA3 = prove
 (`!t. abs t <= &1 / &2 ==> &0 < &1 - t pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t:real`; `&1 / &2`] REAL_LE_SQUARE_ABS) THEN
  ASM_SMT_TAC[]);;

let MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA4 = prove
 (`!t. measure(slice 1 t
                {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
                     Im w pow 2 * (&1 - Re w pow 2) <= &1}
               :real^1->bool) =
       if abs t <= &1 / &2 then inv(sqrt(&1 - t pow 2)) else &0`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `slice 1 t {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
                   Im w pow 2 * (&1 - Re w pow 2) <= &1}
    :real^1->bool =
    if abs t <= &1 / &2
    then interval[vec 0,lift(inv(sqrt(&1 - t pow 2)))] else {}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `y:real^1` THEN
    SIMP_TAC[IN_SLICE; DIMINDEX_1; DIMINDEX_2; ARITH; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `Re(pushin 1 t (y:real^1)) = t /\
      Im(pushin 1 t (y:real^1)) = drop y`
     (fun th -> REWRITE_TAC[th])
    THENL
     [SIMP_TAC[RE_DEF; IM_DEF; pushin; LAMBDA_BETA; DIMINDEX_2; ARITH;
               drop];
      ALL_TAC] THEN
    ASM_SMT_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP;
      MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA2;
      MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA3];
    ALL_TAC] THEN
  ASM_SMT_TAC[MEASURE_EMPTY; MEASURE_INTERVAL_1; DROP_VEC; LIFT_DROP;
    REAL_LE_INV_EQ; SQRT_POS_LE;
      MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA3]);;

let MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA5 = prove
 (`compact {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
                Im w pow 2 * (&1 - Re w pow 2) <= &1}`,
  REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
   [MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(Cx(&0),&3)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL; dist;
                COMPLEX_SUB_LZERO; NORM_NEG] THEN
    X_GEN_TAC `w:complex` THEN STRIP_TAC THEN
    MP_TAC(SPEC `w:complex` COMPLEX_NORM_LE_RE_IM) THEN
    MP_TAC(SPECL [`Re w`; `&1 / &2`] REAL_LE_SQUARE_ABS) THEN
    MP_TAC(SPECL [`&2`; `Im w`] REAL_LE_SQUARE_ABS) THEN
    MP_TAC(SPECL [`Im w pow 2`; `&1 / &4 - Re w pow 2`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `{w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
         Im w pow 2 * (&1 - Re w pow 2) <= &1} =
    {w | Re w >= --(&1 / &2)} INTER {w | Re w <= &1 / &2} INTER
    {w | Im w >= &0} INTER
    {w | lift(Im w pow 2 * (&1 - Re w pow 2)) IN {y | y$1 <= &1}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop;
                LIFT_DROP] THEN
    GEN_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[CLOSED_HALFSPACE_RE_GE; CLOSED_HALFSPACE_RE_LE;
              CLOSED_HALFSPACE_IM_GE] THEN
  MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
  REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE] THEN
  X_GEN_TAC `w:complex` THEN
  SUBGOAL_THEN
   `(\w. lift(Im w pow 2 * (&1 - Re w pow 2))) =
    lift o (\w. Im w pow 2 * (&1 - Re w pow 2))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM REAL_CONTINUOUS_CONTINUOUS1; REAL_CONTINUOUS_MUL;
    REAL_CONTINUOUS_POW; REAL_CONTINUOUS_SUB; REAL_CONTINUOUS_CONST;
    REAL_CONTINUOUS_COMPLEX_COMPONENTS_AT]);;

(* ------------------------------------------------------------------------- *)
(* The area of the fundamental domain is pi / 3. The change of variables     *)
(* w |-> Re w + i / Im w (ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_IMAGE) turns    *)
(* dx dy / y^2 into the Lebesgue measure and maps the region                 *)
(*   |Re w| <= 1/2,  0 < Im w,  (Im w)^2 (1 - (Re w)^2) <= 1                 *)
(* onto the fundamental domain. The measure of the region (of its closure,   *)
(* in the lemma) is the integral of 1 / sqrt(1 - t^2) over [-1/2,1/2] by     *)
(* FUBINI_SIMPLE_COMPACT, that is, asn(1/2) - asn(-1/2) = pi / 3.            *)
(* ------------------------------------------------------------------------- *)

let MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA = prove
 (`compact {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
                Im w pow 2 * (&1 - Re w pow 2) <= &1} /\
   measure {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
                Im w pow 2 * (&1 - Re w pow 2) <= &1} = pi / &3`,
  REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA5] THEN
  MATCH_MP_TAC(INST_TYPE [`:1`,`:M`; `:2`,`:N`] FUBINI_SIMPLE_COMPACT) THEN
  EXISTS_TAC `1` THEN
  REWRITE_TAC[DIMINDEX_1; DIMINDEX_2; ARITH;
    MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA5;
    MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA4;
              MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA_LEMMA1]);;

let MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA3 = prove
 (`!x t. &0 < t
         ==> (t pow 2 * (&1 - x pow 2) <= &1 <=>
              &1 <= x pow 2 + inv t pow 2)`,
  ASM_SMT_TAC[REAL_LE_RDIV_EQ; REAL_POW_LT; REAL_POW_INV]);;

let MODULAR_FUNDAMENTAL_DOMAIN_AREA = prove
 (`integral modular_fundamental_domain (\z. lift(inv(Im z pow 2))) =
   lift(pi / &3)`,
  ABBREV_TAC
   `rc = {w | abs(Re w) <= &1 / &2 /\ &0 <= Im w /\
              Im w pow 2 * (&1 - Re w pow 2) <= &1}` THEN
  ABBREV_TAC
   `r = {w | abs(Re w) <= &1 / &2 /\ &0 < Im w /\
             Im w pow 2 * (&1 - Re w pow 2) <= &1}` THEN
  SUBGOAL_THEN `compact(rc:complex->bool) /\ measure rc = pi / &3`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rc" THEN REWRITE_TAC[MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lebesgue_measurable(r:complex->bool) /\ r SUBSET rc /\
    rc DIFF r SUBSET {w:complex | w$2 = &0}`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `r = rc INTER {w | Im w > &0}` SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["r"; "rc"] THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN GEN_TAC THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[LEBESGUE_MEASURABLE_INTER; LEBESGUE_MEASURABLE_CLOSED;
       COMPACT_IMP_CLOSED; LEBESGUE_MEASURABLE_OPEN; OPEN_HALFSPACE_IM_GT];
      REWRITE_TAC[INTER_SUBSET];
      REWRITE_TAC[SUBSET; IN_DIFF; IN_INTER; IN_ELIM_THM; GSYM IM_DEF] THEN
      EXPAND_TAC "rc" THEN ASM_SMT_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `measurable(r:complex->bool) /\ measure r = pi / &3`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[MEASURABLE_LEBESGUE_MEASURABLE_SUBSET; MEASURABLE_COMPACT];
      TRANS_TAC EQ_TRANS `measure(rc:complex->bool)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      MATCH_MP_TAC MEASURE_NEGLIGIBLE_SYMDIFF THEN
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
      EXISTS_TAC `{w:complex | w$2 = &0}` THEN
      ASM_SMT_TAC[NEGLIGIBLE_STANDARD_HYPERPLANE]];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL ABSOLUTELY_INTEGRABLE_INV_IM_POW_2_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "r" THEN SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\w. Cx(Re w) + ii * inv(Cx(Im w))) r = modular_fundamental_domain`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_MODULAR_FUNDAMENTAL_DOMAIN] THEN
    X_GEN_TAC `z:complex` THEN
    SUBGOAL_THEN
     `&1 <= norm(z:complex) <=> &1 <= Re z pow 2 + Im z pow 2`
    SUBST1_TAC THENL
     [ASM_SMT_TAC[REAL_LE_SQUARE_ABS; REAL_ABS_NORM; COMPLEX_SQNORM];
      ALL_TAC] THEN
    EXPAND_TAC "r" THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
     [ASM_SMT_TAC[CX_INV; RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
       REAL_LT_INV_EQ;
       MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA3];
      STRIP_TAC THEN EXISTS_TAC `Cx(Re z) + ii * Cx(inv(Im z))` THEN
      ASM_SIMP_TAC[RE_ADD; IM_ADD; RE_CX; IM_CX; RE_MUL_II; IM_MUL_II;
        REAL_NEG_0; REAL_ADD_RID; REAL_ADD_LID; GSYM CX_INV; REAL_INV_INV;
        GSYM COMPLEX_EXPAND; REAL_LT_INV_EQ;
        MODULAR_FUNDAMENTAL_DOMAIN_AREA_LEMMA3]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[]);;
