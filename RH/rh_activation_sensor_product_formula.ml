(* ========================================================================= *)
(* The sensor product formula, completing the sensor laws. Damping a sensor  *)
(* (lowering all intercepts, then the head branch and the non-row side taps  *)
(* further) is paid by half-line fees beyond a valid cut; the barred limits  *)
(* exist (prices are trapped in a compact interval), are monotone and convex *)
(* in a common lowering; every sensor family has an archimedean account; for *)
(* the last law the product formula is applied to all sensors with intercept *)
(* penalties (RH_ACTIVATION_ARCH_PF_SENSOR), the non-uniform penalties are   *)
(* restored with the mask and dummy estimates, t goes to infinity and the    *)
(* old shifts are restored with their charge bound.                          *)
(*                                                                           *)
(*   RH_ACTIVATION_SENSORS_LAW       the five sensor laws                    *)
(*   RH_ACTIVATION_SENSORS_BAR_APPEND_MONO, _BAR_APPEND_LE                   *)
(*                                   consequences of the monotonicity law    *)
(*                                                                           *)
(* Encoding (RH/rh_activation_sensor_law.ml and                              *)
(* RH/rh_activation_arch_sensor.ml). RH_ACTIVATION_SENSORS_LAW is the        *)
(* conjunction of the five sensor laws (encoding: the head comment of        *)
(* RH/rh_activation_sensor_law.ml), for all types R, A, K. The two           *)
(* consequences stand behind it, without a hypothesis for the laws. The      *)
(* half-line fee p beyond d at x is the term if d < x then p else &0,        *)
(* written out. The other theorems of the file are auxiliary lemmas with the *)
(* prefix RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_ (_BUDGET, _LOWER_LE_DAMP,    *)
(* _EXISTS_DAMP, _PRICE_FEE, _PRICE_MONO, _PRICE_EMPTY, _TENDSTO, _CONVEX,   *)
(* _CHARGED, _ROW_NEAR, _DUMMY_LOSS, _RESTORE, _PF_PRICE, _PF_BAR,           *)
(* _BAR_LOWER, with helpers for Bose integrals); outside this file they are  *)
(* used only in the general versions RH/erh_activation_*.ml.                 *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)
(* Pruned for this repository: 42 of the 44 theorems of this file are kept.  *)

type_invention_error := false;;
needs "RH/rh_activation_sensor_law.ml";;
needs "RH/rh_pressure_mask_law.ml";;
needs "RH/rh_pressure_bose_basic.ml";;
needs "RH/rh_pressure_mask_integrable.ml";;
needs "RH/rh_primes_digit_width.ml";;
needs "RH/rh_activation_mask_price_api.ml";;
needs "RH/rh_activation_mask_price_convex.ml";;
needs "RH/rh_activation_sensor_read.ml";;
needs "RH/rh_activation_arch_sensor.ml";;
needs "Tensor/rh_price_limit.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary lemmas: Bose integrals, half-line fees, damping, prices, barred *)
(* limits and the product formula before and after limits.                   *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_INTEGRAL_LE_POS = prove
 (`!t (f:real^2->real) g.
        rh_bose_integrable t g /\ (!p. &0 <= f p) /\ (!p. f p <= g p)
        ==> rh_bose_integral t f <= rh_bose_integral t g`,
  ASM_SMT_TAC[RH_BOSE_INSERTION_EXT_INTEGRAL_MONO; rh_bose_integral;
    RH_BOSE_ENVELOPE_INTEGRAL_NONNEG]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_INTEGRAL_ZERO = prove
 (`!t. rh_bose_integral t (\P:real^2. &0) = &0`,
  MATCH_ACCEPT_TAC RH_BOSE_ENVELOPE_INTEGRAL_ZERO);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TAIL_LE = prove
 (`!t d. &0 < t /\ &0 < d ==> rh_bose_measure_tail t d <= &1 / d`,
  ASM_SMT_TAC[rh_bose_measure_tail; REAL_EXP_LE_X; REAL_DIV_RMUL; REAL_LE_RMUL; real_div;
    REAL_MUL_LID; REAL_INV_MUL; REAL_LE_INV2]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BUDGET = prove
 (`!t p d (u:real^2).
        &0 < t /\ &0 <= p /\ &0 < d /\ norm u = &1
        ==> rh_bose_integrable t (\P. if d < u dot P then p else &0) /\
            rh_bose_integral t (\P. if d < u dot P then p else &0) <= p / d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t:real`; `u:real^2`; `d:real`] RH_BOSE_MEASURE_MASS) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(\P:real^2. if d < u dot P then p else &0) =
                (\P. p * (if d < u dot P then &1 else &0))` SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_BOSE_INSERTION_EXT_INTEGRABLE_CMUL] THEN
  ASM_CASES_TAC `p = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_INTEGRAL_ZERO; real_div;
      REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_MASK_PRICE_CONVEX_INTEGRAL_CMUL] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `p / d = p * (&1 / d)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TAIL_LE]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BUDGET_AXIS = prove
 (`!t p d.
        &0 < t /\ &0 <= p /\ &0 < d
        ==> rh_bose_integrable t (\P:real^2. if d < P$1 then p else &0) /\
            rh_bose_integral t (\P:real^2. if d < P$1 then p else &0) <= p / d /\
            rh_bose_integrable t (\P:real^2. if d < --(P$1) then p else &0) /\
            rh_bose_integral t (\P:real^2. if d < --(P$1) then p else &0) <= p / d`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`t:real`; `p:real`; `d:real`; `basis 1:real^2`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BUDGET) THEN
  MP_TAC(ISPECL [`t:real`; `p:real`; `d:real`; `--(basis 1):real^2`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BUDGET) THEN
  ASM_SIMP_TAC[NORM_NEG; NORM_BASIS; DIMINDEX_2; ARITH; DOT_LNEG; DOT_BASIS]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DAMP_APPLY = prove
 (`!t r p q.
        rh_activation_tent_i (rh_activation_tent_damp t r p q) =
        rh_activation_tent_i t /\
        rh_activation_tent_j (rh_activation_tent_damp t r p q) =
        rh_activation_tent_j t /\
        rh_activation_tent_head (rh_activation_tent_damp t r p q) =
        (\i. rh_activation_line_lower (rh_activation_tent_head t i)
               (max r (&0) + max p (&0))) /\
        rh_activation_tent_row (rh_activation_tent_damp t r p q) =
        rh_activation_line_lower (rh_activation_tent_row t) (max r (&0)) /\
        rh_activation_tent_side (rh_activation_tent_damp t r p q) =
        (\j. rh_activation_line_lower (rh_activation_tent_side t j)
               (max r (&0) + max q (&0)))`,
  REWRITE_TAC[rh_activation_tent_damp; rh_activation_tent_i; rh_activation_tent_j;
              rh_activation_tent_head; rh_activation_tent_row;
              rh_activation_tent_side]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_ROW_DAMP = prove
 (`!t r p q x.
        rh_activation_line_eval
          (rh_activation_tent_row (rh_activation_tent_damp t r p q)) x =
        rh_activation_line_eval (rh_activation_tent_row t) x - max r (&0)`,
  REWRITE_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DAMP_APPLY;
              RH_ACTIVATION_LINE_LOWER_APPLY]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_F_DAMP = prove
 (`!t r p q x.
        rh_activation_tent t /\ &0 <= p
        ==> rh_activation_tent_f (rh_activation_tent_damp t r p q) x =
            rh_activation_tent_f t x - (max r (&0) + p)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[rh_activation_tent_f; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DAMP_APPLY;
              RH_ACTIVATION_LINE_LOWER_APPLY] THEN
  ASM_SMT_TAC[RH_ACTIVATION_SUP_IMAGE_SUB; rh_activation_tent]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_G_DAMP = prove
 (`!t r p q x.
        rh_activation_tent t /\ &0 <= q
        ==> rh_activation_tent_g t x <=
            rh_activation_tent_g (rh_activation_tent_damp t r p q) x +
            (max r (&0) + q)`,
  ASM_SMT_TAC[RH_ACTIVATION_TENT_DAMP; RH_ACTIVATION_TENT_G_LE; RH_ACTIVATION_TENT_ROW_LE;
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DAMP_APPLY; RH_ACTIVATION_LINE_LOWER_APPLY]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_LE_DAMP = prove
 (`!t r p q d x.
        rh_activation_tent t /\ rh_activation_tent_valid_cut t d /\
        &0 <= q /\ q <= p
        ==> rh_activation_tent_w (rh_activation_tent_lower t r) x <=
            max (rh_activation_tent_w (rh_activation_tent_damp t r p q) x) (&0) +
            (if d < x then p else &0)`,
  ASM_SMT_TAC[RH_ACTIVATION_TENT_W_LOWER; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_F_DAMP;
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_G_DAMP; rh_activation_tent_w;
    RH_ACTIVATION_TENT_VALID_CUT_NONPOS]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DUMMY_FORMULA = prove
 (`!t (P:real^2).
        rh_activation_tent t
        ==> rh_pl_fun (rh_mask_dummy_profile (rh_activation_tent_mask t)) P =
            max (rh_activation_tent_f t (P$1)) (rh_activation_tent_g t (P$1)) -
            rh_activation_line_eval (rh_activation_tent_row t) (P$1)`,
  REWRITE_TAC[rh_mask_dummy_profile; RH_PL_ADD_APPLY; RH_PL_SUB_APPLY] THEN
  SIMP_TAC[RH_PL_SUM_APPLY; rh_activation_tent_mask; rh_mask_y; FINITE_SING;
           SUM_SING] THEN
  ASM_SMT_TAC[rh_activation_tent_mask; RH_ACTIVATION_TENT_MASK_HEAD_PROFILE;
    RH_ACTIVATION_TENT_MASK_PROFILE; RH_ACTIVATION_TENT_MASK_SIDE_PROFILE; RH_PL_SUB_APPLY;
    RH_PAIR_PL_APPLY; rh_mask_row; RH_ACTIVATION_LINE_PAIR_APPLY; rh_activation_tent_w]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_ROW_NEAR = prove
 (`!t d. rh_activation_tent t /\ &0 < d
         ==> ?eta_r. &0 < eta_r /\ eta_r <= d /\
                   !x. abs x <= eta_r
                       ==> rh_activation_tent_g t x <=
                           rh_activation_line_eval (rh_activation_tent_row t) x`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `e = \j. (SND(rh_activation_tent_row t) - SND(rh_activation_tent_side t j)) /
            (abs(FST(rh_activation_tent_side t j) - FST(rh_activation_tent_row t)) +
             &1)` THEN
  SUBGOAL_THEN `!j. j IN rh_activation_tent_j t ==> &0 < e j`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; rh_activation_tent];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_activation_tent_j t)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_activation_tent]; ALL_TAC] THEN
  MP_TAC(ISPEC `(d:real) INSERT IMAGE (e:idx->real) (rh_activation_tent_j t)`
    INF_FINITE) THEN
  MP_TAC(ISPECL [`(d:real) INSERT IMAGE (e:idx->real) (rh_activation_tent_j t)`;
                 `&0`] REAL_LT_INF_FINITE) THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; NOT_INSERT_EMPTY; FORALL_IN_INSERT;
               FORALL_IN_IMAGE] THEN
  ABBREV_TAC `eta_r = inf (d INSERT IMAGE e (rh_activation_tent_j t))` THEN
  DISCH_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  EXISTS_TAC `eta_r:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_ACTIVATION_TENT_G_LE; REAL_LE_REFL] THEN
  X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[RH_ACTIVATION_LINE_APPLY] THEN
  ABBREV_TAC `aa = FST(rh_activation_tent_side t j) - FST(rh_activation_tent_row t)` THEN
  ABBREV_TAC `cc = SND(rh_activation_tent_row t) - SND(rh_activation_tent_side t j)` THEN
  SUBGOAL_THEN `aa * x <= abs aa * (e:idx->real) j` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs aa * abs x` THEN ASM_SMT_TAC[REAL_ABS_MUL; REAL_LE_LMUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[REAL_DIV_LMUL]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DUMMY_LOSS = prove
 (`!t r p q d eta_r (P:real^2).
        rh_activation_tent t /\ rh_activation_tent_valid_cut t d /\
        &0 <= q /\ q <= p /\
        (!x. abs x <= eta_r
             ==> rh_activation_tent_g t x <=
                 rh_activation_line_eval (rh_activation_tent_row t) x)
        ==> rh_pl_fun (rh_mask_dummy_profile (rh_activation_tent_mask t)) P -
            rh_pl_fun (rh_mask_dummy_profile
                         (rh_activation_tent_mask (rh_activation_tent_damp t r p q))) P
            <= (if d < P$1 then p else &0) +
               ((if eta_r < P$1 then q else &0) + (if eta_r < --(P$1) then q else &0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `rh_activation_tent (rh_activation_tent_damp t r p q)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RH_ACTIVATION_TENT_DAMP]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DUMMY_FORMULA;
               RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_ROW_DAMP] THEN
  ABBREV_TAC `x = (P:real^2)$1` THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_F_DAMP) THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_G_DAMP) THEN
  MP_TAC(ISPECL [`rh_activation_tent_damp t r p q`; `x:real`]
      RH_ACTIVATION_TENT_ROW_LE) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_ROW_DAMP;
               REAL_ARITH `&0 <= q /\ q <= p ==> &0 <= p`] THEN
  REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `d < x` THEN ASM_REWRITE_TAC[] THENL
   [REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_activation_tent_f t x <= rh_activation_tent_g t x` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `rh_activation_tent_f t d` THEN
    ASM_SMT_TAC[RH_ACTIVATION_TENT_F_MONO; REAL_LE_TRANS; rh_activation_tent_valid_cut;
      RH_ACTIVATION_TENT_G_ANTI];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_EXISTS_DAMP = prove
 (`!t r p d a.
        rh_activation_tent t /\ rh_activation_tent_valid_cut t d /\
        &0 < p /\ &0 < a
        ==> ?dl. &0 < dl /\ a * dl <= p /\
                 !tt. &0 < tt
                      ==> rh_mask_dummy (rh_activation_tent_mask t) tt <=
                          rh_mask_dummy (rh_activation_tent_mask
                                           (rh_activation_tent_damp t r p (a * dl)))
                            tt + &3 * (p / d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_activation_tent_valid_cut]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_ROW_NEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `eta_r:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `q = eta_r * (p / d)` THEN
  SUBGOAL_THEN `&0 < q /\ q <= p /\ q / eta_r = p / d` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_DIV];
      ASM_SMT_TAC[REAL_LE_RMUL; REAL_LT_DIV; REAL_DIV_LMUL];
      ASM_SIMP_TAC[REAL_FIELD `&0 < eta_r ==> (eta_r * x) / eta_r = x`]];
    ALL_TAC] THEN
  EXISTS_TAC `q / a` THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN
  X_GEN_TAC `tt:real` THEN DISCH_TAC THEN REWRITE_TAC[rh_mask_dummy] THEN
  MP_TAC(ISPECL [`tt:real`; `p:real`; `d:real`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BUDGET_AXIS) THEN
  MP_TAC(ISPECL [`tt:real`; `q:real`; `eta_r:real`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BUDGET_AXIS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN STRIP_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `D1 = rh_pl_fun (rh_mask_dummy_profile (rh_activation_tent_mask t))` THEN
  ABBREV_TAC `D2 = rh_pl_fun (rh_mask_dummy_profile
                     (rh_activation_tent_mask (rh_activation_tent_damp t r p q)))` THEN
  SUBGOAL_THEN `rh_bose_integrable tt D1 /\ rh_bose_integrable tt D2`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_MASK_INTEGRABLE_DUMMY_PROFILE; RH_ACTIVATION_TENT_MASK_VALID;
     RH_ACTIVATION_TENT_DAMP];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `rh_bose_integral tt (\P. D2 P + ((\P:real^2. if d < P$1 then p else &0) P
    + ((\P:real^2. if eta_r < P$1 then q else &0) P + (\P:real^2. if eta_r < --(P$1) then q else &0)
    P)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RH_BOSE_INSERTION_EXT_INTEGRAL_MONO THEN
    ASM_SIMP_TAC[RH_PRESSURE_MEASURE_HINGE_INTEGRABLE_ADD] THEN
    ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DUMMY_LOSS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RH_PRESSURE_MEASURE_HINGE_INTEGRAL_ADD;
               RH_PRESSURE_MEASURE_HINGE_INTEGRABLE_ADD] THEN
  ASM_REAL_ARITH_TAC);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_MASK_BOSE_L = prove
 (`!(r:A ring) V As (M:idx->rh_mask) (x:idx->idx->A).
     rh_bose_l (rh_view_mask_bose r V As M x) = rh_view_carrier V`,
  REWRITE_TAC[rh_view_mask_bose; rh_bose_masks; rh_bose_add_taps; rh_bose_add_rows;
              rh_bose_l; rh_bose_empty; rh_bose_label]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_FEE = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors)
    (T':(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A)))
    (t:real) (p:idx->real) (d:idx->real).
        rh_pricing r a pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T' /\
        (!i. i IN rh_activation_sensors_i S ==> &0 <= p i /\ &0 < d i) /\
        (!i. i IN rh_activation_sensors_i S
             ==> (!x. rh_activation_tent_w (rh_activation_sensors_tent S i) x <=
                      (if d i < x then p i else &0)) \/
                 (?tq. rh_activation_sensors_has T'
                          (rh_activation_sensors_z S i) tq /\
                        !x. rh_activation_tent_w (rh_activation_sensors_tent S i) x
                            <= max (rh_activation_tent_w tq x) (&0) +
                               (if d i < x then p i else &0)))
        ==> rh_activation_sensors_price r a S V pr t <=
            rh_activation_sensors_price r a T' V pr t +
            sum (rh_activation_sensors_i S) (\i. p i / d i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[rh_activation_sensors_price] THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER th) with Failure _ -> ALL_TAC) THEN
  SUBGOAL_THEN
   `!i. i IN rh_activation_sensors_i (S:(idx,R)rh_activation_sensors)
        ==> ?g. rh_bose_read r
                  (rh_view_mask_bose r V (rh_activation_sensors_i T')
                     (rh_activation_sensors_masks T') (rh_activation_sensors_z T'))
                  (rh_signal_c r (rh_view_carrier V) (rh_activation_sensors_z S i)) g /\
                rh_pl_fun (rh_mask_profile (rh_activation_sensors_masks S i)) (vec 0) <
                rh_pl_fun g (vec 0) /\
                (!P:real^2. rh_pl_fun (rh_mask_profile (rh_activation_sensors_masks S i)) P
                            <= rh_pl_fun g P + (if d i < P$1 then p i else &0))`
  MP_TAC THENL
   [X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o C MP (ASSUME `(i:idx) IN rh_activation_sensors_i
      (S:(idx,R)rh_activation_sensors)`) o SPEC `i:idx`) THENL
     [EXISTS_TAC `rh_pl_zero` THEN ASM_SMT_TAC[RH_PL_ZERO_APPLY; rh_activation_sensors_masks;
       RH_ACTIVATION_TENT_MASK_PROFILE; RH_PAIR_PL_ZERO; RH_BOSE_READ_RULES; RH_BOSE_TAPS_CENTER;
         RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_MASK_BOSE_L];
      FIRST_X_ASSUM(X_CHOOSE_THEN `tq:rh_activation_tent` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `rh_pl_sup (rh_mask_profile (rh_activation_tent_mask tq)) rh_pl_zero` THEN
      ASM_SMT_TAC[RH_BOSE_READ_RULES; rh_activation_sensors_masks; rh_activation_sensors_bose;
        RH_ACTIVATION_SENSORS_HAS_READ; RH_PL_SUP_APPLY; RH_PL_ZERO_APPLY;
        RH_ACTIVATION_TENT_MASK_PROFILE; RH_PAIR_PL_ZERO; RH_BOSE_TAPS_CENTER;
          RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_MASK_BOSE_L; rh_activation_sensors_has]];
    ALL_TAC] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `g:idx->pl`) THEN
  MP_TAC(ISPECL [`r:R ring`; `a:A ring`; `pr:(A->real)#(plane_price#(R->A))`;
                 `t:real`; `V:(real^2)view`;
                 `rh_activation_sensors_i (S:(idx,R)rh_activation_sensors)`;
                 `rh_activation_sensors_masks (S:(idx,R)rh_activation_sensors)`;
                 `rh_activation_sensors_z (S:(idx,R)rh_activation_sensors)`;
                 `rh_activation_sensors_i (T':(idx,R)rh_activation_sensors)`;
                 `rh_activation_sensors_masks (T':(idx,R)rh_activation_sensors)`;
                 `rh_activation_sensors_z (T':(idx,R)rh_activation_sensors)`;
                 `g:idx->pl`] RH_PRICING_MASK_PRICE_LE_SUM) THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> x <= y + b ==> x <= y + c`) THEN
  MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`t:real`; `(p:idx->real) i`; `(d:idx->real) i`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BUDGET_AXIS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `rh_bose_integral t (\P:real^2. if (d:idx->real) i < P$1 then (p:idx->real) i else &0)` THEN
  ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_INTEGRAL_LE_POS]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_MONO = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors)
    (T':(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A))) (t:real).
        rh_pricing r a pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T' /\
        (!j. j IN rh_activation_sensors_i S
             ==> (!x. rh_activation_tent_w (rh_activation_sensors_tent S j) x
                      <= &0) \/
                 (?tq. rh_activation_sensors_has T'
                        (rh_activation_sensors_z S j) tq /\
                      !x. rh_activation_tent_w (rh_activation_sensors_tent S j)
                            x <= max (rh_activation_tent_w tq x) (&0)))
        ==> rh_activation_sensors_price r a S V pr t <=
            rh_activation_sensors_price r a T' V pr t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `a:A ring`; `S:(idx,R)rh_activation_sensors`;
                 `T':(idx,R)rh_activation_sensors`; `V:(real^2)view`;
                 `pr:(A->real)#(plane_price#(R->A))`; `t:real`; `\i:idx. &0`; `\i:idx. &1`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_FEE) THEN
  ASM_REWRITE_TAC[COND_ID; REAL_ADD_RID; REAL_LE_REFL; REAL_LT_01; real_div;
                  REAL_MUL_LZERO; SUM_0]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_EMPTY = prove
 (`!(r:R ring) (a:A ring) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A))) (t:real).
        rh_pricing r a pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {})
        ==> rh_activation_sensors_price r a
              (rh_activation_sensors_empty:(idx,R)rh_activation_sensors) V pr t =
            rh_price_center a (rh_pricing_price pr) V`,
  ASM_SMT_TAC[rh_activation_sensors_price; rh_activation_sensors_empty; rh_activation_sensors_i;
    RH_PRICING_MASK_PRICE_EMPTY]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_EMPTY_OVER = prove
 (`!(r:R ring) Ls.
        rh_activation_sensors_over r Ls
          (rh_activation_sensors_empty:(idx,R)rh_activation_sensors)`,
  REWRITE_TAC[rh_activation_sensors_over; RH_ACTIVATION_SENSORS_EMPTY; rh_activation_sensors_empty;
    rh_activation_sensors_i; NOT_IN_EMPTY]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A))).
        rh_pricing r a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S
        ==> limit euclideanreal (rh_activation_sensors_price r a S V pr)
              (rh_activation_sensors_bar r a S V pr) rh_activation_bar_filter`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER) THEN
  SUBGOAL_THEN
   `?d. !i. i IN rh_activation_sensors_i (S:(idx,R)rh_activation_sensors)
            ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S i) (d i)`
  (X_CHOOSE_TAC `d:idx->real`) THENL
   [ASM_SIMP_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM; RH_ACTIVATION_TENT_EXISTS_VALID_CUT];
    ALL_TAC] THEN
  ABBREV_TAC `c = rh_price_center (a:A ring)
    (rh_pricing_price (pr:(A->real)#(plane_price#(R->A))))
    (V:(real^2)view)` THEN
  MP_TAC(ISPECL
   [`rh_activation_bar_filter`; `euclideanreal`;
    `rh_activation_sensors_price (r:R ring) (a:A ring) S V pr`;
    `real_interval[c,c + sum (rh_activation_sensors_i (S:(idx,R)rh_activation_sensors))
       (\i. max (SND(rh_activation_tent_row (rh_activation_sensors_tent S i))) (&0) /
            (d:idx->real) i)]`] RH_PRICE_LIMIT_COMPACT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[RH_ACTIVATION_BAR_FILTER; COMPACT_IN_EUCLIDEANREAL_INTERVAL] THEN
    MP_TAC RH_ACTIVATION_BAR_FILTER_POS THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_MONO;
       RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_EMPTY;
       RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_EMPTY_OVER; rh_activation_sensors_empty;
       rh_activation_sensors_i];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`r:R ring`; `a:A ring`; `S:(idx,R)rh_activation_sensors`;
                   `rh_activation_sensors_empty:(idx,R)rh_activation_sensors`;
                   `V:(real^2)view`; `pr:(A->real)#(plane_price#(R->A))`; `t:real`;
                   `\i. max (SND(rh_activation_tent_row
                          (rh_activation_sensors_tent (S:(idx,R)rh_activation_sensors) i)))
                            (&0)`;
                   `d:idx->real`] RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_FEE) THEN
    ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_EMPTY;
      RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_EMPTY_OVER; rh_activation_tent_valid_cut;
      RH_ACTIVATION_TENT_W_LE; RH_ACTIVATION_TENT_VALID_CUT_NONPOS];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_activation_sensors_bar]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_SHIFT_ZERO = prove
 (`!M:rh_mask. rh_mask_shift M (&0) = M`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `M:rh_mask` (cases "rh_mask")) THEN
  REWRITE_TAC[rh_mask_shift; rh_mask_y; rh_mask_i; rh_mask_j; rh_mask_row;
              rh_mask_head; rh_mask_side; rh_pair_mk; LIFT_NUM; PASTECART_VEC;
              VECTOR_ADD_RID; ETA_AX]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER = prove
 (`!(r:R ring) Ls (S:(idx,R)rh_activation_sensors) f.
        rh_activation_sensors_over r Ls S
        ==> rh_activation_sensors_over r Ls (rh_activation_sensors_lower S f)`,
  ASM_SMT_TAC[rh_activation_sensors_over; RH_ACTIVATION_SENSORS_LOWER; rh_activation_sensors_lower;
    rh_activation_sensors_i; rh_activation_sensors_z]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_NONTRIVIAL = prove
 (`~trivial_limit rh_activation_bar_filter`,
  MP_TAC RH_ACTIVATION_BAR_FILTER THEN SIMP_TAC[lib_ultrafilter]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_MONO = prove
 (`!(r:R ring) (a:A ring) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A)))
    (S:(idx,R)rh_activation_sensors) (T':(idx,R)rh_activation_sensors).
        rh_pricing r a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T' /\
        (!j. j IN rh_activation_sensors_i S
             ==> (!x. rh_activation_tent_w (rh_activation_sensors_tent S j) x
                      <= &0) \/
                 (?tq. rh_activation_sensors_has T'
                        (rh_activation_sensors_z S j) tq /\
                      !x. rh_activation_tent_w (rh_activation_sensors_tent S j)
                            x <= max (rh_activation_tent_w tq x) (&0)))
        ==> rh_activation_sensors_bar r a S V pr <=
            rh_activation_sensors_bar r a T' V pr`,
  ASM_SMT_TAC[REALLIM_LE; tendsto_real_def; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO;
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_NONTRIVIAL; RH_ACTIVATION_BAR_FILTER_POS;
      EVENTUALLY_MONO; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_MONO]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_PRICE = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors)
    (T':(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A))) t x.
        &0 <= x
        ==> rh_activation_sensors_price r a
              (rh_activation_sensors_append S
                 (rh_activation_sensors_lower T' (\j. x))) V pr t =
            rh_pricing_mask_price r a pr t V
              (rh_activation_sensors_i (rh_activation_sensors_append S T'))
              (\i. rh_mask_shift
                     (rh_activation_sensors_masks (rh_activation_sensors_append S T') i)
                     (rh_activation_sensors_elim (\j. &0) (\j. --x) i))
              (rh_activation_sensors_z (rh_activation_sensors_append S T'))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[rh_activation_sensors_price;
    RH_ACTIVATION_SENSOR_DEFS_APPEND_APPLY; rh_activation_sensors_lower; rh_activation_sensors_i;
    rh_activation_sensors_z] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; rh_activation_sensors_masks; RH_ACTIVATION_SENSOR_DEFS_APPEND_APPLY;
    rh_activation_sensors_tent] THEN
  ASM_SMT_TAC[rh_activation_sensors_elim; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_SHIFT_ZERO;
    RH_ACTIVATION_TENT_MASK_LOWER]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_CONVEX = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors)
    (T':(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A))).
        rh_pricing r a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T'
        ==> (\x. rh_activation_sensors_bar r a
                   (rh_activation_sensors_append S
                      (rh_activation_sensors_lower T' (\j. x))) V pr)
            real_convex_on {x | &0 <= x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_convex_on; IN_ELIM_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= u * x + v * y` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z. rh_activation_sensors_over (r:R ring) (rh_view_carrier (V:(real^2)view))
          (rh_activation_sensors_append (S:(idx,R)rh_activation_sensors)
             (rh_activation_sensors_lower (T':(idx,R)rh_activation_sensors) (\j. z)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND THEN
    ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `rh_activation_bar_filter` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_price (r:R ring) (a:A ring)
       (rh_activation_sensors_append S
          (rh_activation_sensors_lower T' (\j. u * x + v * y))) V pr`;
    `\t. u * rh_activation_sensors_price (r:R ring) (a:A ring)
             (rh_activation_sensors_append S
                (rh_activation_sensors_lower T' (\j. x))) V pr t +
         v * rh_activation_sensors_price r a
             (rh_activation_sensors_append S
                (rh_activation_sensors_lower T' (\j. y))) V pr t`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[tendsto_real_def; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO];
    MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REALLIM_LMUL THEN
    ASM_SIMP_TAC[ETA_AX; tendsto_real_def; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO];
    REWRITE_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC RH_ACTIVATION_BAR_FILTER_POS THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_PRICE] THEN
  MP_TAC(ISPECL [`r:R ring`; `rh_view_carrier (V:(real^2)view)`;
                 `rh_activation_sensors_append (S:(idx,R)rh_activation_sensors) T'`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`r:R ring`; `a:A ring`; `pr:(A->real)#(plane_price#(R->A))`;
    `t:real`; `V:(real^2)view`;
    `rh_activation_sensors_i (rh_activation_sensors_append (S:(idx,R)rh_activation_sensors) T')`;
    `rh_activation_sensors_masks (rh_activation_sensors_append (S:(idx,R)rh_activation_sensors) T')`;
    `rh_activation_sensors_z (rh_activation_sensors_append (S:(idx,R)rh_activation_sensors) T')`;
    `rh_activation_sensors_elim (\j:idx. &0) (\j. --x)`;
    `rh_activation_sensors_elim (\j:idx. &0) (\j. --y)`;
    `u:real`; `v:real`] RH_PRICING_MASK_PRICE_SHIFT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[rh_activation_sensors_elim];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SMT_TAC[rh_activation_sensors_elim]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_APPLY = prove
 (`!(S:(L,R)rh_activation_sensors) r.
        rh_activation_sensors_i (rh_activation_sensors_lower S r) =
        rh_activation_sensors_i S /\
        rh_activation_sensors_tent (rh_activation_sensors_lower S r) =
        (\i. rh_activation_tent_lower (rh_activation_sensors_tent S i) (r i)) /\
        rh_activation_sensors_z (rh_activation_sensors_lower S r) =
        rh_activation_sensors_z S`,
  REWRITE_TAC[rh_activation_sensors_lower; rh_activation_sensors_i;
              rh_activation_sensors_tent; rh_activation_sensors_z]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_LOWER = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors)
    (T':(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A)))
    (p:idx->real) (d:idx->real).
        rh_pricing r a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T' /\
        (!i. i IN rh_activation_sensors_i S ==> &0 <= p i) /\
        (!i. i IN rh_activation_sensors_i S
             ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S i) (d i))
        ==> rh_activation_sensors_bar r a (rh_activation_sensors_append S T') V pr -
            rh_activation_sensors_bar r a
              (rh_activation_sensors_append (rh_activation_sensors_lower S p) T')
              V pr <=
            sum (rh_activation_sensors_i S) (\i. p i / d i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `rh_activation_sensors_over (r:R ring) (rh_view_carrier (V:(real^2)view))
      (rh_activation_sensors_append S T') /\
    rh_activation_sensors_over r (rh_view_carrier V)
      (rh_activation_sensors_append (rh_activation_sensors_lower S p) T')`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND THEN
    ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER];
    ALL_TAC] THEN
  EVERY_ASSUM(fun th -> try STRIP_ASSUME_TAC
    (MATCH_MP RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER th) with Failure _ -> ALL_TAC) THEN
  REWRITE_TAC[REAL_ARITH `x - y <= s <=> x <= y + s`] THEN
  MATCH_MP_TAC(ISPEC `rh_activation_bar_filter` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_price (r:R ring) (a:A ring)
       (rh_activation_sensors_append S T') V pr`;
    `\t. rh_activation_sensors_price (r:R ring) (a:A ring)
           (rh_activation_sensors_append (rh_activation_sensors_lower S p) T') V pr t +
         sum (rh_activation_sensors_i (S:(idx,R)rh_activation_sensors)) (\i. p i / d i)`] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[tendsto_real_def; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO];
    MATCH_MP_TAC REALLIM_ADD THEN ASM_SIMP_TAC[REALLIM_CONST; ETA_AX; tendsto_real_def;
      RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO];
    REWRITE_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_NONTRIVIAL];
    ALL_TAC] THEN
  MP_TAC RH_ACTIVATION_BAR_FILTER_POS THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`r:R ring`; `a:A ring`; `rh_activation_sensors_append (S:(idx,R)rh_activation_sensors) T'`;
                 `rh_activation_sensors_append (rh_activation_sensors_lower (S:(idx,R)rh_activation_sensors) p) T'`;
                 `V:(real^2)view`; `pr:(A->real)#(plane_price#(R->A))`;
                 `t:real`; `rh_activation_sensors_elim p (\i. &0)`;
                 `rh_activation_sensors_elim d (\i. &1)`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_FEE) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_SUM_APPEND; RH_ACTIVATION_SENSORS_ELIM] THEN
  REWRITE_TAC[real_div; REAL_MUL_LZERO; SUM_0; REAL_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[RH_ACTIVATION_SENSOR_DEFS_APPEND_APPLY;
              RH_ACTIVATION_SENSOR_DEFS_FORALL_IXSUM; RH_ACTIVATION_SENSORS_ELIM] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `i:idx` THEN DISCH_TAC THENL
   [ASM_SMT_TAC[rh_activation_tent_valid_cut];
    REAL_ARITH_TAC;
    DISJ2_TAC THEN
    EXISTS_TAC `rh_activation_tent_lower
                  (rh_activation_sensors_tent (S:(idx,R)rh_activation_sensors) i)
                  ((p:idx->real) i)` THEN
    ASM_SMT_TAC[RH_ACTIVATION_SENSORS_HAS_INL; RH_ACTIVATION_SENSORS_HAS;
      RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_APPLY; RH_ACTIVATION_TENT_W_LOWER;
      RH_ACTIVATION_TENT_VALID_CUT_NONPOS];
    ASM_SMT_TAC[RH_ACTIVATION_SENSORS_HAS_INR; RH_ACTIVATION_SENSORS_HAS]]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_CHARGED = prove
 (`!(a:A ring) (S:rh_int_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(int->A))).
        rh_pricing integer_ring a pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors S
        ==> ?U. &0 <= U /\ rh_activation_sensors_charged a S V pr U`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?d. !i. i IN rh_activation_sensors_i (S:rh_int_sensors)
            ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S i) (d i)`
  (X_CHOOSE_TAC `d:idx->real`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_MESON_TAC[RH_ACTIVATION_TENT_EXISTS_VALID_CUT; rh_activation_sensors];
    ALL_TAC] THEN
  ABBREV_TAC `h = \j. sum (rh_view_carrier (V:(real^2)view))
                     (\l. abs(real_of_int
                            (rh_activation_sensors_z (S:rh_int_sensors) j l)))` THEN
  SUBGOAL_THEN `!j. &0 <= (h:idx->real) j` ASSUME_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE];
    ALL_TAC] THEN
  EXISTS_TAC `sum (rh_activation_sensors_i (S:rh_int_sensors))
                (\j. (h:idx->real) j / d j) +
              &4 * sum (rh_activation_sensors_i S) (\j. &1 / d j)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE; REAL_LE_DIV; rh_activation_tent_valid_cut];
    ALL_TAC] THEN
  REWRITE_TAC[rh_activation_sensors_charged] THEN
  MAP_EVERY EXISTS_TAC [`h:idx->real`; `\j:idx. &0`; `d:idx->real`] THEN
  ASM_SIMP_TAC[REAL_LE_REFL] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[rh_width_le; SUM_POS_BOUND; REAL_EXP_LE_X];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`T1:rh_int_sensors`; `u:real`] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_NEG_0; REAL_EXP_0] THEN
  MP_TAC(ISPECL [`integer_ring`; `a:A ring`; `S:rh_int_sensors`;
                 `T1:rh_int_sensors`; `V:(real^2)view`;
                 `pr:(A->real)#(plane_price#(int->A))`; `\j:idx. u * h j`; `d:idx->real`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_LOWER) THEN
  ASM_SIMP_TAC[rh_activation_sensors_over; INTEGER_RING; IN_UNIV; REAL_LE_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `y = z ==> x <= y ==> x <= z`) THEN
  REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
  AP_TERM_TAC THEN REWRITE_TAC[REAL_ARITH `(a + b) - b:real = a`]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRESS_EQ = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A))) t.
        rh_pricing r a pr /\ &0 < t /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S
        ==> rh_bose_press a (rh_activation_sensors_bose r S V) pr t
              (ring_1 (rh_bose_weights a (rh_activation_sensors_bose r S V))) =
            lib_ereal (rh_activation_sensors_price r a S V pr t +
                       rh_activation_sensors_dummy S t)`,
  ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER; rh_activation_sensors_bose;
    rh_activation_sensors_price; rh_activation_sensors_dummy; RH_PRICING_PRESS_MASK_BOSE]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DAMP_APPLY_SENSORS = prove
 (`!(S:(L,R)rh_activation_sensors) r p q.
        rh_activation_sensors_i (rh_activation_sensors_damp S r p q) =
        rh_activation_sensors_i S /\
        rh_activation_sensors_tent (rh_activation_sensors_damp S r p q) =
        (\i. rh_activation_tent_damp (rh_activation_sensors_tent S i)
                                     (r i) (p i) (q i)) /\
        rh_activation_sensors_z (rh_activation_sensors_damp S r p q) =
        rh_activation_sensors_z S`,
  REWRITE_TAC[rh_activation_sensors_damp; rh_activation_sensors_i;
              rh_activation_sensors_tent; rh_activation_sensors_z]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_DAMP = prove
 (`!(r:R ring) Ls (S:(idx,R)rh_activation_sensors) rr pp qq.
        rh_activation_sensors_over r Ls S
        ==> rh_activation_sensors_over r Ls (rh_activation_sensors_damp S rr pp qq)`,
  SIMP_TAC[rh_activation_sensors_over; RH_ACTIVATION_SENSORS_DAMP] THEN
  REWRITE_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DAMP_APPLY_SENSORS] THEN MESON_TAC[]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_RESTORE = prove
 (`!(r0:R ring) (a0:A ring) (S:(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A)))
    (aa:real) (rr:idx->real) (pp:idx->real) (dd:idx->real).
        rh_pricing r0 a0 pr /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r0 (rh_view_carrier V) S /\ &0 < aa /\
        (!j. j IN rh_activation_sensors_i S ==> &0 < pp j) /\
        (!j. j IN rh_activation_sensors_i S
             ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S j) (dd j))
        ==> ?dl. (!j. j IN rh_activation_sensors_i S ==> &0 < dl j) /\
                 !t. &0 < t
                     ==> rh_activation_sensors_price r0 a0
                           (rh_activation_sensors_lower S rr) V pr t +
                         rh_activation_sensors_dummy S t <=
                         rh_activation_sensors_price r0 a0
                           (rh_activation_sensors_damp S rr pp (\j. aa * dl j)) V pr t +
                         rh_activation_sensors_dummy
                           (rh_activation_sensors_damp S rr pp (\j. aa * dl j)) t +
                         &4 * sum (rh_activation_sensors_i S) (\j. pp j / dd j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER) THEN
  SUBGOAL_THEN
   `!j. j IN rh_activation_sensors_i (S:(idx,R)rh_activation_sensors)
        ==> ?dl. &0 < dl /\ aa * dl <= pp j /\
                 !tt. &0 < tt
                      ==> rh_mask_dummy (rh_activation_tent_mask
                                           (rh_activation_sensors_tent S j)) tt <=
                          rh_mask_dummy (rh_activation_tent_mask
                                           (rh_activation_tent_damp
                                              (rh_activation_sensors_tent S j)
                                              (rr j) (pp j) (aa * dl))) tt +
                          &3 * (pp j / dd j)`
  MP_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_EXISTS_DAMP];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `dl:idx->real`) THEN EXISTS_TAC `dl:idx->real` THEN
  CONJ_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH
   `x <= y + s /\ u <= v + &3 * s ==> x + u <= y + v + &4 * s`) THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`r0:R ring`; `a0:A ring`;
                   `rh_activation_sensors_lower (S:(idx,R)rh_activation_sensors) rr`;
                   `rh_activation_sensors_damp (S:(idx,R)rh_activation_sensors) rr pp
                      (\j. aa * (dl:idx->real) j)`;
                   `V:(real^2)view`; `pr:(A->real)#(plane_price#(R->A))`;
                   `t:real`; `pp:idx->real`; `dd:idx->real`]
       RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRICE_FEE) THEN
    REWRITE_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_APPLY] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_LOWER;
      RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_OVER_DAMP; rh_activation_tent_valid_cut;
      RH_ACTIVATION_SENSORS_HAS; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DAMP_APPLY_SENSORS;
      RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LOWER_LE_DAMP; REAL_LE_MUL];
    ALL_TAC] THEN
  ASM_SMT_TAC[rh_activation_sensors_dummy; rh_activation_sensors_masks;
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_DAMP_APPLY_SENSORS; SUM_LMUL; SUM_ADD; SUM_LE]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_INFINITE_PLACE_INT = prove
 (`!(k:K ring) (w:K->real) n.
        w IN infinite_places k ==> w (ring_of_int k n) = abs(real_of_int n)`,
  REWRITE_TAC[infinite_places; IN_IMAGE; LEFT_IMP_EXISTS_THM] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[complex_embeddings; IN_ELIM_THM]) THEN
  ASM_SMT_TAC[RING_HOMOMORPHISM_RING_OF_INT; COMPLEX_RING_OF_INT; COMPLEX_NORM_CX]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_ARITH = prove
 (`!M X DS Y DY SP WW E S0 c.
        &0 < M /\ X + DS <= Y + DY + &4 * SP /\
        M * (Y + DY) <= (WW + M * DS) + E /\ M * SP = c * S0
        ==> M * X <= WW + E + c * (&4 * S0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `M * (X + DS) <= M * (Y + DY + &4 * SP)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_PRICE = prove
 (`!(a:A ring) (H:plane_price) (k:K ring) (i:K->A)
    (V:(real^2)view) (S:rh_int_sensors) (h:idx->real)
    (R:idx->real) (d:idx->real) (D:(K->bool)->bool) (M:real) (c:real).
        number_field k /\ ring_homomorphism (k,a) i /\
        rh_cold_price a H /\ rh_cold_price_product_formula_at a H k i /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors S /\
        (!j. j IN rh_activation_sensors_i S ==> &0 <= h j + R j) /\
        (!j l. j IN rh_activation_sensors_i S /\ l IN rh_view_carrier V
               ==> rh_width_le (rh_activation_sensors_z S j l) (h j)) /\
        (!j. j IN rh_activation_sensors_i S
             ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S j) (d j)) /\
        FINITE D /\ D SUBSET tr_arith_fin_place k /\
        M = sum D (\v. tr_arith_place_weight k (INR v)) /\ &0 < M /\ &0 < c
        ==> ?C. !t. &0 < t
                    ==> ?av price.
                          (!v. v IN D
                               ==> rh_cold_price_sample a H k i (c / t) v (av v)
                                     (price v)) /\
                          M * rh_activation_sensors_price integer_ring a
                                (rh_activation_sensors_lower S
                                   (\j. c / M * (h j + R j))) V
                                (rh_cold_price_global a H k i) t <=
                          sum D (\v. tr_arith_place_weight k (INR v) *
                                     rh_activation_sensors_price integer_ring a S V
                                       (rh_cold_price_sample_pricing k v i (av v)
                                          (price v)) t) +
                          c / t * C +
                          c * (&4 * sum (rh_activation_sensors_i S)
                                         (\j. exp(--(R j)) / d j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  MP_TAC(ISPECL [`integer_ring`; `a:A ring`; `S:rh_int_sensors`;
                 `V:(real^2)view`; `rh_cold_price_global (a:A ring) H (k:K ring) i`;
                 `c / M`; `\j:idx. c / M * (h j + R j)`;
                 `\j:idx. c / M * exp(--(R j))`; `d:idx->real`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_RESTORE) THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT; rh_activation_sensors_over; INTEGER_RING; IN_UNIV;
    REAL_LT_DIV; RH_COLD_PRICE_GLOBAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:idx->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`S:rh_int_sensors`; `V:(real^2)view`;
                 `h:idx->real`; `R:idx->real`; `dl:idx->real`; `a:A ring`;
                 `H:plane_price`; `k:K ring`; `i:K->A`] RH_ACTIVATION_ARCH_PF_SENSOR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_INFINITE_PLACE_INT; rh_width_le];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  ABBREV_TAC
   `Sd = rh_activation_sensors_damp (S:rh_int_sensors)
           (\j. c / M * ((h:idx->real) j + (R:idx->real) j))
           (\j. c / M * exp(--(R j))) (\j. c / M * (dl:idx->real) j)` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`D:(K->bool)->bool`; `M:real`; `c:real`; `t:real`;
    `rh_activation_sensors_price integer_ring (a:A ring) Sd V
       (rh_cold_price_global a H (k:K ring) i) t + rh_activation_sensors_dummy Sd t`;
    `\(v:K->bool) (av:A->real) (price:plane_price).
        rh_activation_sensors_price integer_ring (a:A ring)
          (S:rh_int_sensors) V
          (rh_cold_price_sample_pricing (k:K ring) v (i:K->A) av price) t +
        rh_activation_sensors_dummy S t`]) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PRESS_EQ; RH_ACTIVATION_SENSORS_DAMP;
      RH_COLD_PRICE_SAMPLE_PRICING; REAL_LE_DIV; rh_activation_sensors_over;
        INTEGER_RING; RH_COLD_PRICE_GLOBAL];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `av:(K->bool)->A->real`
    (X_CHOOSE_THEN `price:(K->bool)->plane_price`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "le")))) THEN
  MAP_EVERY EXISTS_TAC [`av:(K->bool)->A->real`; `price:(K->bool)->plane_price`] THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_ARITH THEN
  MAP_EVERY EXISTS_TAC [`rh_activation_sensors_dummy (S:rh_int_sensors) t`;
    `rh_activation_sensors_price integer_ring (a:A ring) Sd V
       (rh_cold_price_global a H (k:K ring) i) t`;
    `rh_activation_sensors_dummy (Sd:rh_int_sensors) t`;
    `sum (rh_activation_sensors_i (S:rh_int_sensors))
         (\j. (c / M * exp(--((R:idx->real) j))) / (d:idx->real) j)`] THEN
  ASM_SIMP_TAC[] THEN
  CONJ_TAC THENL
   [REMOVE_THEN "le" MP_TAC THEN ASM_SIMP_TAC[REAL_ADD_LDISTRIB; SUM_ADD; SUM_RMUL];
    REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
    MATCH_MP_TAC(REAL_FIELD `&0 < M ==> M * (c * inv M * s) = c * s`) THEN
    ASM_SIMP_TAC[]]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_BAR = prove
 (`!(a:A ring) (H:plane_price) (k:K ring) (i:K->A)
    (V:(real^2)view) (S:rh_int_sensors) (h:idx->real)
    (R:idx->real) (d:idx->real) (D:(K->bool)->bool) (M:real) (c:real)
    (Bv:(K->bool)->real).
        number_field k /\ ring_homomorphism (k,a) i /\
        rh_cold_price a H /\ rh_cold_price_product_formula_at a H k i /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors S /\
        (!j. j IN rh_activation_sensors_i S ==> &0 <= h j + R j) /\
        (!j l. j IN rh_activation_sensors_i S /\ l IN rh_view_carrier V
               ==> rh_width_le (rh_activation_sensors_z S j l) (h j)) /\
        (!j. j IN rh_activation_sensors_i S
             ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent S j) (d j)) /\
        FINITE D /\ D SUBSET tr_arith_fin_place k /\
        M = sum D (\v. tr_arith_place_weight k (INR v)) /\ &0 < M /\ &0 < c /\
        (!e. &0 < e
             ==> eventually
                   (\t. !v av price.
                          v IN D /\
                          rh_cold_price_sample a H k i (c / t) v av price /\
                          &0 <= c / t
                          ==> rh_activation_sensors_price integer_ring a S V
                                (rh_cold_price_sample_pricing k v i av price) t
                              <= Bv v + e)
                   rh_activation_bar_filter)
        ==> M * rh_activation_sensors_bar integer_ring a
                  (rh_activation_sensors_lower S (\j. c / M * (h j + R j))) V
                  (rh_cold_price_global a H k i) <=
            sum D (\v. tr_arith_place_weight k (INR v) * Bv v) +
            c * (&4 * sum (rh_activation_sensors_i S) (\j. exp(--(R j)) / d j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_PRICE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C:real` (LABEL_TAC "C")) THEN
  ABBREV_TAC `B0 = sum D (\v. tr_arith_place_weight (k:K ring) (INR v) * (Bv:(K->bool)->real) v) +
                   c * (&4 * sum (rh_activation_sensors_i (S:rh_int_sensors))
                                 (\j. exp(--((R:idx->real) j)) / (d:idx->real) j))` THEN
  MATCH_MP_TAC RH_PRICE_JOINT_EPS THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_ADD_RID] THEN
  MATCH_MP_TAC(ISPEC `rh_activation_bar_filter` REALLIM_LE) THEN
  MAP_EVERY EXISTS_TAC
   [`\t. M * rh_activation_sensors_price integer_ring (a:A ring)
               (rh_activation_sensors_lower (S:rh_int_sensors)
                  (\j. c / M * ((h:idx->real) j + (R:idx->real) j))) V
               (rh_cold_price_global a H (k:K ring) i) t`;
    `\t. (B0 + e) + c / t * C`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_LMUL THEN ASM_SMT_TAC[ETA_AX; tendsto_real_def;
     RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO; rh_activation_sensors_over; INTEGER_RING;
     RH_ACTIVATION_SENSORS_LOWER; RH_COLD_PRICE_GLOBAL];
    MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC[REALLIM_CONST] THEN
    SUBGOAL_THEN `&0 = &0 * C` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REALLIM_RMUL THEN
    REWRITE_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_INV_ZERO];
    REWRITE_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_NONTRIVIAL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / M` o check (let tm = `Bv:(K->bool)->real` in fun th ->
    can (find_term ((=) tm)) (concl th) && is_forall (concl th))) THEN
  ASM_SIMP_TAC[REAL_LT_DIV] THEN MP_TAC RH_ACTIVATION_BAR_FILTER_POS THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "C" (MP_TAC o SPEC `t:real`) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `av:(K->bool)->A->real`
    (X_CHOOSE_THEN `price:(K->bool)->plane_price` STRIP_ASSUME_TAC)) THEN
  TRANS_TAC REAL_LE_TRANS `sum D (\v. tr_arith_place_weight (k:K ring) (INR v) *
    ((Bv:(K->bool)->real) v + e / M)) + c / t * C + c * (&4 * sum (rh_activation_sensors_i
    (S:rh_int_sensors)) (\j. exp(--((R:idx->real) j)) / (d:idx->real) j))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
      `x <= s1 + e + f ==> s1 <= s2 ==> x <= s2 + e + f`)) THEN
    ASM_SMT_TAC[SUM_LE; REAL_LE_LMUL; TR_ARITH_PLACE_WEIGHT_POS; tr_arith_place;
      IN_IMAGE; REAL_LE_DIV];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB] THEN ASM_SIMP_TAC[SUM_ADD; SUM_RMUL] THEN
  ASM_SMT_TAC[REAL_DIV_LMUL]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_ELIM_LOWER = prove
 (`!(h1:idx->real) (R1:idx->real) h R c M.
        (\j. c / M * (rh_activation_sensors_elim h1 (\j. h) j +
                      rh_activation_sensors_elim R1 (\j. R) j)) =
        rh_activation_sensors_elim (\j. c / M * (h1 j + R1 j))
                                   (\j. c / M * (h + R))`,
  ASM_SMT_TAC[rh_activation_sensors_elim]);;

let RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LAW_ARITH = prove
 (`!M A B SB c U sS sT.
        M * B <= SB + c * (&4 * (sS + sT)) /\ M * (A - B) <= c * (U - &4 * sS)
        ==> M * A <= SB + c * (U + &4 * sT)`,
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The sensor laws.                                                          *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_SENSORS_LAW = prove
 (`(!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors) (V:(real^2)view)
      (pr:(A->real)#(plane_price#(R->A))).
        rh_pricing r a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S
        ==> limit euclideanreal (rh_activation_sensors_price r a S V pr)
                  (rh_activation_sensors_bar r a S V pr)
                  rh_activation_bar_filter) /\
    (!(r:R ring) (a:A ring) (V:(real^2)view)
      (pr:(A->real)#(plane_price#(R->A)))
      (S:(idx,R)rh_activation_sensors) (T':(idx,R)rh_activation_sensors).
        rh_pricing r a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T' /\
        (!j. j IN rh_activation_sensors_i S
             ==> (!x. rh_activation_tent_w (rh_activation_sensors_tent S j) x
                      <= &0) \/
                 (?t. rh_activation_sensors_has T'
                        (rh_activation_sensors_z S j) t /\
                      !x. rh_activation_tent_w (rh_activation_sensors_tent S j)
                            x <= max (rh_activation_tent_w t x) (&0)))
        ==> rh_activation_sensors_bar r a S V pr <=
            rh_activation_sensors_bar r a T' V pr) /\
    (!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors)
      (T':(idx,R)rh_activation_sensors) (V:(real^2)view)
      (pr:(A->real)#(plane_price#(R->A))).
        rh_pricing r a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T'
        ==> (\x. rh_activation_sensors_bar r a
                   (rh_activation_sensors_append S
                      (rh_activation_sensors_lower T' (\j. x))) V pr)
            real_convex_on {x | &0 <= x}) /\
    (!(a:A ring) (S:rh_int_sensors) (V:(real^2)view)
      (pr:(A->real)#(plane_price#(int->A))).
        rh_pricing integer_ring a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\ rh_activation_sensors S
        ==> ?U. &0 <= U /\ rh_activation_sensors_charged a S V pr U) /\
    (!(a:A ring) (H:plane_price) (k:K ring)
      (i:K->A) (V:(real^2)view) (S:rh_int_sensors)
      (T':rh_int_sensors) (U:real) (h:real) (R:real)
      (M:real) (c:real) (d:idx->real) (D:(K->bool)->bool)
      (Bv:(K->bool)->real).
        number_field k /\ ring_homomorphism (k,a) i /\ rh_cold_price a H /\
        rh_cold_price_product_formula_at a H k i /\
        FINITE (rh_view_carrier V) /\ ~(rh_view_carrier V = {}) /\
        rh_activation_sensors S /\ rh_activation_sensors T' /\
        rh_activation_sensors_charged a S V (rh_cold_price_global a H k i) U /\
        &0 <= h /\ &0 <= R /\
        (!j l. j IN rh_activation_sensors_i T' /\ l IN rh_view_carrier V
               ==> rh_width_le (rh_activation_sensors_z T' j l) h) /\
        (!j. j IN rh_activation_sensors_i T'
             ==> rh_activation_tent_valid_cut (rh_activation_sensors_tent T' j)
                                              (d j)) /\
        FINITE D /\ D SUBSET tr_arith_fin_place k /\
        M = sum D (\v. tr_arith_place_weight k (INR v)) /\ &0 < M /\ &0 < c /\
        (!e. &0 < e
             ==> eventually
                   (\t. !v av price.
                          v IN D /\
                          rh_cold_price_sample a H k i (c / t) v av price /\
                          &0 <= c / t
                          ==> rh_activation_sensors_price integer_ring a
                                (rh_activation_sensors_append S T') V
                                (rh_cold_price_sample_pricing k v i av price) t
                              <= Bv v + e)
                   rh_activation_bar_filter)
        ==> M * rh_activation_sensors_bar integer_ring a
                  (rh_activation_sensors_append S
                     (rh_activation_sensors_lower T' (\j. c / M * (h + R))))
                  V (rh_cold_price_global a H k i) <=
            sum D (\v. tr_arith_place_weight k (INR v) * Bv v) +
            c * (U + &4 * sum (rh_activation_sensors_i T')
                              (\j. exp(--R) / d j)))`,
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_TENDSTO];
    ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_BAR_MONO];
    ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_CONVEX];
    ASM_SMT_TAC[RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_CHARGED];
    ALL_TAC] THEN
  INTRO_TAC "!a H k i V S T' U h R M c d D Bv" THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [rh_activation_sensors_charged]) THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:idx->real` (X_CHOOSE_THEN `R1:idx->real`
    (X_CHOOSE_THEN `d1:idx->real` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`a:A ring`; `H:plane_price`; `k:K ring`; `i:K->A`; `V:(real^2)view`;
                 `rh_activation_sensors_append (S:rh_int_sensors) T'`;
                 `rh_activation_sensors_elim h1 (\j:idx. h:real)`;
                 `rh_activation_sensors_elim R1 (\j:idx. R:real)`;
                 `rh_activation_sensors_elim (d1:idx->real) (d:idx->real)`;
                 `D:(K->bool)->bool`; `M:real`; `c:real`; `Bv:(K->bool)->real`]
    RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_PF_BAR) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_APPEND; RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_ELIM_LOWER;
               RH_ACTIVATION_SENSORS_LOWER_APPEND] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_DEFS_APPEND_APPLY; RH_ACTIVATION_SENSOR_DEFS_FORALL_IXSUM;
      RH_ACTIVATION_SENSORS_ELIM; REAL_LE_ADD] THEN
    REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_ELIM];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (rh_activation_sensors_i (S:rh_int_sensors)) /\
                FINITE (rh_activation_sensors_i (T':rh_int_sensors))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[rh_activation_sensors]; ALL_TAC] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_SUM_APPEND; RH_ACTIVATION_SENSORS_ELIM] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`rh_activation_sensors_lower (T':rh_int_sensors) (\j. c / M * (h + R))`; `c / M`]) THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSORS_LOWER; REAL_LT_IMP_LE; REAL_LT_DIV] THEN DISCH_TAC THEN
  MATCH_MP_TAC RH_ACTIVATION_SENSOR_PRODUCT_FORMULA_LAW_ARITH THEN
  MAP_EVERY EXISTS_TAC
   [`rh_activation_sensors_bar integer_ring (a:A ring)
       (rh_activation_sensors_append
          (rh_activation_sensors_lower (S:rh_int_sensors)
             (\j. c / M * ((h1:idx->real) j + (R1:idx->real) j)))
          (rh_activation_sensors_lower (T':rh_int_sensors)
             (\j. c / M * (h + R)))) V
       (rh_cold_price_global a H (k:K ring) i)`;
    `sum (rh_activation_sensors_i (S:rh_int_sensors))
         (\j. exp(--((R1:idx->real) j)) / (d1:idx->real) j)`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `M * (c / M * (U - &4 * sum (rh_activation_sensors_i
    (S:rh_int_sensors)) (\j. exp(--((R1:idx->real) j)) / (d1:idx->real) j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    MATCH_MP_TAC(REAL_FIELD `&0 < M ==> M * (c / M * x) = c * x`) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Consequences.                                                             *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_SENSORS_BAR_APPEND_MONO = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A)))
    (T1:(idx,R)rh_activation_sensors) (T2:(idx,R)rh_activation_sensors).
        rh_pricing r a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T1 /\
        rh_activation_sensors_over r (rh_view_carrier V) T2 /\
        (!j. j IN rh_activation_sensors_i T1
             ==> (!x. rh_activation_tent_w (rh_activation_sensors_tent T1 j) x
                      <= &0) \/
                 (?t. rh_activation_sensors_has T2
                        (rh_activation_sensors_z T1 j) t /\
                      !x. rh_activation_tent_w
                            (rh_activation_sensors_tent T1 j)
                            x <= max (rh_activation_tent_w t x) (&0)))
        ==> rh_activation_sensors_bar r a (rh_activation_sensors_append S T1)
              V pr <=
            rh_activation_sensors_bar r a (rh_activation_sensors_append S T2)
              V pr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT1(CONJUNCT2 RH_ACTIVATION_SENSORS_LAW)) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND; RH_ACTIVATION_SENSOR_DEFS_APPEND_APPLY;
    RH_ACTIVATION_SENSOR_DEFS_FORALL_IXSUM; RH_ACTIVATION_SENSORS_ELIM] THEN
  ASM_SMT_TAC[RH_ACTIVATION_SENSORS_HAS_INL; RH_ACTIVATION_SENSORS_HAS;
    RH_ACTIVATION_SENSORS_HAS_INR]);;

let RH_ACTIVATION_SENSORS_BAR_APPEND_LE = prove
 (`!(r:R ring) (a:A ring) (S:(idx,R)rh_activation_sensors) (V:(real^2)view)
    (pr:(A->real)#(plane_price#(R->A)))
    (T1:(idx,R)rh_activation_sensors).
        rh_pricing r a pr /\ FINITE (rh_view_carrier V) /\
        ~(rh_view_carrier V = {}) /\
        rh_activation_sensors_over r (rh_view_carrier V) S /\
        rh_activation_sensors_over r (rh_view_carrier V) T1 /\
        (!j x. j IN rh_activation_sensors_i T1
               ==> rh_activation_tent_w (rh_activation_sensors_tent T1 j) x
                   <= &0)
        ==> rh_activation_sensors_bar r a (rh_activation_sensors_append S T1)
              V pr <=
            rh_activation_sensors_bar r a S V pr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT1(CONJUNCT2 RH_ACTIVATION_SENSORS_LAW)) THEN
  DISCH_THEN(MP_TAC o SPECL
   [`r:R ring`; `a:A ring`; `V:(real^2)view`; `pr:(A->real)#(plane_price#(R->A))`;
    `rh_activation_sensors_append (S:(idx,R)rh_activation_sensors) T1`;
    `S:(idx,R)rh_activation_sensors`]) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[RH_ACTIVATION_SENSOR_DEFS_OVER_APPEND] THEN
  REWRITE_TAC[RH_ACTIVATION_SENSOR_DEFS_APPEND_APPLY;
              RH_ACTIVATION_SENSOR_DEFS_FORALL_IXSUM;
              RH_ACTIVATION_SENSORS_ELIM] THEN
  ASM_SMT_TAC[RH_ACTIVATION_SENSORS_HAS]);;
