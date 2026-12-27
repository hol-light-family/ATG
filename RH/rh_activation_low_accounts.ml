(* ========================================================================= *)
(* Low sensor accounts: envelope allowances, per low signal, for the cost    *)
(* of installing its sensors and for the loss from lowering all its sensors  *)
(* at once (which uses the angular budget); every net tent has a valid cut   *)
(* at half the band lower bound; the entropy error per low signal is at      *)
(* most 1 / B.                                                               *)
(*                                                                           *)
(*   RH_ACTIVATION_LOW_SENSORS_RESOLUTION_INSTALL        installing          *)
(*   RH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOWER          lowering            *)
(*   RH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOW_VALID_CUT  the valid cuts      *)
(*   RH_ACTIVATION_LOW_SENSORS_RESOLUTION_ENTROPY        the entropy error   *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_comparison_low_signal.ml,                          *)
(* RH/rh_activation_low_net.ml, RH/rh_activation_low_allowance.ml,           *)
(* RH/rh_angular_defs.ml).                                                   *)
(*  - A resolution is eta_r with rh_activation_low_sensors_resolution        *)
(*    eta_r; that it is tuned is rh_activation_low_sensors_resolution_tuned  *)
(*    eta_r L B b, here with L = log(&q); its index set and its tents for a  *)
(*    are rh_activation_low_sensors_resolution_index eta_r (rh_low_big_s a)  *)
(*    and rh_activation_low_sensors_resolution_tent eta_r (rh_low_v a) j     *)
(*    (for j IN that set); the tents are used through rh_activation_tent_w,  *)
(*    rh_activation_tent_valid_cut, rh_activation_tent_lower.                *)
(*  - A low signal for q is a:rh_low with rh_low q Es a (Es the label set).  *)
(*    The statements use the cardinality of its band,                        *)
(*    &(rh_primes_band_card (rh_low_big_s a)), and rh_low_v a, rh_low_s a,   *)
(*    rh_low_h a, rh_low_charge q a, rh_low_budget a; the support function   *)
(*    of its cell at P is rh_pl_fun (rh_cell_support (rh_low_cell a)) P.     *)
(*  - Integrability of g and its radial integral are rh_radial_integrable g  *)
(*    and rh_radial_integral g; the first coordinate of P is P$1; the sum    *)
(*    of the entropy bound is the sum over the index set.                    *)
(* The hypothesis rh_digit_prime q is not needed: log(&q) is the log length  *)
(* of the fundamental band of a, which is nonnegative. The lemmas            *)
(* RH_ACTIVATION_LOW_ACCOUNTS_POS_PART, _ALLOWANCE and _DOUBLE are internal. *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_allowance.ml";;
needs "RH/rh_comparison_low_signal.ml";;
needs "RH/rh_angular_width.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Installation cost.                                                        *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_LOW_ACCOUNTS_LENGTH_NONNEG = prove
 (`!B. rh_primes_band B ==> &0 <= rh_primes_band_log_length B`,
  ASM_SMT_TAC[rh_primes_band; rh_primes_band_log_length; SUM_POS_LE; LOG_MONO_LE_IMP;
    REAL_LT_IMP_LE]);;

let RH_ACTIVATION_LOW_ACCOUNTS_EXCESS_CONTINUOUS = prove
 (`!(Fp:pl) u. continuous_map (euclidean,euclideanreal)
                (\P:real^2. max (u * P$1 - rh_pl_fun Fp P) (&0))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_MAX THEN
  REWRITE_TAC[CONTINUOUS_MAP_CONST; TOPSPACE_EUCLIDEANREAL; IN_UNIV] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_SUB THEN REWRITE_TAC[RH_PL_CONTINUOUS; ETA_AX] THEN
  MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN
  REWRITE_TAC[CONTINUOUS_MAP_EQ_LIFT; o_DEF] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o LAND_CONV) [GSYM SUBTOPOLOGY_UNIV] THEN
  ASM_SMT_TAC[CONTINUOUS_MAP_EUCLIDEAN; CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_2]);;

let RH_ACTIVATION_LOW_ACCOUNTS_MASS_NONNEG = prove
 (`!(Fp:pl) u. &0 <= rh_angular_integral
                      (\P:real^2. max (u * P$1 - rh_pl_fun Fp P) (&0))`,
  ASM_SMT_TAC[RH_ANGULAR_INTEGRAL_CONST; REAL_MUL_RZERO; RH_ANGULAR_INTEGRAL_MONO_AE;
    RH_CONTINUOUS_INTEGRABLE_ANGULAR; RH_ACTIVATION_LOW_ACCOUNTS_EXCESS_CONTINUOUS]);;

let RH_ACTIVATION_LOW_ACCOUNTS_POS_PART = prove
 (`rh_angular_integrable (\P:real^2. max (P$1) (&0)) /\
   rh_angular_integral (\P:real^2. max (P$1) (&0)) = &1`,
  MP_TAC(SPEC `rh_axis` RH_INTEGRAL_POS_PART_INNER_ANGULAR) THEN
  REWRITE_TAC[RH_AXIS_INNER; RH_NORM_AXIS] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`rh_pl_const (&0)`; `&1`]
    RH_ACTIVATION_LOW_ACCOUNTS_EXCESS_CONTINUOUS) THEN
  REWRITE_TAC[RH_PL_CONST_APPLY; REAL_MUL_LID; REAL_SUB_RZERO;
    RH_CONTINUOUS_INTEGRABLE_ANGULAR]);;

let RH_ACTIVATION_LOW_ACCOUNTS_MASS_ADD = prove
 (`!(Fp:pl) u c.
        &0 <= c
        ==> rh_angular_integral (\P:real^2. max ((u + c) * P$1 - rh_pl_fun Fp P) (&0))
            <= rh_angular_integral (\P. max (u * P$1 - rh_pl_fun Fp P) (&0)) + c`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\P:real^2. max (u * P$1 - rh_pl_fun Fp P) (&0)`;
                 `\P:real^2. c * max (P$1) (&0)`] RH_ANGULAR_INTEGRAL_ADD) THEN
  MP_TAC(ISPECL [`\P:real^2. max (P$1) (&0)`; `c:real`] RH_ANGULAR_INTEGRAL_CMUL) THEN
  REWRITE_TAC[RH_ACTIVATION_LOW_ACCOUNTS_POS_PART; REAL_MUL_RID] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR;
               RH_ACTIVATION_LOW_ACCOUNTS_EXCESS_CONTINUOUS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC RH_ANGULAR_INTEGRAL_MONO_AE THEN
  ASM_SIMP_TAC[RH_CONTINUOUS_INTEGRABLE_ANGULAR;
               RH_ACTIVATION_LOW_ACCOUNTS_EXCESS_CONTINUOUS] THEN
  X_GEN_TAC `P:real^2` THEN
  MP_TAC(SPECL [`c:real`; `max ((P:real^2)$1) (&0)`] REAL_LE_MUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:real`; `(P:real^2)$1`; `max ((P:real^2)$1) (&0)`] REAL_LE_LMUL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let RH_ACTIVATION_LOW_ACCOUNTS_MASS_LE = prove
 (`!(Fp:pl) u.
        (!P. &0 <= rh_pl_fun Fp P) /\ &0 <= u
        ==> rh_angular_integral (\P:real^2. max (u * P$1 - rh_pl_fun Fp P) (&0))
            <= u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Fp:pl`; `&0`; `u:real`] RH_ACTIVATION_LOW_ACCOUNTS_MASS_ADD) THEN
  ASM_REWRITE_TAC[REAL_ADD_LID; REAL_MUL_LZERO; REAL_SUB_LZERO] THEN
  SUBGOAL_THEN `(\P:real^2. max (--rh_pl_fun Fp P) (&0)) = (\P. &0)`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[];
    REWRITE_TAC[RH_ANGULAR_INTEGRAL_CONST] THEN REAL_ARITH_TAC]);;

let RH_ACTIVATION_LOW_ACCOUNTS_ALLOWANCE = prove
 (`!(q:num) (Es:idx->bool) eta_r (a:rh_low) u B.
        rh_activation_low_sensors_resolution eta_r /\ rh_low q Es a /\
        &0 <= u /\ &(rh_primes_band_card (rh_low_big_s a)) <= B
        ==> ?g:real^2->real.
              (!P. &0 <= g P) /\ rh_radial_integrable g /\
              rh_radial_integral g <=
                (log(&q) + B * &8 * eta_r) *
                rh_angular_integral
                  (\P. max (u * P$1 -
                            rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0)) /\
              (!j P. j IN rh_activation_low_sensors_resolution_index eta_r
                            (rh_low_big_s a) /\
                     &0 <= rh_activation_tent_w
                             (rh_activation_low_sensors_resolution_tent eta_r
                                (rh_low_v a) j) (P$1)
                     ==> u * P$1 - rh_pl_fun (rh_cell_support (rh_low_cell a)) P
                         <= g P)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_low] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`eta_r:real`; `rh_low_big_s a`; `rh_low_v a`;
    `\P:real^2. max (u * P$1 - rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0)`]
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_WIDEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_ACTIVATION_LOW_ACCOUNTS_EXCESS_CONTINUOUS; CONTINUOUS_MAP_EQ_LIFT;
       SUBTOPOLOGY_UNIV; CONTINUOUS_MAP_EUCLIDEAN];
      ASM_SMT_TAC[VECTOR_MUL_COMPONENT; RH_CELL_HOMOG_SUPPORT; rh_pl_homog; REAL_MAX_LMUL_POS];
      REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`rh_low_cell a`; `x:real^2`] RH_CELL_SUPPORT_NONNEG_APPLY) THEN
      MP_TAC(SPECL [`u:real`; `--((x:real^2)$1)`] REAL_LE_MUL) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^2->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:real^2->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `rh_primes_band_log_length (rh_low_big_s a) = log(&q)`
    SUBST1_TAC THENL [ASM_MESON_TAC[rh_primes_band_fundamental]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[RH_ACTIVATION_LOW_ACCOUNTS_MASS_NONNEG] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> l + x <= l + y`) THEN
    ASM_SMT_TAC[REAL_LE_RMUL; rh_activation_low_sensors_resolution];
    ASM_SMT_TAC[]]);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_INSTALL = prove
 (`!(q:num) (Es:idx->bool) (eta_r:real) (a:rh_low) (B:real) (b:real).
        rh_activation_low_sensors_resolution eta_r /\ rh_low q Es a /\
        rh_activation_low_sensors_resolution_tuned eta_r (log(&q)) B b /\
        &(rh_primes_band_card (rh_low_big_s a)) <= B /\ rh_low_v a <= B
        ==> ?g:real^2->real.
              (!P. &0 <= g P) /\ rh_radial_integrable g /\
              rh_radial_integral g <= rh_low_charge q a + &1 / B /\
              (!j P. j IN rh_activation_low_sensors_resolution_index eta_r
                            (rh_low_big_s a)
                     ==> rh_activation_tent_w
                           (rh_activation_low_sensors_resolution_tent eta_r
                              (rh_low_v a) j) (P$1) <=
                         rh_pl_fun (rh_cell_support (rh_low_cell a)) P + g P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < eta_r /\ eta_r <= &1 / &16` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_activation_low_sensors_resolution]; ALL_TAC] THEN
  MP_TAC(ASSUME `rh_low q Es a`) THEN REWRITE_TAC[rh_low] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_activation_low_sensors_resolution_tuned]) THEN
  SUBGOAL_THEN `&0 <= log(&q)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_band_fundamental; RH_ACTIVATION_LOW_ACCOUNTS_LENGTH_NONNEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `Es:idx->bool`; `eta_r:real`; `a:rh_low`;
                 `(&1 + &4 * eta_r) * rh_low_v a`; `B:real`]
    RH_ACTIVATION_LOW_ACCOUNTS_ALLOWANCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:real^2->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g:real^2->real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    REPEAT GEN_TAC THEN
    ASM_CASES_TAC `rh_activation_tent_w
       (rh_activation_low_sensors_resolution_tent eta_r (rh_low_v a) j)
       ((P:real^2)$1) <= &0`
    THENL
     [ASM_SMT_TAC[RH_CELL_SUPPORT_NONNEG_APPLY];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`eta_r:real`; `rh_low_v a`; `j:idx`; `(P:real^2)$1`]
      RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CEILING) THEN
    ASM_SMT_TAC[]] THEN
  TRANS_TAC REAL_LE_TRANS `(log(&q) + B * &8 * eta_r) * rh_angular_integral (\P:real^2. max (((&1
    + &4 * eta_r) * rh_low_v a) * P$1 - rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0))` THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ma = rh_angular_integral
                  (\P:real^2. max (rh_low_v a * P$1 -
                            rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0))` THEN
  SUBGOAL_THEN
   `rh_angular_integral
      (\P:real^2. max (((&1 + &4 * eta_r) * rh_low_v a) * P$1 -
                rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0)) <=
    ma + &4 * eta_r * B`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`rh_cell_support (rh_low_cell a)`; `rh_low_v a`;
                   `&4 * eta_r * rh_low_v a`] RH_ACTIVATION_LOW_ACCOUNTS_MASS_ADD) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_ARITH `(&1 + &4 * eta_r) * v = v + &4 * eta_r * v`] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= m + y ==> x <= m + z`) THEN
    ASM_SMT_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ma /\ ma <= B` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "ma" THEN REWRITE_TAC[RH_ACTIVATION_LOW_ACCOUNTS_MASS_NONNEG] THEN
    TRANS_TAC REAL_LE_TRANS `rh_low_v a` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC RH_ACTIVATION_LOW_ACCOUNTS_MASS_LE THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; RH_CELL_SUPPORT_NONNEG_APPLY];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[rh_low_charge] THEN
  TRANS_TAC REAL_LE_TRANS `(log(&q) + B * &8 * eta_r) * (ma + &4 * eta_r * B)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(B * &8 * eta_r) * ma <= (B * &8 * eta_r) * B` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_MUL];
    ALL_TAC] THEN
  UNDISCH_TAC `(log (&q) + B * &8 * eta_r) * &4 * eta_r * B + (B * &8 * eta_r) * B <= &1 / B` THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Valid cuts of the net tents.                                              *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOW_VALID_CUT = prove
 (`!(q:num) (Es:idx->bool) (eta_r:real) (a:rh_low) j.
        rh_activation_low_sensors_resolution eta_r /\ rh_low q Es a /\
        j IN rh_activation_low_sensors_resolution_index eta_r (rh_low_big_s a)
        ==> rh_activation_tent_valid_cut
              (rh_activation_low_sensors_resolution_tent eta_r (rh_low_v a) j)
              (rh_low_s a / &2)`,
  ASM_SMT_TAC[rh_low; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_VALID_CUT]);;

(* ------------------------------------------------------------------------- *)
(* Paying for a joint intercept shift.                                       *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_LOW_ACCOUNTS_RADIAL_CMUL = prove
 (`!(f:real^2->real) c.
        rh_radial_integrable f
        ==> rh_radial_integrable (\x. c * f x) /\
            rh_radial_integral (\x. c * f x) = c * rh_radial_integral f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_radial_integrable; rh_radial_integral] THEN
  SUBGOAL_THEN
   `(\x:real^2. lift(inv(&2 * norm x pow 3) * c * f x)) =
    (\x. c % lift(inv(&2 * norm x pow 3) * f x))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CMUL; INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
    DROP_CMUL]);;

let RH_ACTIVATION_LOW_ACCOUNTS_DOUBLE = prove
 (`!(q:num) (Es:idx->bool) eta_r (a:rh_low) j P.
        rh_activation_low_sensors_resolution eta_r /\ rh_low q Es a /\
        j IN rh_activation_low_sensors_resolution_index eta_r (rh_low_big_s a) /\
        rh_pl_fun (rh_cell_support (rh_low_cell a)) P <
        rh_activation_tent_w
          (rh_activation_low_sensors_resolution_tent eta_r (rh_low_v a) j) (P$1)
        ==> rh_low_s a * rh_low_v a <=
            &4 * (&2 * rh_low_v a * P$1 -
                  rh_pl_fun (rh_cell_support (rh_low_cell a)) P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ASSUME `rh_low q Es a`) THEN REWRITE_TAC[rh_low] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_low_cell a`; `P:real^2`] RH_CELL_SUPPORT_NONNEG_APPLY) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `rh_low_s a / &2 < (P:real^2)$1` ASSUME_TAC THENL
   [ASM_SMT_TAC[RH_ACTIVATION_TENT_VALID_CUT_NONPOS; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_TENT;
     RH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOW_VALID_CUT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`eta_r:real`; `rh_low_v a`; `j:idx`; `(P:real^2)$1`]
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_CEILING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((&1 + &4 * eta_r) * rh_low_v a) * (P:real^2)$1 <=
                (&3 / &2 * rh_low_v a) * P$1` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_RMUL; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_FACTOR_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `rh_low_v a * (rh_low_s a / &2) <= rh_low_v a * (P:real^2)$1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_LOWER = prove
 (`!(q:num) (Es:idx->bool) (eta_r:real) (a:rh_low) (B:real) (b:real)
    (alpha:real).
        rh_activation_low_sensors_resolution eta_r /\ rh_low q Es a /\
        rh_activation_low_sensors_resolution_tuned eta_r (log(&q)) B b /\
        &(rh_primes_band_card (rh_low_big_s a)) <= B /\ &0 <= alpha
        ==> ?g:real^2->real.
              (!P. &0 <= g P) /\ rh_radial_integrable g /\
              rh_radial_integral g <= alpha * b pow 2 * rh_low_budget a /\
              (!j P. j IN rh_activation_low_sensors_resolution_index eta_r
                            (rh_low_big_s a)
                     ==> rh_activation_tent_w
                           (rh_activation_low_sensors_resolution_tent eta_r
                              (rh_low_v a) j) (P$1) <=
                         max (rh_pl_fun (rh_cell_support (rh_low_cell a)) P)
                             (rh_activation_tent_w
                                (rh_activation_tent_lower
                                   (rh_activation_low_sensors_resolution_tent
                                      eta_r (rh_low_v a) j)
                                   (alpha * (rh_low_h a + &3 * b)))
                                (P$1)) +
                         g P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < eta_r /\ eta_r <= &1 / &16` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[rh_activation_low_sensors_resolution]; ALL_TAC] THEN
  MP_TAC(ASSUME `rh_low q Es a`) THEN REWRITE_TAC[rh_low] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_activation_low_sensors_resolution_tuned]) THEN
  SUBGOAL_THEN `&0 <= log(&q)` ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_band_fundamental; RH_ACTIVATION_LOW_ACCOUNTS_LENGTH_NONNEG];
    ALL_TAC] THEN
  ABBREV_TAC `dl = alpha * (rh_low_h a + &3 * b)` THEN
  ABBREV_TAC `w = dl * &4 / (rh_low_s a * rh_low_v a)` THEN
  SUBGOAL_THEN `&0 <= dl /\ &0 <= w` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_DIV; REAL_LE_MUL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:num`; `Es:idx->bool`; `eta_r:real`; `a:rh_low`;
                 `&2 * rh_low_v a`; `B:real`]
    RH_ACTIVATION_LOW_ACCOUNTS_ALLOWANCE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real^2->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\P:real^2. w * f P` THEN
  ASM_SIMP_TAC[REAL_LE_MUL; RH_ACTIVATION_LOW_ACCOUNTS_RADIAL_CMUL] THEN
  CONJ_TAC THENL
   [ABBREV_TAC `M2 = rh_angular_integral
       (\P:real^2. max ((&2 * rh_low_v a) * P$1 -
                       rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0))` THEN
    ABBREV_TAC `L = log(&q) + B * &8 * eta_r` THEN
    SUBGOAL_THEN `&0 <= M2 /\ &0 <= L` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "M2" THEN
      REWRITE_TAC[RH_ACTIVATION_LOW_ACCOUNTS_MASS_NONNEG] THEN
      ASM_SMT_TAC[REAL_LE_MUL];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `w * (L * M2)` THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `rh_low_h a + &3 * b <= &3 * b * (&1 + rh_low_h a)`
    ASSUME_TAC THENL
     [MP_TAC(SPECL [`rh_low_h a`; `&3 * b - &1`] REAL_LE_MUL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `w <= (alpha * (&3 * b * (&1 + rh_low_h a))) * &4 /
                       (rh_low_s a * rh_low_v a)` ASSUME_TAC THENL
     [ASM_SMT_TAC[real_div; REAL_LE_LMUL; REAL_LE_MUL; REAL_LE_INV];
      ALL_TAC] THEN
    SUBGOAL_THEN `rh_angular_integral
       (\P:real^2. max (&2 * rh_low_v a * P$1 -
                       rh_pl_fun (rh_cell_support (rh_low_cell a)) P) (&0)) = M2`
    ASSUME_TAC THENL
     [EXPAND_TAC "M2" THEN REWRITE_TAC[REAL_MUL_ASSOC]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `((alpha * (&3 * b * (&1 + rh_low_h a))) * &4 / (rh_low_s a * rh_low_v
      a)) * (L * M2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
    SUBGOAL_THEN `((alpha * (&3 * b * (&1 + rh_low_h a))) * &4 /
                  (rh_low_s a * rh_low_v a)) * (L * M2) =
                  alpha * b * (L * &12) * rh_low_budget a` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[rh_low_budget] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_SMT_TAC[RH_LOW_BUDGET_NONNEG; REAL_POW_2; REAL_MUL_ASSOC; REAL_LE_LMUL; REAL_LE_RMUL];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= w * (f:real^2->real) P` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `rh_pl_fun (rh_cell_support (rh_low_cell a)) P <
                 rh_activation_tent_w
                   (rh_activation_low_sensors_resolution_tent eta_r (rh_low_v a) j)
                   (P$1)` THENL
   [ALL_TAC;
    ASM_REAL_ARITH_TAC] THEN
  MP_TAC(SPEC_ALL RH_ACTIVATION_LOW_ACCOUNTS_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rh_low_cell a`; `P:real^2`] RH_CELL_SUPPORT_NONNEG_APPLY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:idx`; `P:real^2`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[RH_ACTIVATION_TENT_W_LOWER; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_TENT;
    REAL_ARITH `&0 <= d ==> max d (&0) = d`] THEN
  SUBGOAL_THEN `dl <= w * (f:real^2->real) P` MP_TAC THENL
   [SUBGOAL_THEN `&1 <= (&4 * (f:real^2->real) P) / (rh_low_s a * rh_low_v a)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LT_MUL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `w * (f:real^2->real) P =
                  dl * ((&4 * f P) / (rh_low_s a * rh_low_v a))` SUBST1_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Entropy error.                                                            *)
(* ------------------------------------------------------------------------- *)

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_ENTROPY = prove
 (`!(q:num) (Es:idx->bool) (eta_r:real) (a:rh_low) (B:real) (b:real).
        rh_activation_low_sensors_resolution eta_r /\ rh_low q Es a /\
        rh_activation_low_sensors_resolution_tuned eta_r (log(&q)) B b /\
        &(rh_primes_band_card (rh_low_big_s a)) <= B /\ inv(rh_low_s a) <= B
        ==> &4 * sum (rh_activation_low_sensors_resolution_index eta_r
                        (rh_low_big_s a))
                     (\j. exp(--(&3 * b)) / (rh_low_s a / &2)) <= &1 / B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_low] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I
    [rh_activation_low_sensors_resolution_tuned]) THEN
  MP_TAC(ISPECL [`eta_r:real`; `rh_low_big_s a`]
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_INDEX_CARD_LE) THEN
  SUBGOAL_THEN `rh_primes_band_log_length (rh_low_big_s a) = log(&q)`
  SUBST1_TAC THENL [ASM_MESON_TAC[rh_primes_band_fundamental]; ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[SUM_CONST; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_FINITE_INDEX] THEN
  ABBREV_TAC `N = &(CARD (rh_activation_low_sensors_resolution_index eta_r
                            (rh_low_big_s a)))` THEN
  ABBREV_TAC `e = exp (--(&3 * b))` THEN
  SUBGOAL_THEN `e / (rh_low_s a / &2) = &2 * e * inv(rh_low_s a)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < rh_low_s a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `N * (&2 * e * inv(rh_low_s a)) <=
                (log(&q) / eta_r pow 2 + B) * (&2 * e * B)` ASSUME_TAC THENL
   [ASM_SMT_TAC[REAL_LE_MUL2; REAL_LE_MUL; REAL_LE_INV_EQ; REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ASM_SMT_TAC[]);;
