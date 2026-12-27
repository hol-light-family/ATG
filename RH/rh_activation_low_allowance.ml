(* ========================================================================= *)
(* Paying for low sensors on widened bands. The positive profiles of the     *)
(* low sensors are supported in slight enlargements of the frequency bands;  *)
(* a nonnegative homogeneous allowance f, restricted to the widened strips   *)
(* and summed, gives an integrable allowance g with cost equal to the total  *)
(* widened log length times the angular integral of f.                       *)
(*                                                                           *)
(* Encoding (RH/rh_activation_low_net.ml, RH/rh_angular_radial.ml): a        *)
(* resolution is the real eta_r with rh_activation_low_sensors_resolution    *)
(* eta_r; a band is a set of intervals with rh_primes_band B (its log length *)
(* and its cardinality are rh_primes_band_log_length B and                   *)
(* &(rh_primes_band_card B)); the index set of the resolution for B is the   *)
(* finite set rh_activation_low_sensors_resolution_index eta_r B and the     *)
(* tent of j is rh_activation_low_sensors_resolution_tent eta_r v j (with    *)
(* the hypothesis &0 < v), its profile is rh_activation_tent_w. The radial   *)
(* and angular measures are the integration data rh_radial_integrable,       *)
(* rh_radial_integral and rh_angular_integral (RH/rh_angular_defs.ml).       *)
(* Continuity of f is (lift o f) continuous_on (:real^2); the first          *)
(* coordinate of x is x$1.                                                   *)
(* RH_ACTIVATION_LOW_SENSORS_RESOLUTION_WIDEN, the statement of the first    *)
(* paragraph, has the resolution and band predicates as hypotheses.          *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_net.ml";;
needs "RH/rh_angular_radial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_ACTIVATION_LOW_ALLOWANCE_RADIAL_SUM = prove
 (`!(s:I->bool) (h:I->real^2->real).
        FINITE s /\ (!i. i IN s ==> rh_radial_integrable (h i))
        ==> rh_radial_integrable (\x. sum s (\i. h i x)) /\
            rh_radial_integral (\x. sum s (\i. h i x)) =
            sum s (\i. rh_radial_integral (h i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^2. lift(inv(&2 * norm x pow 3) * sum s (\i:I. h i x))) =
    (\x. vsum s (\i. lift(inv(&2 * norm x pow 3) * h i x)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL; LIFT_SUM; o_DEF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN s
        ==> (\x:real^2. lift(inv(&2 * norm x pow 3) * (h:I->real^2->real) i x))
            absolutely_integrable_on (:real^2) /\
            rh_radial_integral (h i) =
            drop(integral (:real^2)
                   (\x. lift(inv(&2 * norm x pow 3) * h i x)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_radial_integrable; rh_radial_integral];
    ALL_TAC] THEN
  ASM_SIMP_TAC[rh_radial_integrable; rh_radial_integral;
    ABSOLUTELY_INTEGRABLE_VSUM] THEN
  MP_TAC(ISPECL [`\i:I x:real^2. lift(inv(&2 * norm x pow 3) * h i x)`;
                 `(:real^2)`; `s:I->bool`] INTEGRAL_VSUM) THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SMT_TAC[DROP_VSUM; SUM_EQ; o_THM]);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_WIDEN = prove
 (`!eta_r (B:real#real->bool) v (f:real^2->real).
        rh_activation_low_sensors_resolution eta_r /\ rh_primes_band B /\
        &0 < v /\
        (lift o f) continuous_on (:real^2) /\
        (!s x. &0 < s ==> f (s % x) = s * f x) /\
        (!x. &0 <= f x) /\
        (!x. x$1 <= &0 ==> f x = &0)
        ==> ?g:real^2->real.
              (!x. &0 <= g x) /\
              rh_radial_integrable g /\
              rh_radial_integral g =
              (rh_primes_band_log_length B +
               &(rh_primes_band_card B) * (&8 * eta_r)) *
              rh_angular_integral f /\
              (!j x. j IN rh_activation_low_sensors_resolution_index eta_r B /\
                     &0 <= rh_activation_tent_w
                             (rh_activation_low_sensors_resolution_tent eta_r v j)
                             (x$1)
                     ==> f x <= g x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE B /\ &0 < eta_r /\
                (!iv. iv IN B ==> &0 < FST iv /\ FST iv < SND iv)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[rh_primes_band; rh_activation_low_sensors_resolution];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!iv. iv IN B
        ==> rh_radial_integrable
              (\x:real^2. if exp(log(FST iv) - &4 * eta_r) <= x$1 /\
                             x$1 <= exp(log(SND iv) + &4 * eta_r)
                          then f x else &0) /\
            rh_radial_integral
              (\x:real^2. if exp(log(FST iv) - &4 * eta_r) <= x$1 /\
                             x$1 <= exp(log(SND iv) + &4 * eta_r)
                          then f x else &0) =
            (log(SND iv) - log(FST iv) + &8 * eta_r) * rh_angular_integral f`
  (LABEL_TAC "key") THENL
   [X_GEN_TAC `iv:real#real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`exp(log(FST(iv:real#real)) - &4 * eta_r)`;
                   `exp(log(SND(iv:real#real)) + &4 * eta_r)`;
                   `\x:real^2. x$1`; `f:real^2->real`] RH_SHELL_INTEGRAL) THEN
    SUBGOAL_THEN `(lift o (\x:real^2. x$1)) continuous_on (:real^2)` ASSUME_TAC
    THENL [SIMP_TAC[o_DEF; CONTINUOUS_ON_LIFT_COMPONENT; DIMINDEX_2; ARITH];
           ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_EXP_POS_LT; REAL_EXP_MONO_LE; VECTOR_MUL_COMPONENT] THEN
      SUBGOAL_THEN `log(FST iv) <= log(SND iv)` MP_TAC THENL
       [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
        ASM_REAL_ARITH_TAC];
      ASM_SMT_TAC[LOG_EXP]];
    ALL_TAC] THEN
  EXISTS_TAC `\x:real^2. sum B (\iv:real#real.
      if exp(log(FST iv) - &4 * eta_r) <= x$1 /\ x$1 <= exp(log(SND iv) + &4 * eta_r)
      then f x else &0)` THEN
  MP_TAC(ISPECL [`B:real#real->bool`;
                 `\iv:real#real x:real^2.
                    if exp(log(FST iv) - &4 * eta_r) <= x$1 /\
                       x$1 <= exp(log(SND iv) + &4 * eta_r)
                    then f x else &0`]
         RH_ACTIVATION_LOW_ALLOWANCE_RADIAL_SUM) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE)] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_POS_LE];
    ASM_REWRITE_TAC[];
    ASM_SMT_TAC[SUM_EQ; SUM_RMUL; SUM_ADD; SUM_CONST;
      rh_primes_band_log_length; rh_primes_band_card];
    MAP_EVERY X_GEN_TAC [`j:idx`; `x:real^2`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`eta_r:real`; `B:real#real->bool`; `v:real`; `j:idx`;
                 `(x:real^2)$1`] RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SUPPORT) THEN
  ASM_REWRITE_TAC[RH_PRIMES_BAND_MEM_CARRIER; IN_REAL_INTERVAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `y:real`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `iv:real#real` STRIP_ASSUME_TAC)
       ASSUME_TAC))) THEN
  SUBGOAL_THEN `&0 < FST iv /\ FST iv < SND iv` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\iv:real#real.
                    if exp(log(FST iv) - &4 * eta_r) <= (x:real^2)$1 /\
                       x$1 <= exp(log(SND iv) + &4 * eta_r)
                    then f x else &0`; `B:real#real->bool`; `iv:real#real`]
         SUM_DELETE) THEN
  ASM_SMT_TAC[SUM_POS_LE; REAL_EXP_LOG; REAL_EXP_MONO_LE]]);;
