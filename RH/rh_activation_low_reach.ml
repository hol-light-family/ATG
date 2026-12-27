(* ========================================================================= *)
(* Reach of installed low sensors.                                           *)
(* rh_activation_low_sensors_reaches S a rho: near the band of the low       *)
(* signal a (log distance at most rho) some sensor of S on the signal of a   *)
(* reaches the destination depth of a. At large scales a covering band is    *)
(* reached by dividing by natural powers; reaching gives coverage; the low   *)
(* sensors of a resolution (all net tents of all low signals) reach every    *)
(* low signal at log distance eta_r^2.                                       *)
(*                                                                           *)
(*   RH_PRIMES_BAND_COVERS_EVENTUALLY   covering bands at large scales       *)
(*   rh_activation_low_sensors_reaches S a rho                               *)
(*                                    S reaches the low signal a             *)
(*   RH_ACTIVATION_LOW_SENSORS_REACHES_MONO, _COVERS                         *)
(*                                    more sensors still reach; reaching     *)
(*                                    gives coverage                         *)
(*   rh_activation_low_sensors_resolution_sensors eta_r J lows               *)
(*                                    the low sensors of a resolution        *)
(*   RH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACHES                            *)
(*                                    they reach every low signal            *)
(*                                                                           *)
(* Encoding (K = Q; RH/rh_comparison_low_signal.ml,                          *)
(* RH/rh_activation_low_net.ml, RH/rh_activation_extraction_cover.ml,        *)
(* RH/rh_activation_sensor_tent.ml).                                         *)
(*  - A digit prime is a prime q:num with rh_digit_prime q; a low signal is  *)
(*    a:rh_low with rh_low q Es a (Es the label set); the carrier of its     *)
(*    band, its signal and its destination depth are                         *)
(*    rh_primes_band_carrier (rh_low_big_s a), rh_low_x a, rh_low_v a.       *)
(*  - Sensors are S:(idx,int)rh_activation_sensors (labels idx,              *)
(*    coefficients int); that S has a sensor with signal z and tent t is     *)
(*    rh_activation_sensors_has S z t, the profile of a tent t is            *)
(*    rh_activation_tent_w t, and coverage is                                *)
(*    rh_activation_sensors_covers S z q v. A resolution is eta_r with       *)
(*    rh_activation_low_sensors_resolution eta_r; its index sets and tents   *)
(*    are rh_activation_low_sensors_resolution_index and                     *)
(*    rh_activation_low_sensors_resolution_tent.                             *)
(*  - The low signals are lows:idx->rh_low on a set J of idx; the index set  *)
(*    of their sensors is the idx format ixsigma J (\i. index of lows i) of  *)
(*    Tensor/tr_basic.ml: the sensor ij is the code ixpair i j, with the     *)
(*    components ixfst ij and ixsnd ij. The family is valid when J is FINITE *)
(*    and the low signals are valid:                                         *)
(*    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS; its index set, tents and *)
(*    signals are RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY.        *)
(*  - RH_PRIMES_BAND_COVERS_EVENTUALLY is stated for all x at least some x0. *)
(*    The logarithms are log at positive arguments (x in a band carrier and  *)
(*    y > 0 are positive).                                                   *)
(* The validity of the band, of the low signals and of the digit prime is a  *)
(* hypothesis where it is used.                                              *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_net.ml";;
needs "RH/rh_activation_extraction_cover.ml";;
needs "RH/rh_comparison_low_signal.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Covering bands at large scales.                                           *)
(* ------------------------------------------------------------------------- *)

let RH_PRIMES_BAND_COVERS_EVENTUALLY = prove
 (`!(B:real#real->bool) (q:real).
        rh_primes_band B /\ rh_primes_band_covers B q /\ &1 <= q
        ==> ?x0. !x. x0 <= x
                     ==> ?n. x / q pow n IN rh_primes_band_carrier B`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RH_PRIMES_BAND_IS_COMPACT) THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[REAL_BOUNDED_POS] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `c + &1` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  UNDISCH_TAC `rh_primes_band_covers B q` THEN
  REWRITE_TAC[rh_primes_band_covers] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `n:int`)] THEN
  DISJ_CASES_TAC(SPEC `n:int` INT_IMAGE) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x * q zpow &m`) THEN
    ASM_REWRITE_TAC[REAL_ZPOW_NUM] THEN
    MATCH_MP_TAC(TAUT `~p ==> p ==> q`) THEN
    MATCH_MP_TAC(REAL_ARITH `c + &1 <= x /\ x <= y ==> ~(abs y <= c)`) THEN
    ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    ASM_SMT_TAC[REAL_LE_LMUL; REAL_POW_LE_1];
    ASM_SMT_TAC[REAL_ZPOW_NEG; REAL_ZPOW_NUM; real_div]]);;

(* ------------------------------------------------------------------------- *)
(* Reach of sensors on a low signal.                                         *)
(* ------------------------------------------------------------------------- *)

let rh_activation_low_sensors_reaches = new_definition
 `rh_activation_low_sensors_reaches (S:rh_int_sensors)
                                    (a:rh_low) (rho:real) <=>
    !x. x IN rh_primes_band_carrier (rh_low_big_s a)
        ==> !y. &0 < y /\ abs(log y - log x) <= rho
                ==> ?t. rh_activation_sensors_has S (rh_low_x a) t /\
                        rh_low_v a * y <= rh_activation_tent_w t y`;;

let RH_ACTIVATION_LOW_SENSORS_REACHES_MONO = prove
 (`!(S:rh_int_sensors) (T':rh_int_sensors)
    (a:rh_low) (rho:real).
        rh_activation_low_sensors_reaches S a rho /\
        (!z t. rh_activation_sensors_has S z t
               ==> rh_activation_sensors_has T' z t)
        ==> rh_activation_low_sensors_reaches T' a rho`,
  REWRITE_TAC[rh_activation_low_sensors_reaches] THEN MESON_TAC[]);;

let RH_ACTIVATION_LOW_SENSORS_REACHES_COVERS = prove
 (`!(q:num) (Es:idx->bool) (S:rh_int_sensors) (a:rh_low)
    (rho:real).
        rh_digit_prime q /\ rh_low q Es a /\
        rh_activation_low_sensors_reaches S a rho /\ &0 <= rho
        ==> rh_activation_sensors_covers S (rh_low_x a) q (rh_low_v a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[rh_low; rh_activation_low_sensors_reaches;
              rh_activation_sensors_covers; rh_primes_band_fundamental] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`rh_low_big_s a`; `&q:real`]
         RH_PRIMES_BAND_COVERS_EVENTUALLY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2; rh_digit_prime];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The low sensors of a resolution.                                          *)
(* ------------------------------------------------------------------------- *)

let rh_activation_low_sensors_resolution_sensors = new_definition
 `rh_activation_low_sensors_resolution_sensors (eta_r:real) (J:idx->bool)
                                               (lows:idx->rh_low) =
    (rh_activation_sensors_mk
      (ixsigma J (\i. rh_activation_low_sensors_resolution_index eta_r
                        (rh_low_big_s (lows i))))
      (\ij. rh_activation_low_sensors_resolution_tent eta_r
              (rh_low_v (lows (ixfst ij))) (ixsnd ij))
      (\ij. rh_low_x (lows (ixfst ij))):rh_int_sensors)`;;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY = prove
 (`!(eta_r:real) (J:idx->bool) (lows:idx->rh_low).
        rh_activation_sensors_i
          (rh_activation_low_sensors_resolution_sensors eta_r J lows) =
        ixsigma J (\i. rh_activation_low_sensors_resolution_index eta_r
                         (rh_low_big_s (lows i))) /\
        rh_activation_sensors_tent
          (rh_activation_low_sensors_resolution_sensors eta_r J lows) =
        (\ij. rh_activation_low_sensors_resolution_tent eta_r
                (rh_low_v (lows (ixfst ij))) (ixsnd ij)) /\
        rh_activation_sensors_z
          (rh_activation_low_sensors_resolution_sensors eta_r J lows) =
        (\ij. rh_low_x (lows (ixfst ij)))`,
  REWRITE_TAC[rh_activation_low_sensors_resolution_sensors;
              rh_activation_sensors_i; rh_activation_sensors_tent;
              rh_activation_sensors_z]);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS = prove
 (`!(q:num) (Es:idx->bool) (eta_r:real) (J:idx->bool) (lows:idx->rh_low).
        rh_activation_low_sensors_resolution eta_r /\ FINITE J /\
        (!i. i IN J ==> rh_low q Es (lows i))
        ==> rh_activation_sensors
              (rh_activation_low_sensors_resolution_sensors eta_r J lows)`,
  ASM_SMT_TAC[rh_low; rh_activation_sensors;
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY; TR_BASIC_FINITE_IXSIGMA;
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_FINITE_INDEX; TR_BASIC_IN_IXSIGMA;
    TR_BASIC_IXPAIR; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_TENT]);;

let RH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACHES = prove
 (`!(q:num) (Es:idx->bool) (eta_r:real) (J:idx->bool) (lows:idx->rh_low) i.
        rh_activation_low_sensors_resolution eta_r /\ i IN J /\
        rh_low q Es (lows i)
        ==> rh_activation_low_sensors_reaches
              (rh_activation_low_sensors_resolution_sensors eta_r J lows)
              (lows i) (eta_r pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_low] THEN STRIP_TAC THEN
  REWRITE_TAC[rh_activation_low_sensors_reaches] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN X_GEN_TAC `y:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`eta_r:real`; `rh_low_big_s(lows (i:idx))`;
                 `rh_low_v(lows (i:idx))`; `x:real`; `y:real`]
         RH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rh_activation_low_sensors_resolution_tent eta_r
                (rh_low_v (lows (i:idx))) j` THEN
  ASM_REWRITE_TAC[rh_activation_sensors_has;
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY] THEN
  EXISTS_TAC `ixpair i j` THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXPAIR]);;
