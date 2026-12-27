(* ========================================================================= *)
(* Reach of installed low sensors (general number field K).                  *)
(* erh_activation_low_sensors_reaches S a rho: near the band of the low      *)
(* signal a (log distance at most rho) some sensor of S on the signal of a   *)
(* reaches the destination depth of a. Reaching gives coverage; the low      *)
(* sensors of a resolution (all net tents of all low signals) reach every    *)
(* low signal at log distance eta_r^2.                                       *)
(*                                                                           *)
(* General version of RH/rh_activation_low_reach.ml, whose sensors and low   *)
(* signals have integer signals (K = Q).                                     *)
(*                                                                           *)
(*   erh_activation_low_sensors_reaches S a rho                              *)
(*                                    S reaches the low signal a             *)
(*   ERH_ACTIVATION_LOW_SENSORS_REACHES_MONO, _COVERS                        *)
(*                                    more sensors still reach; reaching     *)
(*                                    gives coverage                         *)
(*   erh_activation_low_sensors_resolution_sensors eta_r J lows              *)
(*                                    the low sensors of a resolution        *)
(*   ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACHES                           *)
(*                                    they reach every low signal            *)
(* The proof of ERH_ACTIVATION_LOW_SENSORS_REACHES_COVERS uses               *)
(* RH_PRIMES_BAND_COVERS_EVENTUALLY of RH/rh_activation_low_reach.ml,        *)
(* which does not depend on K.                                               *)
(*                                                                           *)
(* Encoding (RH/erh_comparison_low_signal.ml, RH/erh_primes_digit_defs.ml,   *)
(* RH/rh_activation_low_net.ml, RH/rh_activation_extraction_cover.ml,        *)
(* RH/rh_activation_sensor_tent.ml).                                         *)
(*  - The number field K is kh:A ring, O_K is ring_of_integers kh; a digit   *)
(*    prime is Q:(A)erh_digit_prime_data with erh_digit_prime kh Q; a low    *)
(*    signal is a:(A)erh_low with erh_low kh Q Es a (Es the label set); the  *)
(*    carrier of its band, its signal and its destination depth are          *)
(*    rh_primes_band_carrier (erh_low_big_s a), erh_low_x a, erh_low_v a.    *)
(*    erh_activation_low_sensors_reaches uses neither K nor Q, so they are   *)
(*    not arguments.                                                         *)
(*  - Sensors are S:(idx,A)rh_activation_sensors (labels idx, coefficients   *)
(*    of type A; that they are over O_K is                                   *)
(*    rh_activation_sensors_over (ring_of_integers kh) Es); that S has a     *)
(*    sensor with signal z and tent t is rh_activation_sensors_has S z t,    *)
(*    the profile of a tent t is rh_activation_tent_w t, and coverage is     *)
(*    rh_activation_sensors_covers S z q v. A resolution is eta_r with       *)
(*    rh_activation_low_sensors_resolution eta_r; its index sets and tents   *)
(*    are rh_activation_low_sensors_resolution_index and                     *)
(*    rh_activation_low_sensors_resolution_tent.                             *)
(*  - The low signals are lows:idx->(A)erh_low on a set J of idx; the index  *)
(*    set of their sensors is the idx format ixsigma J (\i. index of         *)
(*    lows i) of Tensor/tr_basic.ml: the sensor ij is the code ixpair i j,   *)
(*    with the components ixfst ij and ixsnd ij. The family is over O_K      *)
(*    when J is FINITE and the low signals are valid:                        *)
(*    ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS; its index set, tents    *)
(*    and signals are ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY.   *)
(*  - The logarithms are log at positive arguments (x in a band carrier and  *)
(*    y > 0 are positive).                                                   *)
(* The validity of the low signals and of the digit prime is a hypothesis    *)
(* where it is used.                                                         *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_activation_low_net.ml";;
needs "RH/rh_activation_extraction_cover.ml";;
needs "RH/erh_comparison_low_signal.ml";;
needs "RH/rh_activation_low_reach.ml";;
needs "RH/rh_activation_sensor_defs.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Reaching a low signal.                                                    *)
(* ------------------------------------------------------------------------- *)

let erh_activation_low_sensors_reaches = new_definition
 `erh_activation_low_sensors_reaches (S:(idx,A)rh_activation_sensors)
                                     (a:(A)erh_low) (rho:real) <=>
    !x. x IN rh_primes_band_carrier (erh_low_big_s a)
        ==> !y. &0 < y /\ abs(log y - log x) <= rho
                ==> ?t. rh_activation_sensors_has S (erh_low_x a) t /\
                        erh_low_v a * y <= rh_activation_tent_w t y`;;

let ERH_ACTIVATION_LOW_SENSORS_REACHES_MONO = prove
 (`!(S:(idx,A)rh_activation_sensors) (T':(idx,A)rh_activation_sensors)
    (a:(A)erh_low) (rho:real).
        erh_activation_low_sensors_reaches S a rho /\
        (!z t. rh_activation_sensors_has S z t
               ==> rh_activation_sensors_has T' z t)
        ==> erh_activation_low_sensors_reaches T' a rho`,
  REWRITE_TAC[erh_activation_low_sensors_reaches] THEN MESON_TAC[]);;

let ERH_ACTIVATION_LOW_SENSORS_REACHES_COVERS = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) (Es:idx->bool)
    (S:(idx,A)rh_activation_sensors) (a:(A)erh_low) (rho:real).
        erh_digit_prime kh Q /\ erh_low kh Q Es a /\
        erh_activation_low_sensors_reaches S a rho /\ &0 <= rho
        ==> rh_activation_sensors_covers S (erh_low_x a) (erh_digit_prime_q Q)
              (erh_low_v a)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[erh_low; erh_activation_low_sensors_reaches;
              rh_activation_sensors_covers; rh_primes_band_fundamental] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`erh_low_big_s (a:(A)erh_low)`;
                 `&(erh_digit_prime_q (Q:(A)erh_digit_prime_data)):real`]
         RH_PRIMES_BAND_COVERS_EVENTUALLY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[PRIME_GE_2; ERH_DIGIT_PRIME_PRIME_Q];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The low sensors of a resolution.                                          *)
(* ------------------------------------------------------------------------- *)

let erh_activation_low_sensors_resolution_sensors = new_definition
 `erh_activation_low_sensors_resolution_sensors (eta_r:real) (J:idx->bool)
                                                (lows:idx->(A)erh_low) =
    (rh_activation_sensors_mk
      (ixsigma J (\i. rh_activation_low_sensors_resolution_index eta_r
                        (erh_low_big_s (lows i))))
      (\ij. rh_activation_low_sensors_resolution_tent eta_r
              (erh_low_v (lows (ixfst ij))) (ixsnd ij))
      (\ij. erh_low_x (lows (ixfst ij))):(idx,A)rh_activation_sensors)`;;

let ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY = prove
 (`!(eta_r:real) (J:idx->bool) (lows:idx->(A)erh_low).
        rh_activation_sensors_i
          (erh_activation_low_sensors_resolution_sensors eta_r J lows) =
        ixsigma J (\i. rh_activation_low_sensors_resolution_index eta_r
                         (erh_low_big_s (lows i))) /\
        rh_activation_sensors_tent
          (erh_activation_low_sensors_resolution_sensors eta_r J lows) =
        (\ij. rh_activation_low_sensors_resolution_tent eta_r
                (erh_low_v (lows (ixfst ij))) (ixsnd ij)) /\
        rh_activation_sensors_z
          (erh_activation_low_sensors_resolution_sensors eta_r J lows) =
        (\ij. erh_low_x (lows (ixfst ij)))`,
  REWRITE_TAC[erh_activation_low_sensors_resolution_sensors;
              rh_activation_sensors_i; rh_activation_sensors_tent;
              rh_activation_sensors_z]);;

let ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) (Es:idx->bool) (eta_r:real)
    (J:idx->bool) (lows:idx->(A)erh_low).
        rh_activation_low_sensors_resolution eta_r /\ FINITE J /\
        (!i. i IN J ==> erh_low kh Q Es (lows i))
        ==> rh_activation_sensors_over (ring_of_integers kh) Es
              (erh_activation_low_sensors_resolution_sensors eta_r J lows)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_low] THEN
  ASM_SMT_TAC[rh_activation_sensors_over; rh_activation_sensors;
    ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY; TR_BASIC_FINITE_IXSIGMA;
    RH_ACTIVATION_LOW_SENSORS_RESOLUTION_FINITE_INDEX; TR_BASIC_IN_IXSIGMA;
    TR_BASIC_IXPAIR; RH_ACTIVATION_LOW_SENSORS_RESOLUTION_TENT; erh_width_le]);;

let ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACHES = prove
 (`!(kh:A ring) (Q:(A)erh_digit_prime_data) (Es:idx->bool) (eta_r:real)
    (J:idx->bool) (lows:idx->(A)erh_low) i.
        rh_activation_low_sensors_resolution eta_r /\ i IN J /\
        erh_low kh Q Es (lows i)
        ==> erh_activation_low_sensors_reaches
              (erh_activation_low_sensors_resolution_sensors eta_r J lows)
              (lows i) (eta_r pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[erh_low] THEN STRIP_TAC THEN
  REWRITE_TAC[erh_activation_low_sensors_reaches] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN X_GEN_TAC `y:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`eta_r:real`; `erh_low_big_s((lows:idx->(A)erh_low) (i:idx))`;
                 `erh_low_v((lows:idx->(A)erh_low) (i:idx))`; `x:real`; `y:real`]
         RH_ACTIVATION_LOW_SENSORS_RESOLUTION_REACH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:idx` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `rh_activation_low_sensors_resolution_tent eta_r
                (erh_low_v ((lows:idx->(A)erh_low) (i:idx))) j` THEN
  ASM_REWRITE_TAC[rh_activation_sensors_has;
    ERH_ACTIVATION_LOW_SENSORS_RESOLUTION_SENSORS_APPLY] THEN
  EXISTS_TAC `ixpair (i:idx) j` THEN
  ASM_REWRITE_TAC[TR_BASIC_IXPAIR_IN_IXSIGMA; TR_BASIC_IXPAIR]);;
