(* ========================================================================= *)
(* The baseline for sensor prices: the curve of a piece of a sensor, the     *)
(* stage baseline (drifts of the shifted sheets and of the noise symbols,    *)
(* and the residuals of the nominal curves against the radial measures), and *)
(* the baseline of a scaled model.                                           *)
(*                                                                           *)
(*   beal_wp_mux_curve N P h tt gm i a     the curve of the piece a          *)
(*                                         : beal_sens_curve (a literal      *)
(*                                         tuple)                            *)
(*   beal_wp_mux_base_cost A J D N P h tt b mu                               *)
(*                                         the stage baseline                *)
(*   beal_wp_mux_baseline A J D N P h tt Z b                                 *)
(*                                         the baseline of the scaled model  *)
(*                                         Z : I->real                       *)
(* Theorems: BEAL_WP_MUX_CURVE_CLAUSES (the four components of the curve),   *)
(* BEAL_WP_MUX_BASE_COST_CONGR.                                              *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_power_sensors.ml for the protocol P,   *)
(* the pieces, the noise symbols and the levels).                            *)
(* - A curve is the tuple (H,Q,level,slope) of Beal/beal_sensor_curve.ml;    *)
(*   the curve of a piece is the LITERAL tuple with the lambda terms         *)
(*   \j:num. .., so that BEAL_WP_MUX_SCHED_PATH_CURVE                        *)
(*   (Beal/beal_sensor_formula_limit.ml) is an equation of tuples. gamma is  *)
(*   gm:num->real; the piece a is its code (a:idx in beal_wp_mux_piece P i)  *)
(*   and the noise symbol of i, j, a is ixpair i (ixpair (Ixn j) a).         *)
(* - The radial measures are a family of DENSITIES                           *)
(*   mu:beal_sector->real->real; the integral of f against the measure of    *)
(*   the sector si is beal_meas_integral_on (mu si) (:real) f (0 if not      *)
(*   integrable); the congruence for equality of measures is                 *)
(*   BEAL_WP_MUX_BASE_COST_CONGR. The sums over J, over the noise symbols    *)
(*   (beal_wp_mux_noise D N P), over D and over the pieces                   *)
(*   (beal_wp_mux_piece P i) are sum over the sets of idx (sum is 0 on an    *)
(*   infinite set with infinite support). The drift is                       *)
(*   beal_cone_env_drift A a (Beal/beal_cone_price.ml), up is beal_cone_up,  *)
(*   the atom is beal_cone_env_atom si X, the seed is beal_bose_seed b. The  *)
(*   nominal curves have gm = \j. &0.                                        *)
(* - The scaled model is Z:beal_sm (types K, B, I; validity                  *)
(*   beal_sm_scaled_model k v kappa Z is not needed by the definition); the  *)
(*   baseline is a representative of an asymptotic quantity, a sequence      *)
(*   I->real; the radial measure of the stage k at the sector si is          *)
(*   beal_lm_mu (beal_sm_lab Z k) si (beal_sm_b Z k) (Beal/beal_bose.ml).    *)
(* Inputs: Beal/beal_sensor_power_sensors.ml (beal_wp_mux_level, _height,    *)
(* _floor_score, _coeff_score, _noise, _piece), Beal/beal_sensor_curve.ml    *)
(* (:beal_sens_curve, beal_sens_curve_resid), Beal/beal_bose.ml (beal_lm_mu; *)
(* the file does not use the Bose laws), Beal/beal_scaled_model.ml           *)
(* (:beal_sm, beal_sm_lab, beal_sm_b), Beal/beal_cone_price.ml               *)
(* (beal_cone_env_drift).                                                    *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 5 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_power_sensors.ml";;
needs "Beal/beal_sensor_curve.ml";;
needs "Beal/beal_bose.ml";;
needs "Beal/beal_scaled_model.ml";;
needs "Beal/beal_cone_price.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let beal_wp_mux_curve = new_definition
 `beal_wp_mux_curve (N:num) (P:beal_wp_mux) (h:real) (tt:real)
                    (gm:num->real) (i:idx) (a:idx) =
    ((beal_wp_mux_height h tt,
      beal_wp_mux_floor_score P h tt i,
      (\j:num. beal_wp_mux_level N P h tt (ixpair i (ixpair (Ixn j) a))),
      (\j:num. beal_wp_mux_coeff_score P h tt i j + gm j)):beal_sens_curve)`;;

(* The components of the curve *)
let BEAL_WP_MUX_CURVE_CLAUSES = prove
 (`!(N:num) (P:beal_wp_mux) h tt gm i a.
        beal_sens_curve_h (beal_wp_mux_curve N P h tt gm i a) =
        beal_wp_mux_height h tt /\
        beal_sens_curve_q (beal_wp_mux_curve N P h tt gm i a) =
        beal_wp_mux_floor_score P h tt i /\
        (!j:num. beal_sens_curve_level (beal_wp_mux_curve N P h tt gm i a) j =
                 beal_wp_mux_level N P h tt (ixpair i (ixpair (Ixn j) a))) /\
        (!j:num. beal_sens_curve_slope (beal_wp_mux_curve N P h tt gm i a) j =
                 beal_wp_mux_coeff_score P h tt i j + gm j)`,
  REWRITE_TAC[beal_wp_mux_curve; BEAL_SENS_CURVE_TUPLE]);;

(* The stage baseline. Depends on the seed parameter and the radial          *)
(* measures                                                                  *)
let beal_wp_mux_base_cost = new_definition
 `beal_wp_mux_base_cost (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                        (P:beal_wp_mux) (h:real) (tt:real) (b:real)
                        (mu:beal_sector->real->real) =
    sum J (\s. beal_cone_env_drift A
                 (beal_cone_up (beal_wp_mux_off P s * (h * tt)))) +
    sum (beal_wp_mux_noise D N P)
        (\u. beal_cone_env_drift
               (beal_cone_env_atom (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
                                   (beal_bose_seed b))
               (beal_cone_up (beal_wp_mux_level N P h tt u))) +
    sum D (\i. sum (beal_wp_mux_piece P i)
                   (\a. beal_meas_integral_on
                          (mu (beal_wp_mux_piece_val a)) (:real)
                          (beal_sens_curve_resid N
                             (beal_wp_mux_curve N P h tt (\j:num. &0) i a))))`;;

(* The base cost depends on the measures up to equality of measures (the     *)
(* congruence of a functional of measures)                                   *)
let BEAL_WP_MUX_BASE_COST_CONGR = prove
 (`!A J D (N:num) (P:beal_wp_mux) h tt b mu mu'.
        (!si. beal_meas_eq (mu si) (mu' si))
        ==> beal_wp_mux_base_cost A J D N P h tt b mu =
            beal_wp_mux_base_cost A J D N P h tt b mu'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_base_cost] THEN
  SUBGOAL_THEN
   `!si f. beal_meas_integral_on ((mu:beal_sector->real->real) si) (:real) f =
           beal_meas_integral_on (mu' si) (:real) f`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SMT_TAC[BEAL_MEAS_EQ_INTEGRAL]);;

(* The baseline, possibly unbounded through zoom *)
let beal_wp_mux_baseline = new_definition
 `beal_wp_mux_baseline (A:beal_env) (J:idx->bool) (D:idx->bool) (N:num)
                       (P:beal_wp_mux) (h:real) (tt:real) (Z:beal_sm)
                       (b:I->real) =
    \k:I. beal_wp_mux_base_cost A J D N P h tt (b k)
            (\si. beal_lm_mu (beal_sm_lab Z k) si (beal_sm_b Z k))`;;

type_invention_error := false;;
