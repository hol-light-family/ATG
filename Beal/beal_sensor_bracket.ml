(* ========================================================================= *)
(* The bracket estimate as an internal interface: a schedule (the parameters *)
(* h, delta, beta of the sensor formula), its slopes, targets, ports, curves *)
(* and depths at a finite spacing T, the bookkeeping conditions, the slot    *)
(* errors, a concrete sensor realization (a run) in a scaled model, and the  *)
(* proposition that the raw cost of a run is bracketed by the slot errors.   *)
(*                                                                           *)
(*   the core piece of a sensor    beal_wp_mux_core P i : idx (a piece code) *)
(*   a schedule                    :beal_wp_mux_sched, the tuple (h,de,be),  *)
(*                                 validity beal_wp_mux_sched S              *)
(*   its components                beal_wp_mux_sched_h S, _delta S, _beta S  *)
(*   h is positive                 BEAL_WP_MUX_SCHED_POS                     *)
(*   the slopes                    beal_wp_mux_sched_gamma k v kappa P S i j *)
(*                                 beal_wp_mux_sched_eta S i j               *)
(*   the target                    beal_wp_mux_sched_target k v kappa P S    *)
(*                                   i j                                     *)
(*   the raise at s                beal_wp_mux_sched_raise_by P S tt s       *)
(*   the port                      beal_wp_mux_sched_port P S tt i           *)
(*                                 : beal_sens_port (a literal pair)         *)
(*   the curve                     beal_wp_mux_sched_curve k v kappa N P S   *)
(*                                   tt i a : beal_sens_curve                *)
(*   the depth                     beal_wp_mux_sched_depth k v kappa N P S   *)
(*                                   tt lower i j : real->real               *)
(*   the bookkeeping conditions    beal_wp_mux_sched_ok k v kappa D N P S tt *)
(*   their projections             BEAL_WP_MUX_SCHED_OK_T_POS, _SCORE_GT,    *)
(*                                 _CURVE, _NOMINAL, _PORT, _WINDOW,         *)
(*                                 _EXTERIOR                                 *)
(*   the slot error                beal_wp_mux_sched_slot_err k v kappa N P  *)
(*                                   S tt lower i j                          *)
(*   the error                     beal_wp_mux_sched_error k v kappa J D N P *)
(*                                   S tt lower                              *)
(*   a run                         :beal_wp_mux_run, the tuple               *)
(*                                 (live,b,F,e,sigma,z), validity            *)
(*                                 beal_wp_mux_run k v kappa A J D N P S tt  *)
(*                                   Z R                                     *)
(*   its components                beal_wp_mux_run_live R, _b R, _f R, _e R, *)
(*                                 _sigma R, _z R                            *)
(*   the conditions on a run       BEAL_WP_MUX_RUN_OK, _SCALE, _FIELD, _E,   *)
(*                                 _SIGMA, _EMB, _Z, _AV                     *)
(*   the raw cost                  beal_wp_mux_run_raw k A J D N P S tt Z R  *)
(*                                 : I->real                                 *)
(*   the protocol price            beal_wp_mux_run_protocol k v kappa A J D  *)
(*                                   N P S Z R : real                        *)
(*   the backing                   beal_wp_mux_run_backing k v kappa A J D N *)
(*                                   P S tt Z R : I->real                    *)
(*   the bracket                   beal_wp_mux_run_bracket k v kappa A J D N *)
(*                                   P S tt Z R                              *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_power_sensors.ml for the protocol, the *)
(* pieces, terms and noise symbols; of Beal/beal_sensor_formula.ml for the   *)
(* raw cost, F, e, sigma, z).                                                *)
(* - ARGUMENT ORDER of every constant of this file and of the files on runs  *)
(*   (Beal/beal_sensor_readings.ml, Beal/beal_sensor_phase.ml, ..): of the   *)
(*   list  k v kappa A J D N P S tt Z R  those that the definition needs, in *)
(*   this order, then the other arguments. (S is the schedule, tt the        *)
(*   spacing T, Z the scaled model, R the run.)                              *)
(* - A schedule is the tuple S = (h,de,be) :                                 *)
(*   real#(idx->real)#(idx->num->real) with beal_wp_mux_sched S <=> &0 < h;  *)
(*   its validity does not involve P, v, kappa. de and be are only applied:  *)
(*   not normalized; every definition looks at them on D and the slots only. *)
(*   The components of a literal tuple: BEAL_WP_MUX_SCHED_TUPLE.             *)
(* - The indices j are j:num with j < N, j < N + 1; as a real number j is    *)
(*   &j. The core piece is the code beal_wp_mux_piece_mk of the subsector J  *)
(*   of the cut of the window (BEAL_WP_MUX_CORE, _CORE_VAL); a piece of the  *)
(*   sensor i is a code a IN beal_wp_mux_piece P i, and that it is not the   *)
(*   core piece is ~(a = beal_wp_mux_core P i) (the coding is injective).    *)
(* - beal_wp_mux_sched_port is the LITERAL pair of lambda terms;             *)
(*   beal_wp_mux_sched_curve is beal_wp_mux_curve at the slopes              *)
(*   beal_wp_mux_sched_gamma k v kappa P S i; the nominal curve is           *)
(*   beal_wp_mux_curve at the slopes \j. &0; the integral of a slot error is *)
(*   beal_meas_integral_on beal_prof_log_haar (:real) (0 if not integrable); *)
(*   the sums are sum J, sum D, sum {j | j < N}.                             *)
(* - beal_wp_mux_sched_ok is the conjunction of seven conditions, with one   *)
(*   projection each.                                                        *)
(* - A run is the tuple                                                      *)
(*   R = (live,b,F,e,sigma,z) : bool#(I->real)#(A)ring#(K->A)#(A->B)#        *)
(*   (I->idx->idx->B) (the field F is the ring F:A ring; type variables K,   *)
(*   A, B, I). Its validity predicate beal_wp_mux_run k v kappa A J D N P S  *)
(*   tt Z R is the conjunction of the conditions on the run                  *)
(*   (BEAL_WP_MUX_RUN_OK, _SCALE, _FIELD, _E, _SIGMA, _EMB, _Z, _AV) AND OF  *)
(*   THE TYPING OF ITS PARAMETERS: beal_wp_mux k A J D N P,                  *)
(*   beal_wp_mux_sched S, beal_sm_scaled_model k v kappa Z                   *)
(*   (BEAL_WP_MUX_RUN_MUX, _SCHED, _SM). So a statement about a run has ONE  *)
(*   hypothesis for it (as beal_sm_realizes_profile contains the world);     *)
(*   finiteness of J, D and of the carrier of A is NOT part of it (it is a   *)
(*   hypothesis where a statement needs it). The validity of a literal       *)
(*   tuple: BEAL_WP_MUX_RUN_MK (its components: BEAL_WP_MUX_RUN_TUPLE).      *)
(* - The asymptotic quantities are sequences I->real.                        *)
(*   beal_wp_mux_run_backing has the shape of beal_wp_mux_base_cost          *)
(*   (Beal/beal_sensor_baseline.ml) summand by summand, with the actual      *)
(*   curves in place of the nominal ones (BEAL_WP_MUX_RUN_ADJUSTMENT_EQ of   *)
(*   Beal/beal_sensor_formula_limit.ml subtracts them termwise). The bracket *)
(*   is the conjunction of two beal_asym_le (beal_sm_u Z); a constant a is   *)
(*   \i. a; the two errors are beal_wp_mux_sched_error at lower = T and at   *)
(*   lower = F.                                                              *)
(* Theorems: the components of the tuples (BEAL_WP_MUX_SCHED_TUPLE,          *)
(* BEAL_WP_MUX_RUN_TUPLE), the projections of beal_wp_mux_sched,             *)
(* beal_wp_mux_sched_ok and beal_wp_mux_run, BEAL_WP_MUX_CORE, _CORE_VAL,    *)
(* the unfoldings BEAL_WP_MUX_SCHED_PORT_CLAUSES, _SCHED_CURVE_CLAUSES,      *)
(* BEAL_WP_MUX_RUN_RAW_APPLY, and the validity of a                          *)
(* literal tuple BEAL_WP_MUX_RUN_MK.                                         *)
(* Inputs: Beal/beal_sensor_formula.ml (beal_wp_mux_raw; through it          *)
(* beal_wp_mux_cost, beal_wp_mux_curve, _level, _score, _rig),               *)
(* Beal/beal_sensor_port.ml (ports, depth).                                  *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 53 of the 54 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_formula.ml";;
needs "Beal/beal_sensor_port.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The core piece of a sensor.                                               *)
(* ------------------------------------------------------------------------- *)

(* The core piece: the piece J of the cut of the window, as a code *)
let beal_wp_mux_core = new_definition
 `beal_wp_mux_core (P:beal_wp_mux) (i:idx) =
    beal_wp_mux_piece_mk (beal_cut_j (beal_wp_win_cut (beal_wp_mux_win P i)))`;;

(* The core piece is a piece of the sensor *)
let BEAL_WP_MUX_CORE = prove
 (`!(P:beal_wp_mux) i. beal_wp_mux_core P i IN beal_wp_mux_piece P i`,
  REWRITE_TAC[beal_wp_mux_core; BEAL_WP_MUX_PIECE_CORE]);;

let BEAL_WP_MUX_CORE_VAL = prove
 (`!(P:beal_wp_mux) i.
        beal_wp_mux_piece_val (beal_wp_mux_core P i) =
        beal_cut_j (beal_wp_win_cut (beal_wp_mux_win P i))`,
  REWRITE_TAC[beal_wp_mux_core; BEAL_WP_MUX_PIECE_VAL_MK]);;

(* ------------------------------------------------------------------------- *)
(* A schedule: the tuple (h,delta,beta).                                     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_wp_mux_sched",`:real#(idx->real)#(idx->num->real)`);;

let beal_wp_mux_sched_h = new_definition
 `beal_wp_mux_sched_h (S:beal_wp_mux_sched) = FST S`;;

let beal_wp_mux_sched_delta = new_definition
 `beal_wp_mux_sched_delta (S:beal_wp_mux_sched) = FST(SND S)`;;

let beal_wp_mux_sched_beta = new_definition
 `beal_wp_mux_sched_beta (S:beal_wp_mux_sched) = SND(SND S)`;;

(* The components of a literal tuple *)
let BEAL_WP_MUX_SCHED_TUPLE = prove
 (`!(h:real) (de:idx->real) (be:idx->num->real).
        beal_wp_mux_sched_h (h,de,be) = h /\
        beal_wp_mux_sched_delta (h,de,be) = de /\
        beal_wp_mux_sched_beta (h,de,be) = be`,
  REWRITE_TAC[beal_wp_mux_sched_h; beal_wp_mux_sched_delta;
              beal_wp_mux_sched_beta]);;

(* Validity: h is positive *)
let beal_wp_mux_sched = new_definition
 `beal_wp_mux_sched (S:beal_wp_mux_sched) <=> &0 < beal_wp_mux_sched_h S`;;

let BEAL_WP_MUX_SCHED_POS = prove
 (`!S. beal_wp_mux_sched S ==> &0 < beal_wp_mux_sched_h S`,
  REWRITE_TAC[beal_wp_mux_sched]);;

let beal_wp_mux_sched_gamma = new_definition
 `beal_wp_mux_sched_gamma (k:K ring) (v:K->bool) (kappa:real)
                          (P:beal_wp_mux) (S:beal_wp_mux_sched) (i:idx)
                          (j:num) =
    beal_wp_mux_sched_beta S i j +
    beal_wp_win_slope k (beal_wp_mux_win P i) v kappa`;;

let beal_wp_mux_sched_eta = new_definition
 `beal_wp_mux_sched_eta (S:beal_wp_mux_sched) (i:idx) (j:num) =
    beal_wp_mux_sched_beta S i j - beal_wp_mux_sched_delta S i`;;

let beal_wp_mux_sched_target = new_definition
 `beal_wp_mux_sched_target (k:K ring) (v:K->bool) (kappa:real)
                           (P:beal_wp_mux) (S:beal_wp_mux_sched) (i:idx)
                           (j:num) =
    beal_band_lid (beal_wp_mux_band P i j) (&0) (beal_wp_mux_top P i j)
      (beal_wp_mux_sched_delta S i +
       beal_wp_win_slope k (beal_wp_mux_win P i) v kappa)`;;

let beal_wp_mux_sched_raise_by = new_definition
 `beal_wp_mux_sched_raise_by (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                             (s:idx) =
    beal_wp_mux_off P s * (beal_wp_mux_sched_h S * tt)`;;

(* The port: a literal pair *)
let beal_wp_mux_sched_port = new_definition
 `beal_wp_mux_sched_port (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                         (i:idx) =
    (((\j:num. (beal_wp_mux_start P i - &j) * (beal_wp_mux_sched_h S * tt)),
      (\j:num. beal_wp_mux_coeff_score P (beal_wp_mux_sched_h S) tt i j +
               beal_wp_mux_sched_eta S i j)):beal_sens_port)`;;

(* The levels and the slopes of the port *)
let BEAL_WP_MUX_SCHED_PORT_CLAUSES = prove
 (`!(P:beal_wp_mux) S tt i.
        (!j:num. beal_sens_port_level (beal_wp_mux_sched_port P S tt i) j =
                 (beal_wp_mux_start P i - &j) * (beal_wp_mux_sched_h S * tt)) /\
        (!j:num. beal_sens_port_slope (beal_wp_mux_sched_port P S tt i) j =
                 beal_wp_mux_coeff_score P (beal_wp_mux_sched_h S) tt i j +
                 beal_wp_mux_sched_eta S i j)`,
  REWRITE_TAC[beal_wp_mux_sched_port; BEAL_SENS_PORT_TUPLE]);;

let beal_wp_mux_sched_curve = new_definition
 `beal_wp_mux_sched_curve (k:K ring) (v:K->bool) (kappa:real) (N:num)
                          (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                          (i:idx) (a:idx) =
    beal_wp_mux_curve N P (beal_wp_mux_sched_h S) tt
      (beal_wp_mux_sched_gamma k v kappa P S i) i a`;;

(* The components of the curve *)
let BEAL_WP_MUX_SCHED_CURVE_CLAUSES = prove
 (`!(k:K ring) v kappa (N:num) P S tt i a.
        beal_sens_curve_h (beal_wp_mux_sched_curve k v kappa N P S tt i a) =
        beal_wp_mux_height (beal_wp_mux_sched_h S) tt /\
        beal_sens_curve_q (beal_wp_mux_sched_curve k v kappa N P S tt i a) =
        beal_wp_mux_floor_score P (beal_wp_mux_sched_h S) tt i /\
        (!j:num. beal_sens_curve_level
                   (beal_wp_mux_sched_curve k v kappa N P S tt i a) j =
                 beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt
                                   (ixpair i (ixpair (Ixn j) a))) /\
        (!j:num. beal_sens_curve_slope
                   (beal_wp_mux_sched_curve k v kappa N P S tt i a) j =
                 beal_wp_mux_coeff_score P (beal_wp_mux_sched_h S) tt i j +
                 beal_wp_mux_sched_gamma k v kappa P S i j)`,
  REWRITE_TAC[beal_wp_mux_sched_curve; BEAL_WP_MUX_CURVE_CLAUSES]);;

let beal_wp_mux_sched_depth = new_definition
 `beal_wp_mux_sched_depth (k:K ring) (v:K->bool) (kappa:real) (N:num)
                          (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                          (lower:bool) (i:idx) (j:num) =
    beal_sens_port_depth N (beal_wp_mux_sched_port P S tt i)
      (beal_wp_mux_sched_curve k v kappa N P S tt i (beal_wp_mux_core P i))
      lower j`;;

(* ------------------------------------------------------------------------- *)
(* The bookkeeping conditions, ensured by taking T sufficiently large.       *)
(* ------------------------------------------------------------------------- *)

let beal_wp_mux_sched_ok = new_definition
 `beal_wp_mux_sched_ok (k:K ring) (v:K->bool) (kappa:real) (D:idx->bool)
                       (N:num) (P:beal_wp_mux) (S:beal_wp_mux_sched)
                       (tt:real) <=>
    &0 < tt /\
    (!i t. i IN D /\ t IN beal_wp_mux_term N P i
           ==> beal_wp_mux_floor_score P (beal_wp_mux_sched_h S) tt i <
               beal_wp_mux_score P (beal_wp_mux_sched_h S) tt
                 (beal_wp_mux_sched_delta S) (beal_wp_mux_sched_beta S) i t) /\
    (!i a. i IN D /\ a IN beal_wp_mux_piece P i
           ==> beal_sens_curve_valid N
                 (beal_wp_mux_sched_curve k v kappa N P S tt i a)) /\
    (!i a. i IN D /\ a IN beal_wp_mux_piece P i
           ==> beal_sens_curve_valid N
                 (beal_wp_mux_curve N P (beal_wp_mux_sched_h S) tt
                                    (\j:num. &0) i a)) /\
    (!i. i IN D
         ==> beal_sens_port_valid N (beal_wp_mux_sched_port P S tt i)) /\
    (!lower i (j:num).
         i IN D /\ j < N
         ==> beal_prof_window (&0)
               (beal_wp_mux_sched_depth k v kappa N P S tt lower i j)) /\
    (!i (j:num) a.
         i IN D /\ j < N /\ a IN beal_wp_mux_piece P i /\
         ~(a = beal_wp_mux_core P i)
         ==> !r. &0 < r
                 ==> beal_sens_curve_cap N
                       (beal_wp_mux_sched_curve k v kappa N P S tt i a) r <=
                     beal_sens_port_line (beal_wp_mux_sched_port P S tt i)
                                         j r)`;;

let BEAL_WP_MUX_SCHED_OK_T_POS = prove
 (`!(k:K ring) v kappa D (N:num) P S tt.
        beal_wp_mux_sched_ok k v kappa D N P S tt ==> &0 < tt`,
  SIMP_TAC[beal_wp_mux_sched_ok]);;

let BEAL_WP_MUX_SCHED_OK_SCORE_GT = prove
 (`!(k:K ring) v kappa D (N:num) P S tt i t.
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        i IN D /\ t IN beal_wp_mux_term N P i
        ==> beal_wp_mux_floor_score P (beal_wp_mux_sched_h S) tt i <
            beal_wp_mux_score P (beal_wp_mux_sched_h S) tt
              (beal_wp_mux_sched_delta S) (beal_wp_mux_sched_beta S) i t`,
  SIMP_TAC[beal_wp_mux_sched_ok]);;

let BEAL_WP_MUX_SCHED_OK_CURVE = prove
 (`!(k:K ring) v kappa D (N:num) P S tt i a.
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        i IN D /\ a IN beal_wp_mux_piece P i
        ==> beal_sens_curve_valid N
              (beal_wp_mux_sched_curve k v kappa N P S tt i a)`,
  SIMP_TAC[beal_wp_mux_sched_ok]);;

let BEAL_WP_MUX_SCHED_OK_NOMINAL = prove
 (`!(k:K ring) v kappa D (N:num) P S tt i a.
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        i IN D /\ a IN beal_wp_mux_piece P i
        ==> beal_sens_curve_valid N
              (beal_wp_mux_curve N P (beal_wp_mux_sched_h S) tt
                                 (\j:num. &0) i a)`,
  SIMP_TAC[beal_wp_mux_sched_ok]);;

let BEAL_WP_MUX_SCHED_OK_PORT = prove
 (`!(k:K ring) v kappa D (N:num) P S tt i.
        beal_wp_mux_sched_ok k v kappa D N P S tt /\ i IN D
        ==> beal_sens_port_valid N (beal_wp_mux_sched_port P S tt i)`,
  SIMP_TAC[beal_wp_mux_sched_ok]);;

let BEAL_WP_MUX_SCHED_OK_WINDOW = prove
 (`!(k:K ring) v kappa D (N:num) P S tt lower i (j:num).
        beal_wp_mux_sched_ok k v kappa D N P S tt /\ i IN D /\ j < N
        ==> beal_prof_window (&0)
              (beal_wp_mux_sched_depth k v kappa N P S tt lower i j)`,
  SIMP_TAC[beal_wp_mux_sched_ok]);;

let BEAL_WP_MUX_SCHED_OK_EXTERIOR = prove
 (`!(k:K ring) v kappa D (N:num) P S tt i (j:num) a r.
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        i IN D /\ j < N /\ a IN beal_wp_mux_piece P i /\
        ~(a = beal_wp_mux_core P i) /\ &0 < r
        ==> beal_sens_curve_cap N
              (beal_wp_mux_sched_curve k v kappa N P S tt i a) r <=
            beal_sens_port_line (beal_wp_mux_sched_port P S tt i) j r`,
  ASM_SMT_TAC[beal_wp_mux_sched_ok]);;

(* ------------------------------------------------------------------------- *)
(* The slot errors.                                                          *)
(* ------------------------------------------------------------------------- *)

let beal_wp_mux_sched_slot_err = new_definition
 `beal_wp_mux_sched_slot_err (k:K ring) (v:K->bool) (kappa:real) (N:num)
                             (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                             (lower:bool) (i:idx) (j:num) =
    beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut (beal_wp_mux_win P i))) *
    beal_meas_integral_on beal_prof_log_haar (:real)
      (\r. abs(beal_wp_mux_sched_depth k v kappa N P S tt lower i j r -
               beal_wp_mux_sched_target k v kappa P S i j r))`;;

let beal_wp_mux_sched_error = new_definition
 `beal_wp_mux_sched_error (k:K ring) (v:K->bool) (kappa:real) (J:idx->bool)
                          (D:idx->bool) (N:num) (P:beal_wp_mux)
                          (S:beal_wp_mux_sched) (tt:real) (lower:bool) =
    sum J (\s:idx.
      sum D (\i.
        sum {j:num | j < N}
            (\j. beal_wp_mux_sched_slot_err k v kappa N P S tt lower i j)))`;;

(* ------------------------------------------------------------------------- *)
(* A run: a concrete sensor realization. The tuple (live,b,F,e,sigma,z).     *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_wp_mux_run",
 `:bool#(I->real)#(A)ring#(K->A)#(A->B)#(I->idx->idx->B)`);;

let beal_wp_mux_run_live = new_definition
 `beal_wp_mux_run_live (R:beal_wp_mux_run) = FST R`;;

let beal_wp_mux_run_b = new_definition
 `beal_wp_mux_run_b (R:beal_wp_mux_run) = FST(SND R)`;;

(* The field F, a ring (its conditions: BEAL_WP_MUX_RUN_FIELD) *)
let beal_wp_mux_run_f = new_definition
 `beal_wp_mux_run_f (R:beal_wp_mux_run) = FST(SND(SND R))`;;

let beal_wp_mux_run_e = new_definition
 `beal_wp_mux_run_e (R:beal_wp_mux_run) = FST(SND(SND(SND R)))`;;

let beal_wp_mux_run_sigma = new_definition
 `beal_wp_mux_run_sigma (R:beal_wp_mux_run) = FST(SND(SND(SND(SND R))))`;;

let beal_wp_mux_run_z = new_definition
 `beal_wp_mux_run_z (R:beal_wp_mux_run) = SND(SND(SND(SND(SND R))))`;;

(* The components of a literal tuple *)
let BEAL_WP_MUX_RUN_TUPLE = prove
 (`!live (b:I->real) (ka:A ring) (e:K->A) (sg:A->B) (z:I->idx->idx->B).
        beal_wp_mux_run_live (live,b,ka,e,sg,z) = live /\
        beal_wp_mux_run_b (live,b,ka,e,sg,z) = b /\
        beal_wp_mux_run_f (live,b,ka,e,sg,z) = ka /\
        beal_wp_mux_run_e (live,b,ka,e,sg,z) = e /\
        beal_wp_mux_run_sigma (live,b,ka,e,sg,z) = sg /\
        beal_wp_mux_run_z (live,b,ka,e,sg,z) = z`,
  REWRITE_TAC[beal_wp_mux_run_live; beal_wp_mux_run_b; beal_wp_mux_run_f;
              beal_wp_mux_run_e; beal_wp_mux_run_sigma; beal_wp_mux_run_z]);;

(* Validity: the typing of the parameters (BEAL_WP_MUX_RUN_MUX, _SCHED, _SM) *)
(* and the conditions BEAL_WP_MUX_RUN_OK, _SCALE, _FIELD, _E, _SIGMA, _EMB,  *)
(* _Z, _AV                                                                   *)
let beal_wp_mux_run = new_definition
 `beal_wp_mux_run (k:K ring) (v:K->bool) (kappa:real) (A:beal_env)
                  (J:idx->bool) (D:idx->bool) (N:num) (P:beal_wp_mux)
                  (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                  (R:beal_wp_mux_run) <=>
    beal_wp_mux k A J D N P /\
    beal_wp_mux_sched S /\
    beal_sm_scaled_model k v kappa Z /\
    beal_wp_mux_sched_ok k v kappa D N P S tt /\
    (?g. &0 < g /\ !i. beal_sm_b Z i = g * beal_wp_mux_run_b R i) /\
    algebraically_closed_field (beal_wp_mux_run_f R) /\
    ring_char (beal_wp_mux_run_f R) = 0 /\
    ring_homomorphism (k,beal_wp_mux_run_f R) (beal_wp_mux_run_e R) /\
    ring_homomorphism (beal_wp_mux_run_f R,beal_sm_ring Z)
                      (beal_wp_mux_run_sigma R) /\
    (!x. x IN ring_carrier k
         ==> beal_wp_mux_run_sigma R (beal_wp_mux_run_e R x) =
             beal_sm_emb Z x) /\
    (!i s t. s IN D /\ t IN beal_wp_mux_term N P s
             ==> beal_wp_mux_run_z R i s t IN ring_carrier (beal_sm_ring Z)) /\
    (!i s t. s IN D /\ t IN beal_wp_mux_term N P s
             ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                                 (beal_wp_mux_run_z R i s t) =
                 exp(--(beal_wp_mux_score P (beal_wp_mux_sched_h S) tt
                          (beal_wp_mux_sched_delta S)
                          (beal_wp_mux_sched_beta S) s t /
                        beal_sm_b Z i)))`;;

(* The validity of a literal tuple *)
let BEAL_WP_MUX_RUN_MK = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) live b (ka:A ring)
    e sg z.
        beal_wp_mux_run k v kappa A J D N P S tt Z (live,b,ka,e,sg,z) <=>
        beal_wp_mux k A J D N P /\
        beal_wp_mux_sched S /\
        beal_sm_scaled_model k v kappa Z /\
        beal_wp_mux_sched_ok k v kappa D N P S tt /\
        (?g. &0 < g /\ !i. beal_sm_b Z i = g * b i) /\
        algebraically_closed_field ka /\
        ring_char ka = 0 /\
        ring_homomorphism (k,ka) e /\
        ring_homomorphism (ka,beal_sm_ring Z) sg /\
        (!x. x IN ring_carrier k ==> sg (e x) = beal_sm_emb Z x) /\
        (!i s t. s IN D /\ t IN beal_wp_mux_term N P s
                 ==> z i s t IN ring_carrier (beal_sm_ring Z)) /\
        (!i s t. s IN D /\ t IN beal_wp_mux_term N P s
                 ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i)) (z i s t) =
                     exp(--(beal_wp_mux_score P (beal_wp_mux_sched_h S) tt
                              (beal_wp_mux_sched_delta S)
                              (beal_wp_mux_sched_beta S) s t /
                            beal_sm_b Z i)))`,
  REWRITE_TAC[beal_wp_mux_run; BEAL_WP_MUX_RUN_TUPLE]);;

(* The typing of the parameters of a run *)
let BEAL_WP_MUX_RUN_MUX = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R
        ==> beal_wp_mux k A J D N P`,
  SIMP_TAC[beal_wp_mux_run]);;

let BEAL_WP_MUX_RUN_SCHED = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R
        ==> beal_wp_mux_sched S`,
  SIMP_TAC[beal_wp_mux_run]);;

let BEAL_WP_MUX_RUN_SM = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R
        ==> beal_sm_scaled_model k v kappa Z`,
  SIMP_TAC[beal_wp_mux_run]);;

let BEAL_WP_MUX_RUN_OK = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R
        ==> beal_wp_mux_sched_ok k v kappa D N P S tt`,
  SIMP_TAC[beal_wp_mux_run]);;

let BEAL_WP_MUX_RUN_SCALE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R
        ==> ?g. &0 < g /\ !i. beal_sm_b Z i = g * beal_wp_mux_run_b R i`,
  SIMP_TAC[beal_wp_mux_run]);;

(* F is an algebraically closed field of characteristic 0 *)
let BEAL_WP_MUX_RUN_FIELD = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R
        ==> algebraically_closed_field (beal_wp_mux_run_f R) /\
            ring_char (beal_wp_mux_run_f R) = 0`,
  SIMP_TAC[beal_wp_mux_run]);;

(* e is a ring homomorphism from k to F *)
let BEAL_WP_MUX_RUN_E = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R
        ==> ring_homomorphism (k,beal_wp_mux_run_f R) (beal_wp_mux_run_e R)`,
  SIMP_TAC[beal_wp_mux_run]);;

(* sigma is a ring homomorphism from F to the arena field *)
let BEAL_WP_MUX_RUN_SIGMA = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R
        ==> ring_homomorphism (beal_wp_mux_run_f R,beal_sm_ring Z)
                              (beal_wp_mux_run_sigma R)`,
  SIMP_TAC[beal_wp_mux_run]);;

let BEAL_WP_MUX_RUN_EMB = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\ x IN ring_carrier k
        ==> beal_wp_mux_run_sigma R (beal_wp_mux_run_e R x) = beal_sm_emb Z x`,
  SIMP_TAC[beal_wp_mux_run]);;

(* The values of z are elements of the arena *)
let BEAL_WP_MUX_RUN_Z = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i s t.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        s IN D /\ t IN beal_wp_mux_term N P s
        ==> beal_wp_mux_run_z R i s t IN ring_carrier (beal_sm_ring Z)`,
  SIMP_TAC[beal_wp_mux_run]);;

let BEAL_WP_MUX_RUN_AV = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    i s t.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        s IN D /\ t IN beal_wp_mux_term N P s
        ==> beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                            (beal_wp_mux_run_z R i s t) =
            exp(--(beal_wp_mux_score P (beal_wp_mux_sched_h S) tt
                     (beal_wp_mux_sched_delta S) (beal_wp_mux_sched_beta S)
                     s t /
                   beal_sm_b Z i))`,
  SIMP_TAC[beal_wp_mux_run]);;

(* ------------------------------------------------------------------------- *)
(* The raw cost, the protocol price, the backing, and the bracket of a run.  *)
(* ------------------------------------------------------------------------- *)

let beal_wp_mux_run_raw = new_definition
 `beal_wp_mux_run_raw (k:K ring) (A:beal_env) (J:idx->bool) (D:idx->bool)
                      (N:num) (P:beal_wp_mux) (S:beal_wp_mux_sched)
                      (tt:real) (Z:beal_sm) (R:beal_wp_mux_run) =
    beal_wp_mux_raw k (beal_wp_mux_run_f R) A J D N P (beal_wp_mux_sched_h S)
      tt (beal_wp_mux_run_live R) Z (beal_wp_mux_run_b R)
      (beal_wp_mux_run_e R) (beal_wp_mux_run_sigma R) (beal_wp_mux_run_z R)`;;

(* The raw cost at an index *)
let BEAL_WP_MUX_RUN_RAW_APPLY = prove
 (`!(k:K ring) A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run) i.
        beal_wp_mux_run_raw k A J D N P S tt Z R i =
        beal_pp_rig_cost D (beal_wp_mux_term N P)
          (beal_wp_mux_rig k (beal_wp_mux_run_f R) A J D N P
             (beal_wp_mux_run_e R) (beal_wp_mux_sched_h S) tt
             (beal_wp_mux_run_live R) (beal_wp_mux_run_b R i))
          (beal_lm_pm (beal_sm_lab Z i)) (beal_wp_mux_run_sigma R)
          (beal_wp_mux_run_z R i)`,
  REWRITE_TAC[beal_wp_mux_run_raw; beal_wp_mux_raw]);;

let beal_wp_mux_run_protocol = new_definition
 `beal_wp_mux_run_protocol (k:K ring) (v:K->bool) (kappa:real) (A:beal_env)
                           (J:idx->bool) (D:idx->bool) (N:num)
                           (P:beal_wp_mux) (S:beal_wp_mux_sched) (Z:beal_sm)
                           (R:beal_wp_mux_run) =
    if beal_wp_mux_run_live R
    then beal_wp_mux_cost k v kappa A J D N P Z (beal_wp_mux_sched_delta S)
    else &0`;;

(* The backing: like the baseline, but with actual rather than nominal       *)
(* residual                                                                  *)
let beal_wp_mux_run_backing = new_definition
 `beal_wp_mux_run_backing (k:K ring) (v:K->bool) (kappa:real) (A:beal_env)
                          (J:idx->bool) (D:idx->bool) (N:num)
                          (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                          (Z:beal_sm) (R:beal_wp_mux_run) =
    \i:I.
      sum J (\s. beal_cone_env_drift A
                   (beal_cone_up (beal_wp_mux_sched_raise_by P S tt s))) +
      sum (beal_wp_mux_noise D N P)
          (\u. beal_cone_env_drift
                 (beal_cone_env_atom (beal_wp_mux_piece_val (ixsnd (ixsnd u)))
                                     (beal_bose_seed (beal_wp_mux_run_b R i)))
                 (beal_cone_up
                    (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt u))) +
      sum D (\s. sum (beal_wp_mux_piece P s)
                     (\a. beal_meas_integral_on
                            (beal_lm_mu (beal_sm_lab Z i)
                                        (beal_wp_mux_piece_val a)
                                        (beal_sm_b Z i))
                            (:real)
                            (beal_sens_curve_resid N
                               (beal_wp_mux_sched_curve k v kappa N P S tt
                                                        s a))))`;;

(* The bracket: bracket the raw cost using slot errors *)
let beal_wp_mux_run_bracket = new_definition
 `beal_wp_mux_run_bracket (k:K ring) (v:K->bool) (kappa:real) (A:beal_env)
                          (J:idx->bool) (D:idx->bool) (N:num)
                          (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                          (Z:beal_sm) (R:beal_wp_mux_run) <=>
    beal_asym_le (beal_sm_u Z)
      (\i:I. --(beal_wp_mux_sched_error k v kappa J D N P S tt T))
      (\i. beal_wp_mux_run_raw k A J D N P S tt Z R i -
           beal_wp_mux_run_backing k v kappa A J D N P S tt Z R i -
           beal_wp_mux_run_protocol k v kappa A J D N P S Z R) /\
    beal_asym_le (beal_sm_u Z)
      (\i. beal_wp_mux_run_raw k A J D N P S tt Z R i -
           beal_wp_mux_run_backing k v kappa A J D N P S tt Z R i -
           beal_wp_mux_run_protocol k v kappa A J D N P S Z R)
      (\i:I. beal_wp_mux_sched_error k v kappa J D N P S tt F)`;;

type_invention_error := false;;
