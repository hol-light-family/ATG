(* ========================================================================= *)
(* The vocabulary of the last step of the spectral synthesis: the set of     *)
(* small places that covers an input, the scene (the fixed setup for the     *)
(* estimates at the small places), the conditions beal_sb_ready on a         *)
(* snapshot, the exact comparison record of a snapshot against a family of   *)
(* warm test prices, and the proposition beal_sb_source k s C (records exist *)
(* for every ready snapshot), which                                          *)
(* Beal/beal_spectral_bound_warm_comparisons.ml proves and                   *)
(* Beal/beal_spectral_bound_global_estimate.ml uses together with            *)
(* beal_cal_calibrated k s C (BEAL_SB_BOUND).                                *)
(*                                                                           *)
(*   beal_sb_covers k s small        the set small covers the input s        *)
(*     BEAL_SB_COVERS_FLAG, _DELTA, _DISC                                    *)
(*   :beal_sb_scene                  the scenes: the tuples                  *)
(*                                   (small,t,U,low,loss,M); validity        *)
(*                                   beal_sb_scene k s z                     *)
(*     beal_sb_scene_small z, _t z, _u z, _low z, _loss z, _m z              *)
(*     BEAL_SB_SCENE_COVERS, _WIDTH_LT, _T_LT, _FLAG_LT, _FLAG_ADD_LT,       *)
(*     _LOW_POS, _M_POS                                                      *)
(*   beal_sb_scene_gain k s z v      the gain of a scene at a place          *)
(*   beal_sb_ready s q A z st m H    the conditions on a snapshot            *)
(*     BEAL_SB_READY_Q_POS, _M_POS, _DVD, _BASAL, _TOP, _CEIL, _LEN,         *)
(*     _LOW_LE, _FAR_LE                                                      *)
(*   beal_sb_cap_at k s A st l       the marker budget at a depth            *)
(*   beal_sb_shallow k s q A st l    the shallow markers                     *)
(*   beal_sb_record k s q A z st m H C W                                     *)
(*                                   the comparison record of a snapshot     *)
(*     BEAL_SB_RECORD_NEUTRAL, _ARCHIVE, _ARCHIVE_PLUS, _RECESSION, _NEAR,   *)
(*     _FAR, _EXCHANGE                                                       *)
(*   beal_sb_source k s C            records exist for every ready snapshot  *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Everything is at the field type complex (k:complex ring, s:beal_input,  *)
(*   st:beal_cal_state: Beal/beal_spectral.ml,                               *)
(*   Beal/beal_calibration_state.ml). A finite place is v with               *)
(*   v IN tr_arith_fin_place k; its weight is tr_arith_place_weight k        *)
(*   (INR v), its absolute value tr_arith_fin_place_abv k v, its residue     *)
(*   prime tr_arith_fin_place_res_prime k v; a finite set of finite places   *)
(*   is a set with FINITE and SUBSET tr_arith_fin_place k                    *)
(*   (Beal/beal_weighted_sum.ml). The discriminant, as an element of k, is   *)
(*   ring_of_int k (number_field_discriminant k)                             *)
(*   (Beal/beal_lib_log_root_disc.ml); the degree of k is                    *)
(*   extension_degree (subfield_generated k {},k) I.                         *)
(* - beal_sb_covers, beal_sb_ready, beal_sb_record are conjunctions of       *)
(*   conditions, with one projection theorem per condition. In the           *)
(*   conditions a quantifier over the places is over                         *)
(*   v IN tr_arith_fin_place k, over the index set over x IN A; that a       *)
(*   belongs to old x of the state is ~(beal_cal_state_old st x a = 0).      *)
(* - A scene is the TUPLE z = (small,t,U,low,loss,M)                         *)
(*   (Beal/beal_spectral_bound_setup.ml builds a scene as a tuple:           *)
(*   BEAL_SB_SCENE_TUPLE) with the validity beal_sb_scene k s z, whose       *)
(*   conjuncts are the typing of small (a finite set of finite places:       *)
(*   BEAL_SB_SCENE_SMALL_FINITE, _SMALL_SUBSET) and the conditions of the    *)
(*   other projections. loss is only applied (at places); nothing is said    *)
(*   about it.                                                               *)
(* - A test price is a function C:beal_env->test->real; a family of test     *)
(*   prices at the places is W:(complex->bool)->beal_env->test->real, used   *)
(*   at places. The cost of a test tt at a state is                          *)
(*   beal_cal_state_cost s q A st C tt; the test of BEAL_SB_RECORD_RECESSION *)
(*   is tt with beal_wp_test k E tt (E = beal_packet_env                     *)
(*   (beal_cal_state_ix s A) (beal_cal_state_p st)); the set of places of    *)
(*   BEAL_SB_RECORD_NEUTRAL is ff with FINITE ff, ff SUBSET                  *)
(*   tr_arith_fin_place k, and disjointness is DISJOINT.                     *)
(* - beal_sb_source k s C quantifies over all sets A of idx with FINITE A,   *)
(*   ~(A = {}), and over the valid states on them (beal_cal_state k s q A    *)
(*   st). This is the form in which beal_cal_calibrated k s C                *)
(*   (Beal/beal_calibration_calibrated.ml) produces its state, so the two    *)
(*   meet in BEAL_SB_BOUND (Beal/beal_spectral_bound_global_estimate.ml).    *)
(* - Values outside the domain: the logarithm of the absolute value of the   *)
(*   discriminant in beal_sb_scene_gain is lib_rlog (a definition has no     *)
(*   place for a hypothesis; at a place v the argument is positive and it is *)
(*   log; it is the form of BEAL_WEIGHTED_TOTAL_LOG and of                   *)
(*   BEAL_SM_FLAG_OVERLAP_LE_CAP in Beal/beal_jet_bounds_jet_laws.ml).       *)
(*   Division by beal_cal_state_top and by beal_cal_state_denom is the total *)
(*   division (x / 0 = 0).                                                   *)
(* The theorems are the projections, BEAL_SB_SCENE_CLAUSES and               *)
(* BEAL_SB_SCENE_TUPLE (the tuple), and BEAL_SB_SHALLOW (beal_sb_shallow is  *)
(* a test on the packet environment of the state, for all arguments). The    *)
(* projections and the two theorems on the tuple are proved by unfolding.    *)
(* Inputs: Beal/beal_spectral_bound_test.ml (beal_cal_state_flag_test,       *)
(* beal_cal_state_archive, beal_cal_state_archive_plus; through it the       *)
(* state, beal_cal_state_pure_test, beal_cal_state_mix_test,                 *)
(* beal_cal_state_cost), Beal/beal_spectral_bound_prime_errors.ml            *)
(* (beal_cal_state_rebate; through it beal_sb_echo_depth of                  *)
(* Beal/beal_spectral_bound_marker_error.ml).                                *)
(* Arithmetic priority: real. Natural-number binders (q, m, M) annotated.    *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_test.ml";;
needs "Beal/beal_spectral_bound_prime_errors.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Covering: off the distinguished set there is no contribution to the       *)
(* spectral bound, and no ramification.                                      *)
(* ------------------------------------------------------------------------- *)

let beal_sb_covers = new_definition
 `beal_sb_covers (k:complex ring) (s:beal_input)
                 (small:(complex->bool)->bool) <=>
    (!v. v IN tr_arith_fin_place k /\ ~(v IN small)
         ==> beal_spectral_flag_null (beal_spectral_input_flag s v)) /\
    (!v. v IN tr_arith_fin_place k /\ ~(v IN small)
         ==> beal_spectral_input_delta k s v = &0) /\
    (!v. v IN tr_arith_fin_place k /\ ~(v IN small)
         ==> tr_arith_fin_place_abv k v
               (ring_of_int k (number_field_discriminant k)) = &1)`;;

let BEAL_SB_COVERS_FLAG = prove
 (`!k s small.
        beal_sb_covers k s small
        ==> (!v. v IN tr_arith_fin_place k /\ ~(v IN small)
                 ==> beal_spectral_flag_null (beal_spectral_input_flag s v))`,
  ASM_SMT_TAC[beal_sb_covers]);;

let BEAL_SB_COVERS_DELTA = prove
 (`!k s small.
        beal_sb_covers k s small
        ==> (!v. v IN tr_arith_fin_place k /\ ~(v IN small)
                 ==> beal_spectral_input_delta k s v = &0)`,
  ASM_SMT_TAC[beal_sb_covers]);;

let BEAL_SB_COVERS_DISC = prove
 (`!k s small.
        beal_sb_covers k s small
        ==> (!v. v IN tr_arith_fin_place k /\ ~(v IN small)
                 ==> tr_arith_fin_place_abv k v
                       (ring_of_int k (number_field_discriminant k)) = &1)`,
  ASM_SMT_TAC[beal_sb_covers]);;

(* ------------------------------------------------------------------------- *)
(* Scenes: fixed setup for small-place estimates; the tuple                  *)
(* (small,t,U,low,loss,M).                                                   *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("beal_sb_scene",
 `:((complex->bool)->bool)#real#real#real#((complex->bool)->real)#num`);;

let beal_sb_scene_small = new_definition
 `beal_sb_scene_small (z:beal_sb_scene) = FST z`;;

let beal_sb_scene_t = new_definition
 `beal_sb_scene_t (z:beal_sb_scene) = FST(SND z)`;;

let beal_sb_scene_u = new_definition
 `beal_sb_scene_u (z:beal_sb_scene) = FST(SND(SND z))`;;

(* low: shallow marker depth *)
let beal_sb_scene_low = new_definition
 `beal_sb_scene_low (z:beal_sb_scene) = FST(SND(SND(SND z)))`;;

(* loss: local balancing correction *)
let beal_sb_scene_loss = new_definition
 `beal_sb_scene_loss (z:beal_sb_scene) = FST(SND(SND(SND(SND z))))`;;

(* M: required modulus *)
let beal_sb_scene_m = new_definition
 `beal_sb_scene_m (z:beal_sb_scene) = SND(SND(SND(SND(SND z))))`;;

(* The validity of a scene: the typing of small and the conditions *)
let beal_sb_scene = new_definition
 `beal_sb_scene (k:complex ring) (s:beal_input) (z:beal_sb_scene) <=>
    FINITE (beal_sb_scene_small z) /\
    beal_sb_scene_small z SUBSET tr_arith_fin_place k /\
    beal_sb_covers k s (beal_sb_scene_small z) /\
    beal_band_width (beal_spectral_input_band s) < beal_sb_scene_t z /\
    beal_sb_scene_t z < beal_sb_scene_u z /\
    (!v. v IN tr_arith_fin_place k
         ==> beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <
             beal_sb_scene_t z) /\
    (!v. v IN tr_arith_fin_place k
         ==> beal_sb_scene_t z +
             beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <
             beal_sb_scene_u z) /\
    &0 < beal_sb_scene_low z /\
    0 < beal_sb_scene_m z`;;

(* small is finite *)
let BEAL_SB_SCENE_SMALL_FINITE = prove
 (`!k s z.
        beal_sb_scene k s z
        ==> FINITE (beal_sb_scene_small z)`,
  ASM_SMT_TAC[beal_sb_scene]);;

(* small is a set of finite places *)
let BEAL_SB_SCENE_SMALL_SUBSET = prove
 (`!k s z.
        beal_sb_scene k s z
        ==> beal_sb_scene_small z SUBSET tr_arith_fin_place k`,
  ASM_SMT_TAC[beal_sb_scene]);;

let BEAL_SB_SCENE_COVERS = prove
 (`!k s z.
        beal_sb_scene k s z
        ==> beal_sb_covers k s (beal_sb_scene_small z)`,
  ASM_SMT_TAC[beal_sb_scene]);;

let BEAL_SB_SCENE_WIDTH_LT = prove
 (`!k s z.
        beal_sb_scene k s z
        ==> beal_band_width (beal_spectral_input_band s) < beal_sb_scene_t z`,
  ASM_SMT_TAC[beal_sb_scene]);;

let BEAL_SB_SCENE_T_LT = prove
 (`!k s z.
        beal_sb_scene k s z
        ==> beal_sb_scene_t z < beal_sb_scene_u z`,
  ASM_SMT_TAC[beal_sb_scene]);;

let BEAL_SB_SCENE_FLAG_LT = prove
 (`!k s z.
        beal_sb_scene k s z
        ==> (!v. v IN tr_arith_fin_place k
                 ==> beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <
                     beal_sb_scene_t z)`,
  ASM_SMT_TAC[beal_sb_scene]);;

let BEAL_SB_SCENE_FLAG_ADD_LT = prove
 (`!k s z.
        beal_sb_scene k s z
        ==> (!v. v IN tr_arith_fin_place k
                 ==> beal_sb_scene_t z +
                     beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <
                     beal_sb_scene_u z)`,
  ASM_SMT_TAC[beal_sb_scene]);;

let BEAL_SB_SCENE_LOW_POS = prove
 (`!k s z.
        beal_sb_scene k s z
        ==> &0 < beal_sb_scene_low z`,
  ASM_SMT_TAC[beal_sb_scene]);;

let BEAL_SB_SCENE_M_POS = prove
 (`!k s z.
        beal_sb_scene k s z
        ==> 0 < beal_sb_scene_m z`,
  ASM_SMT_TAC[beal_sb_scene]);;

(* The components of an explicit scene *)
let BEAL_SB_SCENE_CLAUSES = prove
 (`!small t U low loss (M:num).
        beal_sb_scene_small (small,t,U,low,loss,M) = small /\
        beal_sb_scene_t (small,t,U,low,loss,M) = t /\
        beal_sb_scene_u (small,t,U,low,loss,M) = U /\
        beal_sb_scene_low (small,t,U,low,loss,M) = low /\
        beal_sb_scene_loss (small,t,U,low,loss,M) = loss /\
        beal_sb_scene_m (small,t,U,low,loss,M) = M`,
  REWRITE_TAC[beal_sb_scene_small; beal_sb_scene_t; beal_sb_scene_u;
              beal_sb_scene_low; beal_sb_scene_loss; beal_sb_scene_m]);;

(* The validity of an explicit scene, written out *)
let BEAL_SB_SCENE_TUPLE = prove
 (`!k s small t U low loss (M:num).
        beal_sb_scene k s (small,t,U,low,loss,M) <=>
        FINITE small /\
        small SUBSET tr_arith_fin_place k /\
        beal_sb_covers k s small /\
        beal_band_width (beal_spectral_input_band s) < t /\
        t < U /\
        (!v. v IN tr_arith_fin_place k
             ==> beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <
                 t) /\
        (!v. v IN tr_arith_fin_place k
             ==> t + beal_spectral_flag_w (beal_spectral_input_flag s v) / &2 <
                 U) /\
        &0 < low /\
        0 < M`,
  REWRITE_TAC[beal_sb_scene; BEAL_SB_SCENE_CLAUSES]);;

let beal_sb_scene_gain = new_definition
 `beal_sb_scene_gain (k:complex ring) (s:beal_input) (z:beal_sb_scene)
                     (v:complex->bool) =
    &(extension_degree (subfield_generated k {},k) I) *
    (&2 * beal_band_len (beal_spectral_input_band s) * beal_sb_scene_t z +
     beal_spectral_flag_psi (beal_spectral_input_flag s v)
                            (beal_spectral_input_band s) +
     &2 * beal_band_width (beal_spectral_input_band s) *
     beal_spectral_input_delta k s v) -
    &2 * beal_band_width (beal_spectral_input_band s) *
    lib_rlog (tr_arith_fin_place_abv k v
                (ring_of_int k (number_field_discriminant k))) -
    &4 * beal_sb_scene_loss z v`;;

(* ------------------------------------------------------------------------- *)
(* Ready: conditions on a snapshot to record comparisons.                    *)
(* ------------------------------------------------------------------------- *)

let beal_sb_ready = new_definition
 `beal_sb_ready (s:beal_input) (q:num) (A:idx->bool) (z:beal_sb_scene)
                (st:beal_cal_state) (m:num) (H:real) <=>
    0 < q /\
    0 < m /\
    beal_sb_scene_m z divides m /\
    (!x. x IN A ==> &0 <= beal_cal_state_d st x) /\
    (!x. x IN A
         ==> &4 * (beal_cal_state_d st x + beal_sb_scene_u z) <=
             beal_cal_state_top st) /\
    (!x. x IN A ==> beal_cal_state_d st x + beal_sb_scene_u z <= H) /\
    (!x a. x IN A /\ ~(beal_cal_state_old st x a = 0)
           ==> beal_band_len (beal_packet_slot_band a) =
               beal_band_len (beal_spectral_input_band s)) /\
    beal_sb_scene_low z <= beal_cal_state_top st /\
    &2 / beal_band_lo (beal_spectral_input_band s) <= beal_cal_state_top st`;;

let BEAL_SB_READY_Q_POS = prove
 (`!s (q:num) A z st (m:num) H.
        beal_sb_ready s q A z st m H
        ==> 0 < q`,
  ASM_SMT_TAC[beal_sb_ready]);;

let BEAL_SB_READY_M_POS = prove
 (`!s (q:num) A z st (m:num) H.
        beal_sb_ready s q A z st m H
        ==> 0 < m`,
  ASM_SMT_TAC[beal_sb_ready]);;

let BEAL_SB_READY_DVD = prove
 (`!s (q:num) A z st (m:num) H.
        beal_sb_ready s q A z st m H
        ==> beal_sb_scene_m z divides m`,
  ASM_SMT_TAC[beal_sb_ready]);;

let BEAL_SB_READY_BASAL = prove
 (`!s (q:num) A z st (m:num) H.
        beal_sb_ready s q A z st m H
        ==> (!x. x IN A ==> &0 <= beal_cal_state_d st x)`,
  ASM_SMT_TAC[beal_sb_ready]);;

let BEAL_SB_READY_TOP = prove
 (`!s (q:num) A z st (m:num) H.
        beal_sb_ready s q A z st m H
        ==> (!x. x IN A
                 ==> &4 * (beal_cal_state_d st x + beal_sb_scene_u z) <=
                     beal_cal_state_top st)`,
  ASM_SMT_TAC[beal_sb_ready]);;

let BEAL_SB_READY_CEIL = prove
 (`!s (q:num) A z st (m:num) H.
        beal_sb_ready s q A z st m H
        ==> (!x. x IN A ==> beal_cal_state_d st x + beal_sb_scene_u z <= H)`,
  ASM_SMT_TAC[beal_sb_ready]);;

let BEAL_SB_READY_LEN = prove
 (`!s (q:num) A z st (m:num) H.
        beal_sb_ready s q A z st m H
        ==> (!x a. x IN A /\ ~(beal_cal_state_old st x a = 0)
                   ==> beal_band_len (beal_packet_slot_band a) =
                       beal_band_len (beal_spectral_input_band s))`,
  ASM_SMT_TAC[beal_sb_ready]);;

let BEAL_SB_READY_LOW_LE = prove
 (`!s (q:num) A z st (m:num) H.
        beal_sb_ready s q A z st m H
        ==> beal_sb_scene_low z <= beal_cal_state_top st`,
  ASM_SMT_TAC[beal_sb_ready]);;

let BEAL_SB_READY_FAR_LE = prove
 (`!s (q:num) A z st (m:num) H.
        beal_sb_ready s q A z st m H
        ==> &2 / beal_band_lo (beal_spectral_input_band s) <= beal_cal_state_top st`,
  ASM_SMT_TAC[beal_sb_ready]);;

(* ------------------------------------------------------------------------- *)
(* The marker budget at a depth and the shallow markers.                     *)
(* ------------------------------------------------------------------------- *)

(* The cap: either marker budget or a slight overestimate, allowing the      *)
(* band enlargement                                                          *)
let beal_sb_cap_at = new_definition
 `beal_sb_cap_at (k:complex ring) (s:beal_input) (A:idx->bool)
                 (st:beal_cal_state) (l:real) =
    &2 *
    (beal_band_len (beal_spectral_input_band s) +
     &3 * beal_angle_eta (beal_packet_angle (beal_cal_state_p st))) *
    l *
    (&(CARD (beal_cal_letter (beal_spectral_input_m s))) *
     beal_cal_state_h A st +
     &(extension_degree (subfield_generated k {},k) I))`;;

let beal_sb_shallow = new_definition
 `beal_sb_shallow (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                  (st:beal_cal_state) (l:real) =
    beal_wp_test_scale (l / beal_cal_state_top st)
                       (beal_cal_state_marks k s q A st)`;;

(* The shallow markers are a test on the packet environment of the state *)
let BEAL_SB_SHALLOW = prove
 (`!k s (q:num) A st l.
        beal_wp_test k (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
                     (beal_sb_shallow k s q A st l)`,
  ASM_SMT_TAC[beal_sb_shallow; BEAL_WP_TEST_SCALE; BEAL_CAL_STATE_MARKS]);;

(* ------------------------------------------------------------------------- *)
(* Records: exact comparison record on a snapshot.                           *)
(* ------------------------------------------------------------------------- *)

let beal_sb_record = new_definition
 `beal_sb_record (k:complex ring) (s:beal_input) (q:num) (A:idx->bool)
                 (z:beal_sb_scene) (st:beal_cal_state) (m:num) (H:real)
                 (C:beal_env->((complex)beal_wp_cmd#real->num)->real)
                 (W:(complex->bool)->beal_env->
                    ((complex)beal_wp_cmd#real->num)->real) <=>
    (!ff. FINITE ff /\ ff SUBSET tr_arith_fin_place k /\
          DISJOINT (beal_sb_scene_small z) ff
          ==> sum (beal_sb_scene_small z)
                  (\v. tr_arith_place_weight k (INR v) *
                       (beal_cal_state_cost s q A st C
                          (beal_cal_state_pure_test k s q A st
                             (beal_sb_scene_u z) (beal_sb_scene_t z)) -
                        beal_cal_state_cost s q A st (W v)
                          (beal_cal_state_flag_test k s q A st
                             (beal_sb_scene_u z) (beal_sb_scene_t z) v))) +
              sum ff
                  (\v. tr_arith_place_weight k (INR v) *
                       (beal_cal_state_cost s q A st C
                          (beal_cal_state_pure_test k s q A st
                             (beal_sb_scene_u z) (beal_sb_scene_t z)) -
                        beal_cal_state_cost s q A st (W v)
                          (beal_cal_state_pure_test k s q A st
                             (beal_sb_scene_u z) (beal_sb_scene_t z)))) <=
              beal_cal_state_cost s q A st C
                (beal_cal_state_pure_test k s q A st (beal_sb_scene_u z)
                   (beal_sb_scene_t z -
                    beal_band_width (beal_spectral_input_band s))) -
              beal_cal_state_cost s q A st C
                (beal_cal_state_pure_test k s q A st
                   (beal_sb_scene_u z) (beal_sb_scene_t z)) +
              beal_cal_state_kappa st *
              beal_wp_test_fee k
                (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
                (beal_cal_state_marks k s q A st) /
              beal_cal_state_denom q A st) /\
    (!v. v IN tr_arith_fin_place k
         ==> beal_cal_state_cost s q A st (W v)
               (beal_cal_state_archive k s q A st) <=
             beal_cal_state_cost s q A st C
               (beal_cal_state_archive k s q A st)) /\
    (!v. v IN tr_arith_fin_place k
         ==> tr_arith_place_weight k (INR v) *
             (beal_cal_state_cost s q A st C
                (beal_cal_state_archive_plus k s q A st m H) -
              beal_cal_state_cost s q A st (W v)
                (beal_cal_state_archive_plus k s q A st m H)) <=
             beal_cal_state_kappa st *
             beal_wp_test_fee k
               (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
               (beal_cal_state_old_marks k s q A st) /
             beal_cal_state_denom q A st) /\
    (!v tt. v IN tr_arith_fin_place k /\
            beal_wp_test k
              (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
              tt /\
            beal_wp_test_taps tt
            ==> !l. &0 <= l /\ l <= beal_cal_state_top st
                    ==> beal_cal_state_cost s q A st (W v)
                          (beal_wp_test_add (beal_cal_state_marks k s q A st)
                                            tt) <=
                        beal_cal_state_cost s q A st (W v)
                          (beal_sb_shallow k s q A st l) +
                        (&1 - l / beal_cal_state_top st) *
                        beal_cal_state_cost s q A st C
                          (beal_wp_test_add (beal_cal_state_marks k s q A st)
                                            tt) +
                        (l / beal_cal_state_top st) *
                        beal_cal_state_cost s q A st C tt) /\
    (!v. v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
         ==> beal_cal_state_cost s q A st (W v)
               (beal_sb_shallow k s q A st (beal_sb_scene_low z)) <=
             beal_sb_cap_at k s A st (beal_sb_scene_low z) -
             &4 * beal_sb_scene_loss z v) /\
    (!v. v IN tr_arith_fin_place k /\ ~(v IN beal_sb_scene_small z)
         ==> beal_cal_state_cost s q A st (W v)
               (beal_sb_shallow k s q A st
                  (beal_sb_echo_depth (beal_spectral_input_band s)
                     (tr_arith_fin_place_res_prime k v))) <=
             beal_sb_cap_at k s A st
               (beal_sb_echo_depth (beal_spectral_input_band s)
                  (tr_arith_fin_place_res_prime k v)) -
             beal_cal_state_rebate s A st (tr_arith_fin_place_res_prime k v)) /\
    (!v. v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
         ==> beal_cal_state_cost s q A st (W v)
               (beal_cal_state_flag_test k s q A st
                  (beal_sb_scene_u z) (beal_sb_scene_t z) v) +
             beal_cal_state_cost s q A st (W v)
               (beal_cal_state_archive_plus k s q A st m H) -
             beal_cal_state_res_cost k s A st (beal_cal_act_idle k) m H +
             beal_sb_scene_gain k s z v <=
             beal_cal_state_cost s q A st (W v)
               (beal_cal_state_mix_test k s q A st
                  (beal_sb_scene_u z) (beal_sb_scene_t z) v) +
             beal_cal_state_cost s q A st (W v)
               (beal_cal_state_archive k s q A st))`;;

let BEAL_SB_RECORD_NEUTRAL = prove
 (`!k s (q:num) A z st (m:num) H C W.
        beal_sb_record k s q A z st m H C W
        ==> (!ff. FINITE ff /\ ff SUBSET tr_arith_fin_place k /\
                  DISJOINT (beal_sb_scene_small z) ff
                  ==> sum (beal_sb_scene_small z)
                          (\v. tr_arith_place_weight k (INR v) *
                               (beal_cal_state_cost s q A st C
                                  (beal_cal_state_pure_test k s q A st
                                     (beal_sb_scene_u z) (beal_sb_scene_t z)) -
                                beal_cal_state_cost s q A st (W v)
                                  (beal_cal_state_flag_test k s q A st
                                     (beal_sb_scene_u z) (beal_sb_scene_t z) v))) +
                      sum ff
                          (\v. tr_arith_place_weight k (INR v) *
                               (beal_cal_state_cost s q A st C
                                  (beal_cal_state_pure_test k s q A st
                                     (beal_sb_scene_u z) (beal_sb_scene_t z)) -
                                beal_cal_state_cost s q A st (W v)
                                  (beal_cal_state_pure_test k s q A st
                                     (beal_sb_scene_u z) (beal_sb_scene_t z)))) <=
                      beal_cal_state_cost s q A st C
                        (beal_cal_state_pure_test k s q A st (beal_sb_scene_u z)
                           (beal_sb_scene_t z -
                            beal_band_width (beal_spectral_input_band s))) -
                      beal_cal_state_cost s q A st C
                        (beal_cal_state_pure_test k s q A st
                           (beal_sb_scene_u z) (beal_sb_scene_t z)) +
                      beal_cal_state_kappa st *
                      beal_wp_test_fee k
                        (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
                        (beal_cal_state_marks k s q A st) /
                      beal_cal_state_denom q A st)`,
  ASM_SIMP_TAC[beal_sb_record]);;

let BEAL_SB_RECORD_ARCHIVE = prove
 (`!k s (q:num) A z st (m:num) H C W.
        beal_sb_record k s q A z st m H C W
        ==> (!v. v IN tr_arith_fin_place k
                 ==> beal_cal_state_cost s q A st (W v)
                       (beal_cal_state_archive k s q A st) <=
                     beal_cal_state_cost s q A st C
                       (beal_cal_state_archive k s q A st))`,
  ASM_SIMP_TAC[beal_sb_record]);;

let BEAL_SB_RECORD_ARCHIVE_PLUS = prove
 (`!k s (q:num) A z st (m:num) H C W.
        beal_sb_record k s q A z st m H C W
        ==> (!v. v IN tr_arith_fin_place k
                 ==> tr_arith_place_weight k (INR v) *
                     (beal_cal_state_cost s q A st C
                        (beal_cal_state_archive_plus k s q A st m H) -
                      beal_cal_state_cost s q A st (W v)
                        (beal_cal_state_archive_plus k s q A st m H)) <=
                     beal_cal_state_kappa st *
                     beal_wp_test_fee k
                       (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
                       (beal_cal_state_old_marks k s q A st) /
                     beal_cal_state_denom q A st)`,
  ASM_SIMP_TAC[beal_sb_record]);;

let BEAL_SB_RECORD_RECESSION = prove
 (`!k s (q:num) A z st (m:num) H C W.
        beal_sb_record k s q A z st m H C W
        ==> (!v tt. v IN tr_arith_fin_place k /\
                    beal_wp_test k
                      (beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st))
                      tt /\
                    beal_wp_test_taps tt
                    ==> !l. &0 <= l /\ l <= beal_cal_state_top st
                            ==> beal_cal_state_cost s q A st (W v)
                                  (beal_wp_test_add (beal_cal_state_marks k s q A st)
                                                    tt) <=
                                beal_cal_state_cost s q A st (W v)
                                  (beal_sb_shallow k s q A st l) +
                                (&1 - l / beal_cal_state_top st) *
                                beal_cal_state_cost s q A st C
                                  (beal_wp_test_add (beal_cal_state_marks k s q A st)
                                                    tt) +
                                (l / beal_cal_state_top st) *
                                beal_cal_state_cost s q A st C tt)`,
  ASM_SIMP_TAC[beal_sb_record]);;

let BEAL_SB_RECORD_NEAR = prove
 (`!k s (q:num) A z st (m:num) H C W.
        beal_sb_record k s q A z st m H C W
        ==> (!v. v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
                 ==> beal_cal_state_cost s q A st (W v)
                       (beal_sb_shallow k s q A st (beal_sb_scene_low z)) <=
                     beal_sb_cap_at k s A st (beal_sb_scene_low z) -
                     &4 * beal_sb_scene_loss z v)`,
  ASM_SIMP_TAC[beal_sb_record]);;

let BEAL_SB_RECORD_FAR = prove
 (`!k s (q:num) A z st (m:num) H C W.
        beal_sb_record k s q A z st m H C W
        ==> (!v. v IN tr_arith_fin_place k /\ ~(v IN beal_sb_scene_small z)
                 ==> beal_cal_state_cost s q A st (W v)
                       (beal_sb_shallow k s q A st
                          (beal_sb_echo_depth (beal_spectral_input_band s)
                             (tr_arith_fin_place_res_prime k v))) <=
                     beal_sb_cap_at k s A st
                       (beal_sb_echo_depth (beal_spectral_input_band s)
                          (tr_arith_fin_place_res_prime k v)) -
                     beal_cal_state_rebate s A st (tr_arith_fin_place_res_prime k v))`,
  ASM_SIMP_TAC[beal_sb_record]);;

let BEAL_SB_RECORD_EXCHANGE = prove
 (`!k s (q:num) A z st (m:num) H C W.
        beal_sb_record k s q A z st m H C W
        ==> (!v. v IN tr_arith_fin_place k /\ v IN beal_sb_scene_small z
                 ==> beal_cal_state_cost s q A st (W v)
                       (beal_cal_state_flag_test k s q A st
                          (beal_sb_scene_u z) (beal_sb_scene_t z) v) +
                     beal_cal_state_cost s q A st (W v)
                       (beal_cal_state_archive_plus k s q A st m H) -
                     beal_cal_state_res_cost k s A st (beal_cal_act_idle k) m H +
                     beal_sb_scene_gain k s z v <=
                     beal_cal_state_cost s q A st (W v)
                       (beal_cal_state_mix_test k s q A st
                          (beal_sb_scene_u z) (beal_sb_scene_t z) v) +
                     beal_cal_state_cost s q A st (W v)
                       (beal_cal_state_archive k s q A st))`,
  ASM_SIMP_TAC[beal_sb_record]);;

(* ------------------------------------------------------------------------- *)
(* beal_sb_source: ability to record the comparisons, for a suitable setup.  *)
(* ------------------------------------------------------------------------- *)

(* The index sets A are the finite nonempty sets of idx; the state is a      *)
(* valid state on A.                                                         *)
let beal_sb_source = new_definition
 `beal_sb_source (k:complex ring) (s:beal_input)
                 (C:beal_env->((complex)beal_wp_cmd#real->num)->real) <=>
    ?z. beal_sb_scene k s z /\
        !(q:num) A st (m:num) H.
            FINITE A /\ ~(A = {}) /\
            beal_cal_state k s q A st /\
            beal_sb_ready s q A z st m H
            ==> ?W. beal_sb_record k s q A z st m H C W`;;

type_invention_error := false;;
