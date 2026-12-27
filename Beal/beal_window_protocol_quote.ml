(* ========================================================================= *)
(* The quotes of a protocol: the bid of its rig in the laboratories of a     *)
(* scaled model, and the frozen and warm prices along a zoom of a Gauss      *)
(* system, with their comparison and scaling laws.                           *)
(*                                                                           *)
(*   beal_wp_mux_bid k ka A J D N P h de be live e Z a b tt : I->real        *)
(*                          the bid of the rig of P in the laboratories of   *)
(*                          the scaled model Z                               *)
(*   beal_wp_mux_frozen k ka A J D N P h de be live e S Q tt : J->real       *)
(*                          the frozen price along the zoom Q                *)
(*   beal_wp_mux_warm k ka A J D N P h de be live e S Q v kappa z tt         *)
(*                          : J->real; the warm price at the sample z        *)
(*   BEAL_WP_MUX_BID_SCALE  the bid after the change of units of Z by g      *)
(*   BEAL_WP_MUX_FROZEN_EQ, _WARM_EQ                                         *)
(*                          frozen and warm are the bids in the cold         *)
(*                          laboratory (at every finite place) and in the    *)
(*                          thermal laboratory                               *)
(*   BEAL_WP_MUX_WARM_LE    warm is at most frozen                           *)
(*   BEAL_WP_MUX_FROZEN_SCALE                                                *)
(*                          the frozen price of beal_wp_mux_scale P g (&1)   *)
(*                          at g * h, g times de and g times be is g times   *)
(*                          that of P                                        *)
(*   BEAL_WP_MUX_RIG_SEQ    the rigs of P at the scales &n are a sequence    *)
(*                          of rigs                                          *)
(*                                                                           *)
(* Encoding (that of Beal/beal_sensor_power_sensors.ml for the protocol and  *)
(* its rig, of Beal/beal_power_price_zoom.ml for frozen and warm, of         *)
(* Beal/beal_gauss_local_model.ml for the laboratories of a zoom).           *)
(* - The scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z;    *)
(*   the price of its laboratory i is beal_lm_pm (beal_sm_lab Z i) and its   *)
(*   scale at i is beal_sm_b Z i; after the change of units by g it is       *)
(*   beal_sm_scale k v Z g; the arena is a:beal_arena with                   *)
(*   beal_gauss_arena ka (beal_sm_ring Z) a, and scaled by g it is           *)
(*   beal_gauss_arena_scale a g.                                             *)
(* - The system and the zoom are S:beal_gsys and Q:beal_gzoom with           *)
(*   beal_gauss_system k ka e S (it contains ring_homomorphism (k,ka) e),    *)
(*   beal_gauss_zoom k S Q; that the system is valid is                      *)
(*   beal_gauss_system_valid k ka e S; the cold and the thermal laboratory   *)
(*   are beal_gauss_zoom_cold_lab k e S Q v and                              *)
(*   beal_gauss_zoom_thermal_lab k e S Q v kappa z; the arena of the system  *)
(*   is beal_gauss_system_arena S; the scales of the zoom as reals are       *)
(*   \i. &(beal_gauss_zoom_b Q i); a sample is z:ZT with                     *)
(*   z IN beal_gauss_zoom_z Q v kappa. e and S are arguments of              *)
(*   beal_wp_mux_frozen and beal_wp_mux_warm, v and kappa of                 *)
(*   beal_wp_mux_warm.                                                       *)
(* - The sequence of rigs is                                                 *)
(*   \n:num. beal_wp_mux_rig k ka A J D N P e h tt live (&n), with           *)
(*   X n = beal_wp_mux_assign A J D N P (&n); BEAL_WP_MUX_RIG_SEQ gives the  *)
(*   hypotheses that the statements of Beal/beal_power_price_zoom.ml ask of  *)
(*   it.                                                                     *)
(* - Asymptotic quantities: beal_wp_mux_bid, beal_wp_mux_frozen,             *)
(*   beal_wp_mux_warm are representatives (sequences on the index type of    *)
(*   the scaled model, of the zoom); the equations BEAL_WP_MUX_BID_SCALE,    *)
(*   _FROZEN_EQ, _FROZEN_SCALE are beal_asym_eq along beal_sm_u Z resp.      *)
(*   beal_gauss_zoom_u Q (Beal/beal_window_protocol_main.ml uses them        *)
(*   inside beal_asym_near and beal_asym_tracks: BEAL_ASYM_NEAR_CONG,        *)
(*   BEAL_ASYM_TRACKS_CONG, BEAL_ASYM_TRACKS_EQ), BEAL_WP_MUX_WARM_LE is     *)
(*   beal_asym_le; BEAL_WP_MUX_WARM_EQ is an EQUATION of the sequences.      *)
(*   g times x is \j. g * x j, the inverse of g is inv g; g times de is      *)
(*   \s. g * de s and g times be is \s j. g * be s j.                        *)
(* - Typing hypotheses are explicit (the validity of P, the carrier of A     *)
(*   finite and nonempty, J and D finite, the hypotheses on ka, the system,  *)
(*   the zoom, the place). BEAL_WP_MUX_WARM_EQ needs none.                   *)
(*   BEAL_WP_MUX_FROZEN_EQ is stated for each tt.                            *)
(* - The cost laws: BEAL_WP_MUX_BID_SCALE uses them through                  *)
(*   BEAL_GAUSS_TRIAL_PRICE_SCALE; the file needs Beal/beal_cone.ml (also    *)
(*   loaded by Beal/beal_gauss_scale.ml and Beal/beal_power_price_zoom.ml).  *)
(* Inputs: Beal/beal_sensor_power_sensors.ml (beal_wp_mux_rig,               *)
(* beal_wp_mux_score, beal_wp_mux_term, beal_wp_mux_assign, BEAL_WP_MUX_RIG, *)
(* _RIG_SCALE, _SCORE_SCALE), Beal/beal_power_price_zoom.ml (beal_pp_frozen, *)
(* beal_pp_warm, BEAL_PP_FROZEN_EQ, _FROZEN_SCALE, _WARM_LE; with            *)
(* Beal/beal_power_price_empirical.ml: beal_pp_rig_bid, and                  *)
(* Beal/beal_power_price_torus.ml: beal_pp_wt),                              *)
(* Beal/beal_gauss_local_model.ml (beal_gauss_zoom_cold_lab,                 *)
(* beal_gauss_zoom_thermal_lab, beal_sm_scale), Beal/beal_gauss_scale.ml     *)
(* (BEAL_GAUSS_TRIAL_PRICE_SCALE, for BEAL_WP_MUX_BID_SCALE),                *)
(* Beal/beal_cone.ml (the cost laws).                                        *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_power_sensors.ml";;
needs "Beal/beal_power_price_zoom.ml";;
needs "Beal/beal_gauss_local_model.ml";;
needs "Beal/beal_gauss_scale.ml";;
needs "Beal/beal_cone.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The bid: generic quote in a lab topped with a coefficient map and         *)
(* variables, using the given seed zoom b                                    *)
let beal_wp_mux_bid = new_definition
 `beal_wp_mux_bid (k:K ring) (ka:A ring) (A:beal_env) (J:idx->bool)
                  (D:idx->bool) (N:num) (P:beal_wp_mux) (h:real)
                  (de:idx->real) (be:idx->num->real) (live:bool) (e:K->A)
                  (Z:beal_sm) (a:beal_arena) (b:I->real) (tt:real) =
    \i:I. beal_pp_rig_bid ka D (beal_wp_mux_term N P)
            (beal_wp_mux_rig k ka A J D N P e h tt live (b i)) a
            (beal_lm_pm (beal_sm_lab Z i))
            (beal_pp_wt (beal_wp_mux_score P h tt de be) (beal_sm_b Z i))`;;

(* The bid after the change of units by g (uses the cost laws) *)
let BEAL_WP_MUX_BID_SCALE = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P h de be live e v kappa
    (Z:beal_sm) (a:beal_arena) g (b:I->real) tt.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        ring_homomorphism (k,ka) e /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_sm_scaled_model k v kappa Z /\
        beal_gauss_arena ka (beal_sm_ring Z) a /\ &0 < g
        ==> beal_asym_eq (beal_sm_u Z)
              (beal_wp_mux_bid k ka A J D N P h de be live e
                 (beal_sm_scale k v Z g) (beal_gauss_arena_scale a g) b tt)
              (\i. inv g *
                   beal_wp_mux_bid k ka A J D N (beal_wp_mux_scale P g (inv g))
                     (g * h) de be live e Z a b tt i)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(MESON[BEAL_ASYM_EQ_REFL]
   `x = y ==> beal_asym_eq (u:(I)net) x y`) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:I` THEN
  ASM_SIMP_TAC[beal_wp_mux_bid; BEAL_WP_MUX_SCALE_INVARIANTS;
    BEAL_SM_SCALE_PRICE; beal_sm_scale; BEAL_SM_OF_PRICES_CLAUSES;
    BEAL_WP_MUX_RIG_SCALE] THEN
  SUBGOAL_THEN
   `beal_wp_mux_score (beal_wp_mux_scale (P:beal_wp_mux) g (inv g)) (g * h) tt
      de be = beal_wp_mux_score P h tt de be`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MAP_EVERY X_GEN_TAC [`s:idx`; `t:idx`] THEN
    MP_TAC(INST [`inv g`,`d:real`; `s:idx`,`i:idx`]
      (SPEC_ALL BEAL_WP_MUX_SCORE_SCALE)) THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_MUL_RINV; REAL_LT_IMP_NZ;
                 REAL_MUL_LID; ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC
   `X = beal_wp_mux_assign A J D N (P:beal_wp_mux) ((b:I->real) i)` THEN
  ABBREV_TAC
   `R = beal_wp_mux_rig (k:K ring) (ka:A ring) A J D N P e h tt live
                        ((b:I->real) i)` THEN
  SUBGOAL_THEN
   `FINITE (X:idx->bool) /\ ~(X = {}) /\
    beal_pp_rig (ka:A ring) X D (beal_wp_mux_term N (P:beal_wp_mux)) R /\
    beal_pp_rig_carrier (R:beal_prig) = X`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_ASSIGN_FINITE; BEAL_WP_MUX_ASSIGN_NONEMPTY;
     BEAL_WP_MUX_RIG; BEAL_WP_MUX_RIG_CARRIER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_pp_rig_bid; BEAL_PP_RIG_SCALE_CLAUSES;
                  BEAL_PP_RIG_TRIAL_SCALE] THEN
  MP_TAC(ISPECL
   [`ka:A ring`; `beal_pp_var X D (beal_wp_mux_term N (P:beal_wp_mux))`;
    `X:idx->bool`;
    `beal_pp_rig_trial (ka:A ring) D (beal_wp_mux_term N (P:beal_wp_mux)) R`;
    `a:beal_arena`; `beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`;
    `beal_pp_extend
       (beal_pp_wt (beal_wp_mux_score (P:beal_wp_mux) h tt de be)
                   (g * beal_sm_b (Z:beal_sm) i))
       (\s (n:num). &0)`; `g:real`] BEAL_GAUSS_TRIAL_PRICE_SCALE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PP_VAR_FINITE; BEAL_WP_MUX_TERM_FINITE; BEAL_PP_RIG_TRIAL;
     ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD; BEAL_SM_LAB; beal_lm_local_model;
     BEAL_SM_LAB_RING];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[BEAL_PP_SMUL_EXTEND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; beal_pp_wt; real_div; REAL_INV_MUL] THEN
  REPEAT GEN_TAC THEN UNDISCH_TAC `&0 < g` THEN CONV_TAC REAL_FIELD);;

let beal_wp_mux_frozen = new_definition
 `beal_wp_mux_frozen (k:K ring) (ka:A ring) (A:beal_env) (J:idx->bool)
                     (D:idx->bool) (N:num) (P:beal_wp_mux) (h:real)
                     (de:idx->real) (be:idx->num->real) (live:bool) (e:K->A)
                     (S:beal_gsys) (Q:beal_gzoom) (tt:real) =
    beal_pp_frozen ka D (beal_wp_mux_term N P) S Q
      (\n:num. beal_wp_mux_rig k ka A J D N P e h tt live (&n))
      (beal_wp_mux_score P h tt de be)`;;

let beal_wp_mux_warm = new_definition
 `beal_wp_mux_warm (k:K ring) (ka:A ring) (A:beal_env) (J:idx->bool)
                   (D:idx->bool) (N:num) (P:beal_wp_mux) (h:real)
                   (de:idx->real) (be:idx->num->real) (live:bool) (e:K->A)
                   (S:beal_gsys) (Q:beal_gzoom) (v:K->bool) (kappa:real)
                   (z:ZT) (tt:real) =
    beal_pp_warm ka D (beal_wp_mux_term N P) S Q
      (\n:num. beal_wp_mux_rig k ka A J D N P e h tt live (&n))
      (beal_wp_mux_score P h tt de be) v kappa z`;;

(* The rigs of a protocol at the seed scales &n (n:num) form a sequence of   *)
(* rigs as the statements of Beal/beal_power_price_zoom.ml want it           *)
let BEAL_WP_MUX_RIG_SEQ = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P e h tt live.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        ring_homomorphism (k,ka) e /\
        algebraically_closed_field ka /\ ring_char ka = 0
        ==> FINITE D /\
            (!s. s IN D ==> FINITE (beal_wp_mux_term N P s)) /\
            (!n:num.
                beal_pp_rig ka (beal_wp_mux_assign A J D N P (&n)) D
                  (beal_wp_mux_term N P)
                  (beal_wp_mux_rig k ka A J D N P e h tt live (&n)) /\
                FINITE (beal_wp_mux_assign A J D N P (&n)) /\
                ~(beal_wp_mux_assign A J D N P (&n) = {}))`,
  ASM_SMT_TAC[BEAL_WP_MUX_TERM_FINITE; BEAL_WP_MUX_ASSIGN_FINITE;
    BEAL_WP_MUX_ASSIGN_NONEMPTY; BEAL_WP_MUX_RIG]);;

let BEAL_WP_MUX_FROZEN_EQ = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P h de be live e (S:beal_gsys)
    (Q:beal_gzoom) v tt.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\ v IN tr_arith_fin_place k
        ==> beal_asym_eq (beal_gauss_zoom_u Q)
              (beal_wp_mux_frozen k ka A J D N P h de be live e S Q tt)
              (beal_wp_mux_bid k ka A J D N P h de be live e
                 (beal_gauss_zoom_cold_lab k e S Q v)
                 (beal_gauss_system_arena S)
                 (\i. &(beal_gauss_zoom_b Q i)) tt)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RIG_SEQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `S:beal_gsys`; `Q:beal_gzoom`;
    `\n:num. beal_wp_mux_assign A J D N (P:beal_wp_mux) (&n)`;
    `D:idx->bool`; `beal_wp_mux_term N (P:beal_wp_mux)`;
    `\n:num. beal_wp_mux_rig (k:K ring) (ka:A ring) A J D N P e h tt live (&n)`;
    `beal_wp_mux_score (P:beal_wp_mux) h tt de be`; `v:K->bool`]
   BEAL_PP_FROZEN_EQ) THEN
  ASM_SIMP_TAC[beal_wp_mux_frozen; beal_wp_mux_bid;
    BEAL_GAUSS_ZOOM_COLD_LAB_PRICE; beal_gauss_zoom_cold_lab;
    BEAL_SM_OF_PRICES_CLAUSES]);;

(* warm is the bid in the thermal laboratory: an equation of sequences *)
let BEAL_WP_MUX_WARM_EQ = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P h de be live e (S:beal_gsys)
    (Q:beal_gzoom) v kappa (z:ZT) tt.
        beal_wp_mux_warm k ka A J D N P h de be live e S Q v kappa z tt =
        beal_wp_mux_bid k ka A J D N P h de be live e
          (beal_gauss_zoom_thermal_lab k e S Q v kappa z)
          (beal_gauss_system_arena S)
          (\i. &(beal_gauss_zoom_b Q i)) tt`,
  REWRITE_TAC[beal_wp_mux_warm; beal_wp_mux_bid; FUN_EQ_THM; beal_pp_warm;
    BEAL_GAUSS_ZOOM_THERMAL_LAB_PRICE; beal_gauss_zoom_thermal_lab;
    BEAL_SM_OF_PRICES_CLAUSES]);;

let BEAL_WP_MUX_WARM_LE = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P h de be live e (S:beal_gsys)
    (Q:beal_gzoom) v kappa (z:ZT) tt.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\ v IN tr_arith_fin_place k /\
        &0 < kappa /\ z IN beal_gauss_zoom_z Q v kappa
        ==> beal_asym_le (beal_gauss_zoom_u Q)
              (beal_wp_mux_warm k ka A J D N P h de be live e S Q v kappa z tt)
              (beal_wp_mux_frozen k ka A J D N P h de be live e S Q tt)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RIG_SEQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_frozen; beal_wp_mux_warm] THEN
  MATCH_MP_TAC BEAL_PP_WARM_LE THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `e:K->A`;
    `\n:num. beal_wp_mux_assign A J D N (P:beal_wp_mux) (&n)`] THEN
  ASM_REWRITE_TAC[]);;

let BEAL_WP_MUX_FROZEN_SCALE = prove
 (`!(k:K ring) (ka:A ring) A J D (N:num) P h de be live e (S:beal_gsys)
    (Q:beal_gzoom) g tt.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        algebraically_closed_field ka /\ ring_char ka = 0 /\
        beal_gauss_system k ka e S /\ beal_gauss_zoom k S Q /\
        beal_gauss_system_valid k ka e S /\ &0 < g
        ==> beal_asym_eq (beal_gauss_zoom_u Q)
              (beal_wp_mux_frozen k ka A J D N (beal_wp_mux_scale P g (&1))
                 (g * h) (\s. g * de s) (\s (j:num). g * be s j) live e S Q tt)
              (\j. g * beal_wp_mux_frozen k ka A J D N P h de be live e S Q
                         tt j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_GAUSS_SYSTEM_BASE) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RIG_SEQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_mux_frozen; BEAL_WP_MUX_SCALE_INVARIANTS;
    BEAL_WP_MUX_RIG_SCALE] THEN
  SUBGOAL_THEN
   `beal_wp_mux_score (beal_wp_mux_scale (P:beal_wp_mux) g (&1)) (g * h) tt
      (\s. g * de s) (\s (j:num). g * be s j) =
    (\s t. g * beal_wp_mux_score P h tt de be s t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN MAP_EVERY X_GEN_TAC [`s:idx`; `t:idx`] THEN
    MP_TAC(INST [`&1`,`d:real`; `s:idx`,`i:idx`]
      (SPEC_ALL BEAL_WP_MUX_SCORE_SCALE)) THEN
    REWRITE_TAC[REAL_LT_01; REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `ka:A ring`; `e:K->A`; `S:beal_gsys`; `Q:beal_gzoom`;
    `\n:num. beal_wp_mux_assign A J D N (P:beal_wp_mux) (&n)`;
    `D:idx->bool`; `beal_wp_mux_term N (P:beal_wp_mux)`;
    `\n:num. beal_wp_mux_rig (k:K ring) (ka:A ring) A J D N P e h tt live (&n)`;
    `beal_wp_mux_score (P:beal_wp_mux) h tt de be`; `g:real`]
   BEAL_PP_FROZEN_SCALE) THEN
  ASM_REWRITE_TAC[]);;

type_invention_error := false;;
