(* ========================================================================= *)
(* The consequences of the raster laws for the raster of a local model       *)
(* (constants, lines, defects, pulls, raising, monotonicity, capacity, sup   *)
(* and inf) and for its layers, the focused rasters of a cut.                *)
(*                                                                           *)
(*   beal_lm_layer Lm D S a f   the layer of the cut D (D:beal_cut);         *)
(*                              BEAL_LM_LAYER: it is a screen on             *)
(*                              beal_cut_i D                                 *)
(*   The raster: BEAL_LM_RASTER_CONST, _RASTER_LINE, _RASTER_DEFECT,         *)
(*   _RASTER_PULL, _RASTER_RAISE, _RASTER_MONO_AE, BEAL_LM_FLOOR_LE,         *)
(*   BEAL_LM_RASTER_MONO, _RASTER_CONGR, BEAL_LM_TAP_LE_RASTER,              *)
(*   BEAL_LM_RASTER_LE_TAP, _RASTER_CAP_P, _RASTER_CAP, _RASTER_SUP,         *)
(*   _RASTER_INF.                                                            *)
(*   The layers: BEAL_LM_LAYER_CONST, _LAYER_SHIFT, _LAYER_RAISE,            *)
(*   _LAYER_MONO, _LAYER_SUP, _LAYER_DEFECT, _LAYER_PULL.                    *)
(* (BEAL_LM_RASTER_CONST etc are consequences for the chosen raster;         *)
(* BEAL_LM_RASTER_LAWS_CONST etc of Beal/beal_profile_raster.ml are the      *)
(* projections of the raster laws for an arbitrary raster W.)                *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_raster_basic.ml; the cut as in             *)
(* beal_sm_view of Beal/beal_profile_definitions.ml).                        *)
(* - The raster is beal_lm_raster Lm si S, a probe for every a and f         *)
(*   (BEAL_LM_RASTER_SCREEN). The measure nu is beal_lm_mu_shape Lm si S     *)
(*   (&1).                                                                   *)
(* - A cut is D:beal_cut with the sectors beal_cut_i D, beal_cut_j D and     *)
(*   BEAL_CUT_LE. The layer beal_lm_layer Lm D S a f is the raster on        *)
(*   beal_cut_j D focused to beal_cut_i D at the site beal_cone_up a:        *)
(*   beal_pc_probe_focus (series) (beal_cut_j D) (family)                    *)
(*   (beal_lm_raster Lm (beal_cut_j D) S a f) (beal_cut_i D)                 *)
(*   (beal_cone_up a), a screen on beal_cut_i D (BEAL_LM_LAYER).             *)
(* - That f r <= g r for almost all r for nu is                              *)
(*   beal_meas_ae (nu) (\r. f r <= g r); the integral of BEAL_LM_RASTER_CAP  *)
(*   is beal_meas_integral_on (nu) (:real).                                  *)
(* The Bose laws: the statements have the typing only; the needs line of     *)
(* Beal/beal_bose_existence.ml is a comment.                                 *)
(* Proofs. BEAL_LM_RASTER_CONST, _RASTER_LINE, _RASTER_DEFECT, _RASTER_PULL  *)
(* are the conjuncts BEAL_LM_RASTER_LAWS_CONST, _HINGE, _DEFECT, _TILT of    *)
(* BEAL_LM_RASTER_LAWS after unfolding beal_lm_g_line, beal_lm_g_q,          *)
(* beal_lm_g_cost, beal_lm_g_bend, beal_lm_g_score, beal_lm_g_sc. The        *)
(* others use the public laws BEAL_PC_PROBE_DEFECT_EQ_ZERO,                  *)
(* _DEFECT_TAP_RIGHT, _EQ_OF_LEN, _DEFECT_OF_GE, _DEFECT_EQ_SUB_INF,         *)
(* _FOCUS_TAP, _SHIFT_FOCUS, _FOCUS_RAISE, _FOCUS_MONO, _FOCUS_SUP,          *)
(* _DEFECT_FOCUS, _PULL_FOCUS and the cost lemmas of                         *)
(* Beal/beal_profile_raster_basic.ml. BEAL_LM_RASTER_SUP and                 *)
(* BEAL_LM_RASTER_INF use the tactic BEAL_LM_G_COMPLETE_ASYM_TAC of          *)
(* Beal/beal_profile_raster_complete.ml.                                     *)
(* Inputs: Beal/beal_profile_raster_complete.ml (BEAL_LM_RASTER_LAWS),       *)
(* Beal/beal_cut.ml.                                                         *)
(* Arithmetic priority: real. No natural number variable occurs.             *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_raster_complete.ml";;
needs "Beal/beal_cut.ml";;
(* needs "Beal/beal_bose_existence.ml";; the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Layers.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* The layer: the raster of the inner sector of a cut, focused to the        *)
(* outer one                                                                 *)
let beal_lm_layer = new_definition
 `beal_lm_layer (Lm:beal_lm) (D:beal_cut) (S:beal_shape) (a:real)
                (f:real->real) =
     beal_pc_probe_focus (beal_lm_series Lm) (beal_cut_j D)
       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
       (beal_lm_raster Lm (beal_cut_j D) S a f) (beal_cut_i D) (beal_cone_up a)`;;

(* a layer is a screen on the outer sector of the cut *)
let BEAL_LM_LAYER = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a f.
           beal_lm_local_model p Lm
           ==> beal_lm_screen Lm (beal_cut_i D) S (beal_lm_layer Lm D S a f)`,
  ASM_SMT_TAC[beal_lm_screen; beal_lm_layer; BEAL_PC_PROBE_FOCUS; BEAL_LM_SERIES;
    BEAL_LM_RASTER_SCREEN]);;

(* ------------------------------------------------------------------------- *)
(* The raster of a local model.                                              *)
(* ------------------------------------------------------------------------- *)

(* The conjunct BEAL_LM_RASTER_LAWS_CONST of the raster laws *)
let BEAL_LM_RASTER_CONST = prove
 (`!p (Lm:beal_lm) si S a.
           beal_lm_local_model p Lm
           ==> (beal_lm_raster Lm si S a (\r. a)) =
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))`,
  ASM_SMT_TAC[BEAL_LM_RASTER_LAWS; BEAL_LM_RASTER_LAWS_CONST]);;

(* The conjunct BEAL_LM_RASTER_LAWS_HINGE of the raster laws *)
let BEAL_LM_RASTER_LINE = prove
 (`!p (Lm:beal_lm) si S a b s.
           beal_lm_local_model p Lm /\
           &0 < s
           ==> (beal_lm_raster Lm si S a (beal_lm_g_line a b s)) = (beal_lm_g_q Lm si S a b s)`,
  ASM_SMT_TAC[BEAL_LM_G_LINE; beal_lm_g_q; BEAL_LM_RASTER_LAWS; BEAL_LM_RASTER_LAWS_HINGE]);;

(* The conjunct BEAL_LM_RASTER_LAWS_DEFECT of the raster laws *)
let BEAL_LM_RASTER_DEFECT = prove
 (`!p (Lm:beal_lm) si S a f g.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial a g
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_defect (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_raster Lm si S a f)
                    (beal_lm_raster Lm si S a g))
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) f g))`,
  ASM_SIMP_TAC[beal_lm_g_cost; BEAL_LM_RASTER_LAWS; BEAL_LM_RASTER_LAWS_DEFECT]);;

(* The conjunct BEAL_LM_RASTER_LAWS_TILT of the raster laws *)
let BEAL_LM_RASTER_PULL = prove
 (`!p (Lm:beal_lm) si S a b f c k.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           a <= b /\
           beal_lm_g_score Lm c k
           ==> (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_raster Lm si S a f)
                  (beal_cone_up b) (beal_lm_g_sc Lm S c)) =
                 (beal_lm_raster Lm si S b (beal_lm_g_bend b k f))`,
  ASM_SMT_TAC[beal_lm_g_score; beal_lm_g_sc; beal_lm_g_bend; BEAL_LM_RASTER_LAWS;
    BEAL_LM_RASTER_LAWS_TILT]);;

(* From BEAL_LM_G_PULL_ONE, BEAL_LM_RASTER_PULL, BEAL_LM_G_SCORE_ONE *)
let BEAL_LM_RASTER_RAISE = prove
 (`!p (Lm:beal_lm) si S a b f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           a <= b
           ==> (beal_pc_probe_sup (beal_lm_raster Lm si S a f)
                  (beal_pc_probe_tap (beal_lm_series Lm) si
                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up b))) =
                 (beal_lm_raster Lm si S b (\r. max b (f r)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_lm_screen (Lm:beal_lm) si S (beal_lm_raster Lm si S a f)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_RASTER; beal_lm_is_raster]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_LM_G_PULL_ONE] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `b:real`; `f:real->real`;
    `ring_1 (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`; `&0`]
   BEAL_LM_RASTER_PULL) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_G_SCORE_ONE]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_lm_g_bend; real_div; REAL_MUL_LZERO; REAL_SUB_RZERO]);;

let BEAL_LM_RASTER_MONO_AE = prove
 (`!p (Lm:beal_lm) si S a b f g.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial b g /\
           a <= b /\
           beal_meas_ae (beal_lm_mu_shape Lm si S (&1)) (\r. f r <= g r)
           ==> beal_pc_probe_le (beal_lm_raster Lm si S a f) (beal_lm_raster Lm si S b g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC `beal_lm_raster (Lm:beal_lm) si S b (\r. max b (f r))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM BEAL_LM_RASTER_RAISE; beal_pc_probe_le; beal_pc_probe_sup];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `beal_lm_raster (Lm:beal_lm) si S b (\r. max b (f r))`;
    `beal_lm_raster (Lm:beal_lm) si S b g`] BEAL_PC_PROBE_DEFECT_EQ_ZERO) THEN
  REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_RASTER_SCREEN];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `b:real`;
    `(\r. max b (f r)):real->real`; `g:real->real`] BEAL_LM_RASTER_DEFECT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_RADIAL_RAISE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_lm_g_cost (beal_lm_mu_shape (Lm:beal_lm) si S (&1)) (\r. max b (f r)) g = &0`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[beal_lm_g_cost] THEN
  MP_TAC(ISPECL
   [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `(:real)`;
    `\r:real. max (max b (f r) - g r) (&0)`; `\r:real. &0`]
   BEAL_MEAS_INTEGRAL_CONGR_AE) THEN
  REWRITE_TAC[BEAL_MEAS_INTEGRAL_CONST; REAL_MUL_RZERO] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MATCH_MP_TAC BEAL_MEAS_AE_MONO THEN
  EXISTS_TAC `\r:real. f r <= g r /\ &0 < r` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAS_AE_AND; BEAL_PROF_SPECTRUM_POSITIVE; BEAL_LM_G_SPECTRUM_MU_SHAPE];
    ASM_SMT_TAC[BEAL_PROF_RADIAL_LE]]);;

let BEAL_LM_FLOOR_LE = prove
 (`!a b f g.
           beal_prof_radial a f /\
           beal_prof_radial b g /\
           (!r. &0 < r ==> f r <= g r)
           ==> a <= b`,
  ASM_SMT_TAC[BEAL_PROF_RADIAL_NEAR; REAL_HALF]);;

let BEAL_LM_RASTER_MONO = prove
 (`!p (Lm:beal_lm) si S a b f g.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial b g /\
           (!r. &0 < r ==> f r <= g r)
           ==> beal_pc_probe_le (beal_lm_raster Lm si S a f) (beal_lm_raster Lm si S b g)`,
  ASM_SMT_TAC[BEAL_LM_RASTER_MONO_AE; BEAL_LM_FLOOR_LE; BEAL_PROF_SPECTRUM_AE;
    BEAL_LM_G_SPECTRUM_MU_SHAPE]);;

let BEAL_LM_RASTER_CONGR = prove
 (`!p (Lm:beal_lm) si S a b f g.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial b g /\
           (!r. &0 < r ==> f r = g r)
           ==> (beal_lm_raster Lm si S a f) = (beal_lm_raster Lm si S b g)`,
  ASM_SMT_TAC[BEAL_PC_PROBE_LE_ANTISYM; BEAL_LM_RASTER_MONO]);;

let BEAL_LM_TAP_LE_RASTER = prove
 (`!p (Lm:beal_lm) si S a f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f
           ==> beal_pc_probe_le
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))
                 (beal_lm_raster Lm si S a f)`,
  ASM_SMT_TAC[BEAL_LM_RASTER_CONST; BEAL_LM_RASTER_MONO; BEAL_PROF_RADIAL_CONST;
    BEAL_PROF_RADIAL_LE]);;

let BEAL_LM_RASTER_LE_TAP = prove
 (`!p (Lm:beal_lm) si S a b f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           (!r. &0 < r ==> f r <= b)
           ==> beal_pc_probe_le (beal_lm_raster Lm si S a f)
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up b))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_LM_RASTER_CONST; BEAL_LM_RASTER_MONO; BEAL_PROF_RADIAL_CONST]);;

let BEAL_LM_RASTER_CAP_P = prove
 (`!p (Lm:beal_lm) si S a f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_cap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_raster Lm si S a f)
                    (beal_cone_up a))
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) f (\r. a)))`,
  ASM_SMT_TAC[BEAL_LM_RASTER_DEFECT; BEAL_PROF_RADIAL_CONST; BEAL_LM_RASTER_CONST;
    BEAL_ASYM_EQ_TRANS; BEAL_ASYM_EQ_SYM; BEAL_PC_PROBE_DEFECT_TAP_RIGHT; BEAL_LM_SERIES_CLAUSES;
    BEAL_LM_TAP_LE_RASTER]);;

let BEAL_LM_RASTER_CAP = prove
 (`!p (Lm:beal_lm) si S a f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_cap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_raster Lm si S a f)
                    (beal_cone_up a))
                 (\i. (beal_meas_integral_on (beal_lm_mu_shape Lm si S (&1)) (:real) (\r. f r - a)))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_LM_G_COST_BASE; BEAL_LM_G_SPECTRUM_MU_SHAPE] THEN
  MATCH_MP_TAC BEAL_LM_RASTER_CAP_P THEN ASM_MESON_TAC[]);;

let BEAL_LM_RASTER_SUP = prove
 (`!p (Lm:beal_lm) si S a f g.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial a g
           ==> (beal_pc_probe_sup (beal_lm_raster Lm si S a f) (beal_lm_raster Lm si S a g)) =
                 (beal_lm_raster Lm si S a (\r. max (f r) (g r)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  MATCH_MP_TAC BEAL_PC_PROBE_EQ_OF_LEN THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_SUP; BEAL_LM_SERIES_CLAUSES;
               BEAL_LM_RASTER_SCREEN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_SUP_LE THEN ASM_SMT_TAC[BEAL_LM_RASTER_MONO; BEAL_PROF_RADIAL_SUP];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_LM_RASTER_DEFECT) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                 `a:real`; `\r. max ((f:real->real) r) (g r)`]
        BEAL_LM_RASTER_CAP_P) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                 `a:real`; `g:real->real`] BEAL_LM_RASTER_CAP_P) THEN
  ASM_SIMP_TAC[BEAL_LM_G_COST_EQ_SUB; beal_pc_probe_defect; beal_pc_probe_cap;
    BEAL_PROF_RADIAL_SUP] THEN
  REPEAT DISCH_TAC THEN
  BEAL_LM_G_COMPLETE_ASYM_TAC);;

let BEAL_LM_RASTER_INF = prove
 (`!p (Lm:beal_lm) si S a f g.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial a g
           ==> (beal_pc_probe_inf (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (beal_lm_raster Lm si S a f) (beal_lm_raster Lm si S a g)) =
                 (beal_lm_raster Lm si S a (\r. min (f r) (g r)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  SUBGOAL_THEN
   `beal_pc_probe_le
      (beal_lm_raster (Lm:beal_lm) si S a (\r. min ((f:real->real) r) (g r)))
      (beal_lm_raster Lm si S a f) /\
    beal_pc_probe_le
      (beal_lm_raster (Lm:beal_lm) si S a (\r. min ((f:real->real) r) (g r)))
      (beal_lm_raster Lm si S a g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_RASTER_MONO; BEAL_PROF_RADIAL_INF];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC BEAL_PC_PROBE_EQ_OF_LEN THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_INF; BEAL_LM_SERIES_CLAUSES;
               BEAL_LM_RASTER_SCREEN] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_LE_INF; BEAL_LM_RASTER_SCREEN];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_raster (Lm:beal_lm) si S a f`;
    `beal_lm_raster (Lm:beal_lm) si S a (\r. min ((f:real->real) r) (g r))`]
   BEAL_PC_PROBE_DEFECT_OF_GE) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_raster (Lm:beal_lm) si S a f`;
    `beal_lm_raster (Lm:beal_lm) si S a g`]
   BEAL_PC_PROBE_DEFECT_EQ_SUB_INF) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                 `a:real`; `f:real->real`;
                 `\r. min ((f:real->real) r) (g r)`]
        BEAL_LM_RASTER_DEFECT) THEN
  MP_TAC(SPEC_ALL BEAL_LM_RASTER_DEFECT) THEN
  MP_TAC(ISPECL [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `f:real->real`;
                 `\r. min ((f:real->real) r) (g r)`; `f:real->real`;
                 `g:real->real`] BEAL_LM_G_COST_CONGR) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_LM_RASTER_SCREEN; BEAL_PROF_RADIAL_INF] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REPEAT DISCH_TAC THEN BEAL_LM_G_COMPLETE_ASYM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The layers of a cut.                                                      *)
(* ------------------------------------------------------------------------- *)

(* From BEAL_LM_RASTER_CONST and the public law BEAL_PC_PROBE_FOCUS_TAP *)
let BEAL_LM_LAYER_CONST = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a.
           beal_lm_local_model p Lm
           ==> (beal_lm_layer Lm D S a (\r. a)) =
                 (beal_pc_probe_tap (beal_lm_series Lm) (beal_cut_i D)
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))`,
  ASM_SMT_TAC[beal_lm_layer; BEAL_LM_RASTER_CONST; BEAL_PC_PROBE_FOCUS_TAP; BEAL_CUT_LE;
    BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS]);;

let BEAL_LM_LAYER_SHIFT = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a f t.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f
           ==> (beal_pc_probe_shift (beal_lm_series Lm) (beal_cut_i D)
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_layer Lm D S a f)
                  (beal_cone_up t)) = (beal_lm_layer Lm D S (a + t) (\r. f r + t))`,
  ASM_SMT_TAC[beal_lm_layer; BEAL_PC_PROBE_SHIFT_FOCUS; BEAL_CUT_LE; BEAL_LM_SERIES;
    BEAL_LM_RASTER_SCREEN; BEAL_CONE_UP_ADD; BEAL_LM_RASTER_LAWS; BEAL_LM_RASTER_LAWS_SHIFT]);;

let BEAL_LM_LAYER_RAISE = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a b f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           a <= b
           ==> (beal_pc_probe_sup (beal_lm_layer Lm D S a f)
                  (beal_pc_probe_tap (beal_lm_series Lm) (beal_cut_i D)
                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up b))) =
                 (beal_lm_layer Lm D S b (\r. max b (f r)))`,
  ASM_SMT_TAC[beal_lm_layer; BEAL_PC_PROBE_FOCUS_RAISE; BEAL_CUT_LE; BEAL_LM_G_UP_LE;
    BEAL_LM_SERIES; BEAL_LM_RASTER_SCREEN; BEAL_LM_RASTER_RAISE]);;

let BEAL_LM_LAYER_MONO = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a b f g.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial b g /\
           (!r. &0 < r ==> f r <= g r)
           ==> beal_pc_probe_le (beal_lm_layer Lm D S a f) (beal_lm_layer Lm D S b g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a <= b` ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_LM_FLOOR_LE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_TRANS THEN
  EXISTS_TAC `beal_lm_layer (Lm:beal_lm) D S b (\r. max b (f r))` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM BEAL_LM_LAYER_RAISE; beal_pc_probe_le; beal_pc_probe_sup];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_lm_layer; BEAL_PC_PROBE_FOCUS_MONO; BEAL_CUT_LE; BEAL_LM_SERIES;
    BEAL_LM_RASTER_SCREEN; BEAL_LM_RASTER_MONO; BEAL_PROF_RADIAL_RAISE; BEAL_PROF_RADIAL_LE]);;

let BEAL_LM_LAYER_SUP = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a f g.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial a g
           ==> (beal_pc_probe_sup (beal_lm_layer Lm D S a f) (beal_lm_layer Lm D S a g)) =
                 (beal_lm_layer Lm D S a (\r. max (f r) (g r)))`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[beal_lm_layer; BEAL_PC_PROBE_FOCUS_SUP; BEAL_CUT_LE;
    BEAL_LM_SERIES; BEAL_LM_RASTER_SCREEN; BEAL_LM_RASTER_SUP]);;

let BEAL_LM_LAYER_DEFECT = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a f g.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial a g
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_defect (beal_lm_series Lm) (beal_cut_i D)
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_layer Lm D S a f)
                    (beal_lm_layer Lm D S a g))
                 (\i. (beal_lm_g_cost (beal_lm_mu_shape Lm (beal_cut_j D) S (&1)) f g))`,
  ASM_SMT_TAC[beal_lm_layer; BEAL_ASYM_EQ_TRANS; BEAL_PC_PROBE_DEFECT_FOCUS; BEAL_LM_SERIES_CLAUSES;
    BEAL_CUT_LE; BEAL_LM_SERIES; BEAL_LM_RASTER_SCREEN; BEAL_LM_RASTER_DEFECT]);;

let BEAL_LM_LAYER_PULL = prove
 (`!p (Lm:beal_lm) (D:beal_cut) S a b f c k.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           a <= b /\
           beal_lm_g_score Lm c k
           ==> (beal_pc_probe_pull (beal_lm_series Lm) (beal_cut_i D)
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_layer Lm D S a f)
                  (beal_cone_up b) (beal_lm_g_sc Lm S c)) =
                 (beal_lm_layer Lm D S b (beal_lm_g_bend b k f))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_LM_G_PULL_SC_RAISE; BEAL_LM_LAYER; beal_lm_layer] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `beal_cut_i D`; `beal_cut_j D`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `beal_lm_raster (Lm:beal_lm) (beal_cut_j D) S a f`;
    `beal_cone_up a`; `beal_lm_g_sc (Lm:beal_lm) S c`] BEAL_PC_PROBE_PULL_FOCUS) THEN
  REWRITE_TAC[BEAL_CUT_LE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_RASTER_SCREEN; BEAL_LM_QUERY_GROUPS;
                  BEAL_LM_G_SC];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `beal_cut_i D`; `beal_cut_j D`;
    `(\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))`;
    `beal_pc_probe_pull (beal_lm_series (Lm:beal_lm)) (beal_cut_j D)
       (\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))
       (\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i))
       (beal_lm_raster (Lm:beal_lm) (beal_cut_j D) S a f) (beal_cone_up a)
       (beal_lm_g_sc Lm S c)`;
    `beal_cone_up a`; `beal_cone_up b`] BEAL_PC_PROBE_FOCUS_RAISE) THEN
  REWRITE_TAC[BEAL_CUT_LE] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_UP_LE; BEAL_LM_SERIES; BEAL_PC_PROBE_PULL; BEAL_LM_RASTER_SCREEN;
     BEAL_LM_QUERY_GROUPS; BEAL_LM_G_SC];
    DISCH_THEN SUBST1_TAC] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `beal_cut_j D`; `S:beal_shape`;
    `beal_lm_raster (Lm:beal_lm) (beal_cut_j D) S a f`; `a:real`; `b:real`; `c:B`]
   BEAL_LM_G_PULL_SC_RAISE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_RASTER; beal_lm_is_raster];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC BEAL_LM_RASTER_PULL THEN ASM_MESON_TAC[]);;

type_invention_error := false;;
