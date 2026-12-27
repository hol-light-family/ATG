(* ========================================================================= *)
(* The consequences of the window laws of one scaled model for the profile   *)
(* probes beal_sm_win and beal_sm_view: monotonicity and congruence in the   *)
(* profile, the comparison with taps and masks, the lattice operations,      *)
(* shift and pulls of views, the product rules for values, values in the     *)
(* range of a scaling, and the capacities and defects (integrals of the      *)
(* profile against beal_prof_log_haar; the band profiles beal_band_up and    *)
(* beal_band_lid).                                                           *)
(*                                                                           *)
(* Encoding (as in Beal/beal_profile_rules.ml, whose head describes the      *)
(* forms).                                                                   *)
(* - The window laws are the hypothesis beal_sm_window_laws k v kappa Z of   *)
(*   every statement, next to the typing beal_sm_scaled_model k v kappa Z    *)
(*   (the first kind in the head of Beal/beal_profile_rules.ml);             *)
(*   BEAL_SM_VIEW_FULL and BEAL_SM_VIEW_RES have the typing only. No         *)
(*   statement of this file uses the profile laws or the Bose laws: neither  *)
(*   Beal/beal_profile_existence.ml nor Beal/beal_bose_existence.ml is among *)
(*   the needs lines.                                                        *)
(* - The family of groups of a win or a view at the shape S is               *)
(*   \z. beal_prof_shape_xgroup S (beal_sm_r Z z); in the statements at the  *)
(*   shape Beal_shape_id (BEAL_SM_HAS_VIEW_CONST_MUL, _HAS_VIEW_MUL_MIXED,   *)
(*   _HAS_VIEW_MUL, _HAS_VIEW_OF_DVD, _HAS_VIEW_CONGR, _WIN_CAP_UP,          *)
(*   _VIEW_CAP_UP) the family and the                                        *)
(*   carriers are \z. ring_additive_group (beal_sm_r Z z),                   *)
(*   ring_carrier (beal_sm_r Z z) (BEAL_SM_SHAPE_GROUPS_ID).                 *)
(* - A view on the cut c is a probe on the sector beal_cut_i c, with the     *)
(*   subsector beal_cut_j c; the full cut of a sector is beal_cut_full si;   *)
(*   the mask is beal_pc_probe_mask (beal_sm_series Z) (beal_cut_i c) X      *)
(*   (beal_cut_j c) (beal_cone_up a) (beal_cone_up t) (the sector of the     *)
(*   probe first).                                                           *)
(* - The origin of the plane is vec 0 (BEAL_SM_TAP_LE_WIN_ZERO,              *)
(*   _WIN_CAP_ZERO, _VIEW_CAP_ZERO); the site up a is                        *)
(*   beal_cone_up a (beal_cone_up (&0) = vec 0: BEAL_CONE_UP_ZERO).          *)
(* - Values. A family of elements of the stage rings, or of the carriers of  *)
(*   a shape, is x:beal_sm_iota->idx typed at every index (it enters the     *)
(*   map of a pull); a hypothesis on its zoomed valuation is that typing     *)
(*   and beal_sm_val Z x d. The pointwise product of two values in the       *)
(*   stage rings is \z w. ring_mul (beal_sm_r Z z) (x z w) (y z w); the      *)
(*   scaling of a shape and the map of a bilinear map on the carriers are    *)
(*   beal_prof_shape_xscale, beal_prof_shape_bilin_xf; divisibility is       *)
(*   ring_divides (beal_sm_r Z z) (x z) (y z w); that y z w is in the range  *)
(*   of the scaling by x z is ?y'. y' IN beal_prof_shape_x S (beal_sm_r Z z) *)
(*   /\ y z w = beal_prof_shape_xscale S (beal_sm_r Z z) (x z) y'.           *)
(* - BEAL_SM_HAS_VIEW_OF_RANGE, _HAS_VIEW_OF_DVD: the conclusion             *)
(*   beal_pc_world_has W .. y is normalized and the hypotheses               *)
(*   beal_pc_world_typed, beal_pc_world_at are not, so the world             *)
(*   beal_pc_world (beal_sm_series Z) W and the typing beal_pc_val .. y are  *)
(*   explicit. In BEAL_SM_HAS_VIEW_CONGR the world comes from the hypothesis *)
(*   beal_pc_world_has W .. y and only the typing of y' is explicit.         *)
(* - Asymptotic equations are beal_asym_eq (beal_sm_uu Z) between sequences  *)
(*   on beal_sm_iota; a constant c is \z. c; a difference of two lengths is  *)
(*   pointwise; the dimension of a shape is &(beal_prof_shape_dim S) (1 at   *)
(*   Beal_shape_id: BEAL_PROF_SHAPE_CARD_ID); the integrals are              *)
(*   beal_meas_integral_on beal_prof_log_haar (:real), integrability is      *)
(*   beal_meas_integrable_on beal_prof_log_haar (:real); a window is         *)
(*   beal_prof_window a f.                                                   *)
(* - Bands: D:beal_band, with beal_band_up D a t, beal_band_lid D a t b,     *)
(*   beal_band_len D, beal_band_width D and the set beal_band_set D.         *)
(* Lemma: BEAL_PROF_LAWS_SUB_ADD (z = (z - y) + y in a ring).                *)
(* Inputs: Beal/beal_profile_rules.ml (beal_sm_window_laws and its           *)
(* projections; through it beal_sm_win, beal_sm_view with their typing, the  *)
(* scaled model, beal_sm_val, the cuts, beal_prof_energy_le, the public      *)
(* constants of the probe calculus),                                         *)
(* Beal/beal_probe_calculus_reading_laws.ml (the laws of focus, res, tap,    *)
(* pull, cap, defect, beal_pc_world_has). Through                            *)
(* Beal/beal_profile_definitions.ml and Beal/beal_profile_covers.ml:         *)
(* Beal/beal_profile_band.ml (beal_band_up, beal_band_lid and their          *)
(* integrals), Beal/beal_profile_radial.ml, Beal/beal_profile_log_haar.ml.   *)
(* Proofs. BEAL_SM_HAS_VIEW_OF_RANGE: the inverse of the scaling is a right  *)
(* inverse chosen by @ on the range, with the zero of the group as the       *)
(* default (so that the pulled value is typed at every index and sample).    *)
(* The equations between lengths, capacities and defects are assembled by    *)
(* BEAL_ASYM_LINARITH_TAC from the rule BEAL_SM_WINDOW_LAWS_WIN_LEN_SUB and  *)
(* the laws BEAL_PC_PROBE_CAP_FOCUS, BEAL_PC_PROBE_DEFECT_FOCUS,             *)
(* BEAL_PC_PROBE_DEFECT_OF_GE.                                               *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)
(* Pruned for this repository: 46 of the 52 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_probe_calculus_reading_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Windows and views: order, congruence, lattice operations, pulls, values.  *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_VIEW_FULL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_sm_view Z (beal_cut_full si) S a f = beal_sm_win Z si S a f`,
  ASM_SMT_TAC[beal_sm_view; BEAL_CUT_FULL_I; BEAL_CUT_FULL_J; BEAL_PC_PROBE_FOCUS_SELF;
    BEAL_SM_SERIES; BEAL_SM_WIN]);;

(* win is monotone in the floor and in the profile *)
let BEAL_SM_WIN_MONO2 = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a b f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        a <= b /\
        (!r. &0 < r ==> f r <= g r)
        ==> beal_pc_probe_le (beal_sm_win Z si S a f) (beal_sm_win Z si S b g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_MONO_AE) THEN
  ASM_REWRITE_TAC[BEAL_PROF_LOG_HAAR_AE] THEN
  SUBGOAL_THEN `{r | &0 < r /\ ~((f:real->real) r <= g r)} = {}`
   (fun th -> REWRITE_TAC[th; REAL_NEGLIGIBLE_EMPTY]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]);;

let BEAL_SM_WIN_MONO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        (!r. &0 < r ==> f r <= g r)
        ==> beal_pc_probe_le (beal_sm_win Z si S a f) (beal_sm_win Z si S a g)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_SM_WIN_MONO2; REAL_LE_REFL]);;

let BEAL_SM_WIN_CONGR_AE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        beal_meas_ae beal_prof_log_haar (\r. f r = g r)
        ==> beal_sm_win Z si S a f = beal_sm_win Z si S a g`,
  ASM_SMT_TAC[BEAL_PC_PROBE_LE_ANTISYM; BEAL_SM_WINDOW_LAWS_WIN_MONO_AE;
    BEAL_MEAS_AE_MONO]);;

let BEAL_SM_WIN_CONGR = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        (!r. &0 < r ==> f r = g r)
        ==> beal_sm_win Z si S a f = beal_sm_win Z si S a g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SM_WIN_CONGR_AE THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[BEAL_PROF_LOG_HAAR_AE] THEN
  SUBGOAL_THEN `{r | &0 < r /\ ~((f:real->real) r = g r)} = {}`
   (fun th -> REWRITE_TAC[th; REAL_NEGLIGIBLE_EMPTY]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]);;

let BEAL_SM_TAP_LE_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up a))
              (beal_sm_win Z si S a f)`,
  ASM_SMT_TAC[BEAL_SM_WINDOW_LAWS_WIN_CONST; BEAL_SM_WIN_MONO; BEAL_PROF_RADIAL_CONST;
    BEAL_PROF_RADIAL_LE]);;

let BEAL_SM_TAP_LE_WIN_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial (&0) f
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (vec 0))
              (beal_sm_win Z si S (&0) f)`,
  ASM_SMT_TAC[BEAL_CONE_UP_ZERO; BEAL_SM_TAP_LE_WIN]);;

let BEAL_SM_WIN_LE_TAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a t f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!r. &0 < r ==> f r <= t)
        ==> beal_pc_probe_le (beal_sm_win Z si S a f)
              (beal_pc_probe_tap (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up t))`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[BEAL_SM_WINDOW_LAWS_WIN_CONST; BEAL_SM_WIN_MONO2; BEAL_PROF_RADIAL_CONST;
    BEAL_PROF_RADIAL_LE; REAL_LT_01]);;

let BEAL_SM_VIEW_CONST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_sm_view Z c S a (\r. a) =
            beal_pc_probe_tap (beal_sm_series Z) (beal_cut_i c)
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up a)`,
  ASM_SMT_TAC[beal_sm_view; BEAL_SM_WINDOW_LAWS_WIN_CONST; BEAL_PC_PROBE_FOCUS_TAP;
    BEAL_CUT_LE; BEAL_SM_SERIES; BEAL_SM_SHAPE_GROUPS]);;

let BEAL_SM_VIEW_RES = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_probe_res (beal_sm_series Z) (beal_cut_i c)
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_view Z c S a f) (beal_cut_j c) =
            beal_sm_win Z (beal_cut_j c) S a f`,
  ASM_SMT_TAC[beal_sm_view; BEAL_PC_PROBE_RES_FOCUS; BEAL_CUT_LE; BEAL_SM_SERIES;
    BEAL_SM_WIN]);;

let BEAL_SM_TAP_LE_VIEW = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up a))
              (beal_sm_view Z c S a f)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_SM_VIEW_CONST; beal_sm_view; BEAL_PC_PROBE_FOCUS_MONO; BEAL_CUT_LE;
    BEAL_SM_SERIES; BEAL_SM_WIN; BEAL_SM_WIN_MONO; BEAL_PROF_RADIAL_CONST;
    BEAL_PROF_RADIAL_LE]);;

let BEAL_SM_VIEW_LE_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f
        ==> beal_pc_probe_le (beal_sm_view Z c S a f)
                             (beal_sm_win Z (beal_cut_i c) S a f)`,
  ASM_SMT_TAC[beal_sm_view; BEAL_PC_PROBE_FOCUS_LE_IFF; BEAL_CUT_LE; BEAL_SM_SERIES;
    BEAL_SM_WIN; BEAL_SM_TAP_LE_WIN; BEAL_SM_WINDOW_LAWS_WIN_RES; BEAL_PC_PROBE_LE_REFL]);;

let BEAL_SM_VIEW_LE_MASK = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a t f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!r. &0 < r ==> f r <= t)
        ==> beal_pc_probe_le (beal_sm_view Z c S a f)
              (beal_pc_probe_mask (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cut_j c)
                 (beal_cone_up a) (beal_cone_up t))`,
  ASM_SIMP_TAC[beal_sm_view; beal_pc_probe_mask; BEAL_PC_PROBE_FOCUS_MONO; BEAL_CUT_LE;
    BEAL_SM_SERIES; BEAL_SM_WIN; BEAL_PC_PROBE_TAP; BEAL_SM_SHAPE_GROUPS;
    BEAL_SM_WIN_LE_TAP]);;

let BEAL_SM_VIEW_MONO_AE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a b f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        a <= b /\
        beal_meas_ae beal_prof_log_haar (\r. f r <= g r)
        ==> beal_pc_probe_le (beal_sm_view Z c S a f) (beal_sm_view Z c S b g)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [beal_sm_view] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_cut_i c`; `beal_cut_j c`;
    `\z:beal_sm_iota. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_win (Z:beal_sm) (beal_cut_j c) S a f`;
    `beal_sm_view (Z:beal_sm) c S b g`; `beal_cone_up a`]
   BEAL_PC_PROBE_FOCUS_LE_IFF) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[BEAL_CUT_LE] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[BEAL_SM_SERIES];
      ASM_SMT_TAC[BEAL_SM_WIN];
      ASM_SMT_TAC[BEAL_SM_VIEW];
      TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_pc_probe_tap (beal_sm_series (Z:beal_sm))
        (beal_cut_i c) (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up b)` THEN
      ASM_SMT_TAC[BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_UP; BEAL_SM_SERIES;
        BEAL_SM_SHAPE_GROUPS; BEAL_SM_TAP_LE_VIEW]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SMT_TAC[BEAL_SM_VIEW_RES; BEAL_SM_WINDOW_LAWS_WIN_MONO_AE]);;

(* view is monotone in the floor and in the profile *)
let BEAL_SM_VIEW_MONO2 = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a b f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        a <= b /\
        (!r. &0 < r ==> f r <= g r)
        ==> beal_pc_probe_le (beal_sm_view Z c S a f) (beal_sm_view Z c S b g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SM_VIEW_MONO_AE THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`] THEN
  ASM_REWRITE_TAC[BEAL_PROF_LOG_HAAR_AE] THEN
  SUBGOAL_THEN `{r | &0 < r /\ ~((f:real->real) r <= g r)} = {}`
   (fun th -> REWRITE_TAC[th; REAL_NEGLIGIBLE_EMPTY]) THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]);;

let BEAL_SM_VIEW_MONO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        (!r. &0 < r ==> f r <= g r)
        ==> beal_pc_probe_le (beal_sm_view Z c S a f) (beal_sm_view Z c S a g)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_SM_VIEW_MONO2; REAL_LE_REFL]);;

let BEAL_SM_VIEW_CONGR = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        (!r. &0 < r ==> f r = g r)
        ==> beal_sm_view Z c S a f = beal_sm_view Z c S a g`,
  ASM_SMT_TAC[beal_sm_view; BEAL_SM_WIN_CONGR]);;

let BEAL_SM_VIEW_SUP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g
        ==> beal_pc_probe_sup (beal_sm_view Z c S a f) (beal_sm_view Z c S a g) =
            beal_sm_view Z c S a (\r. max (f r) (g r))`,
  ASM_SMT_TAC[beal_sm_view; BEAL_SM_WINDOW_LAWS_WIN_SUP; BEAL_PC_PROBE_FOCUS_SUP;
    BEAL_CUT_LE; BEAL_SM_SERIES; BEAL_SM_WIN]);;

let BEAL_SM_VIEW_RAISE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a b f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        a <= b
        ==> beal_pc_probe_sup (beal_sm_view Z c S a f)
              (beal_pc_probe_tap (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up b)) =
            beal_sm_view Z c S b (\r. max b (f r))`,
  ASM_SMT_TAC[beal_sm_view; BEAL_PC_PROBE_FOCUS_RAISE; BEAL_CUT_LE; BEAL_CONE_TEMP_UP;
    BEAL_SM_SERIES; BEAL_SM_WIN; BEAL_SM_WINDOW_LAWS_WIN_RAISE]);;

let BEAL_SM_VIEW_SHIFT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f t.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f
        ==> beal_pc_probe_shift (beal_sm_series Z) (beal_cut_i c)
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_view Z c S a f) (beal_cone_up t) =
            beal_sm_view Z c S (a + t) (\r. f r + t)`,
  ASM_SMT_TAC[beal_sm_view; BEAL_PC_PROBE_SHIFT_FOCUS; BEAL_CUT_LE; BEAL_SM_SERIES;
    BEAL_SM_WIN; BEAL_SM_WINDOW_LAWS_WIN_SHIFT; BEAL_CONE_UP_ADD]);;

let BEAL_SM_VIEW_PULL_SCALE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f x d.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!z. x z IN ring_carrier (beal_sm_r Z z)) /\
        beal_sm_val Z x d
        ==> beal_pc_probe_pull (beal_sm_series Z) (beal_cut_i c)
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_view Z c S a f) (beal_cone_up a)
              (\z. beal_prof_shape_xscale S (beal_sm_r Z z) (x z)) =
            beal_sm_view Z c S a (\r. max a (f r - d / r))`,
  REPEAT STRIP_TAC THEN ASM_SMT_TAC[beal_sm_view; BEAL_PC_PROBE_PULL_FOCUS; BEAL_CUT_LE;
    BEAL_SM_SERIES; BEAL_SM_SHAPE_GROUPS; BEAL_SM_WIN; BEAL_PROF_SHAPE_XSCALE;
    BEAL_SM_WINDOW_LAWS_WIN_PULL_SCALE]);;

let BEAL_SM_VIEW_PULL_UNARY_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S S' (m:num) (n:num) a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_shape_unary m n S S' g /\
        0 < m /\
        0 < n
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
                 (beal_sm_view Z c S' a f) (beal_cone_up a)
                 (\z. beal_prof_shape_unary_xf S S' g (beal_sm_r Z z)))
              (beal_sm_view Z c S a (\r. f (&n / &m * r)))`,
  ASM_SIMP_TAC[beal_sm_view; BEAL_PC_PROBE_PULL_FOCUS; BEAL_CUT_LE; BEAL_SM_SERIES;
    BEAL_SM_SHAPE_GROUPS; BEAL_SM_WIN; BEAL_PROF_SHAPE_UNARY_XF; BEAL_PC_PROBE_FOCUS_MONO;
    BEAL_PC_PROBE_PULL; BEAL_SM_WINDOW_LAWS_WIN_PULL_UNARY_LE]);;

let BEAL_SM_VIEW_PULL_UNARY = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S S' (m:num) (n:num) a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_shape_unary m n S S' g /\
        0 < m /\
        0 < n /\
        beal_prof_shape_unary_reflects (:B) m n S S' g
        ==> beal_pc_probe_pull (beal_sm_series Z) (beal_cut_i c)
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
              (beal_sm_view Z c S' a f) (beal_cone_up a)
              (\z. beal_prof_shape_unary_xf S S' g (beal_sm_r Z z)) =
            beal_sm_view Z c S a (\r. f (&n / &m * r))`,
  ASM_SIMP_TAC[beal_sm_view; BEAL_PC_PROBE_PULL_FOCUS; BEAL_CUT_LE; BEAL_SM_SERIES;
    BEAL_SM_SHAPE_GROUPS; BEAL_SM_WIN; BEAL_PROF_SHAPE_UNARY_XF;
    BEAL_SM_WINDOW_LAWS_WIN_PULL_UNARY]);;

let BEAL_SM_VIEW_PULL_BILIN_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S S' S'' a f g x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_shape_bilin S S' S'' g /\
        (!z. x z IN beal_prof_shape_x S (beal_sm_r Z z))
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
                 (\z. beal_prof_shape_xgroup S'' (beal_sm_r Z z))
                 (beal_sm_view Z c S'' a f) (beal_cone_up a)
                 (\z. beal_prof_shape_bilin_xf S S' S'' g (beal_sm_r Z z) (x z)))
              (beal_sm_view Z c S' a f)`,
  ASM_SIMP_TAC[beal_sm_view; BEAL_PC_PROBE_PULL_FOCUS; BEAL_CUT_LE; BEAL_SM_SERIES;
    BEAL_SM_SHAPE_GROUPS; BEAL_SM_WIN; BEAL_PROF_SHAPE_BILIN_XF; BEAL_PC_PROBE_FOCUS_MONO;
    BEAL_PC_PROBE_PULL; BEAL_SM_WINDOW_LAWS_WIN_PULL_BILIN_LE]);;

let BEAL_SM_HAS_VIEW_BILIN_CONST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c S S' S'' a f g x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_shape_bilin S S' S'' g /\
        (!z. x z IN beal_prof_shape_x S (beal_sm_r Z z)) /\
        beal_pc_world_has W (beal_sm_view Z c S' a f) y
        ==> beal_pc_world_has W (beal_sm_view Z c S'' a f)
              (\z w. beal_prof_shape_bilin_xf S S' S'' g (beal_sm_r Z z)
                       (x z) (y z w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_VIEW_PULL_BILIN_LE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ_ALT] BEAL_PC_WORLD_HAS_MONO)) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_SM_SERIES; BEAL_SM_SHAPE_GROUPS; BEAL_SM_VIEW;
    BEAL_PROF_SHAPE_BILIN_XF]);;

let BEAL_SM_HAS_VIEW_CONST_MUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c a f x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!z. x z IN ring_carrier (beal_sm_r Z z)) /\
        beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a f) y
        ==> beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a f)
              (\z w. ring_mul (beal_sm_r Z z) (x z) (y z w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
    `c:beal_cut`; `Beal_shape_id`; `Beal_shape_id`; `Beal_shape_id`;
    `a:real`; `f:real->real`; `Beal_shape_bilin_mul`;
    `x:beal_sm_iota->idx`; `y:beal_sm_value`] BEAL_SM_HAS_VIEW_BILIN_CONST) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_MUL; BEAL_PROF_SHAPE_ID_X;
                  BEAL_PROF_SHAPE_ID_XOPS]);;

let BEAL_SM_HAS_VIEW_SCALE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c S a f x d y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!z. x z IN ring_carrier (beal_sm_r Z z)) /\
        beal_sm_val Z x d /\
        beal_pc_world_has W
          (beal_sm_view Z c S a (\r. max a (f r - d / r))) y
        ==> beal_pc_world_has W (beal_sm_view Z c S a f)
              (\z w. beal_prof_shape_xscale S (beal_sm_r Z z) (x z) (y z w))`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_HAS_PULL; BEAL_SM_SERIES; BEAL_SM_SHAPE_GROUPS; BEAL_SM_VIEW;
    BEAL_PROF_SHAPE_XSCALE; BEAL_SM_VIEW_PULL_SCALE]);;

let BEAL_SM_HAS_VIEW_BILIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si sj c S S' S'' a f g h be x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        beal_prof_radial a h /\
        beal_cone_sector_le si (beal_cut_i c) /\
        beal_cone_sector_le sj (beal_cut_i c) /\
        beal_prof_energy_le si sj (beal_cut_j c) f g h /\
        beal_prof_shape_bilin S S' S'' be /\
        beal_pc_world_has W (beal_sm_win Z si S a f) x /\
        beal_pc_world_has W (beal_sm_win Z sj S' a g) y
        ==> beal_pc_world_has W (beal_sm_view Z c S'' a h)
              (\z w. beal_prof_shape_bilin_xf S S' S'' be (beal_sm_r Z z)
                       (x z w) (y z w))`,
  ASM_SMT_TAC[BEAL_SM_WINDOW_LAWS_HAS_VIEW_BILIN_MIXED; REAL_LE_REFL]);;

let BEAL_SM_HAS_VIEW_MUL_MIXED = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si sj c u v' a f g h x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial u f /\
        beal_prof_radial v' g /\
        beal_prof_radial a h /\
        a <= u /\
        a <= v' /\
        beal_cone_sector_le si (beal_cut_i c) /\
        beal_cone_sector_le sj (beal_cut_i c) /\
        beal_prof_energy_le si sj (beal_cut_j c) f g h /\
        beal_pc_world_has W (beal_sm_win Z si Beal_shape_id u f) x /\
        beal_pc_world_has W (beal_sm_win Z sj Beal_shape_id v' g) y
        ==> beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a h)
              (\z w. ring_mul (beal_sm_r Z z) (x z w) (y z w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`W:beal_sm_world`; `si:beal_sector`; `sj:beal_sector`;
    `c:beal_cut`; `Beal_shape_id`; `Beal_shape_id`; `Beal_shape_id`;
    `u:real`; `v':real`; `a:real`; `f:real->real`; `g:real->real`;
    `h:real->real`; `Beal_shape_bilin_mul`; `x:beal_sm_value`; `y:beal_sm_value`] o
    MATCH_MP BEAL_SM_WINDOW_LAWS_HAS_VIEW_BILIN_MIXED) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_MUL; BEAL_PROF_SHAPE_ID_XOPS]);;

let BEAL_SM_HAS_VIEW_MUL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si sj c a f g h x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        beal_prof_radial a h /\
        beal_cone_sector_le si (beal_cut_i c) /\
        beal_cone_sector_le sj (beal_cut_i c) /\
        beal_prof_energy_le si sj (beal_cut_j c) f g h /\
        beal_pc_world_has W (beal_sm_win Z si Beal_shape_id a f) x /\
        beal_pc_world_has W (beal_sm_win Z sj Beal_shape_id a g) y
        ==> beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a h)
              (\z w. ring_mul (beal_sm_r Z z) (x z w) (y z w))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SM_HAS_VIEW_MUL_MIXED THEN
  ASM_SMT_TAC[REAL_LE_REFL]);;

let BEAL_SM_VIEW_PULL_SCALE_TAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f x d.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!z. x z IN ring_carrier (beal_sm_r Z z)) /\
        beal_sm_val Z x d /\
        (!r. &0 < r ==> r * (f r - a) <= d)
        ==> beal_pc_probe_pull (beal_sm_series Z) (beal_cut_i c)
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_view Z c S a f) (beal_cone_up a)
              (\z. beal_prof_shape_xscale S (beal_sm_r Z z) (x z)) =
            beal_pc_probe_tap (beal_sm_series Z) (beal_cut_i c)
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up a)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_SM_VIEW_PULL_SCALE; GSYM BEAL_SM_VIEW_CONST] THEN
  ASM_SMT_TAC[BEAL_SM_VIEW_CONGR; BEAL_PROF_RADIAL_CONST; BEAL_PROF_RADIAL_TILT;
    BEAL_SM_VAL_NONNEG; REAL_LE_RDIV_EQ]);;

let BEAL_SM_HAS_VIEW_OF_RANGE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c S a f x d y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!z. x z IN ring_carrier (beal_sm_r Z z)) /\
        beal_sm_val Z x d /\
        (!r. &0 < r ==> r * (f r - a) <= d) /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. beal_prof_shape_x S (beal_sm_r Z z)) y /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) y /\
        beal_pc_world_at (beal_sm_series Z) W (beal_cone_up a) y /\
        eventually
         (\z. !w. ?y'. y' IN beal_prof_shape_x S (beal_sm_r Z z) /\
                       y z w = beal_prof_shape_xscale S (beal_sm_r Z z) (x z) y')
         (beal_sm_uu Z)
        ==> beal_pc_world_has W (beal_sm_view Z c S a f) y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_SM_SHAPE_GROUPS) THEN
  ABBREV_TAC
   `t = \(z:beal_sm_iota) (u:idx).
          if ?y'. y' IN beal_prof_shape_x S (beal_sm_r (Z:beal_sm) z) /\
                  u = beal_prof_shape_xscale S (beal_sm_r Z z) (x z) y'
          then @y'. y' IN beal_prof_shape_x S (beal_sm_r Z z) /\
                    u = beal_prof_shape_xscale S (beal_sm_r Z z) (x z) y'
          else group_id (beal_prof_shape_xgroup S (beal_sm_r Z z))` THEN
  SUBGOAL_THEN
   `!z u. (t:beal_sm_iota->idx->idx) z u IN
          beal_prof_shape_x S (beal_sm_r (Z:beal_sm) z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ID; BEAL_PROF_SHAPE_XGROUP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\z. (\w:beal_sm_samples.
             beal_prof_shape_xscale S (beal_sm_r (Z:beal_sm) z) (x z)
               ((t:beal_sm_iota->idx->idx) z (y z w))) = y z)
     (beal_sm_uu Z)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO];
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN
   `beal_pc_world_has W (beal_sm_view (Z:beal_sm) c S a f)
      (\z (w:beal_sm_samples).
          beal_prof_shape_xscale S (beal_sm_r Z z) (x z)
            ((t:beal_sm_iota->idx->idx) z (y z w)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`; `beal_cut_i c`;
      `\z:beal_sm_iota. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
      `\z:beal_sm_iota. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
      `beal_sm_view (Z:beal_sm) c S a f`; `beal_cone_up a`;
      `\z:beal_sm_iota. beal_prof_shape_xscale S (beal_sm_r (Z:beal_sm) z)
                          (x z)`;
      `\z (w:beal_sm_samples). (t:beal_sm_iota->idx->idx) z (y z w)`]
     BEAL_PC_WORLD_HAS_PULL) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[BEAL_SM_VIEW; BEAL_PROF_SHAPE_XSCALE];
      REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]]] THEN
    MP_TAC(SPEC_ALL BEAL_SM_VIEW_PULL_SCALE_TAP) THEN
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP; beal_pc_val; BEAL_PROF_SHAPE_XGROUP;
      BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_sm_series (Z:beal_sm)`; `beal_cut_i c`;
    `\z:beal_sm_iota. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `\z (w:beal_sm_samples).
        beal_prof_shape_xscale S (beal_sm_r (Z:beal_sm) z) (x z)
          ((t:beal_sm_iota->idx->idx) z (y z w))`] THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; BEAL_PROF_SHAPE_XGROUP; BEAL_SM_VIEW]);;

let BEAL_SM_HAS_VIEW_OF_DVD = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c a f x d y.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!z. x z IN ring_carrier (beal_sm_r Z z)) /\
        beal_sm_val Z x d /\
        (!r. &0 < r ==> r * (f r - a) <= d) /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) y /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) y /\
        beal_pc_world_at (beal_sm_series Z) W (beal_cone_up a) y /\
        eventually (\z. !w. ring_divides (beal_sm_r Z z) (x z) (y z w))
                   (beal_sm_uu Z)
        ==> beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a f) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
    `W:beal_sm_world`; `c:beal_cut`; `Beal_shape_id`;
    `a:real`; `f:real->real`; `x:beal_sm_iota->idx`; `d:real`; `y:beal_sm_value`]
   BEAL_SM_HAS_VIEW_OF_RANGE) THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_ID_X; BEAL_PROF_SHAPE_ID_XOPS] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; ring_divides; RING_POW_1]);;

(* z = (z - y) + y in a ring, for the proof of BEAL_SM_HAS_VIEW_CONGR. *)
let BEAL_PROF_LAWS_SUB_ADD = prove
 (`!(r:A ring) a b.
        a IN ring_carrier r /\ b IN ring_carrier r
        ==> a = ring_add r (ring_add r a (ring_neg r b)) b`,
  RING_TAC);;

let BEAL_SM_HAS_VIEW_CONGR = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c a f x d y y'.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        (!z. x z IN ring_carrier (beal_sm_r Z z)) /\
        beal_sm_val Z x d /\
        (!r. &0 < r ==> r * (f r - a) <= d) /\
        beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a f) y /\
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) y' /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) y' /\
        beal_pc_world_at (beal_sm_series Z) W (beal_cone_up a) y' /\
        eventually
         (\z. !w. ring_divides (beal_sm_r Z z) (x z)
                     (ring_sub (beal_sm_r Z z) (y' z w) (y z w)))
         (beal_sm_uu Z)
        ==> beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a f) y'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `beal_pc_probe (beal_sm_series (Z:beal_sm)) (beal_cut_i c)
      (\z. ring_additive_group (beal_sm_r Z z))
      (beal_sm_view Z c Beal_shape_id a f)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_SM_VIEW_ID]; ALL_TAC] THEN
  BEAL_PC_NORMAL_TAC[] THEN
  SUBGOAL_THEN
   `beal_pc_world_at (beal_sm_series (Z:beal_sm)) W (beal_cone_up a)
      (y:beal_sm_value)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`; `beal_cut_i c`;
      `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
      `beal_cone_up a`; `y:beal_sm_value`] BEAL_PC_WORLD_HAS_TAP) THEN
    ASM_REWRITE_TAC[RING_ADDITIVE_GROUP] THEN ANTS_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `Beal_shape_id` o
        MATCH_MP BEAL_SM_SHAPE_GROUPS) THEN
      REWRITE_TAC[BEAL_PROF_SHAPE_ID_X];
      DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
      ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
      MATCH_MP_TAC BEAL_PC_WORLD_HAS_MONO THEN
      EXISTS_TAC `beal_sm_view (Z:beal_sm) c Beal_shape_id a f` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL
       [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
        `Beal_shape_id`; `a:real`; `f:real->real`] BEAL_SM_TAP_LE_VIEW) THEN
      ASM_REWRITE_TAC[BEAL_PROF_SHAPE_ID_X]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `y':beal_sm_value =
    beal_pc_val_add (\z. ring_additive_group (beal_sm_r (Z:beal_sm) z))
      (beal_pc_val_sub (\z. ring_additive_group (beal_sm_r Z z)) y' y) y`
  SUBST1_TAC THENL
   [REWRITE_TAC[beal_pc_val_add; beal_pc_val_sub; FUN_EQ_THM;
                RING_ADDITIVE_GROUP] THEN
    ASM_SMT_TAC[beal_pc_val; BEAL_PROF_LAWS_SUB_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_ADD THEN
  MAP_EVERY EXISTS_TAC [`beal_sm_series (Z:beal_sm)`; `beal_cut_i c`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC BEAL_SM_HAS_VIEW_OF_DVD THEN
  MAP_EVERY EXISTS_TAC
   [`k:K ring`; `v:K->bool`; `kappa:real`; `x:beal_sm_iota->idx`;
    `d:real`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_val]) THEN
    ASM_SIMP_TAC[beal_pc_val; beal_pc_val_sub; RING_ADDITIVE_GROUP; RING_ADD; RING_NEG];
    MATCH_MP_TAC BEAL_PC_WORLD_TYPED_SUB THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_PC_WORLD_AT_SUB THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[beal_pc_val_sub; RING_ADDITIVE_GROUP; GSYM ring_sub]]);;

(* ------------------------------------------------------------------------- *)
(* Capacity and defect.                                                      *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_VIEW_LEN_SUB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        beal_meas_integrable_on beal_prof_log_haar (:real) (\r. f r - g r)
        ==> beal_asym_eq (beal_sm_uu Z)
              (\z. beal_pc_probe_len (beal_sm_series Z) (beal_cut_i c)
                     (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                     (beal_sm_view Z c S a f) z -
                   beal_pc_probe_len (beal_sm_series Z) (beal_cut_i c)
                     (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                     (beal_sm_view Z c S a g) z)
              (\z. &(beal_prof_shape_dim S) * beal_cone_sector_mass (beal_cut_j c) *
                   beal_meas_integral_on beal_prof_log_haar (:real)
                     (\r. f r - g r))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sm_view] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_cut_i c`; `beal_cut_j c`;
    `\z:beal_sm_iota. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_win (Z:beal_sm) (beal_cut_j c) S a f`; `beal_cone_up a`]
   BEAL_PC_PROBE_CAP_FOCUS) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_cut_i c`; `beal_cut_j c`;
    `\z:beal_sm_iota. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_win (Z:beal_sm) (beal_cut_j c) S a g`; `beal_cone_up a`]
   BEAL_PC_PROBE_CAP_FOCUS) THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`beal_cut_j c`; `S:beal_shape`; `a:real`; `f:real->real`;
    `g:real->real`] o MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_LEN_SUB) THEN
  ASM_SIMP_TAC[BEAL_CUT_LE; BEAL_SM_SERIES_U; beal_pc_probe_cap; BEAL_SM_WIN] THEN
  DISCH_THEN(fun th3 -> DISCH_THEN(fun th2 -> DISCH_THEN(fun th1 ->
    BEAL_ASYM_LINARITH_TAC[th1; th2; th3]))));;

let BEAL_SM_WIN_DEFECT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        beal_meas_integrable_on beal_prof_log_haar (:real)
          (\r. max (f r - g r) (&0))
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_defect (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (beal_sm_win Z si S a f) (beal_sm_win Z si S a g))
              (\z. &(beal_prof_shape_dim S) * beal_cone_sector_mass si *
                   beal_meas_integral_on beal_prof_log_haar (:real)
                     (\r. max (f r - g r) (&0)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\r. max ((f:real->real) r - g r) (&0)) = (\r. max (f r) (g r) - g r)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th])
  THENL [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[beal_pc_probe_defect; BEAL_SM_WINDOW_LAWS_WIN_SUP;
    BEAL_SM_WINDOW_LAWS_WIN_LEN_SUB; BEAL_PROF_RADIAL_SUP]);;

let BEAL_SM_VIEW_DEFECT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        beal_meas_integrable_on beal_prof_log_haar (:real)
          (\r. max (f r - g r) (&0))
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_defect (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (beal_sm_view Z c S a f) (beal_sm_view Z c S a g))
              (\z. &(beal_prof_shape_dim S) * beal_cone_sector_mass (beal_cut_j c) *
                   beal_meas_integral_on beal_prof_log_haar (:real)
                     (\r. max (f r - g r) (&0)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sm_view] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_cut_i c`; `beal_cut_j c`;
    `\z:beal_sm_iota. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_win (Z:beal_sm) (beal_cut_j c) S a f`;
    `beal_sm_win (Z:beal_sm) (beal_cut_j c) S a g`; `beal_cone_up a`]
   BEAL_PC_PROBE_DEFECT_FOCUS) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `beal_cut_j c`;
    `S:beal_shape`; `a:real`; `f:real->real`; `g:real->real`]
   BEAL_SM_WIN_DEFECT) THEN
  ASM_REWRITE_TAC[BEAL_CUT_LE; BEAL_SM_SERIES_U] THEN
  DISCH_TAC THEN ANTS_TAC THENL [ASM_SMT_TAC[BEAL_SM_WIN]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_SM_WIN_CAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_window a f
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (beal_sm_win Z si S a f) (beal_cone_up a))
              (\z. &(beal_prof_shape_dim S) * beal_cone_sector_mass si *
                   beal_meas_integral_on beal_prof_log_haar (:real) (\r. f r - a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_probe_cap] THEN
  FIRST_ASSUM(fun th ->
    REWRITE_TAC[GSYM(MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_CONST th)]) THEN
  ASM_SIMP_TAC[BEAL_SM_WINDOW_LAWS_WIN_LEN_SUB; BEAL_PROF_RADIAL_CONST;
    BEAL_PROF_WINDOW_TO_RADIAL; BEAL_PROF_WINDOW_LOG_INTEGRABLE]);;

let BEAL_SM_VIEW_CAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_window a f
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (beal_sm_view Z c S a f) (beal_cone_up a))
              (\z. &(beal_prof_shape_dim S) * beal_cone_sector_mass (beal_cut_j c) *
                   beal_meas_integral_on beal_prof_log_haar (:real) (\r. f r - a))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sm_view] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_cut_i c`; `beal_cut_j c`;
    `\z:beal_sm_iota. beal_prof_shape_xgroup S (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_win (Z:beal_sm) (beal_cut_j c) S a f`; `beal_cone_up a`]
   BEAL_PC_PROBE_CAP_FOCUS) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `beal_cut_j c`;
    `S:beal_shape`; `a:real`; `f:real->real`] BEAL_SM_WIN_CAP) THEN
  ASM_REWRITE_TAC[BEAL_CUT_LE; BEAL_SM_SERIES_U] THEN
  DISCH_TAC THEN ANTS_TAC THENL [ASM_SMT_TAC[BEAL_SM_WIN]; ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> BEAL_ASYM_LINARITH_TAC[th]));;

let BEAL_SM_WIN_CAP_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_window (&0) f
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (beal_sm_win Z si S (&0) f) (vec 0))
              (\z. &(beal_prof_shape_dim S) * beal_cone_sector_mass si *
                   beal_meas_integral_on beal_prof_log_haar (:real) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `si:beal_sector`;
    `S:beal_shape`; `&0`; `f:real->real`] BEAL_SM_WIN_CAP) THEN
  ASM_REWRITE_TAC[BEAL_CONE_UP_ZERO; REAL_SUB_RZERO; ETA_AX]);;

let BEAL_SM_VIEW_CAP_ZERO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_window (&0) f
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) (beal_cut_i c)
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (beal_sm_view Z c S (&0) f) (vec 0))
              (\z. &(beal_prof_shape_dim S) * beal_cone_sector_mass (beal_cut_j c) *
                   beal_meas_integral_on beal_prof_log_haar (:real) f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `S:beal_shape`; `&0`; `f:real->real`] BEAL_SM_VIEW_CAP) THEN
  ASM_REWRITE_TAC[BEAL_CONE_UP_ZERO; REAL_SUB_RZERO; ETA_AX]);;

let BEAL_PROF_SHAPE_CARD_ID = prove
 (`beal_prof_shape_dim Beal_shape_id = 1`,
  REWRITE_TAC[beal_prof_shape_dim]);;

let BEAL_SM_WIN_CAP_UP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si a t D.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (beal_sm_win Z si Beal_shape_id a (beal_band_up D a t)) (beal_cone_up a))
              (\z. beal_cone_sector_mass si * beal_band_len D * (max a t - a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `si:beal_sector`;
    `Beal_shape_id`; `a:real`; `beal_band_up D a t`] BEAL_SM_WIN_CAP) THEN
  ASM_REWRITE_TAC[BEAL_BAND_WINDOW_UP; BEAL_BAND_INTEGRAL_UP;
                  BEAL_PROF_SHAPE_CARD_ID; BEAL_PROF_SHAPE_ID_X;
                  REAL_MUL_LID]);;

let BEAL_SM_VIEW_CAP_UP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c a t D.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) (beal_cut_i c)
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (beal_sm_view Z c Beal_shape_id a (beal_band_up D a t)) (beal_cone_up a))
              (\z. beal_cone_sector_mass (beal_cut_j c) * beal_band_len D *
                   (max a t - a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `Beal_shape_id`; `a:real`; `beal_band_up D a t`] BEAL_SM_VIEW_CAP) THEN
  ASM_REWRITE_TAC[BEAL_BAND_WINDOW_UP; BEAL_BAND_INTEGRAL_UP;
                  BEAL_PROF_SHAPE_CARD_ID; BEAL_PROF_SHAPE_ID_X;
                  REAL_MUL_LID]);;

let BEAL_SM_INTERP_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a b m f g h t A x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        beal_prof_radial m h /\
        &0 <= t /\
        t <= &1 /\
        (!r. &0 < r ==> h r <= (&1 - t) * f r + t * g r) /\
        beal_pc_envs A /\
        (!z y. y IN beal_cone_env_carrier (A z)
               ==> x z y IN beal_prof_shape_x S (beal_sm_r Z z)) /\
        eventually (\z. beal_cone_env_typed (A z) si (x z)) (beal_sm_uu Z)
        ==> beal_pc_read_interp (beal_sm_series Z) A t
              (beal_pc_probe_read (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                 (beal_sm_win Z si S a f) x)
              (beal_pc_probe_read (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                 (beal_sm_win Z si S b g) x)
              (beal_pc_probe_read (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) A
                 (beal_sm_win Z si S m h) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`beal_cut_full si`; `S:beal_shape`; `a:real`; `b:real`; `m:real`;
    `f:real->real`; `g:real->real`; `h:real->real`; `t:real`;
    `A:beal_sm_iota->beal_env`; `x:beal_sm_iota->idx->idx`] o
    MATCH_MP BEAL_SM_WINDOW_LAWS_INTERP_VIEW) THEN
  ASM_SIMP_TAC[BEAL_CUT_FULL_I; BEAL_SM_VIEW_FULL]);;

type_invention_error := false;;
