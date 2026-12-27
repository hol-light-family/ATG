(* ========================================================================= *)
(* The profile probes of a scaled model: the radial profile probe            *)
(* beal_sm_win (the pack, along the zoom ultrafilter, of the rasters of the  *)
(* laboratories at the rescaled profiles; it includes windows and profiles   *)
(* with tails) and the profile probe beal_sm_view on a subsector (the        *)
(* window across beal_cut_j c, just the floor elsewhere in beal_cut_i c).    *)
(*                                                                           *)
(*   beal_sm_win Z si S a f       the radial profile probe on the sector si  *)
(*   beal_sm_view Z c S a f       the profile probe on the cut c             *)
(*                                                                           *)
(* Encoding (the form of the pack laws: Beal/beal_probe_calculus_pack.ml).   *)
(* - A scaled model is Z:beal_sm (Beal/beal_scaled_model.ml); the series is  *)
(*   beal_sm_series Z, on the total index type beal_sm_iota =                *)
(*   I#(B)beal_lm_iota, with the net beal_sm_uu Z; a total index is z, an    *)
(*   element of a carrier y, a sample w.                                     *)
(* - The family of groups of beal_sm_win Z si S a f and of                   *)
(*   beal_sm_view Z c S a f is                                               *)
(*       \z. beal_prof_shape_xgroup S (beal_sm_r Z z)                        *)
(*   with the carriers beal_prof_shape_x S (beal_sm_r Z z): this term is the *)
(*   family argument of every operation of the probe calculus on a win or a  *)
(*   view (len, cap, defect, res, shift, pull, read, focus, tap). For the    *)
(*   shape Beal_shape_id it is \z. ring_additive_group (beal_sm_r Z z), with *)
(*   the carriers ring_carrier (beal_sm_r Z z) (BEAL_SM_SHAPE_GROUPS_ID),    *)
(*   and the statements of the profile files that are about Beal_shape_id    *)
(*   are written in that form (as Beal/beal_bose.ml does for beal_lm_ask);   *)
(*   BEAL_PROF_SHAPE_ID_X rewrites the general form into it.                 *)
(* - win: beal_sm_win Z si S a f is beal_pc_probe_pack (beal_sm_u Z)         *)
(*   beal_lm_u (\i j. beal_lm_pm (beal_sm_lab Z i)) si X P with the curried  *)
(*   family X = \i j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i)  *)
(*   j) and the members P i = beal_lm_raster (beal_sm_lab Z i) si S a        *)
(*   (\r. f (beal_sm_b Z i * r)), probes of the series (beal_lm_u,           *)
(*   (\j. beal_lm_pm (beal_sm_lab Z i))) = beal_lm_series (beal_sm_lab Z i). *)
(*   The packed series is beal_sm_series Z (BEAL_SM_SERIES_PACK of           *)
(*   Beal/beal_scaled_model_series.ml) and the uncurried family              *)
(*   \z. X (FST z) (SND z) is the family above (unfold beal_sm_r). To apply  *)
(*   a pack law to a win: rewrite with beal_sm_win and                       *)
(*   BEAL_SM_SERIES_PACK; its hypotheses are lib_ultrafilter (beal_sm_u Z)   *)
(*   (BEAL_SM_U), the series of the laboratories (BEAL_LM_SERIES after       *)
(*   REWRITE_TAC[GSYM beal_lm_series]) and the typing of the members         *)
(*   (BEAL_LM_RASTER_SCREEN); the proof of BEAL_SM_WIN below is the pattern. *)
(* - view: beal_sm_view Z c S a f is beal_pc_probe_focus (beal_sm_series Z)  *)
(*   (beal_cut_j c) Y (beal_sm_win Z (beal_cut_j c) S a f) (beal_cut_i c)    *)
(*   (beal_cone_up a) with Y the family of groups above: the sector of the   *)
(*   focused probe first, the sector of the result after the probe (the      *)
(*   argument order of beal_pc_probe_focus).                                 *)
(* Typing.                                                                   *)
(* - BEAL_SM_SHAPE_GROUPS: the family is a family of finite abelian groups.  *)
(* - BEAL_SM_SHAPE_GROUPS_ID: the family and the carriers at Beal_shape_id.  *)
(* - BEAL_SM_WIN, BEAL_SM_VIEW: win and view are probes of the series of a   *)
(*   scaled model; neither the Bose laws nor the profile laws are used: the  *)
(*   raster of a local model is a raster by its definition. BEAL_SM_WIN_ID,  *)
(*   BEAL_SM_VIEW_ID: the same at Beal_shape_id, in the form with            *)
(*   ring_additive_group.                                                    *)
(* Inputs: Beal/beal_scaled_model_series.ml (beal_sm_series, BEAL_SM_SERIES, *)
(* BEAL_SM_SERIES_PACK), Beal/beal_cut.ml, Beal/beal_profile_covers.ml and   *)
(* Beal/beal_profile_energy.ml (both not used here),                         *)
(* Beal/beal_profile_raster.ml (beal_lm_raster, BEAL_LM_RASTER_SCREEN;       *)
(* through it Beal/beal_bose.ml and, for BEAL_PC_PROBE_FOCUS,                *)
(* Beal/beal_probe_calculus_reading_laws.ml),                                *)
(* Beal/beal_probe_calculus_pack.ml (BEAL_PC_PROBE_PACK).                    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 9 of the 10 theorems of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_scaled_model_series.ml";;
needs "Beal/beal_cut.ml";;
needs "Beal/beal_profile_covers.ml";;
needs "Beal/beal_profile_energy.ml";;
needs "Beal/beal_profile_raster.ml";;
needs "Beal/beal_probe_calculus_pack.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The profile probes of a scaled model.                                     *)
(* ------------------------------------------------------------------------- *)

(* The radial profile probe (for beal_prof_radial a f) *)
let beal_sm_win = new_definition
 `beal_sm_win (Z:beal_sm) (si:beal_sector) (S:beal_shape) (a:real)
              (f:real->real) =
    beal_pc_probe_pack (beal_sm_u Z) (beal_lm_u:((B)beal_lm_iota)net)
      (\i j. beal_lm_pm (beal_sm_lab Z i)) si
      (\i j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
      (\i. beal_lm_raster (beal_sm_lab Z i) si S a
             (\r. f (beal_sm_b Z i * r)))`;;

(* The radial profile on a subsector, just the floor elsewhere *)
let beal_sm_view = new_definition
 `beal_sm_view (Z:beal_sm) (c:beal_cut) (S:beal_shape) (a:real)
               (f:real->real) =
    beal_pc_probe_focus (beal_sm_series Z) (beal_cut_j c)
      (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
      (beal_sm_win Z (beal_cut_j c) S a f) (beal_cut_i c) (beal_cone_up a)`;;

(* ------------------------------------------------------------------------- *)
(* Typing.                                                                   *)
(* ------------------------------------------------------------------------- *)

(* the groups of the profile probes are finite abelian groups *)
let BEAL_SM_SHAPE_GROUPS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) S.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_groups (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))`,
  ASM_SMT_TAC[beal_pc_groups; BEAL_PROF_SHAPE_XGROUP; BEAL_PROF_SHAPE_X_FINITE;
    BEAL_SM_R_FINITE]);;

(* the family and the carriers at the shape Beal_shape_id *)
let BEAL_SM_SHAPE_GROUPS_ID = prove
 (`!(Z:beal_sm).
        (\z. beal_prof_shape_xgroup Beal_shape_id (beal_sm_r Z z)) =
        (\z. ring_additive_group (beal_sm_r Z z)) /\
        (!z. beal_prof_shape_x Beal_shape_id (beal_sm_r Z z) =
             ring_carrier (beal_sm_r Z z))`,
  REWRITE_TAC[BEAL_PROF_SHAPE_ID_X]);;

(* win is a probe of the series of the scaled model *)
let BEAL_SM_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_probe (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_win Z si S a f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sm_win; BEAL_SM_SERIES_PACK] THEN
  MP_TAC(ISPECL
   [`beal_sm_u (Z:beal_sm)`; `beal_lm_u:((B)beal_lm_iota)net`;
    `\(i:I) (j:(B)beal_lm_iota). beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`;
    `si:beal_sector`;
    `\(i:I) (j:(B)beal_lm_iota).
        beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab (Z:beal_sm) i) j)`;
    `\i:I. beal_lm_raster (beal_sm_lab (Z:beal_sm) i) si S a
             (\r. f (beal_sm_b Z i * r))`]
   BEAL_PC_PROBE_PACK) THEN
  REWRITE_TAC[beal_sm_r; GSYM beal_lm_series] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[BEAL_SM_U; BEAL_LM_SERIES;
    BEAL_SM_LAB; BEAL_LM_RASTER_SCREEN]);;

(* a value of a window is a value of the world, in the carriers, typed at    *)
(* the sector                                                                *)
let BEAL_SM_WIN_NORMAL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si S a f x.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world_has W (beal_sm_win Z si S a f) x
        ==> beal_pc_world (beal_sm_series Z) W /\
            beal_pc_val (\z. beal_prof_shape_x S (beal_sm_r Z z)) x /\
            beal_pc_world_typed (beal_sm_series Z) W si x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o SPEC_ALL o MATCH_MP BEAL_SM_WIN) MP_TAC) THEN
  FIRST_ASSUM(fun th ->
    DISCH_THEN(MP_TAC o MATCH_MP BEAL_PC_PROBE_NORMAL_HAS o CONJ th)) THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP]);;

(* view is a probe on the sector beal_cut_i c *)
let BEAL_SM_VIEW = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c S a f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_probe (beal_sm_series Z) (beal_cut_i c)
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_view Z c S a f)`,
  ASM_SMT_TAC[beal_sm_view; BEAL_PC_PROBE_FOCUS; BEAL_SM_SERIES;
    BEAL_SM_WIN]);;

(* the same at the shape Beal_shape_id, with ring_additive_group *)
let BEAL_SM_WIN_ID = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si a f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_probe (beal_sm_series Z) si
              (\z. ring_additive_group (beal_sm_r Z z))
              (beal_sm_win Z si Beal_shape_id a f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`si:beal_sector`; `Beal_shape_id`; `a:real`;
    `f:real->real`] o MATCH_MP BEAL_SM_WIN) THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_ID_X]);;

let BEAL_SM_VIEW_ID = prove
 (`!(k:K ring) v kappa (Z:beal_sm) c a f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_pc_probe (beal_sm_series Z) (beal_cut_i c)
              (\z. ring_additive_group (beal_sm_r Z z))
              (beal_sm_view Z c Beal_shape_id a f)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPECL [`c:beal_cut`; `Beal_shape_id`; `a:real`;
    `f:real->real`] o MATCH_MP BEAL_SM_VIEW) THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_ID_X]);;

type_invention_error := false;;

(* The type of a world for the series of a scaled model.                     *)
new_type_abbrev("beal_sm_world",`:(B,beal_sm_iota)beal_pc_world`);;

(* The type of the samples for the series of a scaled model.                 *)
new_type_abbrev("beal_sm_samples",`:(B,beal_sm_iota)beal_pc_samples`);;

(* The type beal_val for the series of a scaled model.                       *)
new_type_abbrev("beal_sm_value",`:beal_sm_iota->beal_sm_samples->idx`);;
