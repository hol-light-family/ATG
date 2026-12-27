(* ========================================================================= *)
(* The zoom of the raster laws to a scaled model. The window probe           *)
(* beal_sm_win of a scaled model is the pack, along the zoom ultrafilter, of *)
(* the rasters of the laboratories at the profiles in physical frequencies;  *)
(* the measure of the stage i is the weighted Bose measure of the laboratory *)
(* i at its scale b i, the image of the measure at scale 1 under             *)
(* r |-> b i * r; its integrals tend to the logarithmic Haar integral times  *)
(* the mass of the sector and the dimension of the shape. From the laws of   *)
(* the rasters: constants, monotonicity, sup, inf, raising, restriction,     *)
(* shift, capacity, the difference of two lengths, the hinge (ten of the     *)
(* eighteen rules of the window laws of Beal/beal_profile_rules.ml).         *)
(*                                                                           *)
(*   beal_sm_zooming_phys Z i f           the profile f in physical          *)
(*                                        frequencies (real->real)           *)
(*   beal_sm_zooming_frame Z i si S a f   the frame: the inner stage         *)
(*   beal_sm_zooming_nu Z i si S          the measure of the stage i (a      *)
(*                                        density)                           *)
(*   Theorems: BEAL_SM_ZOOMING_RADIAL, _WIN, _VIEW, _AE_NU, _MAP,            *)
(*   _INTEGRAL_PHYS, _DEFECT, _INTEGRABLE_NU, _TENDSTO_NU, _WIN_CONST,       *)
(*   _WIN_MONO_AE, _WIN_SUP, _WIN_INF, _WIN_RAISE, _WIN_RES, _WIN_SHIFT,     *)
(*   _TAP_LE_WIN, _VIEW_SHIFT, _WIN_CAP_MU, _WIN_LEN_SUB, _WIN_HINGE.        *)
(* (BEAL_SM_ZOOMING_WIN_CONST etc hold for every scaled model;               *)
(* BEAL_SM_WINDOW_LAWS_WIN_CONST etc of Beal/beal_profile_rules.ml are the   *)
(* projections of the window laws, and BEAL_SM_TAP_LE_WIN,                   *)
(* BEAL_SM_VIEW_SHIFT of Beal/beal_profile_laws.ml are stated under the      *)
(* hypothesis beal_sm_window_laws.)                                          *)
(*                                                                           *)
(* Encoding (the forms of Beal/beal_profile_definitions.ml,                  *)
(* Beal/beal_profile_rules.ml and of the raster chain,                       *)
(* Beal/beal_profile_raster_laws.ml).                                        *)
(* - A scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z; an   *)
(*   outer index is i:I, an index of a laboratory j:(B)beal_lm_iota, a total *)
(*   index z:beal_sm_iota = I#(B)beal_lm_iota. The series of the laboratory  *)
(*   i is beal_lm_series (beal_sm_lab Z i), its family of groups             *)
(*   (\j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j)); the     *)
(*   series of Z is beal_sm_series Z, its family                             *)
(*   (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)).                         *)
(* - beal_sm_zooming_phys, beal_sm_zooming_frame and beal_sm_zooming_nu are  *)
(*   constants, with the unfolding BEAL_SM_ZOOMING_NU and the definitions    *)
(*   beal_sm_zooming_phys, beal_sm_zooming_frame:                            *)
(*   beal_sm_zooming_phys Z i f = (\r. f (beal_sm_b Z i * r)) is the profile *)
(*   of the definition of beal_sm_win, and beal_sm_zooming_nu Z i si S =     *)
(*   beal_lm_mu_shape (beal_sm_lab Z i) si S (beal_sm_b Z i) is the measure  *)
(*   of the rule BEAL_SM_WINDOW_LAWS_WIN_CAP_MU.                             *)
(* - The pack of the probes P i along the zoom ultrafilter is                *)
(*   beal_pc_probe_pack (beal_sm_u Z) beal_lm_u                              *)
(*   (\i j. beal_lm_pm (beal_sm_lab Z i)) si (\i j. beal_prof_shape_xgroup S *)
(*   (beal_lm_r (beal_sm_lab Z i) j)) P, the form of the definition of       *)
(*   beal_sm_win and of the rule BEAL_SM_WINDOW_LAWS_WIN_HINGE; the pack     *)
(*   laws of Beal/beal_probe_calculus_pack.ml apply to it after              *)
(*   REWRITE_TAC[BEAL_SM_SERIES_PACK; beal_sm_r] (hypotheses BEAL_SM_U,      *)
(*   BEAL_LM_SERIES after REWRITE_TAC[GSYM beal_lm_series], the screens).    *)
(* - Measures are densities: the image of rho under r |-> b i * r is         *)
(*   beal_meas_map_mul (beal_sm_b Z i) rho; an equality of measures is       *)
(*   beal_meas_eq; almost everywhere for the logarithmic Haar measure is     *)
(*   beal_meas_ae beal_prof_log_haar; integrals are                          *)
(*   beal_meas_integral_on rho (:real), integrability of f is                *)
(*   beal_meas_integrable_on rho (:real) f; the directed profile defect of   *)
(*   f and g is beal_lm_g_cost rho f g.                                      *)
(* - Asymptotic quantities: the defect of two frames is a sequence on        *)
(*   (B)beal_lm_iota, compared by beal_asym_eq beal_lm_u; the capacity and   *)
(*   the length of a win are sequences on beal_sm_iota, compared by          *)
(*   beal_asym_eq (beal_sm_uu Z); a constant c is (\j. c).                   *)
(* - A limit along the zoom ultrafilter is (g ---> l) (beal_sm_u Z); the     *)
(*   dimension of the shape is beal_prof_shape_dim S; the mass of the sector *)
(*   is beal_cone_sector_mass si.                                            *)
(* - BEAL_SM_ZOOMING_WIN_CONST, _WIN_MONO_AE, _WIN_SUP, _WIN_INF,            *)
(*   _WIN_RAISE, _WIN_RES, _WIN_SHIFT, _WIN_LEN_SUB, _WIN_HINGE have the     *)
(*   TEXT of the corresponding rule of beal_sm_window_laws                   *)
(*   (Beal/beal_profile_rules.ml) under the hypothesis                       *)
(*   beal_sm_scaled_model k v kappa Z; _WIN_CAP_MU is the rule after         *)
(*   REWRITE_TAC[beal_sm_zooming_nu]. The law BEAL_PROFILES_LAWS of          *)
(*   Beal/beal_profile_existence.ml is assembled from them.                  *)
(* - BEAL_SM_ZOOMING_INTEGRAL_PHYS holds for every f: both sides are 0 for a *)
(*   function that is not integrable.                                        *)
(* The Bose laws. The statements have the typing only, and the file has the  *)
(* needs line of Beal/beal_bose_existence.ml:                                *)
(* BEAL_SM_ZOOMING_AE_NU, _MAP and _INTEGRABLE_NU use BEAL_BOSE_LAWS through *)
(* the projections BEAL_LM_BOSE_LAWS_MU_LE_LOG_HAAR and                      *)
(* BEAL_LM_BOSE_LAWS_MU_MUL, BEAL_SM_ZOOMING_TENDSTO_NU uses                 *)
(* BEAL_BOSE_TENDS_MU; the other proofs use the laws through the statements  *)
(* of the raster chain.                                                      *)
(* Lemmas.                                                                   *)
(* - BEAL_SM_ZOOMING_NU: the unfolding of beal_sm_zooming_nu.                *)
(* - BEAL_SM_ZOOMING_FRAME: a frame is a screen of its laboratory.           *)
(* - BEAL_SM_ZOOMING_PACK_TYPING: the hypotheses of the pack laws at a win   *)
(*   (the zoom ultrafilter, the series and the groups of the laboratories,   *)
(*   the frames are probes), in the form in which they occur after           *)
(*   REWRITE_TAC[BEAL_SM_ZOOMING_WIN; BEAL_SM_SERIES_PACK]; used in the      *)
(*   proofs below and in Beal/beal_profile_zoom_scale.ml,                    *)
(*   Beal/beal_profile_zoom_apply.ml, Beal/beal_profile_zoom_saturation.ml.  *)
(* - BEAL_SM_ZOOMING_NU_SPECTRUM: beal_sm_zooming_nu Z i si S is a spectrum  *)
(*   (it is used in BEAL_SM_ZOOMING_WIN_CAP_MU and _WIN_LEN_SUB).            *)
(* Inputs: Beal/beal_profile_definitions.ml (beal_sm_win, beal_sm_view),     *)
(* Beal/beal_profile_raster_laws.ml (the laws of the rasters and layers;     *)
(* through it the raster chain: beal_lm_g_cost, BEAL_LM_G_LINE,              *)
(* beal_prof_spectrum), the Bose laws of Beal/beal_bose_existence.ml.        *)
(* Proofs. The statements are proved from the statements of the raster       *)
(* chain, the pack laws and the Bose laws. BEAL_SM_ZOOMING_AE_NU and         *)
(* _INTEGRABLE_NU: BEAL_LM_BOSE_LAWS_MU_LE_LOG_HAAR with BEAL_MEAS_AE_SUM,   *)
(* BEAL_MEAS_AE_LE, BEAL_MEAS_INTEGRABLE_SUM_MEAS, BEAL_MEAS_LE_INTEGRABLE;  *)
(* BEAL_SM_ZOOMING_MAP: BEAL_LM_BOSE_LAWS_MU_MUL at b = 1 / w d, t = b i     *)
(* with BEAL_MEAS_MAP_MUL_SUM, BEAL_MEAS_EQ_SUM; BEAL_SM_ZOOMING_TENDSTO_NU: *)
(* BEAL_BOSE_TENDS_MU at the scales b i / w d (BEAL_SM_TENDSTO_B, the        *)
(* weights are positive) with BEAL_MEAS_INTEGRAL_SUM_MEAS and REALLIM_SUM;   *)
(* BEAL_SM_ZOOMING_WIN_CAP_MU: BEAL_PC_PROBE_DEFECT_TAP_RIGHT,               *)
(* BEAL_PC_PROBE_DEFECT_PACK, BEAL_ASYM_PACK_CONGR;                          *)
(* BEAL_SM_ZOOMING_WIN_LEN_SUB: BEAL_ASYM_LINARITH_TAC.                      *)
(* Arithmetic priority: real. No natural number variable occurs in a         *)
(* statement.                                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 31 of the 33 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_definitions.ml";;
needs "Beal/beal_profile_raster_laws.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The physical profile, the inner stage, the measure of a stage.            *)
(* ------------------------------------------------------------------------- *)

(* The profile in physical frequencies                                       *)
let beal_sm_zooming_phys = new_definition
 `beal_sm_zooming_phys (Z:beal_sm) (i:I) (f:real->real) =
    \r. f (beal_sm_b Z i * r)`;;

let BEAL_SM_ZOOMING_RADIAL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) a f i.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f
        ==> beal_prof_radial a (beal_sm_zooming_phys Z i f)`,
  ASM_SMT_TAC[beal_sm_zooming_phys; BEAL_PROF_RADIAL_DILATE; BEAL_SM_B_POS]);;

(* The frame: the inner stage                                                *)
let beal_sm_zooming_frame = new_definition
 `beal_sm_zooming_frame (Z:beal_sm) (i:I) (si:beal_sector) (S:beal_shape)
                        (a:real) (f:real->real) =
    beal_lm_raster (beal_sm_lab Z i) si S a (beal_sm_zooming_phys Z i f)`;;

(* the inner stage is a screen of its laboratory *)
let BEAL_SM_ZOOMING_FRAME = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i si S a f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_lm_screen (beal_sm_lab Z i) si S
              (beal_sm_zooming_frame Z i si S a f)`,
  ASM_SMT_TAC[beal_lm_screen; beal_sm_zooming_frame; BEAL_LM_RASTER_SCREEN;
    BEAL_SM_LAB]);;

(* the typing of the members of the pack: the hypotheses of the pack laws    *)
(* of Beal/beal_probe_calculus_pack.ml at a win                              *)
let BEAL_SM_ZOOMING_PACK_TYPING = prove
 (`!(k:K ring) v kappa (Z:beal_sm).
        beal_sm_scaled_model k v kappa Z
        ==> lib_ultrafilter (beal_sm_u Z) /\
            (!i. beal_pc_series ((beal_lm_u:((B)beal_lm_iota)net),
                                 (\j. beal_lm_pm (beal_sm_lab Z i)))) /\
            (!i S. beal_pc_groups
                     (\j. beal_prof_shape_xgroup S
                            (beal_lm_r (beal_sm_lab Z i) j))) /\
            (!i si S a f.
                 beal_pc_probe (beal_lm_u,(\j. beal_lm_pm (beal_sm_lab Z i))) si
                   (\j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
                   (beal_sm_zooming_frame Z i si S a f))`,
  ASM_SMT_TAC[beal_lm_series; beal_lm_screen; BEAL_SM_LAB; BEAL_SM_U;
    BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS; BEAL_SM_ZOOMING_FRAME]);;

(* beal_sm_win as the pack of the frames (the definition of beal_sm_win)     *)
let BEAL_SM_ZOOMING_WIN = prove
 (`!(Z:beal_sm) si S a f.
        beal_sm_win Z si S a f =
        beal_pc_probe_pack (beal_sm_u Z) beal_lm_u
          (\i j. beal_lm_pm (beal_sm_lab Z i)) si
          (\i j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
          (\i. beal_sm_zooming_frame Z i si S a f)`,
  REWRITE_TAC[beal_sm_win; beal_sm_zooming_frame; beal_sm_zooming_phys]);;

let BEAL_SM_ZOOMING_VIEW = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (D:beal_cut) S a f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_sm_view Z D S a f =
            beal_pc_probe_pack (beal_sm_u Z) beal_lm_u
              (\i j. beal_lm_pm (beal_sm_lab Z i)) (beal_cut_i D)
              (\i j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
              (\i. beal_lm_layer (beal_sm_lab Z i) D S a
                     (beal_sm_zooming_phys Z i f))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  ASM_SIMP_TAC[beal_sm_view; beal_lm_layer; BEAL_SM_ZOOMING_WIN;
    BEAL_SM_SERIES_PACK; beal_lm_series; GSYM beal_sm_zooming_frame;
    BEAL_PC_PROBE_PACK_FOCUS; BEAL_CUT_LE; beal_sm_r]);;

(* the readings of a frame and of a layer of a laboratory along a typed map  *)
(* of the zoomed world are readings                                          *)
let BEAL_SM_ZOOMING_LAB_READ = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A S x.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_envs A /\
        (!z c. c IN beal_cone_env_carrier (A z)
               ==> x z c IN beal_prof_shape_x S (beal_sm_r Z z))
        ==> (!i si a f.
               beal_pc_read (beal_lm_u,(\j. beal_lm_pm (beal_sm_lab Z i)))
                 (\j. A (i,j))
                 (beal_pc_probe_read (beal_lm_series (beal_sm_lab Z i)) si
                    (\j. beal_prof_shape_xgroup S
                           (beal_lm_r (beal_sm_lab Z i) j))
                    (\j. A (i,j))
                    (beal_sm_zooming_frame Z i si S a f) (\j. x (i,j)))) /\
            (!i D a f.
               beal_pc_read (beal_lm_u,(\j. beal_lm_pm (beal_sm_lab Z i)))
                 (\j. A (i,j))
                 (beal_pc_probe_read (beal_lm_series (beal_sm_lab Z i))
                    (beal_cut_i D)
                    (\j. beal_prof_shape_xgroup S
                           (beal_lm_r (beal_sm_lab Z i) j))
                    (\j. A (i,j))
                    (beal_lm_layer (beal_sm_lab Z i) D S a f)
                    (\j. x (i,j))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  REWRITE_TAC[beal_lm_series] THEN CONJ_TAC THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC BEAL_PC_PROBE_READ THEN
  ASM_REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP] THEN
  ASM_SMT_TAC[beal_pc_envs; beal_sm_r; beal_lm_series; beal_lm_screen;
    BEAL_LM_LAYER]);;

(* The measure of the stage i: the weighted Bose measure of the laboratory   *)
(* i at its scale, a density                                                 *)
let beal_sm_zooming_nu = new_definition
 `beal_sm_zooming_nu (Z:beal_sm) (i:I) (si:beal_sector) (S:beal_shape) =
    beal_lm_mu_shape (beal_sm_lab Z i) si S (beal_sm_b Z i)`;;

(* the unfolding of beal_sm_zooming_nu: the measure of the rule              *)
(* BEAL_SM_WINDOW_LAWS_WIN_CAP_MU                                            *)
let BEAL_SM_ZOOMING_NU = prove
 (`!(Z:beal_sm) i si S.
        beal_sm_zooming_nu Z i si S =
        beal_lm_mu_shape (beal_sm_lab Z i) si S (beal_sm_b Z i)`,
  REWRITE_TAC[beal_sm_zooming_nu]);;

(* beal_sm_zooming_nu Z i si S is a spectrum (from                           *)
(* BEAL_LM_G_SPECTRUM_MU_SHAPE)                                              *)
let BEAL_SM_ZOOMING_NU_SPECTRUM = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i si S.
        beal_sm_scaled_model k v kappa Z
        ==> beal_prof_spectrum (beal_sm_zooming_nu Z i si S)`,
  ASM_SMT_TAC[beal_sm_zooming_nu; BEAL_LM_G_SPECTRUM_MU_SHAPE; BEAL_SM_LAB]);;

(* ------------------------------------------------------------------------- *)
(* The measures of the stages (with the Bose laws).                          *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_ZOOMING_AE_NU = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i si S P.
        beal_sm_scaled_model k v kappa Z /\
        beal_meas_ae beal_prof_log_haar P
        ==> beal_meas_ae (beal_sm_zooming_nu Z i si S) P`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_LAWS o SPEC `i:I` o
    MATCH_MP BEAL_SM_LAB) THEN
  REWRITE_TAC[beal_sm_zooming_nu; beal_lm_mu_shape] THEN
  MP_TAC(ISPECL
   [`{d:num | d < beal_prof_shape_dim S}`;
    `\(d:num) (r:real).
        beal_lm_mu (beal_sm_lab (Z:beal_sm) i) si
          (beal_sm_b Z i / &(beal_prof_shape_w S d)) r`;
    `P:real->bool`] BEAL_MEAS_AE_SUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; ETA_AX; BEAL_LM_MU_MEAS] THEN
  ASM_SMT_TAC[BEAL_MEAS_AE_LE; BEAL_LM_MU_MEAS;
    BEAL_LM_BOSE_LAWS_MU_LE_LOG_HAAR]);;

(* The measure at the scale b i is the image of the measure at the scale 1   *)
(* under r |-> b i * r                                                       *)
let BEAL_SM_ZOOMING_MAP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i si S.
        beal_sm_scaled_model k v kappa Z
        ==> beal_meas_eq
              (beal_meas_map_mul (beal_sm_b Z i)
                 (beal_lm_mu_shape (beal_sm_lab Z i) si S (&1)))
              (beal_sm_zooming_nu Z i si S)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_LAWS o SPEC `i:I` o
    MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_B_POS) THEN
  REWRITE_TAC[beal_sm_zooming_nu; beal_lm_mu_shape; BEAL_MEAS_MAP_MUL_SUM] THEN
  MATCH_MP_TAC BEAL_MEAS_EQ_SUM THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SMT_TAC[BEAL_MEAS_EQ_SYM; BEAL_LM_BOSE_LAWS_MU_MUL]);;

let BEAL_SM_ZOOMING_INTEGRAL_PHYS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i si S f.
        beal_sm_scaled_model k v kappa Z
        ==> beal_meas_integral_on
              (beal_lm_mu_shape (beal_sm_lab Z i) si S (&1)) (:real)
              (beal_sm_zooming_phys Z i f) =
            beal_meas_integral_on (beal_sm_zooming_nu Z i si S) (:real) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_ZOOMING_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`(:real)`; `f:real->real`] o
    MATCH_MP BEAL_MEAS_EQ_INTEGRAL) THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MP_TAC(ISPECL
   [`beal_sm_b (Z:beal_sm) i`;
    `beal_lm_mu_shape (beal_sm_lab (Z:beal_sm) i) si S (&1)`;
    `(:real)`; `f:real->real`] BEAL_MEAS_INTEGRAL_MAP_MUL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[BEAL_SM_B_POS]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[IN_UNIV; beal_sm_zooming_phys] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV]);;

let BEAL_SM_ZOOMING_DEFECT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i si S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_defect (beal_lm_series (beal_sm_lab Z i)) si
                 (\j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
                 (beal_sm_zooming_frame Z i si S a f)
                 (beal_sm_zooming_frame Z i si S a g))
              (\j. beal_lm_g_cost (beal_sm_zooming_nu Z i si S) f g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sm_zooming_frame] THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`;
    `beal_sm_lab (Z:beal_sm) i`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `beal_sm_zooming_phys (Z:beal_sm) i f`;
    `beal_sm_zooming_phys (Z:beal_sm) i g`] BEAL_LM_RASTER_DEFECT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_LAB; BEAL_SM_ZOOMING_RADIAL]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ABS_TAC THEN
  ASM_SIMP_TAC[beal_lm_g_cost; GSYM BEAL_SM_ZOOMING_INTEGRAL_PHYS;
    beal_sm_zooming_phys]);;

let BEAL_SM_ZOOMING_INTEGRABLE_NU = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i si S f.
        beal_sm_scaled_model k v kappa Z /\
        beal_meas_integrable_on beal_prof_log_haar (:real) f
        ==> beal_meas_integrable_on (beal_sm_zooming_nu Z i si S) (:real) f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_LAWS o SPEC `i:I` o
    MATCH_MP BEAL_SM_LAB) THEN
  REWRITE_TAC[beal_sm_zooming_nu; beal_lm_mu_shape] THEN
  MP_TAC(ISPECL
   [`{d:num | d < beal_prof_shape_dim S}`;
    `\(d:num) (r:real).
        beal_lm_mu (beal_sm_lab (Z:beal_sm) i) si
          (beal_sm_b Z i / &(beal_prof_shape_w S d)) r`;
    `(:real)`; `f:real->real`] BEAL_MEAS_INTEGRABLE_SUM_MEAS) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; ETA_AX; BEAL_LM_MU_MEAS] THEN
  ASM_SMT_TAC[BEAL_MEAS_LE_INTEGRABLE; BEAL_LM_MU_MEAS; BEAL_PROF_LOG_HAAR_MEAS;
    BEAL_LM_BOSE_LAWS_MU_LE_LOG_HAAR]);;

let BEAL_SM_ZOOMING_TENDSTO_NU = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S f.
        beal_sm_scaled_model k v kappa Z /\
        beal_meas_integrable_on beal_prof_log_haar (:real) f
        ==> ((\i. beal_meas_integral_on (beal_sm_zooming_nu Z i si S)
                    (:real) f)
             ---> &(beal_prof_shape_dim S) * beal_cone_sector_mass si *
                  beal_meas_integral_on beal_prof_log_haar (:real) f)
            (beal_sm_u Z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  SUBGOAL_THEN
   `!(i:I) d. beal_meas_integrable_on
                (beal_lm_mu (beal_sm_lab (Z:beal_sm) i) si
                   (beal_sm_b Z i / &(beal_prof_shape_w S d))) (:real) f`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAS_LE_INTEGRABLE; BEAL_LM_MU_MEAS; BEAL_PROF_LOG_HAAR_MEAS;
      BEAL_LM_BOSE_LAWS_MU_LE_LOG_HAAR; BEAL_BOSE_LAWS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[beal_sm_zooming_nu; beal_lm_mu_shape;
    BEAL_MEAS_INTEGRAL_SUM_MEAS; FINITE_NUMSEG_LT; ETA_AX] THEN
  SUBGOAL_THEN
   `&(beal_prof_shape_dim S) * beal_cone_sector_mass si *
    beal_meas_integral_on beal_prof_log_haar (:real) f =
    sum {d | d < beal_prof_shape_dim S}
        (\d. beal_cone_sector_mass si *
             beal_meas_integral_on beal_prof_log_haar (:real) f)`
  SUBST1_TAC THENL
   [SIMP_TAC[SUM_CONST; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]; ALL_TAC] THEN
  MATCH_MP_TAC REALLIM_SUM THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_BOSE_TENDS_MU THEN EXISTS_TAC `tr_arith_fin_place_res_prime
    (k:K ring) v` THEN ASM_REWRITE_TAC[BEAL_COUNTABLE_TENDSTO_POSINFINITY] THEN
  X_GEN_TAC `c:real` THEN
  FIRST_ASSUM(MP_TAC o SPEC `c * &(beal_prof_shape_w S d)` o
    REWRITE_RULE[BEAL_COUNTABLE_TENDSTO_POSINFINITY] o
    MATCH_MP BEAL_SM_TENDSTO_B) THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; REAL_LE_RDIV_EQ; BEAL_PROF_SHAPE_POS]);;

(* ------------------------------------------------------------------------- *)
(* The laws of win and view that are proved in this file: the rules          *)
(* BEAL_SM_ZOOMING_WIN_CONST to _WIN_SHIFT, _WIN_CAP_MU, _WIN_LEN_SUB and    *)
(* _WIN_HINGE of the window laws, with BEAL_SM_ZOOMING_TAP_LE_WIN and        *)
(* _VIEW_SHIFT.                                                              *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_ZOOMING_WIN_CONST = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a.
        beal_sm_scaled_model k v kappa Z
        ==> beal_sm_win Z si S a (\r. a) =
            beal_pc_probe_tap (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_WIN; BEAL_SM_SERIES_PACK; BEAL_PC_PROBE_PACK_TAP;
    beal_sm_r; beal_sm_zooming_frame; beal_sm_zooming_phys; beal_lm_series;
    BEAL_LM_RASTER_CONST]);;

let BEAL_SM_ZOOMING_WIN_MONO_AE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a b f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial b g /\
        a <= b /\
        beal_meas_ae beal_prof_log_haar (\r. f r <= g r)
        ==> beal_pc_probe_le (beal_sm_win Z si S a f) (beal_sm_win Z si S b g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  REWRITE_TAC[BEAL_SM_ZOOMING_WIN] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_PACK_MONO THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
  REWRITE_TAC[beal_sm_zooming_frame] THEN
  MATCH_MP_TAC BEAL_LM_RASTER_MONO_AE THEN
  EXISTS_TAC `tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_ZOOMING_RADIAL]; ALL_TAC]) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `i:I`;
                 `si:beal_sector`; `S:beal_shape`;
                 `\r:real. (f:real->real) r <= g r`] BEAL_SM_ZOOMING_AE_NU) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL BEAL_SM_ZOOMING_MAP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP BEAL_MEAS_EQ_AE th)]) THEN
  ASM_SIMP_TAC[BEAL_MEAS_AE_MAP_MUL; BEAL_SM_B_POS; beal_sm_zooming_phys]);;

let BEAL_SM_ZOOMING_WIN_SUP = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g
        ==> beal_pc_probe_sup (beal_sm_win Z si S a f) (beal_sm_win Z si S a g) =
            beal_sm_win Z si S a (\r. max (f r) (g r))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_WIN; GSYM BEAL_PC_PROBE_PACK_SUP] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[beal_sm_zooming_frame; beal_sm_zooming_phys] THEN
  ASM_SMT_TAC[BEAL_LM_RASTER_SUP; beal_sm_zooming_phys; BEAL_SM_ZOOMING_RADIAL]);;

let BEAL_SM_ZOOMING_WIN_INF = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g
        ==> beal_pc_probe_inf (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_win Z si S a f) (beal_sm_win Z si S a g) =
            beal_sm_win Z si S a (\r. min (f r) (g r))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_WIN; GSYM BEAL_PC_PROBE_PACK_INF; beal_sm_r] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[beal_sm_zooming_frame; beal_sm_zooming_phys] THEN
  ASM_SMT_TAC[BEAL_LM_RASTER_INF; beal_sm_zooming_phys; BEAL_SM_ZOOMING_RADIAL]);;

let BEAL_SM_ZOOMING_WIN_RAISE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a b f.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        a <= b
        ==> beal_pc_probe_sup (beal_sm_win Z si S a f)
              (beal_pc_probe_tap (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up b)) =
            beal_sm_win Z si S b (\r. max b (f r))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_SM_ZOOMING_WIN_CONST] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_WIN; GSYM BEAL_PC_PROBE_PACK_SUP] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[beal_sm_zooming_frame; beal_sm_zooming_phys] THEN
  ASM_SMT_TAC[BEAL_LM_RASTER_CONST; BEAL_LM_RASTER_RAISE; beal_sm_zooming_phys;
    BEAL_SM_ZOOMING_RADIAL]);;

let BEAL_SM_ZOOMING_WIN_RES = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si sj S a f.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_res (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_win Z si S a f) sj =
            beal_sm_win Z sj S a f`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_WIN; BEAL_SM_SERIES_PACK;
    GSYM BEAL_PC_PROBE_PACK_RES; beal_sm_r] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  ASM_SMT_TAC[beal_sm_zooming_frame; beal_lm_series; BEAL_LM_RASTER_LAWS_RES;
    BEAL_LM_RASTER_LAWS; BEAL_SM_ZOOMING_RADIAL]);;

let BEAL_SM_ZOOMING_WIN_SHIFT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f t.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f
        ==> beal_pc_probe_shift (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_win Z si S a f) (beal_cone_up t) =
            beal_sm_win Z si S (a + t) (\r. f r + t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_WIN; BEAL_SM_SERIES_PACK;
    GSYM BEAL_PC_PROBE_PACK_SHIFT; beal_sm_r] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[beal_sm_zooming_frame; GSYM beal_lm_series] THEN
  MP_TAC(ISPEC `beal_sm_lab (Z:beal_sm) i` BEAL_LM_RASTER_LAWS_SHIFT) THEN
  DISCH_THEN(MP_TAC o SPEC `beal_lm_raster (beal_sm_lab (Z:beal_sm) i)`) THEN
  ASM_SIMP_TAC[BEAL_LM_RASTER_LAWS; BEAL_SM_ZOOMING_RADIAL;
    beal_sm_zooming_phys]);;

let BEAL_SM_ZOOMING_TAP_LE_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f
        ==> beal_pc_probe_le
              (beal_pc_probe_tap (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_cone_up a))
              (beal_sm_win Z si S a f)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_SM_ZOOMING_WIN_CONST] THEN
  ASM_SMT_TAC[BEAL_SM_ZOOMING_WIN_MONO_AE; BEAL_PROF_RADIAL_CONST;
    BEAL_MEAS_AE_MONO; BEAL_PROF_LOG_HAAR_AE_POS; BEAL_PROF_RADIAL_LE]);;

let BEAL_SM_ZOOMING_VIEW_SHIFT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (D:beal_cut) S a f t.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f
        ==> beal_pc_probe_shift (beal_sm_series Z) (beal_cut_i D)
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_view Z D S a f) (beal_cone_up t) =
            beal_sm_view Z D S (a + t) (\r. f r + t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_SM_ZOOMING_VIEW th]) THEN
  REWRITE_TAC[BEAL_SM_SERIES_PACK] THEN
  MP_TAC(ISPECL
   [`beal_sm_u (Z:beal_sm)`; `beal_lm_u:((B)beal_lm_iota)net`;
    `\(i:I) (j:(B)beal_lm_iota). beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`;
    `beal_cut_i D`;
    `\(i:I) (j:(B)beal_lm_iota).
        beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab (Z:beal_sm) i) j)`;
    `\i:I. beal_lm_layer (beal_sm_lab (Z:beal_sm) i) D S a
             (beal_sm_zooming_phys Z i f)`;
    `beal_cone_up t`]
   BEAL_PC_PROBE_PACK_SHIFT) THEN
  ASM_REWRITE_TAC[beal_sm_r; GSYM beal_lm_series] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_SERIES; beal_lm_screen; BEAL_LM_LAYER];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[BEAL_LM_LAYER_SHIFT; BEAL_SM_ZOOMING_RADIAL;
    beal_sm_zooming_phys]);;

(* the shift of a world by a floor and the windows and views: a value of the *)
(* shifted window in the shifted world is a value of the window in the world *)
let BEAL_SM_ZOOMING_HAS_WIN_SHIFT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si S a f t x.
        beal_sm_scaled_model k v kappa Z /\ beal_prof_radial a f
        ==> (beal_pc_world_has (beal_pc_world_shift W (beal_cone_up t))
               (beal_sm_win Z si S (a + t) (\r. f r + t)) x <=>
             beal_pc_world_has W (beal_sm_win Z si S a f) x)`,
  ASM_SMT_TAC[BEAL_SM_ZOOMING_WIN_SHIFT; BEAL_PC_WORLD_HAS_SHIFT; BEAL_SM_SERIES;
    BEAL_SM_WIN]);;

let BEAL_SM_ZOOMING_HAS_VIEW_UNSHIFT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W D S a f t x.
        beal_sm_scaled_model k v kappa Z /\ beal_prof_radial a f /\
        beal_pc_world_has (beal_pc_world_shift W (beal_cone_up t))
          (beal_sm_view Z D S (a + t) (\r. f r + t)) x
        ==> beal_pc_world_has W (beal_sm_view Z D S a f) x`,
  ASM_SMT_TAC[BEAL_SM_ZOOMING_VIEW_SHIFT; BEAL_PC_WORLD_HAS_SHIFT;
    BEAL_SM_SERIES; BEAL_SM_VIEW]);;

let BEAL_SM_ZOOMING_WIN_CAP_MU = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_cap (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (beal_sm_win Z si S a f) (beal_cone_up a))
              (\z. beal_meas_integral_on (beal_sm_zooming_nu Z (FST z) si S)
                     (:real) (\r. f r - a))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `beal_pc_probe_defect (beal_sm_series (Z:beal_sm))
    si (\z. beal_prof_shape_xgroup S (beal_sm_r Z z)) (beal_sm_win Z si S a f)
    (beal_pc_probe_tap (beal_sm_series Z) si (\z. beal_prof_shape_xgroup S
    (beal_sm_r Z z)) (beal_cone_up a))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_ASYM_EQ_SYM; BEAL_PC_PROBE_DEFECT_TAP_RIGHT; BEAL_SM_SERIES_U;
     BEAL_SM_ZOOMING_TAP_LE_WIN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM BEAL_SM_ZOOMING_WIN_CONST; BEAL_SM_ZOOMING_WIN;
    BEAL_SM_SERIES_PACK; beal_sm_uu] THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `beal_asym_pack (\i. beal_pc_probe_defect
    ((beal_lm_u:((B)beal_lm_iota)net), (\j. beal_lm_pm (beal_sm_lab (Z:beal_sm)
    i))) si (\j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
    (beal_sm_zooming_frame Z i si S a f) (beal_sm_zooming_frame Z i si S a (\r.
    a)))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`beal_sm_u (Z:beal_sm)`; `beal_lm_u:((B)beal_lm_iota)net`;
      `\(i:I) (j:(B)beal_lm_iota). beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`;
      `si:beal_sector`;
      `\(i:I) (j:(B)beal_lm_iota).
          beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab (Z:beal_sm) i) j)`;
      `\i:I. beal_sm_zooming_frame (Z:beal_sm) i si S a f`;
      `\i:I. beal_sm_zooming_frame (Z:beal_sm) i si S a (\r. a)`]
     BEAL_PC_PROBE_DEFECT_PACK) THEN
    ASM_REWRITE_TAC[beal_sm_r];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:beal_sm_iota.
        beal_meas_integral_on (beal_sm_zooming_nu (Z:beal_sm) (FST z) si S)
          (:real) (\r. f r - a)) =
    beal_asym_pack
     (\(i:I) (j:(B)beal_lm_iota).
        beal_lm_g_cost (beal_sm_zooming_nu (Z:beal_sm) i si S) f (\r. a))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[beal_asym_pack; BEAL_LM_G_COST_BASE;
     BEAL_SM_ZOOMING_NU_SPECTRUM];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_ASYM_PACK_CONGR THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
  ASM_SIMP_TAC[GSYM beal_lm_series; BEAL_SM_ZOOMING_DEFECT;
    BEAL_PROF_RADIAL_CONST]);;

let BEAL_SM_ZOOMING_WIN_LEN_SUB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_radial a g /\
        beal_meas_integrable_on beal_prof_log_haar (:real) (\r. f r - g r)
        ==> beal_asym_eq (beal_sm_uu Z)
              (\z. beal_pc_probe_len (beal_sm_series Z) si
                     (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                     (beal_sm_win Z si S a f) z -
                   beal_pc_probe_len (beal_sm_series Z) si
                     (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                     (beal_sm_win Z si S a g) z)
              (\z. &(beal_prof_shape_dim S) * beal_cone_sector_mass si *
                   beal_meas_integral_on beal_prof_log_haar (:real)
                     (\r. f r - g r))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SM_ZOOMING_WIN_CAP_MU) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `si:beal_sector`; `S:beal_shape`; `a:real`; `g:real->real`]
    BEAL_SM_ZOOMING_WIN_CAP_MU) THEN
  ASM_REWRITE_TAC[beal_pc_probe_cap] THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `si:beal_sector`; `S:beal_shape`;
                 `\r:real. (f:real->real) r - g r`]
    BEAL_SM_ZOOMING_TENDSTO_NU) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM BEAL_SM_REALLIM_FST] THEN
  REWRITE_TAC[GSYM BEAL_ASYM_EQ_CONST] THEN
  SUBGOAL_THEN
   `!i:I. beal_meas_integral_on (beal_sm_zooming_nu (Z:beal_sm) i si S) (:real)
            (\r. f r - g r) =
          beal_meas_integral_on (beal_sm_zooming_nu Z i si S) (:real)
            (\r. f r - a) -
          beal_meas_integral_on (beal_sm_zooming_nu Z i si S) (:real)
            (\r. g r - a)`
   (fun th -> REWRITE_TAC[th])
  THENL
   [X_GEN_TAC `i:I` THEN
    MP_TAC(ISPECL
     [`beal_sm_zooming_nu (Z:beal_sm) i si S`; `(:real)`;
      `\r:real. (f:real->real) r - a`; `\r:real. (g:real->real) r - a`]
     BEAL_MEAS_INTEGRAL_SUB) THEN
    REWRITE_TAC[REAL_ARITH `(x - a) - (y - a):real = x - y`] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_SMT_TAC[BEAL_LM_G_INTEGRABLE_BASE;
      BEAL_SM_ZOOMING_NU_SPECTRUM];
    ALL_TAC] THEN
  DISCH_THEN(fun t1 -> DISCH_THEN(fun t2 -> DISCH_THEN(fun t3 ->
    BEAL_ASYM_LINARITH_TAC[t1; t2; t3]))));;

let BEAL_SM_ZOOMING_WIN_HINGE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a b s.
        beal_sm_scaled_model k v kappa Z /\
        &0 < s
        ==> beal_sm_win Z si S a (\r. max a (b - s / r)) =
            beal_pc_probe_pack (beal_sm_u Z) beal_lm_u
              (\i j. beal_lm_pm (beal_sm_lab Z i)) si
              (\i j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
              (\i. beal_lm_query (beal_sm_lab Z i) si S (beal_cone_up a)
                     (beal_cone_up b) (s / beal_sm_b Z i))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  REWRITE_TAC[BEAL_SM_ZOOMING_WIN] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  REWRITE_TAC[beal_sm_zooming_frame; beal_sm_zooming_phys] THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`;
    `beal_sm_lab (Z:beal_sm) i`; `si:beal_sector`; `S:beal_shape`; `a:real`;
    `b:real`; `s / beal_sm_b (Z:beal_sm) i`] BEAL_LM_RASTER_LINE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[REAL_LT_DIV; BEAL_SM_B_POS];
    ALL_TAC] THEN
  REWRITE_TAC[BEAL_LM_G_LINE; beal_lm_g_q] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ASM_SMT_TAC[real_div; REAL_INV_MUL]);;

type_invention_error := false;;
