(* ========================================================================= *)
(* The pulls of the window probe of a scaled model. The pull of a win along  *)
(* a family of additive maps is the pack of the pulls of the frames; along a *)
(* unary map of shapes of degree n / m it is (at most) the win of the        *)
(* dilated profile, along a bilinear map with a constant coefficient it is   *)
(* at most the win; along the scaling by a family of stage scalars of zoomed *)
(* valuation d it is the win of the profile tilted by d (four of the         *)
(* eighteen rules of the window laws of Beal/beal_profile_rules.ml).         *)
(* The tilt is continuous in its slope: the test function 1/r, cut off near  *)
(* zero, is integrable for the logarithmic Haar measure, so the convergence  *)
(* of the measures of the stages bounds the defect.                          *)
(*                                                                           *)
(* The theorems (the file has no definition):                                *)
(*   BEAL_SM_ZOOMING_PHYS_DILATE      the physical profile of a dilated      *)
(*                                    profile                                *)
(*   BEAL_SM_ZOOMING_PULL             the pull of a win is the pack of the   *)
(*                                    pulls of the frames                    *)
(*   BEAL_SM_ZOOMING_WIN_PULL_UNARY_LE, _WIN_PULL_UNARY, _WIN_PULL_BILIN_LE  *)
(*                                    the pulls along the maps of shapes     *)
(*   BEAL_SM_ZOOMING_PACK_BEND_LE     the continuity of the tilt             *)
(*   BEAL_SM_ZOOMING_FRAME_PULL       the pull of a frame along a scaling    *)
(*   BEAL_SM_ZOOMING_WIN_PULL_SCALE   the pull of a win along a scaling      *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_zoom_basic.ml; the rules as in             *)
(* Beal/beal_profile_rules.ml).                                              *)
(* - The pull of a probe P on Y along additive maps g from X to Y, a probe   *)
(*   on X, is beal_pc_probe_pull L si X Y P a g, the family of the result    *)
(*   first. The shapes are S, S', S'' (T is a HOL constant).                 *)
(* - BEAL_SM_ZOOMING_PULL: the family of maps is g:beal_sm_iota->idx->idx, a *)
(*   homomorphism of the groups at EVERY total index z; the member of the    *)
(*   pack at i has the family of maps (\j. g (i,j)).                         *)
(* - The unary and bilinear laws have the TEXT of the rules                  *)
(*   BEAL_SM_WINDOW_LAWS_WIN_PULL_UNARY_LE, _WIN_PULL_UNARY,                 *)
(*   _WIN_PULL_BILIN_LE of beal_sm_window_laws under the hypothesis          *)
(*   beal_sm_scaled_model k v kappa Z: m, n are natural numbers, the map of  *)
(*   g on the carriers is beal_prof_shape_unary_xf S S' g (beal_sm_r Z z),   *)
(*   that g reflects is beal_prof_shape_unary_reflects (:B) m n S S' g, the  *)
(*   scaled argument is &n / &m * r; the coefficient c of the bilinear law   *)
(*   is typed at every z.                                                    *)
(* - BEAL_SM_ZOOMING_PACK_BEND_LE, _FRAME_PULL: the slopes are k', l:I->real *)
(*   and the score is k', because k is the number field of the scaled model. *)
(*   The tilted profile is beal_lm_g_bend a k' f; the convergence of the     *)
(*   slopes is (k' ---> d) (beal_sm_u Z); that c has the score k' in the     *)
(*   laboratory i is beal_lm_g_score (beal_sm_lab Z i) c k'.                 *)
(* - BEAL_SM_ZOOMING_FRAME_PULL: the scalars are x:(B)beal_lm_iota->idx with *)
(*   x j in the carrier of the stage ring at EVERY j (the map of a pull is a *)
(*   homomorphism at every index); the scaling by x j on the carrier is      *)
(*   beal_prof_shape_xscale S (beal_lm_r (beal_sm_lab Z i) j) (x j).         *)
(* - BEAL_SM_ZOOMING_WIN_PULL_SCALE: the TEXT of the rule                    *)
(*   BEAL_SM_WINDOW_LAWS_WIN_PULL_SCALE (c typed at every z next to          *)
(*   beal_sm_val Z c d, as there).                                           *)
(* The Bose laws: the statements have the typing only, and the file has the  *)
(* needs line of Beal/beal_bose_existence.ml. No proof of this file cites a  *)
(* Bose law itself; the laws enter through the statements of                 *)
(* Beal/beal_profile_zoom_basic.ml, Beal/beal_profile_product_unary.ml,      *)
(* Beal/beal_profile_raster_laws.ml and Beal/beal_profile_raster_basic.ml.   *)
(* Lemmas.                                                                   *)
(* - BEAL_SM_ZOOMING_PULL_FRAME_PROBE: the pull of a frame is a probe of its *)
(*   laboratory, in the form of a member of a pack.                          *)
(* - BEAL_SM_ZOOMING_ASYM_PACK_LE_ZERO: a pack of asymptotic values bounded  *)
(*   at each stage by constants that tend to zero is at most zero.           *)
(* - BEAL_SM_ZOOMING_BEND_SUB_LE: the pointwise estimate of two tilts.       *)
(* - BEAL_SM_ZOOMING_SCORE_RLOG: the score of a nonzero element of the       *)
(*   valuation ring of a laboratory.                                         *)
(* Proofs. BEAL_SM_ZOOMING_PULL: BEAL_PC_PROBE_PACK_PULL. The three laws of  *)
(* shapes: from BEAL_LM_H_RASTER_PULL_UNARY_LE, _PULL_UNARY, _PULL_BILIN_LE  *)
(* of Beal/beal_profile_product_unary.ml with BEAL_SM_ZOOMING_PULL,          *)
(* BEAL_PC_PROBE_PACK_MONO and BEAL_SM_ZOOMING_PHYS_DILATE.                  *)
(* BEAL_SM_ZOOMING_FRAME_PULL: from BEAL_LM_RASTER_PULL,                     *)
(* BEAL_LM_G_PROBE_EXT, BEAL_PC_WORLD_HAS_PULL and BEAL_PC_WORLD_HAS_CONGR   *)
(* (the two scalings agree eventually). BEAL_SM_ZOOMING_PACK_BEND_LE: with   *)
(* g the function 1/r on r >= m, m a lower end of f, the defect of the two   *)
(* frames at i is at most abs(l i - k' i) times the integral of g against    *)
(* the measure of the stage (BEAL_PC_PROBE_DEFECT_LE_ZERO,                   *)
(* BEAL_PC_PROBE_DEFECT_PACK, BEAL_SM_ZOOMING_DEFECT, BEAL_LM_G_INTEGRAL_LE, *)
(* BEAL_LM_G_COST_INT, BEAL_SM_ZOOMING_INTEGRABLE_NU,                        *)
(* BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV, BEAL_SM_ZOOMING_TENDSTO_NU,     *)
(* BEAL_SM_ZOOMING_ASYM_PACK_LE_ZERO). BEAL_SM_ZOOMING_WIN_PULL_SCALE:       *)
(* unfold beal_sm_val; the scores k i = --lib_rlog (av (x i)) with           *)
(* BEAL_LM_G_SCORE_NONNEG; BEAL_SM_ZOOMING_PULL; BEAL_PC_PROBE_PACK_CONGR    *)
(* with BEAL_SM_ZOOMING_FRAME_PULL and BEAL_SM_EVENTUALLY_IFF;               *)
(* BEAL_SM_ZOOMING_PACK_BEND_LE twice with BEAL_PC_PROBE_LE_ANTISYM;         *)
(* BEAL_SM_ZOOMING_WIN.                                                      *)
(* Inputs: Beal/beal_profile_zoom_basic.ml (beal_sm_zooming_phys,            *)
(* beal_sm_zooming_frame, beal_sm_zooming_nu and the pack forms),            *)
(* Beal/beal_profile_product_unary.ml (the three raster laws of shapes),     *)
(* Beal/beal_scaled_model_val.ml (beal_sm_val). Uses the Bose laws.          *)
(* Arithmetic priority: real. The natural number variables m, n are          *)
(* annotated.                                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_zoom_basic.ml";;
needs "Beal/beal_profile_product_unary.ml";;
needs "Beal/beal_scaled_model_val.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Dilations and pulls of the packed frames.                                 *)
(* ------------------------------------------------------------------------- *)

(* The physical profile of a dilated profile, for every tuple Z              *)
let BEAL_SM_ZOOMING_PHYS_DILATE = prove
 (`!(Z:beal_sm) i f d.
        beal_sm_zooming_phys Z i (\r. f (d * r)) =
        (\r. beal_sm_zooming_phys Z i f (d * r))`,
  ASM_SMT_TAC[beal_sm_zooming_phys]);;

(* The pull of a win along a family of additive maps is the pack of the      *)
(* pulls of the frames                                                       *)
let BEAL_SM_ZOOMING_PULL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S S' a f g.
        beal_sm_scaled_model k v kappa Z /\
        (!z. group_homomorphism
               (beal_prof_shape_xgroup S' (beal_sm_r Z z),
                beal_prof_shape_xgroup S (beal_sm_r Z z)) (g z))
        ==> beal_pc_probe_pull (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_win Z si S a f) (beal_cone_up a) g =
            beal_pc_probe_pack (beal_sm_u Z) beal_lm_u
              (\i j. beal_lm_pm (beal_sm_lab Z i)) si
              (\i j. beal_prof_shape_xgroup S' (beal_lm_r (beal_sm_lab Z i) j))
              (\i. beal_pc_probe_pull (beal_lm_series (beal_sm_lab Z i)) si
                     (\j. beal_prof_shape_xgroup S'
                            (beal_lm_r (beal_sm_lab Z i) j))
                     (\j. beal_prof_shape_xgroup S
                            (beal_lm_r (beal_sm_lab Z i) j))
                     (beal_sm_zooming_frame Z i si S a f) (beal_cone_up a)
                     (\j. g (i,j)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  REWRITE_TAC[BEAL_SM_ZOOMING_WIN; BEAL_SM_SERIES_PACK; beal_lm_series] THEN
  MP_TAC(ISPECL
   [`beal_sm_u (Z:beal_sm)`; `beal_lm_u:((B)beal_lm_iota)net`;
    `\(i:I) (j:(B)beal_lm_iota). beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`;
    `si:beal_sector`;
    `\(i:I) (j:(B)beal_lm_iota).
        beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab (Z:beal_sm) i) j)`;
    `\(i:I) (j:(B)beal_lm_iota).
        beal_prof_shape_xgroup S' (beal_lm_r (beal_sm_lab (Z:beal_sm) i) j)`;
    `\i:I. beal_sm_zooming_frame (Z:beal_sm) i si S a f`;
    `beal_cone_up a`;
    `\(i:I) (j:(B)beal_lm_iota). (g:beal_sm_iota->idx->idx) (i,j)`]
   BEAL_PC_PROBE_PACK_PULL) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_sm_r];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[beal_sm_r]);;

(* the pull of a frame along a family of additive maps is a probe of the     *)
(* laboratory, in the form in which it occurs as a member of a pack          *)
let BEAL_SM_ZOOMING_PULL_FRAME_PROBE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i si S S' a b f h.
        beal_sm_scaled_model k v kappa Z /\
        (!j. group_homomorphism
               (beal_prof_shape_xgroup S' (beal_lm_r (beal_sm_lab Z i) j),
                beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j)) (h j))
        ==> beal_pc_probe (beal_lm_u,(\j. beal_lm_pm (beal_sm_lab Z i))) si
              (\j. beal_prof_shape_xgroup S' (beal_lm_r (beal_sm_lab Z i) j))
              (beal_pc_probe_pull (beal_lm_series (beal_sm_lab Z i)) si
                 (\j. beal_prof_shape_xgroup S' (beal_lm_r (beal_sm_lab Z i) j))
                 (\j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
                 (beal_sm_zooming_frame Z i si S a f) (beal_cone_up b) h)`,
  ASM_SMT_TAC[BEAL_SM_ZOOMING_PACK_TYPING; beal_lm_series; BEAL_PC_PROBE_PULL]);;

(* ------------------------------------------------------------------------- *)
(* The pulls of a win along the maps of shapes (with the Bose laws): three   *)
(* rules of the window laws.                                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_ZOOMING_WIN_PULL_UNARY_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S S' (m:num) (n:num) a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_shape_unary m n S S' g /\
        0 < m /\
        0 < n
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
                 (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
                 (beal_sm_win Z si S' a f) (beal_cone_up a)
                 (\z. beal_prof_shape_unary_xf S S' g (beal_sm_r Z z)))
              (beal_sm_win Z si S a (\r. f (&n / &m * r)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_PULL; BEAL_SM_ZOOMING_WIN;
    BEAL_PROF_SHAPE_UNARY_XF] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_PACK_MONO THEN ASM_SIMP_TAC[beal_sm_r] THEN
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_PULL_FRAME_PROBE; ALWAYS_EVENTUALLY;
    beal_sm_zooming_frame; BEAL_SM_ZOOMING_PHYS_DILATE;
    BEAL_LM_H_RASTER_PULL_UNARY_LE; BEAL_SM_ZOOMING_RADIAL;
      BEAL_PROF_SHAPE_UNARY_XF]);;

let BEAL_SM_ZOOMING_WIN_PULL_UNARY = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S S' (m:num) (n:num) a f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_shape_unary m n S S' g /\
        0 < m /\
        0 < n /\
        beal_prof_shape_unary_reflects (:B) m n S S' g
        ==> beal_pc_probe_pull (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
              (beal_sm_win Z si S' a f) (beal_cone_up a)
              (\z. beal_prof_shape_unary_xf S S' g (beal_sm_r Z z)) =
            beal_sm_win Z si S a (\r. f (&n / &m * r))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_UNARY_XF; BEAL_SM_ZOOMING_PULL;
    BEAL_SM_ZOOMING_WIN; beal_sm_zooming_frame; BEAL_SM_ZOOMING_PHYS_DILATE;
    beal_sm_r; BEAL_LM_H_RASTER_PULL_UNARY; BEAL_SM_ZOOMING_RADIAL]);;

let BEAL_SM_ZOOMING_WIN_PULL_BILIN_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S S' S'' a f g c.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_prof_shape_bilin S S' S'' g /\
        (!z. c z IN beal_prof_shape_x S (beal_sm_r Z z))
        ==> beal_pc_probe_le
              (beal_pc_probe_pull (beal_sm_series Z) si
                 (\z. beal_prof_shape_xgroup S' (beal_sm_r Z z))
                 (\z. beal_prof_shape_xgroup S'' (beal_sm_r Z z))
                 (beal_sm_win Z si S'' a f) (beal_cone_up a)
                 (\z. beal_prof_shape_bilin_xf S S' S'' g (beal_sm_r Z z) (c z)))
              (beal_sm_win Z si S' a f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_PULL; BEAL_PROF_SHAPE_BILIN_XF;
    BEAL_SM_ZOOMING_WIN] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_PACK_MONO THEN ASM_SIMP_TAC[beal_sm_r] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:I` THEN
    ASM_SMT_TAC[BEAL_SM_ZOOMING_PULL_FRAME_PROBE; beal_sm_r;
      BEAL_PROF_SHAPE_BILIN_XF];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `i:I` THEN
  REWRITE_TAC[beal_sm_zooming_frame] THEN
  MATCH_MP_TAC BEAL_LM_H_RASTER_PULL_BILIN_LE THEN
  EXISTS_TAC `tr_arith_fin_place_res_prime (k:K ring) v` THEN
  ASM_SMT_TAC[BEAL_SM_ZOOMING_RADIAL; beal_sm_r]);;

(* ------------------------------------------------------------------------- *)
(* The pull along a scalar of the stage rings: continuity of the tilt.       *)
(* ------------------------------------------------------------------------- *)

(* a pack of asymptotic values that are bounded at each stage by constants  *)
(* tending to zero is at most zero (for BEAL_SM_ZOOMING_PACK_BEND_LE)       *)
let BEAL_SM_ZOOMING_ASYM_PACK_LE_ZERO = prove
 (`!(u:(I)net) (v:(J)net) (x:I->J->real) ee.
        (ee ---> &0) u /\
        eventually (\i. beal_asym_le v (x i) (\j. ee i)) u
        ==> beal_asym_le (beal_asym_tensor u v) (beal_asym_pack x) (\z. &0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_asym_le; BEAL_ASYM_EVENTUALLY_TENSOR; beal_asym_pack] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2` o GEN_REWRITE_RULE I [tendsto_real]) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  UNDISCH_TAC
   `eventually (\i. beal_asym_le (v:(J)net) ((x:I->J->real) i) (\j. ee i))
               (u:(I)net)` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; beal_asym_le]);;

(* the pointwise estimate of the tilts (for BEAL_SM_ZOOMING_PACK_BEND_LE)   *)
let BEAL_SM_ZOOMING_BEND_SUB_LE = prove
 (`!a ff k' l r m0.
        &0 < r /\ &0 <= k' /\ &0 <= l /\ (r < m0 ==> ff = a)
        ==> max (max a (ff - k' / r) - max a (ff - l / r)) (&0) <=
            abs(l - k') * (if m0 <= r then inv r else &0)`,
  ASM_SMT_TAC[REAL_LE_DIV; real_div; REAL_ABS_MUL; REAL_ABS_INV]);;

let BEAL_SM_ZOOMING_PACK_BEND_LE_DZ = prove
 (`!(L:beal_series) si X P Q.
      beal_pc_series L /\
      beal_pc_probe L si X P /\ beal_pc_probe L si X Q /\
      beal_asym_le (FST L) (beal_pc_probe_defect L si X P Q) (\i. &0)
      ==> beal_pc_probe_le P Q`,
  MESON_TAC[BEAL_PC_PROBE_DEFECT_LE_ZERO]);;

let BEAL_SM_ZOOMING_PACK_BEND_LE_FSTP = prove
 (`!(u:(I)net) (v:(J)net) (lab:I->J->beal_pm).
      FST (beal_pc_series_pack u v lab) = beal_asym_tensor u v`,
  REWRITE_TAC[beal_pc_series_pack]);;

let BEAL_SM_ZOOMING_PACK_BEND_LE_LIM0 = prove
 (`!(net:(I)net) f g c.
      (f ---> &0) net /\ (g ---> c) net
      ==> ((\i. f i * g i) ---> &0) net`,
  ASM_SMT_TAC[REALLIM_MUL]);;

(* Continuity of the tilt (the test function 1/r, restricted away from       *)
(* zero, is log-integrable, so the convergence of the measures bounds the    *)
(* defect)                                                                   *)
let BEAL_SM_ZOOMING_PACK_BEND_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f (k':I->real) (l:I->real) d.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        eventually (\i. &0 <= k' i) (beal_sm_u Z) /\
        eventually (\i. &0 <= l i) (beal_sm_u Z) /\
        (k' ---> d) (beal_sm_u Z) /\
        (l ---> d) (beal_sm_u Z)
        ==> beal_pc_probe_le
              (beal_pc_probe_pack (beal_sm_u Z) beal_lm_u
                 (\i j. beal_lm_pm (beal_sm_lab Z i)) si
                 (\i j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
                 (\i. beal_sm_zooming_frame Z i si S a
                        (beal_lm_g_bend a (k' i) f)))
              (beal_pc_probe_pack (beal_sm_u Z) beal_lm_u
                 (\i j. beal_lm_pm (beal_sm_lab Z i)) si
                 (\i j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
                 (\i. beal_sm_zooming_frame Z i si S a
                        (beal_lm_g_bend a (l i) f)))`,
  let pk =
   [`beal_sm_u (Z:beal_sm)`; `beal_lm_u:((B)beal_lm_iota)net`;
    `\(i:I) (j:(B)beal_lm_iota). beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`]
  and gr =
   [`si:beal_sector`;
    `\(i:I) (j:(B)beal_lm_iota).
        beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab (Z:beal_sm) i) j)`]
  and fk =
   `\i:I. beal_sm_zooming_frame (Z:beal_sm) i si S a
            (beal_lm_g_bend a (k' i) f)`
  and fl =
   `\i:I. beal_sm_zooming_frame (Z:beal_sm) i si S a
            (beal_lm_g_bend a (l i) f)` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_LAB) THEN
  MP_TAC(SPEC_ALL BEAL_PROF_RADIAL_NEAR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m0:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `gg = \r:real. if r IN {r | m0 <= r} then inv r else &0` THEN
  SUBGOAL_THEN `beal_meas_integrable_on beal_prof_log_haar (:real) gg`
  ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN
    ASM_SIMP_TAC[BEAL_MEAS_INTEGRAL_RESTRICT; INTER_UNIV;
      BEAL_PROF_LOG_HAAR_INTEGRABLE_ON_ICI_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\i. abs((l:I->real) i - k' i) *
          beal_meas_integral_on (beal_sm_zooming_nu (Z:beal_sm) i si S)
                                (:real) gg) ---> &0) (beal_sm_u Z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_SM_ZOOMING_PACK_BEND_LE_LIM0 THEN
    EXISTS_TAC
     `&(beal_prof_shape_dim S) * beal_cone_sector_mass si *
      beal_meas_integral_on beal_prof_log_haar (:real) gg` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`beal_sm_u (Z:beal_sm)`; `l:I->real`; `k':I->real`; `d:real`;
        `d:real`] REALLIM_SUB) THEN
      ASM_SMT_TAC[REALLIM_ABS];
      ASM_SIMP_TAC[BEAL_SM_ZOOMING_TENDSTO_NU]];
    ALL_TAC] THEN
  MP_TAC(ISPECL (pk @ gr @ [fk]) BEAL_PC_PROBE_PACK) THEN
  MP_TAC(ISPECL (pk @ gr @ [fl]) BEAL_PC_PROBE_PACK) THEN
  MP_TAC(ISPECL pk BEAL_PC_SERIES_PACK) THEN
  MP_TAC(ISPECL (pk @ gr @ [fk; fl]) BEAL_PC_PROBE_DEFECT_PACK) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC BEAL_SM_ZOOMING_PACK_BEND_LE_DZ THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_series_pack (beal_sm_u (Z:beal_sm))
       (beal_lm_u:((B)beal_lm_iota)net)
       (\i j. beal_lm_pm (beal_sm_lab Z i))`;
    `si:beal_sector`;
    `\z:I#(B)beal_lm_iota.
        beal_prof_shape_xgroup S
          (beal_lm_r (beal_sm_lab (Z:beal_sm) (FST z)) (SND z))`] THEN
  ASM_REWRITE_TAC[BEAL_SM_ZOOMING_PACK_BEND_LE_FSTP] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    BEAL_ASYM_LE_TRANS) o CONJUNCT1 o GEN_REWRITE_RULE I [beal_asym_eq]) THEN
  MATCH_MP_TAC BEAL_SM_ZOOMING_ASYM_PACK_LE_ZERO THEN
  EXISTS_TAC
   `\i. abs((l:I->real) i - k' i) *
        beal_meas_integral_on (beal_sm_zooming_nu (Z:beal_sm) i si S)
                              (:real) gg` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `eventually (\i. &0 <= (l:I->real) i) (beal_sm_u (Z:beal_sm))` THEN
  UNDISCH_TAC `eventually (\i. &0 <= (k':I->real) i) (beal_sm_u (Z:beal_sm))` THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_prof_radial a (beal_lm_g_bend a ((k':I->real) i) f) /\
    beal_prof_radial a (beal_lm_g_bend a ((l:I->real) i) f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_RADIAL_BEND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `i:I`;
    `si:beal_sector`; `S:beal_shape`; `a:real`;
    `beal_lm_g_bend a ((k':I->real) i) f`;
    `beal_lm_g_bend a ((l:I->real) i) f`] BEAL_SM_ZOOMING_DEFECT) THEN
  ASM_REWRITE_TAC[beal_lm_series] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    BEAL_ASYM_LE_TRANS) o CONJUNCT1 o GEN_REWRITE_RULE I [beal_asym_eq]) THEN
  SUBGOAL_THEN
   `beal_lm_g_cost (beal_sm_zooming_nu (Z:beal_sm) i si S)
      (beal_lm_g_bend a ((k':I->real) i) f)
      (beal_lm_g_bend a ((l:I->real) i) f) <=
    abs(l i - k' i) *
    beal_meas_integral_on (beal_sm_zooming_nu Z i si S) (:real) gg`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_lm_g_cost; GSYM BEAL_MEAS_INTEGRAL_CMUL] THEN
    SUBGOAL_THEN
     `beal_prof_spectrum (beal_sm_zooming_nu (Z:beal_sm) i si S)`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[beal_sm_zooming_nu; BEAL_LM_G_SPECTRUM_MU_SHAPE];
      ALL_TAC] THEN
    MATCH_MP_TAC BEAL_LM_G_INTEGRAL_LE THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_LM_G_COST_INT; ETA_AX];
      ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_CMUL; BEAL_SM_ZOOMING_INTEGRABLE_NU];
      X_GEN_TAC `r:real` THEN DISCH_TAC THEN
      REWRITE_TAC[beal_lm_g_bend] THEN EXPAND_TAC "gg" THEN
      ASM_SMT_TAC[BEAL_SM_ZOOMING_BEND_SUB_LE]];
    ALL_TAC] THEN
  ASM_SMT_TAC[beal_asym_le; ALWAYS_EVENTUALLY]);;

(* The pull of a frame along the scaling by a scalar of score k' of the      *)
(* laboratory is the frame of the bent profile                               *)
let BEAL_SM_ZOOMING_FRAME_PULL = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i si S a f c k' x.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        beal_lm_g_score (beal_sm_lab Z i) c k' /\
        (!j. x j IN ring_carrier (beal_lm_r (beal_sm_lab Z i) j)) /\
        eventually (\j. beal_lm_red (beal_sm_lab Z i) j c = x j) beal_lm_u
        ==> beal_pc_probe_pull (beal_lm_series (beal_sm_lab Z i)) si
              (\j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
              (\j. beal_prof_shape_xgroup S (beal_lm_r (beal_sm_lab Z i) j))
              (beal_sm_zooming_frame Z i si S a f) (beal_cone_up a)
              (\j. beal_prof_shape_xscale S (beal_lm_r (beal_sm_lab Z i) j)
                     (x j)) =
            beal_sm_zooming_frame Z i si S a
              (beal_lm_g_bend a (beal_sm_b Z i * k') f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_LAB) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:I` o MATCH_MP BEAL_SM_B_POS) THEN
  ABBREV_TAC `Lm = beal_sm_lab (Z:beal_sm) i` THEN
  SUBGOAL_THEN
   `beal_sm_zooming_phys (Z:beal_sm) i
      (beal_lm_g_bend a (beal_sm_b Z i * k') f) =
    beal_lm_g_bend a k' (beal_sm_zooming_phys Z i f)`
  ASSUME_TAC THENL
   [REWRITE_TAC[beal_sm_zooming_phys; beal_lm_g_bend; FUN_EQ_THM] THEN
    X_GEN_TAC `r:real` THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[real_div; REAL_INV_MUL] THEN
    UNDISCH_TAC `&0 < beal_sm_b (Z:beal_sm) i` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_sm_zooming_frame] THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `Lm:beal_lm`;
    `si:beal_sector`; `S:beal_shape`; `a:real`; `a:real`;
    `beal_sm_zooming_phys (Z:beal_sm) i f`; `c:B`; `k':real`]
   BEAL_LM_RASTER_PULL) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_ZOOMING_RADIAL];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ABBREV_TAC
   `P = beal_lm_raster (Lm:beal_lm) si S a
          (beal_sm_zooming_phys (Z:beal_sm) i f)` THEN
  SUBGOAL_THEN
   `beal_pc_series (beal_lm_series (Lm:beal_lm)) /\
    beal_pc_groups (\j. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) j)) /\
    beal_pc_probe (beal_lm_series (Lm:beal_lm)) si
      (\j. beal_prof_shape_xgroup S (beal_lm_r Lm j)) P /\
    (!j. group_homomorphism
           (beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) j),
            beal_prof_shape_xgroup S (beal_lm_r Lm j))
           (beal_prof_shape_xscale S (beal_lm_r Lm j) (x j))) /\
    (!j. group_homomorphism
           (beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) j),
            beal_prof_shape_xgroup S (beal_lm_r Lm j))
           (beal_lm_g_sc Lm S c j))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS; BEAL_LM_RASTER_SCREEN;
     BEAL_PROF_SHAPE_XSCALE; BEAL_LM_G_SC];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_LM_G_PROBE_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\j. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) j)`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_PULL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_PC_PROBE_PULL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`W:(B,(B)beal_lm_iota)beal_pc_world`; `y:beal_lm_value`] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_PULL] THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `eventually
     (\j. (\w. beal_prof_shape_xscale S (beal_lm_r (Lm:beal_lm) j) (x j)
                 ((y:beal_lm_value)
                  j w)) =
          (\w. beal_lm_g_sc Lm S c j (y j w)))
     (FST (beal_lm_series (Lm:beal_lm))) /\
    eventually
     (\j. (\w. beal_lm_g_sc (Lm:beal_lm) S c j
                 ((y:beal_lm_value)
                  j w)) =
          (\w. beal_prof_shape_xscale S (beal_lm_r Lm j) (x j) (y j w)))
     (FST (beal_lm_series (Lm:beal_lm)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_SERIES_CLAUSES; EVENTUALLY_MONO; beal_lm_g_sc];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!h. (!j. group_homomorphism
               (beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) j),
                beal_prof_shape_xgroup S (beal_lm_r Lm j)) (h j))
        ==> beal_pc_val
              (\j. group_carrier
                     (beal_prof_shape_xgroup S (beal_lm_r Lm j)))
              (\j w. h j
                ((y:beal_lm_value)
                 j w))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[beal_pc_val];
    ALL_TAC] THEN
  EQ_TAC THEN DISCH_THEN(LABEL_TAC "has") THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_CONGR THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\j. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) j)`] THEN
  USE_THEN "has" (fun th -> EXISTS_TAC(rand(concl th))) THEN
  ASM_SIMP_TAC[ETA_AX]);;

(* the score of a nonzero element of the valuation ring of a laboratory     *)
(* (for BEAL_SM_ZOOMING_WIN_PULL_SCALE)                                     *)
let BEAL_SM_ZOOMING_SCORE_RLOG = prove
 (`!(k:K ring) v kappa (Z:beal_sm) i x.
        beal_sm_scaled_model k v kappa Z /\
        x IN beal_lm_o (beal_sm_lab Z i) /\
        ~(x = ring_0 (beal_sm_ring Z))
        ==> beal_lm_g_score (beal_sm_lab Z i) x
              (--(lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                                            x)))`,
  ASM_SMT_TAC[beal_lm_g_score; BEAL_SM_LAB; BEAL_SM_LAB_RING;
    NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE; BEAL_CONE_PM_ULTRA; BEAL_LM_PM;
    absolute_value; BEAL_LM_O_SUBRING; subring_of; LIB_RLOG_POS; EXP_LOG]);;

(* The pull of a win along a scaling: one of the rules of the window laws    *)
let BEAL_SM_ZOOMING_WIN_PULL_SCALE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si S a f c d.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial a f /\
        (!z. c z IN ring_carrier (beal_sm_r Z z)) /\
        beal_sm_val Z c d
        ==> beal_pc_probe_pull (beal_sm_series Z) si
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (\z. beal_prof_shape_xgroup S (beal_sm_r Z z))
              (beal_sm_win Z si S a f) (beal_cone_up a)
              (\z. beal_prof_shape_xscale S (beal_sm_r Z z) (c z)) =
            beal_sm_win Z si S a (\r. max a (f r - d / r))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= d` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_SM_VAL_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. (c:beal_sm_iota->idx) (i,j) IN
          ring_carrier (beal_lm_r (beal_sm_lab (Z:beal_sm) i) j)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_sm_r];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:I->B`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "hc") ASSUME_TAC)) o
    GEN_REWRITE_RULE I [beal_sm_val]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_SM_ZOOMING_PACK_TYPING) THEN
  SUBGOAL_THEN
   `eventually
     (\i. beal_lm_g_score (beal_sm_lab (Z:beal_sm) i) ((x:I->B) i)
            (--(lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                                          (x i)))))
     (beal_sm_u Z)`
  (LABEL_TAC "hk") THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_SM_ZOOMING_SCORE_RLOG];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_SM_ZOOMING_PULL; BEAL_PROF_SHAPE_XSCALE] THEN
  REWRITE_TAC[BEAL_SM_ZOOMING_WIN; beal_sm_r] THEN
  TRANS_TAC EQ_TRANS `beal_pc_probe_pack (beal_sm_u (Z:beal_sm)) beal_lm_u (\i j.
    beal_lm_pm (beal_sm_lab Z i)) si (\i j. beal_prof_shape_xgroup S (beal_lm_r
    (beal_sm_lab Z i) j)) (\i. beal_sm_zooming_frame Z i si S a (beal_lm_g_bend a
    (beal_sm_b Z i * --(lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
    ((x:I->B) i)))) f))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_PROBE_PACK_CONGR THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_SM_ZOOMING_PULL_FRAME_PROBE; BEAL_PROF_SHAPE_XSCALE];
      ALL_TAC] THEN
    USE_THEN "hc" (MP_TAC o
      REWRITE_RULE[BEAL_SM_EVENTUALLY_IFF; beal_sm_red]) THEN
    USE_THEN "hk" MP_TAC THEN
    REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC[BEAL_SM_ZOOMING_FRAME_PULL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually
     (\i. &0 <= beal_sm_b (Z:beal_sm) i *
                --(lib_rlog (beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i))
                                             ((x:I->B) i))))
     (beal_sm_u Z) /\
    eventually (\i:I. &0 <= d) (beal_sm_u (Z:beal_sm))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; REAL_LE_MUL; BEAL_SM_B_POS;
     BEAL_LM_G_SCORE_NONNEG; BEAL_SM_LAB];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN REWRITE_TAC[beal_lm_g_bend] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[beal_lm_g_bend] BEAL_SM_ZOOMING_PACK_BEND_LE) THEN
  MAP_EVERY EXISTS_TAC [`k:K ring`; `v:K->bool`; `kappa:real`; `d:real`] THEN
  ASM_REWRITE_TAC[REALLIM_CONST]);;

type_invention_error := false;;
