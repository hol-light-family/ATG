(* ========================================================================= *)
(* The profile formula for the transfer of one raster into another along     *)
(* the scaling by a scalar of positive score, and its eventual forms as the  *)
(* floor goes to minus infinity (the tool of the localization of products).  *)
(*                                                                           *)
(*   beal_lm_h_transferred k f g : real->real   the transferred profile      *)
(*   BEAL_LM_H_RADIAL_TRANSFERRED       it is radial when f and g are        *)
(*   BEAL_LM_RASTER_TRANSFER            the profile formula for transfer     *)
(*   BEAL_LM_EVENTUAL_TRANSFER, _EVENTUAL_TRANSFER_LE,                       *)
(*   _EVENTUAL_TRANSFER_LINES           its eventual forms                   *)
(*                                                                           *)
(* Encoding (as Beal/beal_profile_raster_basic.ml and                        *)
(* Beal/beal_profile_raster_laws.ml).                                        *)
(* - The raster is beal_lm_raster Lm si S; the family of groups is           *)
(*   (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)), the series             *)
(*   beal_lm_series Lm; the tap at the height a is beal_pc_probe_tap .. ..   *)
(*   .. (beal_cone_up a); sup and <= of probes are beal_pc_probe_sup,        *)
(*   beal_pc_probe_le.                                                       *)
(* - The transfer of R (on X) into Q (on Y) along an additive f from X to    *)
(*   Y, a probe on Y, is beal_pc_probe_transfer L si X Y Q f R; here X = Y   *)
(*   is the family of the shape S and f = beal_lm_g_sc Lm S c, the scaling   *)
(*   by the reduction of c.                                                  *)
(* - beal_lm_h_transferred unfolds to the lambda term                        *)
(*   (\r. min (f r) (g r + k / r)); the infimum of                           *)
(*   two profiles is (\r. min (f r) (g r)); the infima with a line are       *)
(*   written (\r. min (beal_lm_g_line a h s r) ..).                          *)
(* - That a statement holds as the floor b goes to minus infinity is         *)
(*   eventually (\b. ..) at_neginfinity (the net on the reals of             *)
(*   Multivariate/topology.ml; EVENTUALLY_AT_NEGINFINITY).                   *)
(* - Measurable is f real_measurable_on (:real) (Lebesgue measurable).       *)
(* - In BEAL_LM_EVENTUAL_TRANSFER_LINES the slope t may be negative          *)
(*   (0 < t + k only): beal_lm_g_line a j t is the lambda term for every     *)
(*   real t.                                                                 *)
(* The Bose laws: BEAL_LM_RASTER_TRANSFER and its three eventual forms use   *)
(* them through Beal/beal_profile_raster_laws.ml; the statements have the    *)
(* typing only (beal_lm_local_model p Lm), and the needs line of             *)
(* Beal/beal_bose_existence.ml is a comment.                                 *)
(* Proofs. BEAL_LM_H_RADIAL_TRANSFERRED: BEAL_PROF_RADIAL_OF_LE and the      *)
(* measurability of r |-> k / r; BEAL_LM_EVENTUAL_TRANSFER_LINES is proved   *)
(* from BEAL_LM_EVENTUAL_TRANSFER (the bend of a line is a line). The        *)
(* others use the public laws BEAL_PC_PROBE_EQ_OF_LEN, _LE_TRANSFER_IFF,     *)
(* _LEN_TRANSFER, _DEFECT_OF_GE and BEAL_LM_RASTER_PULL, _RASTER_DEFECT,     *)
(* _RASTER_MONO, _RASTER_RAISE, _RASTER_CONGR of                             *)
(* Beal/beal_profile_raster_laws.ml; BEAL_LM_RASTER_TRANSFER uses the        *)
(* tactic BEAL_LM_G_COMPLETE_ASYM_TAC of                                     *)
(* Beal/beal_profile_raster_complete.ml.                                     *)
(* Inputs: Beal/beal_profile_raster_laws.ml (through it the raster files     *)
(* and the public laws of the probe calculus). Uses the Bose laws.           *)
(* Used in Beal/beal_profile_product_unary.ml                                *)
(* (BEAL_LM_EVENTUAL_TRANSFER_LINES) and                                     *)
(* Beal/beal_profile_product_localize.ml (BEAL_LM_EVENTUAL_TRANSFER_LE).     *)
(* Arithmetic priority: real. No natural number variable occurs.             *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_raster_laws.ml";;
(* needs "Beal/beal_bose_existence.ml";; the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The transferred profile.                                                  *)
(* ------------------------------------------------------------------------- *)

let beal_lm_h_transferred = new_definition
 `beal_lm_h_transferred (k:real) (f:real->real) (g:real->real) =
     \r. min (f r) (g r + k / r)`;;

let BEAL_LM_H_RADIAL_TRANSFERRED = prove
 (`!a k f g.
           &0 <= k /\
           beal_prof_radial a f /\
           beal_prof_radial a g
           ==> beal_prof_radial a (beal_lm_h_transferred k f g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_h_transferred] THEN
  MATCH_MP_TAC BEAL_PROF_RADIAL_OF_LE THEN EXISTS_TAC `f:real->real` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
 [MATCH_MP_TAC REAL_MEASURABLE_ON_MIN THEN ASM_SMT_TAC[BEAL_PROF_RADIAL_MEASURABLE;
   REAL_MEASURABLE_ON_ADD; BEAL_PROF_MEASURABLE_DIV];
  ASM_SMT_TAC[BEAL_PROF_RADIAL_LE; REAL_LE_DIV];
  REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The transfer of rasters.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The profile formula for transfer                                          *)
let BEAL_LM_RASTER_TRANSFER = prove
 (`!p (Lm:beal_lm) si S a f g c k.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_prof_radial a g /\
           beal_lm_g_score Lm c k
           ==> (beal_pc_probe_transfer (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_raster Lm si S a f)
                  (beal_lm_g_sc Lm S c) (beal_lm_raster Lm si S a g))
                 = (beal_lm_raster Lm si S a (beal_lm_h_transferred k f g))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_G_TYPING) THEN
  SUBGOAL_THEN `!r. &0 < r ==> a <= (g:real->real) r` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_PROF_RADIAL_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_prof_radial a (beal_lm_h_transferred k f g) /\
    beal_prof_radial a (beal_lm_g_bend a k f) /\
    beal_prof_radial a (beal_lm_g_bend a k (beal_lm_h_transferred k f g))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_H_RADIAL_TRANSFERRED; BEAL_LM_G_RADIAL_BEND;
                  REAL_LE_REFL; BEAL_LM_G_SCORE_NONNEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_probe_le
      (beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))
      (beal_lm_raster Lm si S a g) /\
    beal_pc_probe_le
      (beal_lm_raster (Lm:beal_lm) si S a (beal_lm_h_transferred k f g))
      (beal_lm_raster Lm si S a f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_TAP_LE_RASTER; BEAL_LM_RASTER_MONO;
      beal_lm_h_transferred];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC BEAL_PC_PROBE_EQ_OF_LEN THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_TRANSFER; BEAL_LM_SERIES_CLAUSES;
               BEAL_LM_RASTER_SCREEN; BEAL_PC_PROBE_LE_TRANSFER_IFF;
               BEAL_LM_RASTER_PULL; REAL_LE_REFL] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_RASTER_MONO; beal_lm_h_transferred; BEAL_LM_G_BEND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_raster (Lm:beal_lm) si S a f`;
    `beal_lm_raster (Lm:beal_lm) si S a g`;
    `beal_lm_g_sc (Lm:beal_lm) S c`; `beal_cone_up a`]
   BEAL_PC_PROBE_LEN_TRANSFER) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                 `a:real`; `beal_lm_g_bend a k f`; `g:real->real`]
        BEAL_LM_RASTER_DEFECT) THEN
  MP_TAC(ISPECL
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`;
    `beal_lm_raster (Lm:beal_lm) si S a f`;
    `beal_lm_raster (Lm:beal_lm) si S a (beal_lm_h_transferred k f g)`]
   BEAL_PC_PROBE_DEFECT_OF_GE) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                 `a:real`; `f:real->real`; `beal_lm_h_transferred k f g`]
        BEAL_LM_RASTER_DEFECT) THEN
  MP_TAC(ISPECL [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `f:real->real`;
                 `beal_lm_h_transferred k f g`; `beal_lm_g_bend a k f`;
                 `g:real->real`] BEAL_LM_G_COST_CONGR) THEN
  ASM_SIMP_TAC[BEAL_LM_SERIES_CLAUSES; BEAL_LM_RASTER_SCREEN;
               BEAL_LM_RASTER_PULL; REAL_LE_REFL] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[beal_lm_h_transferred; BEAL_LM_G_BEND];
    DISCH_THEN SUBST1_TAC] THEN
  REPEAT DISCH_TAC THEN BEAL_LM_G_COMPLETE_ASYM_TAC);;

let BEAL_LM_EVENTUAL_TRANSFER = prove
 (`!p (Lm:beal_lm) si S a h s c k f.
           beal_lm_local_model p Lm /\
           beal_lm_g_score Lm c k /\
           &0 < s /\
           f real_measurable_on (:real) /\
           (!b. beal_prof_radial b (beal_lm_g_bend b k f))
           ==> eventually
                 (\b.
                  (beal_pc_probe_sup
                   (beal_pc_probe_transfer (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (beal_lm_raster Lm si S b (beal_lm_g_line b h s)) (beal_lm_g_sc Lm S c)
                    (beal_lm_raster Lm si S b (beal_lm_g_bend b k f)))
                   (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)))
                  = (beal_lm_raster Lm si S a (\r. min (beal_lm_g_line a h s r) (max a (f r)))))
                 at_neginfinity`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= k` ASSUME_TAC THENL
   [ASM_MESON_TAC[BEAL_LM_G_SCORE_NONNEG]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?l. &0 < l /\ !r. &0 < r /\ r < l ==> max a (h - s * inv r) = a`
   (X_CHOOSE_THEN `l:real` STRIP_ASSUME_TAC)
  THENL
   [MP_TAC(SPECL [`a:real`; `beal_lm_g_line a h s`] BEAL_PROF_RADIAL_NEAR) THEN
    ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE; BEAL_LM_G_LINE; real_div];
    ALL_TAC] THEN
  REWRITE_TAC[EVENTUALLY_AT_NEGINFINITY] THEN
  EXISTS_TAC `min a (a - k * inv l)` THEN X_GEN_TAC `b:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `b <= a /\ b + k * inv l <= a` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_prof_radial b
     (beal_lm_h_transferred k (beal_lm_g_line b h s) (beal_lm_g_bend b k f))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_LM_H_RADIAL_TRANSFERRED THEN
    ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_LM_RASTER_TRANSFER; BEAL_LM_G_RADIAL_LINE; BEAL_LM_RASTER_RAISE] THEN
  MATCH_MP_TAC BEAL_LM_RASTER_CONGR THEN EXISTS_TAC `p:num` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_RADIAL_RAISE; ETA_AX];
    MATCH_MP_TAC BEAL_PROF_RADIAL_OF_LE THEN
    EXISTS_TAC `beal_lm_g_line a h s` THEN
    ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_MEASURABLE_ON_MIN THEN CONJ_TAC THENL
       [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC BEAL_PROF_RADIAL_MEASURABLE THEN
        EXISTS_TAC `a:real` THEN ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE];
        ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST]];
      REWRITE_TAC[BEAL_LM_G_LINE] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    REWRITE_TAC[beal_lm_h_transferred; BEAL_LM_G_LINE; BEAL_LM_G_BEND;
                real_div] THEN
    ASM_CASES_TAC `r < l` THENL
     [ASM_SMT_TAC[];
      SUBGOAL_THEN `k * inv r <= k * inv l` MP_TAC THENL
       [ASM_SMT_TAC[REAL_LE_LMUL; REAL_LE_INV2];
        ASM_REAL_ARITH_TAC]]]);;

let BEAL_LM_EVENTUAL_TRANSFER_LE = prove
 (`!p (Lm:beal_lm) si S a h s c k f.
           beal_lm_local_model p Lm /\
           beal_prof_radial a f /\
           beal_lm_g_score Lm c k /\
           &0 < k /\
           &0 < s
           ==> eventually
                 (\b. beal_pc_probe_le
                  (beal_pc_probe_transfer (beal_lm_series Lm) si
                   (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                   (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                   (beal_lm_raster Lm si S b (beal_lm_g_line b h s)) (beal_lm_g_sc Lm S c)
                   (beal_lm_raster Lm si S b (beal_lm_g_bend b k f)))
                  (beal_lm_raster Lm si S a f))
                 at_neginfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_LM_EVENTUAL_TRANSFER) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_RADIAL_MEASURABLE; BEAL_LM_G_RADIAL_BEND_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `b:real` THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_lm_raster (Lm:beal_lm) si S a (\r. min (beal_lm_g_line
    a h s r) (max a (f r)))` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[BEAL_PC_PROBE_LE_SUP_LEFT];
    MATCH_MP_TAC BEAL_LM_RASTER_MONO THEN EXISTS_TAC `p:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_PROF_RADIAL_INF THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[ETA_AX; BEAL_LM_G_RADIAL_LINE];
        ASM_SMT_TAC[BEAL_PROF_RADIAL_RAISE]];
      ASM_SMT_TAC[BEAL_PROF_RADIAL_LE]]]);;

let BEAL_LM_EVENTUAL_TRANSFER_LINES = prove
 (`!p (Lm:beal_lm) si S a h s t c k j.
           beal_lm_local_model p Lm /\
           beal_lm_g_score Lm c k /\
           &0 < s /\
           &0 < t + k
           ==> eventually
                 (\b.
                  (beal_pc_probe_sup
                   (beal_pc_probe_transfer (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (beal_lm_raster Lm si S b (beal_lm_g_line b h s)) (beal_lm_g_sc Lm S c)
                    (beal_lm_raster Lm si S b (beal_lm_g_line b j (t + k))))
                   (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)))
                  =
                  (beal_lm_raster Lm si S a
                   (\r. min (beal_lm_g_line a h s r) (beal_lm_g_line a j t r))))
                 at_neginfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
 [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`; `a:real`;
  `h:real`; `s:real`; `c:B`; `k:real`; `(\r. j - t / r):real->real`]
 BEAL_LM_EVENTUAL_TRANSFER) THEN
  SUBGOAL_THEN
 `!b. beal_lm_g_bend b k (\r. j - t / r) = beal_lm_g_line b j (t + k)`
  ASSUME_TAC THENL
 [ASM_SMT_TAC[beal_lm_g_bend; BEAL_LM_G_LINE; FUN_EQ_THM];
  ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[BEAL_LM_G_RADIAL_LINE; REAL_MEASURABLE_ON_SUB;
    REAL_MEASURABLE_ON_CONST; BEAL_PROF_MEASURABLE_DIV; BEAL_LM_G_LINE]);;

type_invention_error := false;;
