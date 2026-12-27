(* ========================================================================= *)
(* The capacities used in the cost proof: the space taken up by a scalar     *)
(* profile in a scaled model (its integral against the radial measures of    *)
(* the laboratories), the length of a window as a toll, and the tolls of the *)
(* residual profile of a curve.                                              *)
(*                                                                           *)
(*   beal_sens_toll Z si f : beal_sm_iota->real                              *)
(*                                 the toll of f: the space it takes up      *)
(*   BEAL_SENS_LEN_WIN             the length of the window of f is the toll *)
(*                                 of f                                      *)
(*   BEAL_SENS_TOLL_SUB            the toll of a difference                  *)
(*   BEAL_SENS_TOLL_RESID          the defect between the full and the cap   *)
(*                                 view of a valid curve is the toll of its  *)
(*                                 residual profile                          *)
(*   BEAL_SENS_TOLL_SAVINGS        the toll of the residual profile as a sum *)
(*                                 over the slots                            *)
(*   BEAL_SENS_SLOT_DEFECT         the defect between the views of two       *)
(*                                 windows f, g is bounded through the       *)
(*                                 integral of abs(f - g)                    *)
(*   Lemmas: BEAL_SENS_TOLL_CHAIN, BEAL_SENS_TOLL_EQ_LE_CONST (the linear    *)
(*   arithmetic of asymptotic quantities in BEAL_SENS_TOLL_RESID and         *)
(*   BEAL_SENS_SLOT_DEFECT).                                                 *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z. An   *)
(*   asymptotic quantity is a representative, a sequence on the total index  *)
(*   type beal_sm_iota; beal_sens_toll Z si f is at z the integral of f      *)
(*   against the density beal_lm_mu (beal_sm_lab Z (FST z)) si               *)
(*   (beal_sm_b Z (FST z)) of the radial measure of the laboratory           *)
(*   (beal_meas_integral_on .. (:real) f, which is 0 if f is not             *)
(*   integrable).                                                            *)
(* - The windows beal_sm_win Z si Beal_shape_id (&0) f and                   *)
(*   beal_sm_view Z p Beal_shape_id (&0) f are probes on the family          *)
(*   \z. ring_additive_group (beal_sm_r Z z) (the form for Beal_shape_id).   *)
(*   The length and the defect are beal_pc_probe_len, beal_pc_probe_defect   *)
(*   of beal_sm_series Z; an equation with one of them is beal_asym_eq       *)
(*   (beal_sm_uu Z), an inequality is beal_asym_le; a constant a is \z. a.   *)
(* - A curve is c:beal_sens_curve (Beal/beal_sensor_curve.ml); the sum over  *)
(*   the slots is sum {j | j < N + 1}; the profiles are beal_prof_radial     *)
(*   (&0) or beal_prof_window (&0); the integral of BEAL_SENS_SLOT_DEFECT is *)
(*   beal_meas_integral_on beal_prof_log_haar (:real); the mass of the       *)
(*   sector J of a cut p is beal_cone_sector_mass (beal_cut_j p).            *)
(* - The window laws are the hypothesis beal_sm_window_laws k v kappa Z      *)
(*   (BEAL_SENS_LEN_WIN, BEAL_SENS_TOLL_RESID, BEAL_SENS_SLOT_DEFECT).       *)
(* - The Bose laws are no hypothesis: BEAL_SENS_TOLL_SUB, _TOLL_RESID,       *)
(*   _TOLL_SAVINGS have the typing hypotheses only. The Bose laws enter      *)
(*   through the two statements BEAL_SENS_INTEGRAL_READY,                    *)
(*   BEAL_SENS_MU_AE_POS of Beal/beal_sensor_measure.ml only (typing         *)
(*   hypotheses; proved there with the Bose laws of                          *)
(*   Beal/beal_bose_existence.ml), so this file has no needs line for them.  *)
(* - BEAL_SENS_TOLL_SUB and BEAL_SENS_TOLL_SAVINGS are stated POINTWISE (at  *)
(*   every index z), not as beal_asym_eq: both sides are explicit sequences; *)
(*   the pointwise form implies the equation beal_asym_eq (beal_sm_uu Z)     *)
(*   (BEAL_ASYM_EQ_REFL after rewriting) and can be used under finite sums.  *)
(* Proofs. BEAL_SENS_LEN_WIN: the window law BEAL_SM_WINDOW_LAWS_WIN_CAP_MU  *)
(* at Beal_shape_id and a = 0, BEAL_LM_MU_SHAPE_ID, BEAL_PC_PROBE_CAP_ZERO.  *)
(* BEAL_SENS_TOLL_RESID: BEAL_PC_PROBE_DEFECT_FOCUS,                         *)
(* BEAL_PC_PROBE_DEFECT_OF_GE with BEAL_SM_WIN_MONO (cap <= full),           *)
(* BEAL_SENS_LEN_WIN twice, BEAL_SENS_TOLL_SUB. BEAL_SENS_TOLL_SAVINGS:      *)
(* BEAL_MEAS_INTEGRAL_SUB in each summand, BEAL_MEAS_INTEGRAL_SUM,           *)
(* BEAL_MEAS_INTEGRAL_CONGR_AE with BEAL_SENS_MU_AE_POS and                  *)
(* BEAL_SENS_CURVE_VALID_SUM_SAVINGS. BEAL_SENS_SLOT_DEFECT:                 *)
(* BEAL_SM_VIEW_DEFECT, BEAL_PROF_SHAPE_CARD_ID, monotonicity of the         *)
(* integral (max (f - g) 0 <= abs (f - g)); the zero function is integrable  *)
(* by BEAL_MEAS_INTEGRABLE_CONST.                                            *)
(* Inputs: Beal/beal_sensor_noise_profile.ml (the curves, beal_sens_listen,  *)
(* BEAL_SENS_CURVE_VALID_SUM_SAVINGS, the radial profiles of a valid curve), *)
(* Beal/beal_profile_laws.ml (BEAL_SM_WIN_MONO, BEAL_SM_VIEW_DEFECT,         *)
(* BEAL_PROF_SHAPE_CARD_ID; through it beal_sm_window_laws with              *)
(* BEAL_SM_WINDOW_LAWS_WIN_CAP_MU, BEAL_LM_MU_SHAPE_ID, the measure          *)
(* library), Beal/beal_sensor_measure.ml (BEAL_SENS_MU_AE_POS,               *)
(* BEAL_SENS_INTEGRAL_READY).                                                *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 9 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_noise_profile.ml";;
needs "Beal/beal_profile_laws.ml";;
needs "Beal/beal_sensor_measure.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* The toll: space taken up by a scalar profile *)
let beal_sens_toll = new_definition
 `beal_sens_toll (Z:beal_sm) (si:beal_sector) (f:real->real) =
    \z:beal_sm_iota.
       beal_meas_integral_on
         (beal_lm_mu (beal_sm_lab Z (FST z)) si (beal_sm_b Z (FST z)))
         (:real) f`;;

(* The length of the window of f is the toll of f *)
let BEAL_SENS_LEN_WIN = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si f.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial (&0) f
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_len (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (beal_sm_win Z si Beal_shape_id (&0) f))
              (beal_sens_toll Z si f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`si:beal_sector`; `Beal_shape_id`; `&0`; `f:real->real`] o
   MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_CAP_MU) THEN
  ASM_REWRITE_TAC[BEAL_CONE_UP_ZERO; BEAL_LM_MU_SHAPE_ID; REAL_SUB_RZERO;
                  ETA_AX; BEAL_PROF_SHAPE_ID_X; GSYM beal_sens_toll] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_win (Z:beal_sm) si Beal_shape_id (&0) f`]
   BEAL_PC_PROBE_CAP_ZERO) THEN
  REWRITE_TAC[BEAL_SM_SERIES_U] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_SM_SERIES];
      MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                     `Beal_shape_id`] BEAL_SM_SHAPE_GROUPS) THEN
      ASM_REWRITE_TAC[BEAL_PROF_SHAPE_ID_X]];
    MESON_TAC[BEAL_ASYM_EQ_SYM; BEAL_ASYM_EQ_TRANS]]);;

(* The toll of a difference; pointwise *)
let BEAL_SENS_TOLL_SUB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_prof_radial (&0) f /\ beal_prof_radial (&0) g
        ==> !z. beal_sens_toll Z si f z - beal_sens_toll Z si g z =
                beal_sens_toll Z si (\r. f r - g r) z`,
  ASM_SMT_TAC[beal_sens_toll; BEAL_MEAS_INTEGRAL_SUB; BEAL_SENS_INTEGRAL_READY;
    BEAL_SM_LAB]);;

(* Lemma: the linear arithmetic of BEAL_SENS_TOLL_RESID *)
let BEAL_SENS_TOLL_CHAIN = prove
 (`!(u:(I)net) d1 d2 lf lc tf tc.
        beal_asym_eq u d1 d2 /\
        beal_asym_eq u d2 (\i. lf i - lc i) /\
        beal_asym_eq u lf tf /\
        beal_asym_eq u lc tc
        ==> beal_asym_eq u d1 (\z. tf z - tc z)`,
  REPEAT STRIP_TAC THEN
  BEAL_ASYM_LINARITH_TAC
   [ASSUME `beal_asym_eq (u:(I)net) d1 d2`;
    ASSUME `beal_asym_eq (u:(I)net) d2 (\i. lf i - lc i)`;
    ASSUME `beal_asym_eq (u:(I)net) lf tf`;
    ASSUME `beal_asym_eq (u:(I)net) lc tc`]);;

(* The toll of the residual profile of a curve, as a defect *)
let BEAL_SENS_TOLL_RESID = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (N:num) c p.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_sens_curve_valid N c
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_pc_probe_defect (beal_sm_series Z) (beal_cut_i p)
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (beal_sm_view Z p Beal_shape_id (&0) (beal_sens_curve_full c))
                 (beal_sm_view Z p Beal_shape_id (&0)
                               (beal_sens_curve_cap N c)))
              (beal_sens_toll Z (beal_cut_j p) (beal_sens_curve_resid N c))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SENS_CURVE_VALID_RADIAL_FULL) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SENS_CURVE_VALID_RADIAL_CAP) THEN
  SUBGOAL_THEN
   `beal_sens_toll (Z:beal_sm) (beal_cut_j p) (beal_sens_curve_resid N c) =
    (\z. beal_sens_toll Z (beal_cut_j p) (beal_sens_curve_full c) z -
         beal_sens_toll Z (beal_cut_j p) (beal_sens_curve_cap N c) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:beal_sm_iota` THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `beal_cut_j p`;
      `beal_sens_curve_full c`; `beal_sens_curve_cap N c`]
     BEAL_SENS_TOLL_SUB) THEN
    ASM_SMT_TAC[FUN_EQ_THM; beal_sens_curve_resid];
    ALL_TAC] THEN
  REWRITE_TAC[beal_sm_view; BEAL_PROF_SHAPE_ID_X] THEN
  MATCH_MP_TAC BEAL_SENS_TOLL_CHAIN THEN
  EXISTS_TAC
   `beal_pc_probe_defect (beal_sm_series (Z:beal_sm)) (beal_cut_j p)
      (\z. ring_additive_group (beal_sm_r Z z))
      (beal_sm_win Z (beal_cut_j p) Beal_shape_id (&0)
                   (beal_sens_curve_full c))
      (beal_sm_win Z (beal_cut_j p) Beal_shape_id (&0)
                   (beal_sens_curve_cap N c))` THEN
  EXISTS_TAC
   `beal_pc_probe_len (beal_sm_series (Z:beal_sm)) (beal_cut_j p)
      (\z. ring_additive_group (beal_sm_r Z z))
      (beal_sm_win Z (beal_cut_j p) Beal_shape_id (&0)
                   (beal_sens_curve_full c))` THEN
  EXISTS_TAC
   `beal_pc_probe_len (beal_sm_series (Z:beal_sm)) (beal_cut_j p)
      (\z. ring_additive_group (beal_sm_r Z z))
      (beal_sm_win Z (beal_cut_j p) Beal_shape_id (&0)
                   (beal_sens_curve_cap N c))` THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SMT_TAC[BEAL_PC_PROBE_DEFECT_FOCUS;
    BEAL_SM_SERIES_U; BEAL_CUT_LE; BEAL_SM_WIN_ID; BEAL_PC_PROBE_DEFECT_OF_GE;
    BEAL_SM_WIN_MONO; BEAL_SENS_CURVE_CAP_LE_FULL; BEAL_SENS_LEN_WIN]);;

(* The toll of the residual profile as a sum over the slots; pointwise *)
let BEAL_SENS_TOLL_SAVINGS = prove
 (`!(k:K ring) v kappa (Z:beal_sm) (N:num) c si.
        beal_sm_scaled_model k v kappa Z /\
        beal_sens_curve_valid N c
        ==> !z. sum {j:num | j < N + 1}
                  (\j. beal_sens_toll Z si
                         (beal_sens_listen (beal_sens_curve_level c j)
                                           (beal_sens_curve_slope c j)
                                           (beal_sens_curve_full c)) z -
                       beal_sens_toll Z si
                         (beal_sens_listen (beal_sens_curve_level c j)
                                           (beal_sens_curve_slope c j)
                                           (beal_sens_curve_comp N c j)) z) =
                beal_sens_toll Z si (beal_sens_curve_resid N c) z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_sens_toll] THEN
  ABBREV_TAC
   `mu = beal_lm_mu (beal_sm_lab (Z:beal_sm) (FST(z:beal_sm_iota))) si
                    (beal_sm_b Z (FST z))` THEN
  SUBGOAL_THEN
   `!j:num. j < N + 1
        ==> beal_meas_integrable_on mu (:real)
              (beal_sens_listen (beal_sens_curve_level c j)
                                (beal_sens_curve_slope c j)
                                (beal_sens_curve_full c)) /\
            beal_meas_integrable_on mu (:real)
              (beal_sens_listen (beal_sens_curve_level c j)
                                (beal_sens_curve_slope c j)
                                (beal_sens_curve_comp N c j))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SENS_INTEGRAL_READY; BEAL_SENS_RADIAL_LISTEN;
      BEAL_SENS_CURVE_VALID_LEVEL; BEAL_SENS_CURVE_VALID_SLOPE;
      BEAL_SENS_CURVE_VALID_RADIAL_FULL; BEAL_SENS_CURVE_VALID_RADIAL_COMP;
      BEAL_SM_LAB];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `sum {j:num | j < N + 1}
      (\j. beal_meas_integral_on mu (:real)
             (\r. beal_sens_listen (beal_sens_curve_level c j)
                                   (beal_sens_curve_slope c j)
                                   (beal_sens_curve_full c) r -
                  beal_sens_listen (beal_sens_curve_level c j)
                                   (beal_sens_curve_slope c j)
                                   (beal_sens_curve_comp N c j) r))` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[SUM_EQ; BEAL_MEAS_INTEGRAL_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`mu:real->real`; `(:real)`; `{j:num | j < N + 1}`;
    `\(j:num) (r:real).
        beal_sens_listen (beal_sens_curve_level c j)
                         (beal_sens_curve_slope c j)
                         (beal_sens_curve_full c) r -
        beal_sens_listen (beal_sens_curve_level c j)
                         (beal_sens_curve_slope c j)
                         (beal_sens_curve_comp N c j) r`]
   BEAL_MEAS_INTEGRAL_SUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_MEAS_INTEGRABLE_SUB];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`mu:real->real`; `(:real)`;
    `\r. sum {j:num | j < N + 1}
           (\j. beal_sens_listen (beal_sens_curve_level c j)
                                 (beal_sens_curve_slope c j)
                                 (beal_sens_curve_full c) r -
                beal_sens_listen (beal_sens_curve_level c j)
                                 (beal_sens_curve_slope c j)
                                 (beal_sens_curve_comp N c j) r)`;
    `beal_sens_curve_resid N c`] BEAL_MEAS_INTEGRAL_CONGR_AE) THEN
  ASM_SMT_TAC[BEAL_MEAS_AE_MONO; BEAL_SENS_MU_AE_POS;
    BEAL_SENS_CURVE_VALID_SUM_SAVINGS; BEAL_SM_LAB]);;

(* Lemma: an element equal to a constant is below every larger constant *)
let BEAL_SENS_TOLL_EQ_LE_CONST = prove
 (`!(u:(I)net) d a b.
        beal_asym_eq u d (\z. a) /\ a <= b ==> beal_asym_le u d (\z. b)`,
  REPEAT STRIP_TAC THEN
  BEAL_ASYM_LINARITH_TAC
   [ASSUME `beal_asym_eq (u:(I)net) d (\z. a)`; ASSUME `a <= b`]);;

(* The defect between the views of two windows: the bound by abs(f - g) *)
let BEAL_SENS_SLOT_DEFECT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) p f g.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_window (&0) f /\ beal_prof_window (&0) g
        ==> beal_asym_le (beal_sm_uu Z)
              (beal_pc_probe_defect (beal_sm_series Z) (beal_cut_i p)
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (beal_sm_view Z p Beal_shape_id (&0) f)
                 (beal_sm_view Z p Beal_shape_id (&0) g))
              (\z. beal_cone_sector_mass (beal_cut_j p) *
                   beal_meas_integral_on beal_prof_log_haar (:real)
                     (\r. abs(f r - g r)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on beal_prof_log_haar (:real) f /\
    beal_meas_integrable_on beal_prof_log_haar (:real) g`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `beal_prof_window (&0) f`;
      UNDISCH_TAC `beal_prof_window (&0) g`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP BEAL_PROF_WINDOW_LOG_INTEGRABLE) THEN
    REWRITE_TAC[REAL_SUB_RZERO; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on beal_prof_log_haar (:real) (\r. f r - g r)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_SUB THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on beal_prof_log_haar (:real)
      (\r. max (f r - g r) (&0)) /\
    beal_meas_integrable_on beal_prof_log_haar (:real)
      (\r. abs(f r - g r))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_MAX; BEAL_PROF_LOG_HAAR_MEAS;
      BEAL_MEAS_INTEGRABLE_CONST; BEAL_MEAS_INTEGRABLE_ABS];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_SENS_TOLL_EQ_LE_CONST THEN
  EXISTS_TAC
   `&(beal_prof_shape_dim Beal_shape_id) *
    beal_cone_sector_mass (beal_cut_j p) *
    beal_meas_integral_on beal_prof_log_haar (:real)
      (\r. max (f r - g r) (&0))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `p:beal_cut`;
      `Beal_shape_id`; `&0`; `f:real->real`; `g:real->real`]
     BEAL_SM_VIEW_DEFECT) THEN
    ASM_SIMP_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_PROF_SHAPE_ID_X];
    ASM_SMT_TAC[BEAL_PROF_SHAPE_CARD_ID; REAL_MUL_LID; REAL_LE_LMUL;
      BEAL_CONE_SECTOR_MASS_POS; BEAL_MEAS_INTEGRAL_MONO_AE;
      BEAL_PROF_LOG_HAAR_MEAS; BEAL_MEAS_AE_OF_FORALL]]);;

type_invention_error := false;;
