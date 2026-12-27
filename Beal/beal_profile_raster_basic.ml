(* ========================================================================= *)
(* The bends and lines of profiles, the spectra (a class of measures), the   *)
(* directed profile defect cost, the weighted Bose measure is a spectrum and *)
(* is monotone in the sector, the vertical queries with their Bose laws, a   *)
(* generic law of pulls, the scores of scalars and the scaling maps.         *)
(*                                                                           *)
(*   beal_lm_g_bend h k f          \r. max h (f r - k / r)                   *)
(*   beal_lm_g_line a b s          \r. max a (b - s / r)                     *)
(*   beal_prof_spectrum rho        rho is a spectrum                         *)
(*                                 (BEAL_PROF_SPECTRUM_MEAS, _POSITIVE,      *)
(*                                 _TAIL: the typing and the two conditions; *)
(*                                 BEAL_PROF_SPECTRUM_AE)                    *)
(*   beal_lm_g_cost rho f g        the directed profile defect, a real       *)
(*   beal_lm_g_q Lm si S a b s     the vertical query (BEAL_LM_G_Q: it is a  *)
(*                                 screen)                                   *)
(*   beal_lm_g_score Lm c k        k is a score of the scalar c              *)
(*                                 (BEAL_LM_G_SCORE_MEM: the first of its    *)
(*                                 two conditions)                           *)
(*   beal_lm_g_sc Lm S c           the scaling by c, a family of maps        *)
(*                                 (BEAL_LM_G_SC: every map is a             *)
(*                                 homomorphism)                             *)
(* The other theorems are BEAL_LM_G_... (BEAL_LM_G_SPECTRUM_MU_SHAPE: the    *)
(* weighted Bose measure is a spectrum).                                     *)
(*                                                                           *)
(* Encoding (the forms of Beal/beal_profile_raster.ml).                      *)
(* - Profiles are functions real->real written as lambda terms; the sup and  *)
(*   the inf of two profiles are (\r. max (f r) (g r)), (\r. min (f r) (g    *)
(*   r)); a radial profile is beal_prof_radial a f.                          *)
(* - beal_lm_g_bend and beal_lm_g_line unfold to the forms of the laws of    *)
(*   beal_lm_raster_laws (BEAL_LM_G_BEND, BEAL_LM_G_LINE).                   *)
(* - A measure is its density rho. That it is a spectrum is the predicate    *)
(*   beal_prof_spectrum rho, which CONTAINS beal_meas rho; the cost is       *)
(*   beal_meas_integral_on rho (:real) of the positive part, the form of the *)
(*   law BEAL_LM_RASTER_LAWS_DEFECT. That f is integrable is                 *)
(*   beal_meas_integrable_on rho (:real) f; the order of measures is         *)
(*   beal_meas_le nu rho.                                                    *)
(* - The local model is Lm:beal_lm with beal_lm_local_model p Lm; a screen   *)
(*   is P with beal_lm_screen Lm si S P; the family of groups is (\i.        *)
(*   beal_prof_shape_xgroup S (beal_lm_r Lm i)), the series beal_lm_series   *)
(*   Lm. The tap at the shift up by a is beal_pc_probe_tap .. .. ..          *)
(*   (beal_cone_up a); the order, the sup and the inf of probes are          *)
(*   beal_pc_probe_le, beal_pc_probe_sup, beal_pc_probe_inf (the last takes  *)
(*   the family); equality of probes is HOL equality.                        *)
(* - The cap, the defect and the length are sequences; their equations are   *)
(*   beal_asym_eq beal_lm_u, and a constant c is (\i. c).                    *)
(* - beal_lm_g_score Lm c k: c IN beal_lm_o Lm and beal_cone_pm_av           *)
(*   (beal_lm_pm Lm) c = exp(--k), the two hypotheses of the law             *)
(*   BEAL_LM_RASTER_LAWS_TILT and of BEAL_LM_QUERY_LAWS_PULL_QUERY_SCALE.    *)
(*   The product and the one of the arena are ring_mul, ring_1 of            *)
(*   beal_cone_pm_ring (beal_lm_pm Lm).                                      *)
(* - beal_lm_g_sc Lm S c is the FAMILY of maps (\i. beal_prof_shape_xscale S *)
(*   (beal_lm_r Lm i) (beal_lm_red Lm i c)), the term of the law             *)
(*   BEAL_LM_RASTER_LAWS_TILT; every member is a homomorphism of the group   *)
(*   of the screen, for every c of the type B (BEAL_LM_G_SC).                *)
(* - The generic laws BEAL_LM_G_PROBE_EXT, BEAL_LM_G_PULL_COMP are stated    *)
(*   for a series L:beal_series and families of groups, with the side        *)
(*   hypotheses of the public laws. In BEAL_LM_G_PROBE_EXT the hypothesis    *)
(*   ranges over the worlds of the series and the typed values only, and the *)
(*   two probes are typed (they are normalized, which is what makes it       *)
(*   true). In BEAL_LM_G_PULL_COMP the three families of maps are            *)
(*   homomorphisms at every index, and the equation g (f x) = j x holds      *)
(*   eventually on the carriers of X.                                        *)
(* - BEAL_LM_G_COST_NONNEG has the hypothesis beal_meas rho (a density that  *)
(*   is somewhere negative is no measure); BEAL_LM_G_COST_SELF and           *)
(*   BEAL_LM_G_COST_SHIFT hold for every function rho and have none. In      *)
(*   BEAL_LM_G_COST_MONO_MEASURE the smaller measure nu is a density with    *)
(*   beal_meas.                                                              *)
(* - BEAL_LM_G_RADIAL_BEND_POS: the new floor h is arbitrary.                *)
(* The Bose laws. BEAL_LM_G_SPECTRUM_MU_SHAPE, BEAL_LM_G_MU_MONO,            *)
(* BEAL_LM_G_MU_SHAPE_MONO, BEAL_LM_G_TAP_LE_Q .. BEAL_LM_G_DEFECT_Q_TAP and *)
(* BEAL_LM_G_PULL_Q are stated with the typing only (beal_lm_local_model p   *)
(* Lm). Their proofs use BEAL_BOSE_LAWS of Beal/beal_bose_existence.ml.      *)
(* The proofs. BEAL_LM_G_PULL_COMP and BEAL_LM_G_PULL_ONE are proved by      *)
(* extensionality over worlds and values directly from the public law        *)
(* BEAL_PC_WORLD_HAS_PULL; BEAL_LM_G_PULL_ONE is not an instance of a law    *)
(* for the pull along the identity map, since the scaling by the one of the  *)
(* arena is the identity on the carriers only (BEAL_LM_G_BASIC_SC_ONE).      *)
(* BEAL_LM_G_CAP_Q: the cost is first written as the sum over the            *)
(* coordinates of the integrals against beal_lm_mu Lm si (&1 / &(w d)), then *)
(* the laws BEAL_LM_QUERY_LAWS_CAP_QUERY and BEAL_LM_BOSE_LAWS_CAP_ASK are   *)
(* joined by BEAL_ASYM_EQ_SUM.                                               *)
(* Auxiliary lemmas:                                                         *)
(*   BEAL_LM_G_BASIC_AV          the absolute value of the arena             *)
(*   BEAL_LM_G_BASIC_SC_ONE      the scaling by the one of the arena is the  *)
(*                               identity on the carrier                     *)
(*   BEAL_LM_G_BASIC_SC_MUL      sc c i (sc d i x) = sc (c * d) i x on the   *)
(*                               carrier, for c, d in the stage ring         *)
(*   BEAL_LM_G_TYPING            the typing facts of a local model at the    *)
(*                               family of groups of a screen, as one        *)
(*                               conjunction (series, groups, the scaling    *)
(*                               maps, queries and taps, the spectrum)       *)
(* Inputs: Beal/beal_profile_raster.ml (beal_lm_mu_shape, beal_lm_screen;    *)
(* through it Beal/beal_bose.ml: beal_lm_mu, beal_lm_query and the laws;     *)
(* Beal/beal_profile_radial.ml; Beal/beal_lib_meas.ml; the public laws of    *)
(* the probe calculus), Beal/beal_probe_calculus_partition.ml                *)
(* (BEAL_CONE_SECTOR_SUBSECTOR_INDUCTION, for BEAL_LM_G_MU_MONO),            *)
(* Beal/beal_bose_existence.ml (the Bose laws: BEAL_BOSE_LAWS).              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 67 of the 69 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_raster.ml";;
needs "Beal/beal_probe_calculus_partition.ml";;
needs "Beal/beal_bose_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Bends and lines.                                                          *)
(* ------------------------------------------------------------------------- *)

let beal_lm_g_bend = new_definition
 `beal_lm_g_bend (h:real) (k:real) (f:real->real) =
     \r. max h (f r - k / r)`;;

let beal_lm_g_line = new_definition
 `beal_lm_g_line (a:real) (b:real) (s:real) = beal_lm_g_bend a s (\r. b)`;;

(* the unfolding of beal_lm_g_bend                                           *)
let BEAL_LM_G_BEND = prove
 (`!h k f.
           beal_lm_g_bend h k f = (\r. max h (f r - k / r))`,
  REWRITE_TAC[beal_lm_g_bend]);;

(* the unfolding of beal_lm_g_line: the profile of BEAL_LM_RASTER_LAWS_HINGE *)
let BEAL_LM_G_LINE = prove
 (`!a b s.
           beal_lm_g_line a b s = (\r. max a (b - s / r))`,
  REWRITE_TAC[beal_lm_g_line; beal_lm_g_bend]);;

let BEAL_LM_G_RADIAL_LINE = prove
 (`!a b s.
           &0 < s
           ==> beal_prof_radial a (beal_lm_g_line a b s)`,
  SIMP_TAC[BEAL_LM_G_LINE; BEAL_PROF_RADIAL_HINGE]);;

let BEAL_LM_G_RADIAL_BEND_POS = prove
 (`!a h k f.
           beal_prof_radial a f /\
           &0 < k
           ==> beal_prof_radial h (beal_lm_g_bend h k f)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `M:real` o MATCH_MP BEAL_PROF_RADIAL_BDD) THEN
  MATCH_MP_TAC BEAL_PROF_RADIAL_OF_LE THEN
  EXISTS_TAC `\r. max h (M - k / r)` THEN
  ASM_SIMP_TAC[BEAL_PROF_RADIAL_HINGE; beal_lm_g_bend] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MEASURABLE_ON_MAX; REAL_MEASURABLE_ON_CONST; REAL_MEASURABLE_ON_SUB;
      BEAL_PROF_MEASURABLE_DIV; BEAL_PROF_RADIAL_MEASURABLE];
    REAL_ARITH_TAC;
    ASM_SMT_TAC[]]);;

(* from BEAL_LM_G_RADIAL_BEND_POS                                            *)
let BEAL_LM_G_RADIAL_BEND = prove
 (`!a h k f.
           beal_prof_radial a f /\
           a <= h /\
           &0 <= k
           ==> beal_prof_radial h (beal_lm_g_bend h k f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `k = &0` THENL
   [ASM_SIMP_TAC[beal_lm_g_bend; real_div; REAL_MUL_LZERO; REAL_SUB_RZERO; BEAL_PROF_RADIAL_RAISE];
    ASM_SMT_TAC[BEAL_LM_G_RADIAL_BEND_POS]]);;

(* two successive bends                                                      *)
let BEAL_LM_G_BEND_BEND = prove
 (`!a h k s f r.
           a <= h /\
           &0 <= k /\
           &0 < r
           ==> (beal_lm_g_bend h k (beal_lm_g_bend a s f)) r = (beal_lm_g_bend h (s + k) f) r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_g_bend] THEN
  ASM_SMT_TAC[REAL_LE_DIV]);;

let BEAL_LM_G_BEND_SUP = prove
 (`!h k f g.
           (beal_lm_g_bend h k (\r. max (f r) (g r))) =
             (\r. max ((beal_lm_g_bend h k f) r) ((beal_lm_g_bend h k g) r))`,
  REWRITE_TAC[beal_lm_g_bend; FUN_EQ_THM] THEN REAL_ARITH_TAC);;

let BEAL_LM_G_BEND_SHIFT = prove
 (`!h k f t.
           (beal_lm_g_bend (h + t) k (\r. f r + t)) = (\r. (beal_lm_g_bend h k f) r + t)`,
  REWRITE_TAC[beal_lm_g_bend; FUN_EQ_THM] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Bose costs: the spectra and the directed profile defect.                  *)
(* ------------------------------------------------------------------------- *)

(* A spectrum: a measure with two conditions (BEAL_PROF_SPECTRUM_POSITIVE,   *)
(* BEAL_PROF_SPECTRUM_TAIL)                                                  *)
let beal_prof_spectrum = new_definition
 `beal_prof_spectrum (rho:real->real) <=>
     beal_meas rho /\
     beal_meas_ae rho (\r. &0 < r) /\
     (!l. &0 < l ==> beal_meas_finite rho {r | l <= r})`;;

(* the typing of a spectrum                                                  *)
let BEAL_PROF_SPECTRUM_MEAS = prove
 (`!rho.
           beal_prof_spectrum rho
           ==> beal_meas rho`,
  SIMP_TAC[beal_prof_spectrum]);;

let BEAL_PROF_SPECTRUM_POSITIVE = prove
 (`!rho.
           beal_prof_spectrum rho
           ==> beal_meas_ae rho (\r. &0 < r)`,
  SIMP_TAC[beal_prof_spectrum]);;

let BEAL_PROF_SPECTRUM_TAIL = prove
 (`!rho l.
           beal_prof_spectrum rho /\
           &0 < l
           ==> beal_meas_finite rho {r | l <= r}`,
  SIMP_TAC[beal_prof_spectrum]);;

(* what holds for the positive r holds almost everywhere *)
let BEAL_PROF_SPECTRUM_AE = prove
 (`!rho P.
           beal_prof_spectrum rho /\
           (!r. &0 < r ==> P r)
           ==> beal_meas_ae rho P`,
  ASM_SMT_TAC[BEAL_MEAS_AE_MONO; BEAL_PROF_SPECTRUM_POSITIVE]);;

(* The cost: the directed profile defect                                     *)
let beal_lm_g_cost = new_definition
 `beal_lm_g_cost (rho:real->real) (f:real->real) (g:real->real) =
     beal_meas_integral_on rho (:real) (\r. max (f r - g r) (&0))`;;

let BEAL_LM_G_COST_NONNEG = prove
 (`!rho f g.
           beal_meas rho
           ==> &0 <= (beal_lm_g_cost rho f g)`,
  ASM_SMT_TAC[beal_lm_g_cost; BEAL_MEAS_INTEGRAL_POS_AE; BEAL_MEAS_AE_OF_FORALL]);;

let BEAL_LM_G_COST_SELF = prove
 (`!rho f.
           (beal_lm_g_cost rho f f) = &0`,
  REWRITE_TAC[beal_lm_g_cost; REAL_SUB_REFL; REAL_ARITH `max (&0) (&0) = &0`;
              BEAL_MEAS_INTEGRAL_CONST; REAL_MUL_RZERO]);;

let BEAL_LM_G_COST_SHIFT = prove
 (`!rho f g t.
           (beal_lm_g_cost rho (\r. f r + t) (\r. g r + t)) = (beal_lm_g_cost rho f g)`,
  REWRITE_TAC[beal_lm_g_cost; REAL_ARITH `(a + t) - (b + t) = a - b`]);;

let BEAL_LM_G_INTEGRAL_CONGR = prove
 (`!rho f g.
           beal_prof_spectrum rho /\
           (!r. &0 < r ==> f r = g r)
           ==> beal_meas_integral_on rho (:real) f = beal_meas_integral_on rho (:real) g`,
  ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_CONGR_AE; BEAL_PROF_SPECTRUM_AE]);;

let BEAL_LM_G_COST_CONGR = prove
 (`!rho f g ff gg.
           beal_prof_spectrum rho /\
           (!r. &0 < r ==> max (f r - g r) (&0) = max (ff r - gg r) (&0))
           ==> (beal_lm_g_cost rho f g) = (beal_lm_g_cost rho ff gg)`,
  ASM_SMT_TAC[beal_lm_g_cost; BEAL_LM_G_INTEGRAL_CONGR]);;

let BEAL_LM_G_COST_OF_LE = prove
 (`!rho f g.
           beal_prof_spectrum rho /\
           (!r. &0 < r ==> f r <= g r)
           ==> (beal_lm_g_cost rho f g) = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`rho:real->real`; `f:real->real`; `g:real->real`;
                 `g:real->real`; `g:real->real`] BEAL_LM_G_COST_CONGR) THEN
  ASM_SMT_TAC[BEAL_LM_G_COST_SELF]);;

let BEAL_LM_G_INTEGRAL_LE = prove
 (`!rho f g.
           beal_prof_spectrum rho /\
           beal_meas_integrable_on rho (:real) f /\
           beal_meas_integrable_on rho (:real) g /\
           (!r. &0 < r ==> f r <= g r)
           ==> beal_meas_integral_on rho (:real) f <= beal_meas_integral_on rho (:real) g`,
  ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_MONO_AE; BEAL_PROF_SPECTRUM_MEAS; BEAL_PROF_SPECTRUM_AE]);;

let BEAL_LM_G_COST_OF_GE = prove
 (`!rho f g.
           beal_prof_spectrum rho /\
           (!r. &0 < r ==> g r <= f r)
           ==> (beal_lm_g_cost rho f g) = beal_meas_integral_on rho (:real) (\r. f r - g r)`,
  ASM_SMT_TAC[beal_lm_g_cost; BEAL_LM_G_INTEGRAL_CONGR]);;

let BEAL_LM_G_COST_BASE = prove
 (`!rho a f.
           beal_prof_spectrum rho /\
           beal_prof_radial a f
           ==> (beal_lm_g_cost rho f (\r. a)) = beal_meas_integral_on rho (:real) (\r. f r - a)`,
  ASM_SMT_TAC[BEAL_LM_G_COST_OF_GE; BEAL_PROF_RADIAL_LE]);;

let BEAL_LM_G_INTEGRABLE_BASE = prove
 (`!rho a f.
           beal_prof_spectrum rho /\
           beal_prof_radial a f
           ==> beal_meas_integrable_on rho (:real) (\r. f r - a)`,
  ASM_SMT_TAC[beal_prof_spectrum; BEAL_PROF_RADIAL_INTEGRABLE]);;

let BEAL_LM_G_COST_INT_OF_LE = prove
 (`!rho a b f g.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           beal_prof_radial b g /\
           a <= b
           ==> beal_meas_integrable_on rho (:real) (\r. max (f r - g r) (&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_MEAS_INTEGRABLE_BOUND THEN
  EXISTS_TAC `\r:real. f r - a` THEN
  REWRITE_TAC[REAL_LEBESGUE_MEASURABLE_UNIV] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_SPECTRUM_MEAS];
    MATCH_MP_TAC REAL_MEASURABLE_ON_MAX THEN
    ASM_SMT_TAC[REAL_MEASURABLE_ON_CONST; REAL_MEASURABLE_ON_SUB; BEAL_PROF_RADIAL_MEASURABLE];
    MATCH_MP_TAC BEAL_LM_G_INTEGRABLE_BASE THEN ASM_REWRITE_TAC[];
    ASM_SMT_TAC[BEAL_PROF_SPECTRUM_AE; BEAL_PROF_RADIAL_LE]]);;

let BEAL_LM_G_COST_INT = prove
 (`!rho a f g.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           beal_prof_radial a g
           ==> beal_meas_integrable_on rho (:real) (\r. max (f r - g r) (&0))`,
  ASM_SMT_TAC[BEAL_LM_G_COST_INT_OF_LE]);;

let BEAL_LM_G_COST_TRIANGLE = prove
 (`!rho a f g j.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           beal_prof_radial a g /\
           beal_prof_radial a j
           ==> (beal_lm_g_cost rho f j) <= (beal_lm_g_cost rho f g) + (beal_lm_g_cost rho g j)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_lm_g_cost; GSYM BEAL_MEAS_INTEGRAL_ADD;
    BEAL_LM_G_COST_INT] THEN
  MATCH_MP_TAC BEAL_LM_G_INTEGRAL_LE THEN
  ASM_SIMP_TAC[BEAL_MEAS_INTEGRABLE_ADD; BEAL_LM_G_COST_INT] THEN REAL_ARITH_TAC);;

let BEAL_LM_G_COST_BEND_LE = prove
 (`!rho a h k f g.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           beal_prof_radial a g /\
           a <= h /\
           &0 <= k
           ==> (beal_lm_g_cost rho (beal_lm_g_bend h k f) (beal_lm_g_bend h k g)) <=
                 (beal_lm_g_cost rho f g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_g_cost] THEN
  MATCH_MP_TAC BEAL_LM_G_INTEGRAL_LE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`rho:real->real`; `h:real`; `beal_lm_g_bend h k f`;
                   `beal_lm_g_bend h k g`] BEAL_LM_G_COST_INT) THEN
    ASM_SMT_TAC[BEAL_LM_G_RADIAL_BEND];
    ASM_SIMP_TAC[BEAL_LM_G_COST_INT];
    REWRITE_TAC[beal_lm_g_bend] THEN REAL_ARITH_TAC]);;

let BEAL_LM_G_COST_MONO_MEASURE = prove
 (`!rho nu a f g.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           beal_prof_radial a g /\
           beal_meas nu /\
           beal_meas_le nu rho
           ==> (beal_lm_g_cost nu f g) <= (beal_lm_g_cost rho f g)`,
  ASM_SMT_TAC[beal_lm_g_cost; BEAL_MEAS_LE_INTEGRAL; BEAL_PROF_SPECTRUM_MEAS; BEAL_LM_G_COST_INT;
    BEAL_MEAS_AE_OF_FORALL]);;

let BEAL_LM_G_COST_SUP_ADD_INF = prove
 (`!rho a f g.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           beal_prof_radial a g
           ==> (beal_lm_g_cost rho (\r. max (f r) (g r)) (\r. a)) +
                 (beal_lm_g_cost rho (\r. min (f r) (g r)) (\r. a)) =
                 (beal_lm_g_cost rho f (\r. a)) + (beal_lm_g_cost rho g (\r. a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_prof_radial a (\r. max (f r) (g r)) /\
    beal_prof_radial a (\r. min (f r) (g r))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_RADIAL_SUP; BEAL_PROF_RADIAL_INF]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_LM_G_COST_BASE] THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on rho (:real) (\r. max (f r) (g r) - a) /\
    beal_meas_integrable_on rho (:real) (\r. min (f r) (g r) - a) /\
    beal_meas_integrable_on rho (:real) (\r. f r - a) /\
    beal_meas_integrable_on rho (:real) (\r. g r - a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_INTEGRABLE_BASE];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_ADD; BEAL_LM_G_INTEGRAL_CONGR]);;

let BEAL_LM_G_COST_EQ_SUB = prove
 (`!rho a f g.
           beal_prof_spectrum rho /\
           beal_prof_radial a f /\
           beal_prof_radial a g
           ==> (beal_lm_g_cost rho f g) =
                 (beal_lm_g_cost rho (\r. max (f r) (g r)) (\r. a)) -
                 (beal_lm_g_cost rho g (\r. a))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `beal_prof_radial a (\r. max (f r) (g r))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_RADIAL_SUP]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_LM_G_COST_BASE] THEN
  SUBGOAL_THEN
   `beal_meas_integrable_on rho (:real) (\r. max (f r) (g r) - a) /\
    beal_meas_integrable_on rho (:real) (\r. g r - a)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_G_INTEGRABLE_BASE];
    ALL_TAC] THEN
  ASM_SMT_TAC[BEAL_MEAS_INTEGRAL_SUB; beal_lm_g_cost; BEAL_LM_G_INTEGRAL_CONGR]);;

(* ------------------------------------------------------------------------- *)
(* The shape measure (with the Bose laws).                                   *)
(* ------------------------------------------------------------------------- *)

(* the weighted Bose measure is a spectrum                                   *)
let BEAL_LM_G_SPECTRUM_MU_SHAPE = prove
 (`!p (Lm:beal_lm) si S b.
           beal_lm_local_model p Lm
           ==> beal_prof_spectrum (beal_lm_mu_shape Lm si S b)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_LAWS) THEN
  REWRITE_TAC[beal_prof_spectrum; BEAL_LM_MU_SHAPE_MEAS; beal_lm_mu_shape] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`{d | d < beal_prof_shape_dim S}`;
      `\d:num. beal_lm_mu (Lm:beal_lm) si (b / &(beal_prof_shape_w S d))`;
      `\r. &0 < r`] BEAL_MEAS_AE_SUM) THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT; BEAL_LM_MU_MEAS; BEAL_MEAS_AE_LE; BEAL_PROF_LOG_HAAR_AE_POS;
      BEAL_LM_BOSE_LAWS_MU_LE_LOG_HAAR];
    X_GEN_TAC `l:real` THEN DISCH_TAC THEN REWRITE_TAC[beal_meas_finite] THEN
    MP_TAC(ISPECL
     [`{d | d < beal_prof_shape_dim S}`;
      `\d:num. beal_lm_mu (Lm:beal_lm) si (b / &(beal_prof_shape_w S d))`;
      `{r:real | l <= r}`; `\r:real. &1`] BEAL_MEAS_INTEGRABLE_SUM_MEAS) THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT; BEAL_LM_MU_MEAS; beal_meas_finite;
      BEAL_LM_BOSE_LAWS_MU_ICI_LT_TOP]]);;

let BEAL_LM_G_MU_MONO = prove
 (`!p (Lm:beal_lm) si sj b.
           beal_lm_local_model p Lm /\
           beal_cone_sector_le sj si
           ==> beal_meas_le (beal_lm_mu Lm sj b) (beal_lm_mu Lm si b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_LAWS) THEN
  UNDISCH_TAC `beal_cone_sector_le sj si` THEN
  SPEC_TAC(`si:beal_sector`,`si:beal_sector`) THEN
  MATCH_MP_TAC BEAL_CONE_SECTOR_SUBSECTOR_INDUCTION THEN
  REWRITE_TAC[BEAL_MEAS_LE_REFL] THEN
  REPEAT GEN_TAC THEN
  STRIP_TAC THEN MATCH_MP_TAC BEAL_MEAS_LE_TRANS THEN
  EXISTS_TAC `beal_lm_mu (Lm:beal_lm) si' b` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I
    [beal_cone_sector_bisect]) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_BOSE_LAWS_MU_SPLIT) THEN
  DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o SPEC `b:real` o MATCH_MP th)) THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP BEAL_MEAS_EQ_LE
     (CONJ (SPEC `beal_lm_mu (Lm:beal_lm) si' b` BEAL_MEAS_EQ_REFL) th))) THEN
  ASM_SMT_TAC[BEAL_MEAS_LE_ADD; BEAL_LM_MU_MEAS]);;

let BEAL_LM_G_MU_SHAPE_MONO = prove
 (`!p (Lm:beal_lm) si sj S b.
           beal_lm_local_model p Lm /\
           beal_cone_sector_le sj si
           ==> beal_meas_le (beal_lm_mu_shape Lm sj S b) (beal_lm_mu_shape Lm si S b)`,
  ASM_SIMP_TAC[beal_lm_mu_shape; BEAL_MEAS_LE_SUM; ETA_AX; FINITE_NUMSEG_LT;
    BEAL_LM_G_MU_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Vertical queries.                                                         *)
(* ------------------------------------------------------------------------- *)

(* Short for a vertical query                                                *)
let beal_lm_g_q = new_definition
 `beal_lm_g_q (Lm:beal_lm) (si:beal_sector) (S:beal_shape)
              (a:real) (b:real) (s:real) =
     beal_lm_query Lm si S (beal_cone_up a) (beal_cone_up b) s`;;

(* a vertical query is a screen                                              *)
let BEAL_LM_G_Q = prove
 (`!p (Lm:beal_lm) si S a b s.
           beal_lm_local_model p Lm
           ==> beal_lm_screen Lm si S (beal_lm_g_q Lm si S a b s)`,
  REWRITE_TAC[beal_lm_g_q] THEN MESON_TAC[BEAL_LM_SCREEN_QUERY]);;

let BEAL_LM_G_UP_LE = prove
 (`!si a h.
           a <= h
           ==> !r. r IN beal_cone_sector_set si ==>
                 beal_cone_temp r (beal_cone_up a) <= beal_cone_temp r (beal_cone_up h)`,
  SIMP_TAC[BEAL_CONE_TEMP_UP]);;

let BEAL_LM_G_TAP_LE_Q = prove
 (`!p (Lm:beal_lm) si S a b s.
           beal_lm_local_model p Lm /\
           &0 <= s
           ==> beal_pc_probe_le
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))
                 (beal_lm_g_q Lm si S a b s)`,
  ASM_SMT_TAC[beal_lm_g_q; BEAL_LM_BOSE_IMPL_QUERY_LAWS; BEAL_LM_QUERY_LAWS_TAP_LE_QUERY]);;

let BEAL_LM_G_Q_FLOOR = prove
 (`!p (Lm:beal_lm) si S a b h s.
           beal_lm_local_model p Lm /\
           &0 <= s /\
           a <= h
           ==> (beal_pc_probe_sup (beal_lm_g_q Lm si S a b s)
                  (beal_pc_probe_tap (beal_lm_series Lm) si
                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up h))) =
                 (beal_lm_g_q Lm si S h b s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_g_q] THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_QUERY_LAWS; BEAL_LM_QUERY_LAWS_QUERY_FLOOR; BEAL_CONE_TEMP_UP]);;

let BEAL_LM_G_Q_LE_TAP = prove
 (`!p (Lm:beal_lm) si S a b h s.
           beal_lm_local_model p Lm /\
           &0 <= s /\
           a <= h /\
           b <= h
           ==> beal_pc_probe_le (beal_lm_g_q Lm si S a b s)
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_g_q] THEN
  TRANS_TAC BEAL_PC_PROBE_LE_TRANS `beal_pc_probe_sup (beal_pc_probe_tap (beal_lm_series
    (Lm:beal_lm)) si (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))
    (beal_pc_probe_tap (beal_lm_series Lm) si (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
    (beal_cone_up b))` THEN
  ASM_SMT_TAC[BEAL_LM_BOSE_IMPL_QUERY_LAWS; BEAL_LM_QUERY_LAWS_QUERY_LE_TAPS; BEAL_PC_PROBE_SUP_LE;
    BEAL_PC_PROBE_TAP_MONO; BEAL_CONE_TEMP_UP; BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS]);;

let BEAL_LM_G_Q_EQ_TAP = prove
 (`!p (Lm:beal_lm) si S a b s.
           beal_lm_local_model p Lm /\
           &0 <= s /\
           b <= a
           ==> (beal_lm_g_q Lm si S a b s) =
                 (beal_pc_probe_tap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_PC_PROBE_LE_ANTISYM THEN
  ASM_SIMP_TAC[BEAL_LM_G_Q_LE_TAP; REAL_LE_REFL; BEAL_LM_G_TAP_LE_Q]);;

let BEAL_LM_G_Q_MONO = prove
 (`!p (Lm:beal_lm) si S a b h s t.
           beal_lm_local_model p Lm /\
           b <= h /\
           &0 <= t /\
           t <= s
           ==> beal_pc_probe_le (beal_lm_g_q Lm si S a b s) (beal_lm_g_q Lm si S a h t)`,
  ASM_SMT_TAC[beal_lm_g_q; BEAL_LM_BOSE_IMPL_QUERY_LAWS; BEAL_LM_QUERY_LAWS_QUERY_MONO;
    BEAL_CONE_TEMP_UP]);;

let BEAL_LM_G_SHIFT_Q = prove
 (`!p (Lm:beal_lm) si S a b s t.
           beal_lm_local_model p Lm /\
           &0 <= s
           ==> (beal_pc_probe_shift (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_g_q Lm si S a b s)
                  (beal_cone_up t)) = (beal_lm_g_q Lm si S (a + t) (b + t) s)`,
  ASM_SMT_TAC[beal_lm_g_q; BEAL_CONE_UP_ADD; BEAL_LM_BOSE_IMPL_QUERY_LAWS;
    BEAL_LM_QUERY_LAWS_SHIFT_QUERY]);;

let BEAL_LM_G_RES_Q = prove
 (`!p (Lm:beal_lm) si sj S a b s.
           beal_lm_local_model p Lm /\
           &0 <= s /\
           beal_cone_sector_le sj si
           ==> (beal_pc_probe_res (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_g_q Lm si S a b s) sj) =
                 (beal_lm_g_q Lm sj S a b s)`,
  ASM_SMT_TAC[beal_lm_g_q; BEAL_LM_BOSE_IMPL_QUERY_LAWS; BEAL_LM_QUERY_LAWS_RES_QUERY]);;

let BEAL_LM_G_CAP_Q = prove
 (`!p (Lm:beal_lm) si S a b s.
           beal_lm_local_model p Lm /\
           &0 < s
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_cap (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_g_q Lm si S a b s)
                    (beal_cone_up a))
                 (\i.
                    (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) (beal_lm_g_line a b s) (\r. a)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_BOSE_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_BOSE_IMPL_QUERY_LAWS) THEN
  SUBGOAL_THEN
   `beal_lm_g_cost (beal_lm_mu_shape (Lm:beal_lm) si S (&1))
                   (beal_lm_g_line a b s) (\r. a) =
    sum {d | d < beal_prof_shape_dim S}
        (\d. beal_meas_integral_on
               (beal_lm_mu Lm si (&1 / &(beal_prof_shape_w S d))) (:real)
               (\r. max ((b - a) - s / r) (&0)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_G_COST_BASE; BEAL_LM_G_RADIAL_LINE; BEAL_LM_G_SPECTRUM_MU_SHAPE] THEN
    MP_TAC(ISPECL [`beal_lm_mu_shape (Lm:beal_lm) si S (&1)`; `(:real)`;
                   `\r. beal_lm_g_line a b s r - a`;
                   `\r. max ((b - a) - s / r) (&0)`]
      BEAL_MEAS_INTEGRAL_CONGR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[BEAL_LM_G_LINE] THEN REAL_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[beal_lm_mu_shape] THEN
    MP_TAC(ISPECL
     [`{d | d < beal_prof_shape_dim S}`;
      `\d:num. beal_lm_mu (Lm:beal_lm) si (&1 / &(beal_prof_shape_w S d))`;
      `(:real)`; `\r. max ((b - a) - s / r) (&0)`]
     BEAL_MEAS_INTEGRAL_SUM_MEAS) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG_LT; BEAL_LM_BOSE_LAWS_INTEGRABLE_HINGE];
    ALL_TAC] THEN
  REWRITE_TAC[beal_lm_g_q] THEN
  TRANS_TAC BEAL_ASYM_EQ_TRANS `\i. sum {d | d < beal_prof_shape_dim S} (\d. beal_pc_probe_cap
    (beal_lm_series (Lm:beal_lm)) si (\i. ring_additive_group (beal_lm_r Lm i)) (beal_lm_ask Lm si
    (beal_cone_up a) (beal_cone_up b) (&(beal_prof_shape_w S d) * s)) (beal_cone_up a) i)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_LM_QUERY_LAWS_CAP_QUERY; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_lm_u:((B)beal_lm_iota)net`; `{d | d < beal_prof_shape_dim S}`;
    `\d. beal_pc_probe_cap (beal_lm_series (Lm:beal_lm)) si
           (\i. ring_additive_group (beal_lm_r Lm i))
           (beal_lm_ask Lm si (beal_cone_up a) (beal_cone_up b)
                        (&(beal_prof_shape_w S d) * s))
           (beal_cone_up a)`;
    `\(d:num) (i:(B)beal_lm_iota).
        beal_meas_integral_on
          (beal_lm_mu (Lm:beal_lm) si (&1 / &(beal_prof_shape_w S d))) (:real)
          (\r. max ((b - a) - s / r) (&0))`]
   BEAL_ASYM_EQ_SUM) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `d:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL
   [`si:beal_sector`; `beal_cone_up a`; `b - a:real`; `s:real`;
    `&1 / &(beal_prof_shape_w S d)`] o
    MATCH_MP BEAL_LM_BOSE_LAWS_CAP_ASK) THEN
  ASM_SMT_TAC[BEAL_PROF_SHAPE_POS; REAL_LT_DIV; BEAL_CONE_UP_ADD]);;

let BEAL_LM_G_DEFECT_Q_TAP = prove
 (`!p (Lm:beal_lm) si S a b h s.
           beal_lm_local_model p Lm /\
           &0 < s /\
           a <= h
           ==> beal_asym_eq beal_lm_u
                 (beal_pc_probe_defect (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_g_q Lm si S a b s)
                    (beal_pc_probe_tap (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up h)))
                 (\i.
                    (beal_lm_g_cost (beal_lm_mu_shape Lm si S (&1)) (beal_lm_g_line a b s) (\r. h)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[beal_pc_probe_defect; BEAL_LM_G_Q_FLOOR; REAL_LT_IMP_LE] THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `si:beal_sector`; `S:beal_shape`;
                 `h:real`; `b:real`; `s:real`] BEAL_LM_G_CAP_Q) THEN
  ASM_REWRITE_TAC[beal_pc_probe_cap] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN ASM_SMT_TAC[BEAL_LM_G_COST_CONGR;
    BEAL_LM_G_SPECTRUM_MU_SHAPE; BEAL_LM_G_LINE]);;

(* ------------------------------------------------------------------------- *)
(* Pulls and scalars.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_G_PROBE_EXT = prove
 (`!(L:beal_series) si X P R.
           beal_pc_probe L si X P /\
           beal_pc_probe L si X R /\
           (!W x. beal_pc_world L W /\
              beal_pc_val (\i. group_carrier (X i)) x ==>
              (beal_pc_world_has W P x <=> beal_pc_world_has W R x))
           ==> P = R`,
  REWRITE_TAC[beal_pc_world_has] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN ASM_SMT_TAC[BEAL_PC_PROBE_NORMAL]);;

let BEAL_LM_G_PULL_COMP = prove
 (`!(L:beal_series) si X Y Z P a g f j.
           beal_pc_series L /\
           beal_pc_groups X /\
           beal_pc_groups Y /\
           beal_pc_probe L si Z P /\
           (!i. group_homomorphism (Y i,Z i) (g i)) /\
           (!i. group_homomorphism (X i,Y i) (f i)) /\
           (!i. group_homomorphism (X i,Z i) (j i)) /\
           eventually (\i. !x. x IN group_carrier (X i) ==> g i (f i x) = j i x) (FST L)
           ==> beal_pc_probe_pull L si X Y (beal_pc_probe_pull L si Y Z P a g) a f =
                 beal_pc_probe_pull L si X Z P a j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_G_PROBE_EXT THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `si:beal_sector`; `X:I->(idx)group`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_PULL; BEAL_PC_WORLD_HAS_PULL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p ==> q /\ (r <=> s)) ==> (p /\ q /\ r <=> p /\ s)`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(!i x. x IN group_carrier (X i)
           ==> (f:I->idx->idx) i x IN group_carrier (Y i)) /\
    (!i y. y IN group_carrier (Y i)
           ==> (g:I->idx->idx) i y IN group_carrier (Z i)) /\
    (!i x. x IN group_carrier (X i)
           ==> (j:I->idx->idx) i x IN group_carrier (Z i))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o BETA_RULE o GEN_REWRITE_RULE I [beal_pc_val]) THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_HAS_TAP; beal_pc_val;
      BEAL_PC_WORLD_TYPED_MAP; BEAL_PC_WORLD_AT_MAP];
    ALL_TAC] THEN
  (* the two values agree eventually *)
  EQ_TAC THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE
   [TAUT `a /\ b /\ c /\ d ==> e <=> c ==> a /\ b /\ d ==> e`]
   BEAL_PC_WORLD_HAS_CONGR)) THEN
  MAP_EVERY EXISTS_TAC [`L:beal_series`; `si:beal_sector`; `Z:I->(idx)group`] THEN
  ASM_SMT_TAC[beal_pc_val; EVENTUALLY_MONO]);;

(* A score k of the scalar c: two conditions                                 *)
let beal_lm_g_score = new_definition
 `beal_lm_g_score (Lm:beal_lm) (c:B) (k:real) <=>
     c IN beal_lm_o Lm /\ beal_cone_pm_av (beal_lm_pm Lm) c = exp(--k)`;;

let BEAL_LM_G_SCORE_MEM = prove
 (`!(Lm:beal_lm) c k.
           beal_lm_g_score Lm c k
           ==> c IN beal_lm_o Lm`,
  SIMP_TAC[beal_lm_g_score]);;

let BEAL_LM_G_SCORE_NONNEG = prove
 (`!p (Lm:beal_lm) c k.
           beal_lm_local_model p Lm /\
           beal_lm_g_score Lm c k
           ==> &0 <= k`,
  ASM_SMT_TAC[beal_lm_g_score; BEAL_LM_AV_LE_ONE; REAL_EXP_0; REAL_EXP_MONO_LE]);;

(* the absolute value of the arena of a local model is an absolute value *)
let BEAL_LM_G_BASIC_AV = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> absolute_value (beal_cone_pm_ring (beal_lm_pm Lm))
                           (beal_cone_pm_av (beal_lm_pm Lm))`,
  ASM_SMT_TAC[BEAL_LM_PM; BEAL_CONE_PM_ULTRA; NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE]);;

let BEAL_LM_G_SCORE_MUL = prove
 (`!p (Lm:beal_lm) c d k t.
           beal_lm_local_model p Lm /\
           beal_lm_g_score Lm c k /\
           beal_lm_g_score Lm d t
           ==> beal_lm_g_score Lm (ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) c d) (k + t)`,
  ASM_SMT_TAC[beal_lm_g_score; BEAL_LM_O_SUBRING; subring_of; BEAL_LM_G_BASIC_AV;
    ABSOLUTE_VALUE_MUL; REAL_NEG_ADD; REAL_EXP_ADD]);;

let BEAL_LM_G_SCORE_ONE = prove
 (`!p (Lm:beal_lm).
           beal_lm_local_model p Lm
           ==> beal_lm_g_score Lm (ring_1 (beal_cone_pm_ring (beal_lm_pm Lm))) (&0)`,
  ASM_SMT_TAC[beal_lm_g_score; BEAL_LM_O_SUBRING; subring_of; REAL_EXP_0;
    ABSOLUTE_VALUE_1; BEAL_LM_FIELD; BEAL_LM_G_BASIC_AV; field]);;

let BEAL_LM_G_EXISTS_SCORE = prove
 (`!p (Lm:beal_lm) k.
           beal_lm_local_model p Lm /\
           &0 < k
           ==> ?c. beal_lm_g_score Lm c k`,
  ASM_SMT_TAC[beal_lm_g_score; BEAL_CONE_PM_ONTO; REAL_EXP_POS_LT; BEAL_LM_PM; BEAL_LM_MEM_O_OF_LT;
    REAL_EXP_NEG; REAL_INV_LT_1; REAL_EXP_LT_1]);;

(* The scaling by the reduction of c, as a family of maps                    *)
let beal_lm_g_sc = new_definition
 `beal_lm_g_sc (Lm:beal_lm) (S:beal_shape) (c:B) =
     \i. beal_prof_shape_xscale S (beal_lm_r Lm i) (beal_lm_red Lm i c)`;;

(* every scaling map is a homomorphism of the group of the screen, for every *)
(* c                                                                         *)
let BEAL_LM_G_SC = prove
 (`!p (Lm:beal_lm) S c.
           beal_lm_local_model p Lm
           ==> !i. group_homomorphism
                 (beal_prof_shape_xgroup S (beal_lm_r Lm i) ,beal_prof_shape_xgroup S
                    (beal_lm_r Lm i)) (beal_lm_g_sc Lm S c i)`,
  ASM_SMT_TAC[beal_lm_g_sc; BEAL_PROF_SHAPE_XSCALE; BEAL_LM_RED]);;

(* the typing facts of a local model that the public probe laws ask for at   *)
(* the family of groups of a screen                                          *)
let BEAL_LM_G_TYPING = prove
 (`!p (Lm:beal_lm) S.
        beal_lm_local_model p Lm
        ==> beal_pc_series (beal_lm_series Lm) /\
            beal_pc_groups (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) /\
            (!c i. group_homomorphism
                     (beal_prof_shape_xgroup S (beal_lm_r Lm i),
                      beal_prof_shape_xgroup S (beal_lm_r Lm i))
                     (beal_lm_g_sc Lm S c i)) /\
            (!si a b s. beal_pc_probe (beal_lm_series Lm) si
                          (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                          (beal_lm_g_q Lm si S a b s)) /\
            (!si a. beal_pc_probe (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (beal_pc_probe_tap (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a)) /\
            (!si. beal_prof_spectrum (beal_lm_mu_shape Lm si S (&1)))`,
  ASM_SMT_TAC[beal_lm_screen; BEAL_LM_SERIES; BEAL_LM_QUERY_GROUPS; BEAL_LM_G_SC; BEAL_LM_G_Q;
    BEAL_LM_SCREEN_TAP; BEAL_LM_G_SPECTRUM_MU_SHAPE]);;

(* the scaling by the one of the arena is the identity on the carrier *)
let BEAL_LM_G_BASIC_SC_ONE = prove
 (`!p (Lm:beal_lm) S i x.
        beal_lm_local_model p Lm /\
        x IN group_carrier (beal_prof_shape_xgroup S (beal_lm_r Lm i))
        ==> beal_lm_g_sc Lm S (ring_1 (beal_cone_pm_ring (beal_lm_pm Lm))) i x =
            x`,
  ASM_SMT_TAC[BEAL_PROF_SHAPE_XGROUP; beal_lm_g_sc; beal_prof_shape_xscale; BEAL_LM_RED_ONE;
    BEAL_PROF_SHAPE_CODE_VEC; BEAL_PROF_SHAPE_SCALE_ONE_APPLY]);;

(* the scalings compose as the scalars multiply, at the indices where both   *)
(* scalars are in the stage ring                                             *)
let BEAL_LM_G_BASIC_SC_MUL = prove
 (`!p (Lm:beal_lm) S c d i x.
        beal_lm_local_model p Lm /\
        c IN beal_lm_s Lm i /\ d IN beal_lm_s Lm i /\
        x IN group_carrier (beal_prof_shape_xgroup S (beal_lm_r Lm i))
        ==> beal_lm_g_sc Lm S c i (beal_lm_g_sc Lm S d i x) =
            beal_lm_g_sc Lm S
              (ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) c d) i x`,
  REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP; beal_lm_g_sc] THEN ASM_SMT_TAC[BEAL_LM_RED_MUL; BEAL_LM_RED;
    BEAL_PROF_SHAPE_XSCALE; BEAL_PROF_SHAPE_CODE_VEC; beal_prof_shape_xscale;
    BEAL_PROF_SHAPE_SCALE_MUL_APPLY]);;

let BEAL_LM_G_PULL_ONE = prove
 (`!p (Lm:beal_lm) si S P a.
           beal_lm_local_model p Lm /\
           beal_lm_screen Lm si S P
           ==> (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up a)
                  (beal_lm_g_sc Lm S (ring_1 (beal_cone_pm_ring (beal_lm_pm Lm))))) =
                 (beal_pc_probe_sup P
                    (beal_pc_probe_tap (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)))`,
  REWRITE_TAC[beal_lm_screen] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_QUERY_GROUPS) THEN
  MATCH_MP_TAC BEAL_LM_G_PROBE_EXT THEN
  MAP_EVERY EXISTS_TAC
   [`beal_lm_series (Lm:beal_lm)`; `si:beal_sector`;
    `\i. beal_prof_shape_xgroup S (beal_lm_r (Lm:beal_lm) i)`] THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_PULL; BEAL_PC_PROBE_SUP; BEAL_PC_PROBE_TAP;
               BEAL_LM_G_SC; BEAL_PC_WORLD_HAS_PULL; BEAL_PC_WORLD_HAS_SUP] THEN
  ASM_SMT_TAC[beal_pc_val; FUN_EQ_THM; BEAL_LM_G_BASIC_SC_ONE]);;

let BEAL_LM_G_PULL_SC_MUL = prove
 (`!p (Lm:beal_lm) si S P a c d k t.
           beal_lm_local_model p Lm /\
           beal_lm_g_score Lm c k /\
           beal_lm_g_score Lm d t /\
           beal_lm_screen Lm si S P
           ==> (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (beal_pc_probe_pull (beal_lm_series Lm) si
                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                     (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up a)
                     (beal_lm_g_sc Lm S c)) (beal_cone_up a) (beal_lm_g_sc Lm S d)) =
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up a)
                    (beal_lm_g_sc Lm S (ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) c d)))`,
  REWRITE_TAC[beal_lm_screen; beal_lm_g_score] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_QUERY_GROUPS) THEN
  MATCH_MP_TAC BEAL_LM_G_PULL_COMP THEN
  ASM_REWRITE_TAC[BEAL_LM_SERIES_CLAUSES] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_LM_G_SC th]) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `c:B`] BEAL_LM_EVENTUALLY_MEM_S) THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `d:B`] BEAL_LM_EVENTUALLY_MEM_S) THEN
  ASM_REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_LM_G_BASIC_SC_MUL]);;

(* from the public law BEAL_PC_PROBE_PULL_RAISE                              *)
let BEAL_LM_G_PULL_SC_RAISE = prove
 (`!p (Lm:beal_lm) si S P a h c.
           beal_lm_local_model p Lm /\
           a <= h /\
           beal_lm_screen Lm si S P
           ==> (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up h)
                  (beal_lm_g_sc Lm S c)) =
                 (beal_pc_probe_sup
                    (beal_pc_probe_pull (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up a)
                       (beal_lm_g_sc Lm S c))
                    (beal_pc_probe_tap (beal_lm_series Lm) si
                       (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up h)))`,
  ASM_SMT_TAC[beal_lm_screen; BEAL_PC_PROBE_PULL_RAISE; BEAL_LM_G_UP_LE; BEAL_LM_SERIES;
    BEAL_LM_QUERY_GROUPS; BEAL_LM_G_SC]);;

let BEAL_LM_G_PULL_SC_SUP_TAP = prove
 (`!p (Lm:beal_lm) si S P a h c.
           beal_lm_local_model p Lm /\
           a <= h /\
           beal_lm_screen Lm si S P
           ==> (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (beal_pc_probe_sup P
                     (beal_pc_probe_tap (beal_lm_series Lm) si
                        (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)))
                  (beal_cone_up h) (beal_lm_g_sc Lm S c)) =
                 (beal_pc_probe_pull (beal_lm_series Lm) si
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                    (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P (beal_cone_up h)
                    (beal_lm_g_sc Lm S c))`,
  REWRITE_TAC[beal_lm_screen] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `S:beal_shape` o
    MATCH_MP BEAL_LM_QUERY_GROUPS) THEN
  FIRST_ASSUM(ASSUME_TAC o SPECL [`S:beal_shape`; `c:B`] o
    MATCH_MP BEAL_LM_G_SC) THEN
  ASM_SIMP_TAC[BEAL_PC_PROBE_PULL_SUP; BEAL_PC_PROBE_TAP; BEAL_PC_PROBE_SUP_EQ_LEFT] THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_LE_TRANS; BEAL_PC_PROBE_PULL_MONO; BEAL_PC_PROBE_TAP_MONO;
    BEAL_CONE_TEMP_UP; BEAL_PC_PROBE_PULL_TAP; BEAL_PC_PROBE_TAP_LE_PULL; BEAL_PC_PROBE_TAP]);;

let BEAL_LM_G_PULL_Q = prove
 (`!p (Lm:beal_lm) si S a b s c k.
           beal_lm_local_model p Lm /\
           beal_lm_g_score Lm c k /\
           &0 <= s
           ==> (beal_pc_probe_pull (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_lm_g_q Lm si S a b s)
                  (beal_cone_up a) (beal_lm_g_sc Lm S c)) = (beal_lm_g_q Lm si S a b (s + k))`,
  ASM_SMT_TAC[beal_lm_g_score; beal_lm_g_q; beal_lm_g_sc; BEAL_LM_BOSE_IMPL_QUERY_LAWS;
    BEAL_LM_QUERY_LAWS_PULL_QUERY_SCALE]);;

type_invention_error := false;;
