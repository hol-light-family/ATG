(* ========================================================================= *)
(* The weighted Bose measure of a shape, the screens of a local model (its   *)
(* probes with values in a shape), the rasters (families of screens indexed  *)
(* by sector, shape, floor and profile), the raster laws (the defining       *)
(* relations of the interpretation of radial profiles before zoom), and the  *)
(* raster of a local model, chosen to satisfy the laws if possible.          *)
(*                                                                           *)
(*   beal_lm_mu_shape Lm si S b    the weighted Bose measure, real->real (a  *)
(*                                 density; BEAL_LM_MU_SHAPE_MEAS,           *)
(*                                 BEAL_LM_MU_SHAPE_ID)                      *)
(*   :beal_lm_screen               the type of the screens                   *)
(*   beal_lm_screen Lm si S P      P is a screen (BEAL_LM_SCREEN_TAP,        *)
(*                                 BEAL_LM_SCREEN_QUERY: taps and queries    *)
(*                                 are screens)                              *)
(*   :beal_lm_raster               the type of the rasters                   *)
(*   beal_lm_is_raster Lm W        W is a raster of Lm                       *)
(*   beal_lm_raster_laws Lm W      the raster laws (projections              *)
(*                                 BEAL_LM_RASTER_LAWS_CONST, _HINGE,        *)
(*                                 _DEFECT, _TILT, _RES, _SHIFT)             *)
(*   beal_lm_raster Lm             the raster of Lm                          *)
(*                                 (BEAL_LM_RASTER_NONEMPTY, BEAL_LM_RASTER, *)
(*                                 BEAL_LM_RASTER_SCREEN,                    *)
(*                                 BEAL_LM_RASTER_CHOICE)                    *)
(* (The chosen value is the constant beal_lm_raster, the type is the type    *)
(* abbreviation of that name, and that W is a raster of Lm is                *)
(* beal_lm_is_raster.)                                                       *)
(*                                                                           *)
(* Encoding (the probe calculus as in Beal/beal_bose.ml).                    *)
(* - The local model is Lm:beal_lm; the series is beal_lm_series Lm, the     *)
(*   family of groups of a probe with values in the shape S is \i.           *)
(*   beal_prof_shape_xgroup S (beal_lm_r Lm i) (Beal/beal_bose_query.ml).    *)
(* - beal_lm_mu_shape: the sum of the measures over the coordinates of the   *)
(*   shape is the pointwise sum of the densities over {d | d <               *)
(*   beal_prof_shape_dim S}; it is a measure for every model, sector, shape  *)
(*   and b (BEAL_LM_MU_SHAPE_MEAS). Its integrals are beal_meas_integral_on  *)
(*   (beal_lm_mu_shape Lm si S b) (:real) f. BEAL_LM_MU_SHAPE_ID is an       *)
(*   EQUALITY OF FUNCTIONS (the two densities are the same function;         *)
(*   beal_meas_eq follows by BEAL_MEAS_EQ_REFL).                             *)
(* - The screens are a TYPE of probes: the type of the probes of the series  *)
(*   of a local model on B (the abbreviation :beal_lm_screen; it does not    *)
(*   depend on the sector or the shape), and that P is a screen on the       *)
(*   sector si with values in S is beal_lm_screen Lm si S P, by definition   *)
(*   beal_pc_probe (beal_lm_series Lm) si (\i. beal_prof_shape_xgroup S      *)
(*   (beal_lm_r Lm i)) P.                                                    *)
(* - The rasters are the TYPE of the families W si S a f of screens:         *)
(*   :beal_lm_raster = beal_sector->beal_shape->real->(real->real)->         *)
(*   beal_lm_screen, and that W is a raster is beal_lm_is_raster Lm W: every *)
(*   W si S a f is a screen (for EVERY function f, radial or not).           *)
(* - The raster laws are a predicate on one raster: beal_lm_raster_laws Lm   *)
(*   W, the conjunction of six laws, with one projection for each. It has NO *)
(*   typing conjunct: the typing of W is beal_lm_is_raster Lm W, a separate  *)
(*   hypothesis. In the laws: the shift up by a is beal_cone_up a; an        *)
(*   equation between probes is HOL equality (both sides are normalized      *)
(*   probes for a raster of a local model); a radial profile is              *)
(*   beal_prof_radial a f; the defect is a sequence and its equation is      *)
(*   beal_asym_eq beal_lm_u, a constant c is \i. c; the order of sectors is  *)
(*   beal_cone_sector_le sj si; the scaling of the shape on the carrier is   *)
(*   beal_prof_shape_xscale S (beal_lm_r Lm i) (beal_lm_red Lm i c); c IN    *)
(*   beal_lm_o Lm and beal_cone_pm_av (beal_lm_pm Lm) c are as in            *)
(*   BEAL_LM_QUERY_LAWS_PULL_QUERY_SCALE of Beal/beal_bose.ml.               *)
(* - beal_lm_raster: the choice is among the rasters of Lm,                  *)
(*     beal_lm_raster Lm = @W. beal_lm_is_raster Lm W /\                     *)
(*        ((?W'. beal_lm_is_raster Lm W' /\ beal_lm_raster_laws Lm W')       *)
(*         ==> beal_lm_raster_laws Lm W)                                     *)
(*   Then the raster of a local model is a raster WITHOUT any law            *)
(*   (BEAL_LM_RASTER, BEAL_LM_RASTER_SCREEN; from BEAL_LM_RASTER_NONEMPTY,   *)
(*   the raster of taps), and it satisfies the laws as soon as some raster   *)
(*   does (BEAL_LM_RASTER_CHOICE, which has the typing of the witness in its *)
(*   hypothesis). That the raster of every local model satisfies the laws is *)
(*   BEAL_LM_RASTER_LAWS of Beal/beal_profile_raster_complete.ml, which uses *)
(*   the Bose laws.                                                          *)
(* Inputs: Beal/beal_bose.ml (beal_lm_mu, BEAL_LM_MU_MEAS; through it        *)
(* Beal/beal_bose_query.ml: beal_lm_series, beal_lm_query, BEAL_LM_SERIES,   *)
(* BEAL_LM_QUERY_GROUPS, BEAL_LM_QUERY; Beal/beal_profile_shape.ml;          *)
(* Beal/beal_probe_calculus_reading_laws.ml: BEAL_PC_PROBE_TAP;              *)
(* Beal/beal_lib_meas.ml: BEAL_MEAS_SUM), Beal/beal_profile_radial.ml        *)
(* (beal_prof_radial). No statement here uses a Bose law, so there is no     *)
(* needs line for Beal/beal_bose_existence.ml.                               *)
(* Arithmetic priority: real; natural number variables are annotated.        *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_bose.ml";;
needs "Beal/beal_profile_radial.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The weighted Bose measure.                                                *)
(* ------------------------------------------------------------------------- *)

(* The weighted Bose measure: the sum over the coordinates of the shape,     *)
(* with individual frequency scalings (a density)                            *)
let beal_lm_mu_shape = new_definition
 `beal_lm_mu_shape (Lm:beal_lm) (si:beal_sector) (S:beal_shape) (b:real) =
    \r:real. sum {d | d < beal_prof_shape_dim S}
                 (\d. beal_lm_mu Lm si (b / &(beal_prof_shape_w S d)) r)`;;

(* the weighted Bose measure is a measure, for every model, sector, shape    *)
(* and b                                                                     *)
let BEAL_LM_MU_SHAPE_MEAS = prove
 (`!(Lm:beal_lm) si S b. beal_meas (beal_lm_mu_shape Lm si S b)`,
  ASM_SIMP_TAC[beal_lm_mu_shape; BEAL_MEAS_SUM; FINITE_NUMSEG_LT; ETA_AX;
    BEAL_LM_MU_MEAS]);;

(* at the shape Beal_shape_id, as an equality of functions *)
let BEAL_LM_MU_SHAPE_ID = prove
 (`!(Lm:beal_lm) si b.
        beal_lm_mu_shape Lm si Beal_shape_id b = beal_lm_mu Lm si b`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_lm_mu_shape; BEAL_PROF_SHAPE_ID; FUN_EQ_THM] THEN
  SUBGOAL_THEN `{d:num | d < 1} = {0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN ARITH_TAC;
    REWRITE_TAC[SUM_SING; REAL_DIV_1]]);;

(* ------------------------------------------------------------------------- *)
(* Screens and rasters.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The type of a screen: a probe of the series of a local model on the field *)
(* B                                                                         *)
new_type_abbrev("beal_lm_screen",
 `:(B,(B)beal_lm_iota)beal_pc_world->
   ((B)beal_lm_iota->(B,(B)beal_lm_iota)beal_pc_samples->idx)->bool`);;

(* The type of a raster *)
new_type_abbrev("beal_lm_raster",
 `:beal_sector->beal_shape->real->(real->real)->beal_lm_screen`);;

(* P is a screen: a probe of the series of the model on the sector si with   *)
(* values in the shape S                                                     *)
let beal_lm_screen = new_definition
 `beal_lm_screen (Lm:beal_lm) (si:beal_sector) (S:beal_shape)
                 (P:beal_lm_screen) <=>
    beal_pc_probe (beal_lm_series Lm) si
      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) P`;;

(* W is a raster: a family of screens *)
let beal_lm_is_raster = new_definition
 `beal_lm_is_raster (Lm:beal_lm) (W:beal_lm_raster) <=>
    !si S a f. beal_lm_screen Lm si S (W si S a f)`;;

(* a tap is a screen (from the typing law of taps) *)
let BEAL_LM_SCREEN_TAP = prove
 (`!p (Lm:beal_lm) si S a.
        beal_lm_local_model p Lm
        ==> beal_lm_screen Lm si S
              (beal_pc_probe_tap (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) a)`,
  ASM_SMT_TAC[beal_lm_screen; BEAL_PC_PROBE_TAP; BEAL_LM_SERIES;
    BEAL_LM_QUERY_GROUPS]);;

(* a query is a screen (BEAL_LM_QUERY) *)
let BEAL_LM_SCREEN_QUERY = prove
 (`!p (Lm:beal_lm) si S a c s.
        beal_lm_local_model p Lm
        ==> beal_lm_screen Lm si S (beal_lm_query Lm si S a c s)`,
  REWRITE_TAC[beal_lm_screen; BEAL_LM_QUERY]);;

(* ------------------------------------------------------------------------- *)
(* The defining relations of the interpretation of profiles, before zoom.    *)
(* ------------------------------------------------------------------------- *)

(* The raster laws (six laws): the frequency is physical (vertical); no      *)
(* rescaling yet                                                             *)
let beal_lm_raster_laws = new_definition
 `beal_lm_raster_laws (Lm:beal_lm) (W:beal_lm_raster) <=>
    (!si S a.
        W si S a (\r. a) =
        beal_pc_probe_tap (beal_lm_series Lm) si
          (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i)) (beal_cone_up a)) /\
    (!si S a b s.
        &0 < s
        ==> W si S a (\r. max a (b - s / r)) =
            beal_lm_query Lm si S (beal_cone_up a) (beal_cone_up b) s) /\
    (!si S a f g.
        beal_prof_radial a f /\
        beal_prof_radial a g
        ==> beal_asym_eq beal_lm_u
              (beal_pc_probe_defect (beal_lm_series Lm) si
                 (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                 (W si S a f) (W si S a g))
              (\i. beal_meas_integral_on (beal_lm_mu_shape Lm si S (&1))
                     (:real) (\r. max (f r - g r) (&0)))) /\
    (!si S a b f c k.
        beal_prof_radial a f /\
        a <= b /\
        c IN beal_lm_o Lm /\
        beal_cone_pm_av (beal_lm_pm Lm) c = exp(--k)
        ==> beal_pc_probe_pull (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (W si S a f) (beal_cone_up b)
              (\i. beal_prof_shape_xscale S (beal_lm_r Lm i)
                     (beal_lm_red Lm i c)) =
            W si S b (\r. max b (f r - k / r))) /\
    (!si sj S a f.
        beal_prof_radial a f /\
        beal_cone_sector_le sj si
        ==> beal_pc_probe_res (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (W si S a f) sj =
            W sj S a f) /\
    (!si S a f t.
        beal_prof_radial a f
        ==> beal_pc_probe_shift (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (W si S a f) (beal_cone_up t) =
            W si S (a + t) (\r. f r + t))`;;

let BEAL_LM_RASTER_LAWS_CONST = prove
 (`!(Lm:beal_lm) W.
        beal_lm_raster_laws Lm W
        ==> !si S a.
                W si S a (\r. a) =
                beal_pc_probe_tap (beal_lm_series Lm) si
                  (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                  (beal_cone_up a)`,
  SIMP_TAC[beal_lm_raster_laws]);;

let BEAL_LM_RASTER_LAWS_HINGE = prove
 (`!(Lm:beal_lm) W.
        beal_lm_raster_laws Lm W
        ==> !si S a b s.
                &0 < s
                ==> W si S a (\r. max a (b - s / r)) =
                    beal_lm_query Lm si S (beal_cone_up a) (beal_cone_up b) s`,
  SIMP_TAC[beal_lm_raster_laws]);;

let BEAL_LM_RASTER_LAWS_DEFECT = prove
 (`!(Lm:beal_lm) W.
        beal_lm_raster_laws Lm W
        ==> !si S a f g.
                beal_prof_radial a f /\
                beal_prof_radial a g
                ==> beal_asym_eq beal_lm_u
                      (beal_pc_probe_defect (beal_lm_series Lm) si
                         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                         (W si S a f) (W si S a g))
                      (\i. beal_meas_integral_on
                             (beal_lm_mu_shape Lm si S (&1))
                             (:real) (\r. max (f r - g r) (&0)))`,
  SIMP_TAC[beal_lm_raster_laws]);;

let BEAL_LM_RASTER_LAWS_TILT = prove
 (`!(Lm:beal_lm) W.
        beal_lm_raster_laws Lm W
        ==> !si S a b f c k.
                beal_prof_radial a f /\
                a <= b /\
                c IN beal_lm_o Lm /\
                beal_cone_pm_av (beal_lm_pm Lm) c = exp(--k)
                ==> beal_pc_probe_pull (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (W si S a f) (beal_cone_up b)
                      (\i. beal_prof_shape_xscale S (beal_lm_r Lm i)
                             (beal_lm_red Lm i c)) =
                    W si S b (\r. max b (f r - k / r))`,
  SIMP_TAC[beal_lm_raster_laws]);;

let BEAL_LM_RASTER_LAWS_RES = prove
 (`!(Lm:beal_lm) W.
        beal_lm_raster_laws Lm W
        ==> !si sj S a f.
                beal_prof_radial a f /\
                beal_cone_sector_le sj si
                ==> beal_pc_probe_res (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (W si S a f) sj =
                    W sj S a f`,
  SIMP_TAC[beal_lm_raster_laws]);;

let BEAL_LM_RASTER_LAWS_SHIFT = prove
 (`!(Lm:beal_lm) W.
        beal_lm_raster_laws Lm W
        ==> !si S a f t.
                beal_prof_radial a f
                ==> beal_pc_probe_shift (beal_lm_series Lm) si
                      (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
                      (W si S a f) (beal_cone_up t) =
                    W si S (a + t) (\r. f r + t)`,
  SIMP_TAC[beal_lm_raster_laws]);;

(* ------------------------------------------------------------------------- *)
(* The raster of a local model.                                              *)
(* ------------------------------------------------------------------------- *)

(* There is a raster: the raster of taps *)
let BEAL_LM_RASTER_NONEMPTY = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm ==> ?W. beal_lm_is_raster Lm W`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC
   `(\si S a f.
       beal_pc_probe_tap (beal_lm_series (Lm:beal_lm)) si
         (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
         (beal_cone_up a)):beal_lm_raster` THEN
  REWRITE_TAC[beal_lm_is_raster] THEN ASM_SMT_TAC[BEAL_LM_SCREEN_TAP]);;

(* The raster of a local model: radial profile probes, chosen to satisfy the *)
(* laws if possible (a choice among the rasters)                             *)
let beal_lm_raster = new_definition
 `beal_lm_raster (Lm:beal_lm) =
    @W. beal_lm_is_raster Lm W /\
        ((?W'. beal_lm_is_raster Lm W' /\ beal_lm_raster_laws Lm W')
         ==> beal_lm_raster_laws Lm W)`;;

(* the chosen raster is a raster (with no law) *)
let BEAL_LM_RASTER = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm ==> beal_lm_is_raster Lm (beal_lm_raster Lm)`,
  ASM_SMT_TAC[BEAL_LM_RASTER_NONEMPTY; beal_lm_raster]);;

(* the form in which the typing is used: every member is a probe *)
let BEAL_LM_RASTER_SCREEN = prove
 (`!p (Lm:beal_lm) si S a f.
        beal_lm_local_model p Lm
        ==> beal_pc_probe (beal_lm_series Lm) si
              (\i. beal_prof_shape_xgroup S (beal_lm_r Lm i))
              (beal_lm_raster Lm si S a f)`,
  ASM_SMT_TAC[BEAL_LM_RASTER; beal_lm_is_raster; beal_lm_screen]);;

(* a value of a screen is a value of the world, in the carriers, typed at    *)
(* the sector                                                                *)
let BEAL_LM_SCREEN_NORMAL = prove
 (`!(Lm:beal_lm) si S P W x.
        beal_lm_screen Lm si S P /\ beal_pc_world_has W P x
        ==> beal_pc_world (beal_lm_series Lm) W /\
            beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x /\
            beal_pc_world_typed (beal_lm_series Lm) W si x`,
  REWRITE_TAC[beal_lm_screen] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PC_PROBE_NORMAL_HAS) THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP]);;

(* a value of a member of the raster is a value of the world, in the         *)
(* carriers, typed at the sector                                             *)
let BEAL_LM_RASTER_NORMAL = prove
 (`!p (Lm:beal_lm) W si S a f x.
        beal_lm_local_model p Lm /\
        beal_pc_world_has W (beal_lm_raster Lm si S a f) x
        ==> beal_pc_world (beal_lm_series Lm) W /\
            beal_pc_val (\i. beal_prof_shape_x S (beal_lm_r Lm i)) x /\
            beal_pc_world_typed (beal_lm_series Lm) W si x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (ASSUME_TAC o SPEC_ALL o MATCH_MP BEAL_LM_RASTER_SCREEN) MP_TAC) THEN
  FIRST_ASSUM(fun th ->
    DISCH_THEN(MP_TAC o MATCH_MP BEAL_PC_PROBE_NORMAL_HAS o CONJ th)) THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_XGROUP]);;

let BEAL_LM_RASTER_CHOICE = prove
 (`!(Lm:beal_lm).
        (?W. beal_lm_is_raster Lm W /\ beal_lm_raster_laws Lm W)
        ==> beal_lm_raster_laws Lm (beal_lm_raster Lm)`,
  ASM_SMT_TAC[beal_lm_raster]);;

type_invention_error := false;;
