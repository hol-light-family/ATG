(* ========================================================================= *)
(* The listening lemmas: a profile is heard on a scaled input by listening   *)
(* through a different profile on the input, and conversely; with the lemmas *)
(* on the pieces of a sector. No definition.                                 *)
(*                                                                           *)
(*   BEAL_SENS_HAS_PIECE_IFF     a view is the window of beal_cut_j c at     *)
(*                               the values typed there                      *)
(*   BEAL_SENS_HAS_AUTO_APART    a view holds at the floor at the values     *)
(*                               typed on a sector apart from beal_cut_j c   *)
(*   BEAL_SENS_HAS_FULL_IFF      a window holds iff the views at the parts   *)
(*                               of a partition of its sector hold           *)
(*   BEAL_SENS_HAS_MUL_IFF       assuming the floor, listening on the input  *)
(*                               is equivalent to hearing on the output      *)
(*   BEAL_SENS_HAS_MUL_AUTO      automatic listening when no positive depths *)
(*                               are requested                               *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The scaled model is Z:beal_sm with beal_sm_scaled_model k v kappa Z; a  *)
(*   world of its series is W:(B,beal_sm_iota)beal_pc_world with             *)
(*   beal_pc_world (beal_sm_series Z) W where a statement needs it; a value  *)
(*   is x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx with            *)
(*   beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) x where needed.          *)
(* - The views and the windows at the identity shape are beal_sm_view Z c    *)
(*   Beal_shape_id a f and beal_sm_win Z si Beal_shape_id a f, probes on the *)
(*   family \z. ring_additive_group (beal_sm_r Z z) (BEAL_SM_VIEW_ID,        *)
(*   BEAL_SM_WIN_ID).                                                        *)
(* - The supply is beal_pc_world_has W P x; typing and the floor are         *)
(*   beal_pc_world_typed, beal_pc_world_at of the series; the shift up by a  *)
(*   is beal_cone_up a; the world shifted down by it is beal_pc_world_shift  *)
(*   W (--(beal_cone_up a)).                                                 *)
(* - A partition of the sector si is p:beal_sector->bool with                *)
(*   beal_cone_sector_partition si p (it contains FINITE p), not empty: ~(p  *)
(*   = {}); the cut of si and a part sj is beal_cut_mk si sj for sj IN p     *)
(*   (BEAL_CUT_MK gives its components from sj <= si); the quantifier over   *)
(*   the parts is !sj. sj IN p ==> ..                                        *)
(* - A family of scalars is u:beal_sm_iota->idx with !z. u z IN ring_carrier *)
(*   (beal_sm_r Z z) (as in BEAL_SM_VIEW_PULL_SCALE); that it has the depths *)
(*   d is beal_sm_val Z u d; the scaled value is \z w. ring_mul (beal_sm_r Z *)
(*   z) (u z) (x z w); the profile to listen through is beal_sens_listen a d *)
(*   f; a radial profile is beal_prof_radial a f.                            *)
(* - The window laws are the hypothesis beal_sm_window_laws k v kappa Z of   *)
(*   BEAL_SENS_HAS_FULL_IFF, BEAL_SENS_HAS_MUL_IFF and                       *)
(*   BEAL_SENS_HAS_MUL_AUTO.                                                 *)
(* Side hypotheses.                                                          *)
(* - BEAL_SENS_HAS_PIECE_IFF, BEAL_SENS_HAS_FULL_IFF: equivalences between   *)
(*   two normalized sides (in BEAL_SENS_HAS_FULL_IFF because p is not        *)
(*   empty): no world, no typing of x.                                       *)
(* - BEAL_SENS_HAS_AUTO_APART, BEAL_SENS_HAS_MUL_AUTO: the conclusion is     *)
(*   normalized and the hypotheses on the typing and the floor are not: the  *)
(*   world and the typing of x are explicit.                                 *)
(* - BEAL_SENS_HAS_MUL_IFF: both sides imply the world                       *)
(*   (BEAL_PC_WORLD_SHIFT), but the left side types only the product u * x:  *)
(*   the typing of x is explicit.                                            *)
(* The proofs. BEAL_SENS_HAS_FULL_IFF: the finite sup of the views of the    *)
(* parts is beal_pc_probe_fsup p (..), and BEAL_PC_PROBE_LE_PARTITION        *)
(* compares it with the window part by part (BEAL_SM_WINDOW_LAWS_WIN_RES,    *)
(* BEAL_SM_VIEW_RES, BEAL_PC_PROBE_RES_MONO). BEAL_SENS_HAS_MUL_IFF: the     *)
(* right side is rewritten by BEAL_PC_WORLD_HAS_SHIFT_NEG,                   *)
(* BEAL_SM_VIEW_SHIFT, BEAL_SM_VIEW_RAISE, BEAL_SM_VIEW_PULL_SCALE,          *)
(* BEAL_PC_WORLD_HAS_SUP, BEAL_PC_WORLD_HAS_PULL into the left side and two  *)
(* taps; the taps hold because the left side implies that W is a world       *)
(* (BEAL_PC_PROBE_NORMAL): the statement has no hypothesis on W.             *)
(* Inputs: Beal/beal_sensor_raise.ml (BEAL_PC_WORLD_HAS_SHIFT_NEG; through   *)
(* it the public laws of the probe calculus),                                *)
(* Beal/beal_sensor_noise_profile.ml (beal_sens_listen,                      *)
(* BEAL_SENS_RADIAL_LISTEN), Beal/beal_profile_laws.ml (BEAL_SM_VIEW_RES,    *)
(* _VIEW_LE_WIN, _VIEW_SHIFT, _VIEW_RAISE, _VIEW_PULL_SCALE, _VIEW_CONGR,    *)
(* _VIEW_CONST; through it BEAL_SM_WINDOW_LAWS_WIN_RES of                    *)
(* Beal/beal_profile_rules.ml).                                              *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_raise.ml";;
needs "Beal/beal_sensor_noise_profile.ml";;
needs "Beal/beal_profile_laws.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Sectors.                                                                  *)
(* ------------------------------------------------------------------------- *)

let BEAL_SENS_HAS_PIECE_IFF = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c a f x.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_j c) x
        ==> (beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a f) x <=>
             beal_pc_world_has W
               (beal_sm_win Z (beal_cut_j c) Beal_shape_id a f) x)`,
  ASM_SMT_TAC[BEAL_SM_VIEW_RES; BEAL_PC_WORLD_HAS_RES; BEAL_CUT_LE;
    BEAL_SM_SERIES; BEAL_SM_VIEW]);;

let BEAL_SENS_HAS_AUTO_APART = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c si a f x.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) x /\
        beal_pc_world_typed (beal_sm_series Z) W si x /\
        beal_pc_world_at (beal_sm_series Z) W (beal_cone_up a) x /\
        beal_cone_sector_le si (beal_cut_i c) /\
        beal_cone_sector_apart (beal_cut_j c) si
        ==> beal_pc_world_has W (beal_sm_view Z c Beal_shape_id a f) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_cut_i c`; `si:beal_sector`;
    `\z:beal_sm_iota. beal_prof_shape_xgroup Beal_shape_id
                        (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_view (Z:beal_sm) c Beal_shape_id a f`; `x:beal_sm_value`]
   BEAL_PC_WORLD_HAS_RES) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES; BEAL_SM_VIEW] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC I [GSYM th]) THEN
  ASM_SIMP_TAC[beal_sm_view; BEAL_PC_PROBE_RES_FOCUS_APART; BEAL_CUT_LE;
    BEAL_SM_SERIES; BEAL_SM_WIN] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP; BEAL_SM_SERIES; BEAL_SM_SHAPE_GROUPS;
    BEAL_PROF_SHAPE_ID_X; RING_ADDITIVE_GROUP]);;

let BEAL_SENS_HAS_FULL_IFF = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si p a f x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_cone_sector_partition si p /\ ~(p = {}) /\
        beal_prof_radial a f
        ==> (beal_pc_world_has W (beal_sm_win Z si Beal_shape_id a f) x <=>
             !sj. sj IN p
                  ==> beal_pc_world_has W
                        (beal_sm_view Z (beal_cut_mk si sj) Beal_shape_id a f)
                        x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [beal_cone_sector_partition]) THEN
  REWRITE_TAC[beal_pc_world_has] THEN EQ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_VIEW_LE_WIN; BEAL_CUT_MK; beal_pc_probe_le];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `si:beal_sector`;
    `\z:beal_sm_iota. beal_prof_shape_xgroup Beal_shape_id
                        (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_win (Z:beal_sm) si Beal_shape_id a f`;
    `beal_pc_probe_fsup p
       (\sj. beal_sm_view (Z:beal_sm) (beal_cut_mk si sj) Beal_shape_id a f)`;
    `p:beal_sector->bool`] BEAL_PC_PROBE_LE_PARTITION) THEN
  ASM_SMT_TAC[BEAL_SM_WIN; BEAL_SM_WINDOW_LAWS_WIN_RES; BEAL_SM_VIEW_RES;
    BEAL_CUT_MK; BEAL_PC_PROBE_RES_MONO; beal_pc_probe_le;
      beal_pc_probe_fsup; BEAL_PC_PROBE_FSUP; BEAL_SM_VIEW; BEAL_SM_SERIES]);;

(* ------------------------------------------------------------------------- *)
(* Listening (with the window laws).                                         *)
(* ------------------------------------------------------------------------- *)

(* Assuming the floor, listening on the input is equivalent to hearing on    *)
(* the output                                                                *)
let BEAL_SENS_HAS_MUL_IFF = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f a u d x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial (&0) f /\
        &0 <= a /\
        (!z. u z IN ring_carrier (beal_sm_r Z z)) /\
        beal_sm_val Z u d /\
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) x /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
        beal_pc_world_at (beal_sm_series Z) W (beal_cone_up a) x
        ==> (beal_pc_world_has W (beal_sm_view Z c Beal_shape_id (&0) f)
               (\z w. ring_mul (beal_sm_r Z z) (u z) (x z w)) <=>
             beal_pc_world_has (beal_pc_world_shift W (--(beal_cone_up a)))
               (beal_sm_view Z c Beal_shape_id (&0) (beal_sens_listen a d f))
               x)`,
  let xg = `\z:beal_sm_iota. beal_prof_shape_xgroup Beal_shape_id
                                (beal_sm_r (Z:beal_sm) z)` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `Beal_shape_id` o
    MATCH_MP BEAL_SM_SHAPE_GROUPS) THEN
  SUBGOAL_THEN
   `beal_prof_radial (&0) (beal_sens_listen a d f) /\
    beal_prof_radial (&0) (\r. max (&0) (f r - d / r))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SENS_RADIAL_LISTEN; BEAL_PROF_RADIAL_TILT;
      BEAL_SM_VAL_NONNEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_cut_i c`;
    xg;
    `beal_sm_view (Z:beal_sm) c Beal_shape_id (&0) (beal_sens_listen a d f)`;
    `beal_cone_up a`; `x:beal_sm_value`] BEAL_PC_WORLD_HAS_SHIFT_NEG) THEN
  ASM_SIMP_TAC[BEAL_SM_VIEW] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_SM_VIEW_SHIFT; REAL_ADD_LID] THEN
  SUBGOAL_THEN
   `(\r. beal_sens_listen a d f r + a) =
    (\r. max a (max (&0) (f r - d / r)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; beal_sens_listen] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `Beal_shape_id`; `&0`; `a:real`; `\r. max (&0) (f r - d / r)`]
   BEAL_SM_VIEW_RAISE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `Beal_shape_id`; `&0`; `f:real->real`; `u:beal_sm_iota->idx`; `d:real`]
   BEAL_SM_VIEW_PULL_SCALE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BEAL_PC_WORLD_HAS_SUP] THEN
  BEAL_PC_SIMP_TAC[BEAL_PROF_SHAPE_XSCALE; BEAL_SM_VIEW;
    BEAL_PROF_SHAPE_ID_XOPS; RING_POW_1] THEN
  MATCH_MP_TAC(TAUT
   `(p ==> q /\ r) ==> (p <=> (q /\ p) /\ r)`) THEN
  GEN_REWRITE_TAC LAND_CONV [beal_pc_world_has] THEN DISCH_TAC THEN
  MAP_EVERY (fun h -> MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`; `beal_cut_i c`; xg; h;
    `x:beal_sm_value`]
   BEAL_PC_WORLD_HAS_TAP)) [`beal_cone_up a`; `beal_cone_up (&0)`] THEN
  ASM_SIMP_TAC[BEAL_PROF_SHAPE_ID_X; RING_ADDITIVE_GROUP] THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_AT_COOL; BEAL_CONE_TEMP_UP;
    BEAL_PC_PROBE_NORMAL; BEAL_SM_VIEW]);;

(* Automatic listening when no positive depths are requested *)
let BEAL_SENS_HAS_MUL_AUTO = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W c f a u d x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        beal_prof_radial (&0) f /\
        &0 <= a /\
        (!z. u z IN ring_carrier (beal_sm_r Z z)) /\
        beal_sm_val Z u d /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) x /\
        beal_pc_world_typed (beal_sm_series Z) W (beal_cut_i c) x /\
        beal_pc_world_at (beal_sm_series Z) W (beal_cone_up a) x /\
        (!r. &0 < r ==> beal_sens_listen a d f r = &0)
        ==> beal_pc_world_has W (beal_sm_view Z c Beal_shape_id (&0) f)
              (\z w. ring_mul (beal_sm_r Z z) (u z) (x z w))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_SENS_HAS_MUL_IFF] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `Beal_shape_id` o
    MATCH_MP BEAL_SM_SHAPE_GROUPS) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `c:beal_cut`;
    `Beal_shape_id`; `&0`; `beal_sens_listen a d f`; `\r:real. &0`]
   BEAL_SM_VIEW_CONGR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PROF_RADIAL_CONST; BEAL_SENS_RADIAL_LISTEN;
     BEAL_SM_VAL_NONNEG];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[BEAL_SM_VIEW_CONST] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_HAS_TAP; BEAL_PC_WORLD_SHIFT;
    BEAL_PROF_SHAPE_ID_X; RING_ADDITIVE_GROUP; BEAL_PC_WORLD_SHIFT_TYPED] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SHIFT_AT] THEN
  ASM_REWRITE_TAC[BEAL_CONE_UP_ZERO; VECTOR_ARITH `vec 0 - --a:real^2 = a`]);;

type_invention_error := false;;
