(* ========================================================================= *)
(* Relating the page readings of a run to hearing the combined signal        *)
(* through the cap: the signals of the pages as world values, the reading of *)
(* the shifted bare pages, and the two bounds (separate slot readings        *)
(* suffice to hear through the cap; the cap suffices for the lower slot      *)
(* readings).                                                                *)
(*                                                                           *)
(* The constants (arguments as in Beal/beal_sensor_readings.ml: of the list  *)
(* k v kappa A J D N P S tt Z R those that the definition needs, then the    *)
(* others) and the theorems (prefix BEAL_WP_MUX_RUN_).                       *)
(*   _HAS_VAL                a heard value is typed                          *)
(*   _VAL_ADD_SUB            (x + y) - x = y for typed values                *)
(*   _HAS_ADD_LEFT, _HAS_ADD_RIGHT, _HAS_OF_SUM                              *)
(*                           hearing a sum: isolating a term by subtraction  *)
(*   beal_wp_mux_run_s_in J P Z R x i j                                      *)
(*   beal_wp_mux_run_s_out J P S tt Z R x i j                                *)
(*   beal_wp_mux_run_s_mix J N P S tt Z R x i                                *)
(*                           the signals of the pages as world values        *)
(*   _S_IN, _S_OUT, _S_MIX   the three are values in the stage rings         *)
(*   _S_MIX_EQ               beal_wp_mux_run_s_mix is the sum of             *)
(*                           beal_wp_mux_run_s_out over the slots j < N      *)
(*   _SEES_PAGE_BASE         the reading of the shifted bare pages           *)
(*   _SEES_PAGE_BASE_FACTS   a world that sees the page base is a world of   *)
(*                           the series, x is a tuple of sheets and every    *)
(*                           sheet is assigned                               *)
(*   _TYPED_S_IN, _AT_S_IN   beal_wp_mux_run_s_in is typed, and is at the    *)
(*                           level of its slot                               *)
(*   beal_wp_mux_run_channel k v kappa N P S tt lower i j : real->real       *)
(*                           the part of the cap of the core piece dedicated *)
(*                           to a slot                                       *)
(*   _CHANNEL_UPPER          the upper channel is the cap                    *)
(*   _CHANNEL_IFF            hearing beal_wp_mux_run_s_out through the       *)
(*                           channel is hearing beal_wp_mux_run_s_in through *)
(*                           the depth in the shifted world                  *)
(*   _SEES_PAGES             seeing the pages is seeing the page base and    *)
(*                           hearing beal_wp_mux_run_s_out of every slot     *)
(*                           through its channel                             *)
(*   _SIGNAL_UPPER           separate slot readings suffice to hear through  *)
(*                           the cap                                         *)
(*   _SIGNAL_LOWER           the cap suffices for the lower slot readings    *)
(* Lemmas: BEAL_SENS_SIGNALS_SEES_PAGE_READ, _SEES_PAGES_UNFOLD (what a      *)
(* world of the series sees of the collection on a page and of the pages of  *)
(* a tuple of sheets), BEAL_SENS_SIGNALS_FOCUS_CORE (the focus of the core   *)
(* piece is the cut of the window).                                          *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_bracket.ml, Beal/beal_sensor_readings.ml,      *)
(* Beal/beal_sensor_listening.ml).                                           *)
(* - A run R is given by the ONE hypothesis                                  *)
(*   beal_wp_mux_run k v kappa A J D N P S tt Z R; the finiteness conditions *)
(*   are FINITE (beal_cone_env_carrier A), its nonemptiness, FINITE J,       *)
(*   FINITE D; the indices are i IN D, j < N, a IN beal_wp_mux_piece P i,    *)
(*   s IN J.                                                                 *)
(* - A world of the series is W:(B,beal_sm_iota)beal_pc_world; a value in    *)
(*   the stage rings is x:beal_sm_iota->(B,beal_sm_iota)beal_pc_samples->idx *)
(*   with beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) x; the group        *)
(*   operations on these values are those of the family of additive groups   *)
(*   \z. ring_additive_group (beal_sm_r Z z): x + y is beal_pc_val_add of    *)
(*   it, a finite sum is beal_pc_val_sum of it over a finite set (d:C->bool  *)
(*   in BEAL_WP_MUX_RUN_HAS_OF_SUM, the slots j < N in _S_MIX_EQ). A probe   *)
(*   is p with beal_pc_probe (beal_sm_series Z) si                           *)
(*   (\z. ring_additive_group (beal_sm_r Z z)) p: the family of the windows  *)
(*   at Beal_shape_id (BEAL_SM_VIEW_ID).                                     *)
(* - A tuple of sheets is x with                                             *)
(*   beal_pc_val (\z. ixpi J (\s. beal_cone_env_carrier A)) x (codes of      *)
(*   functions on J: the carrier of beal_wp_mux_run_page_env A J z,          *)
(*   BEAL_WP_MUX_RUN_PAGE_ENV_CARRIER); its entry at s is ixapp J (x z w) s  *)
(*   and its component at s is \z w. ixapp J (x z w) s (the form of          *)
(*   BEAL_PC_WORLD_SEES_PI).                                                 *)
(* - beal_wp_mux_run_s_in, beal_wp_mux_run_s_out, beal_wp_mux_run_s_mix      *)
(*   have no argument for a world (a value does not depend on a world), and  *)
(*   beal_wp_mux_run_channel has none for the run.                           *)
(* - The relations of a world to a value are beal_pc_world_has (through a    *)
(*   probe), beal_pc_world_sees (of a reading), beal_pc_world_typed and      *)
(*   beal_pc_world_at (both for beal_sm_series Z); the shifted world is      *)
(*   beal_pc_world_shift W (--(beal_cone_up a)); the view of the cut c with  *)
(*   the profile f is beal_sm_view Z c Beal_shape_id (&0) f.                 *)
(* The laws.                                                                 *)
(* - The profile laws: the statements have the typing only. In the proofs    *)
(*   the window laws of the scaled model of the run are                      *)
(*   MATCH_MP BEAL_PROFILES_LAWS (its typing) of                             *)
(*   Beal/beal_profile_existence.ml (the needs closure of that file does not *)
(*   contain this file); BEAL_WP_MUX_RUN_CHANNEL_IFF, _SIGNAL_UPPER and      *)
(*   _SIGNAL_LOWER cite it, and _SEES_PAGES rests on _CHANNEL_IFF.           *)
(* Side hypotheses.                                                          *)
(* - BEAL_WP_MUX_RUN_HAS_ADD_LEFT, _HAS_ADD_RIGHT: the typing of the summand *)
(*   that is not known to be heard is a hypothesis (the left side types only *)
(*   the sum; an untyped y with x + y in the carriers would make the left    *)
(*   side true and the normalized right side false).                         *)
(*   BEAL_WP_MUX_RUN_HAS_OF_SUM: the typing of f j (the conclusion is        *)
(*   normalized); the summands f i, i <> j, are typed by their hypotheses.   *)
(* - BEAL_WP_MUX_RUN_SEES_PAGE_BASE: the world and the typing of x in        *)
(*   ixpi J are hypotheses (for J = {} the right side is void; for any J it  *)
(*   types the components only, as in BEAL_PC_WORLD_SEES_PI).                *)
(* - BEAL_WP_MUX_RUN_SEES_PAGES: both sides are normalized readings on the   *)
(*   family of the pages (the right side through                             *)
(*   beal_wp_mux_run_page_base): no world, no typing.                        *)
(* - BEAL_WP_MUX_RUN_TYPED_S_IN, _AT_S_IN, _CHANNEL_IFF, _SIGNAL_UPPER,      *)
(*   _SIGNAL_LOWER: the hypothesis beal_pc_world_sees W .. x gives the world *)
(*   and the typing of x.                                                    *)
(* Proofs of the four statements that rest on the profile laws.              *)
(* BEAL_WP_MUX_RUN_CHANNEL_IFF: BEAL_SENS_HAS_MUL_IFF at                     *)
(* u = beal_wp_mux_run_sig_coeff P S tt Z R i j, d = the slope of the port   *)
(* (BEAL_WP_MUX_RUN_VAL_SIG_COEFF), a = its level (BEAL_WP_MUX_RUN_AT_SLOT), *)
(* with BEAL_SENS_PORT_RADIAL_CHANNEL; the depth is the listen of the        *)
(* channel by definition (beal_sens_port_depth).                             *)
(* BEAL_WP_MUX_RUN_SEES_PAGES: BEAL_PC_WORLD_SEES_PI, _SEES_RAISE,           *)
(* _SEES_SUP, _SEES_FINSET_SUP, _SEES_READ, _SEES_BOT (in the lemmas         *)
(* BEAL_SENS_SIGNALS_SEES_PAGE_READ, _SEES_PAGES_UNFOLD) and                 *)
(* BEAL_WP_MUX_RUN_CHANNEL_IFF. BEAL_WP_MUX_RUN_SIGNAL_UPPER:                *)
(* BEAL_WP_MUX_RUN_S_MIX_EQ, BEAL_PC_WORLD_HAS_SUM; the core piece by        *)
(* BEAL_WP_MUX_RUN_SEES_PAGES and _CHANNEL_UPPER, the other pieces by        *)
(* BEAL_SENS_HAS_MUL_AUTO with BEAL_WP_MUX_SCHED_OK_EXTERIOR                 *)
(* (BEAL_SENS_LISTEN_EQ_ZERO). BEAL_WP_MUX_RUN_SIGNAL_LOWER:                 *)
(* BEAL_WP_MUX_RUN_SEES_PAGES, _HAS_OF_SUM at j after BEAL_SM_VIEW_MONO      *)
(* (BEAL_SENS_PORT_CHANNEL_LE), the other slots by BEAL_SENS_HAS_MUL_AUTO    *)
(* with BEAL_SENS_PORT_VALID_LISTEN_OTHER.                                   *)
(* Inputs: Beal/beal_sensor_phase.ml (through it the readings of a run),     *)
(* Beal/beal_sensor_listening.ml (BEAL_SENS_HAS_MUL_IFF,                     *)
(* BEAL_SENS_HAS_MUL_AUTO), Beal/beal_profile_existence.ml (the profile      *)
(* laws).                                                                    *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_phase.ml";;
needs "Beal/beal_sensor_listening.ml";;
needs "Beal/beal_profile_existence.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Hearing a sum: isolating a term by subtraction.                           *)
(* ------------------------------------------------------------------------- *)

(* A heard value is typed (the normalization of probes, at the family of     *)
(* the stage rings)                                                          *)
let BEAL_WP_MUX_RUN_HAS_VAL = prove
 (`!(Z:beal_sm) W si p x.
        beal_pc_probe (beal_sm_series Z) si
                      (\z. ring_additive_group (beal_sm_r Z z)) p /\
        beal_pc_world_has W p x
        ==> beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_pc_world_has] THEN
  DISCH_THEN(MP_TAC o MATCH_MP BEAL_PC_PROBE_NORMAL) THEN
  SIMP_TAC[RING_ADDITIVE_GROUP]);;

(* (x + y) - x = y and (x + y) - y = x for typed values *)
let BEAL_WP_MUX_RUN_VAL_ADD_SUB = prove
 (`!(Z:beal_sm) (x:beal_sm_value) y.
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) x /\
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) y
        ==> beal_pc_val_sub (\z. ring_additive_group (beal_sm_r Z z))
              (beal_pc_val_add (\z. ring_additive_group (beal_sm_r Z z)) x y)
              x = y /\
            beal_pc_val_sub (\z. ring_additive_group (beal_sm_r Z z))
              (beal_pc_val_add (\z. ring_additive_group (beal_sm_r Z z)) x y)
              y = x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[beal_pc_val; beal_pc_val_sub; beal_pc_val_add; FUN_EQ_THM;
              RING_ADDITIVE_GROUP] THEN
  STRIP_TAC THEN CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`z:beal_sm_iota`; `w:beal_sm_samples`] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL
    [`z:beal_sm_iota`; `w:beal_sm_samples`])) THEN
  SPEC_TAC(`(y:beal_sm_value) z w`, `b:idx`) THEN
  SPEC_TAC(`(x:beal_sm_value) z w`, `a:idx`) THEN
  SPEC_TAC(`beal_sm_r (Z:beal_sm) z`,`r:(idx)ring`) THEN
  RING_TAC);;

let BEAL_WP_MUX_RUN_HAS_ADD_LEFT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si p x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_probe (beal_sm_series Z) si
                      (\z. ring_additive_group (beal_sm_r Z z)) p /\
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) y /\
        beal_pc_world_has W p x
        ==> (beal_pc_world_has W p
               (beal_pc_val_add (\z. ring_additive_group (beal_sm_r Z z))
                                x y) <=>
             beal_pc_world_has W p y)`,
  ASM_SMT_TAC[BEAL_SM_SERIES; BEAL_WP_MUX_RUN_HAS_VAL; BEAL_WP_MUX_RUN_VAL_ADD_SUB;
    BEAL_PC_WORLD_HAS_SUB; BEAL_PC_WORLD_HAS_ADD]);;

let BEAL_WP_MUX_RUN_HAS_ADD_RIGHT = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si p x y.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_probe (beal_sm_series Z) si
                      (\z. ring_additive_group (beal_sm_r Z z)) p /\
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) x /\
        beal_pc_world_has W p y
        ==> (beal_pc_world_has W p
               (beal_pc_val_add (\z. ring_additive_group (beal_sm_r Z z))
                                x y) <=>
             beal_pc_world_has W p x)`,
  ASM_SMT_TAC[BEAL_SM_SERIES; BEAL_WP_MUX_RUN_HAS_VAL; BEAL_WP_MUX_RUN_VAL_ADD_SUB;
    BEAL_PC_WORLD_HAS_SUB; BEAL_PC_WORLD_HAS_ADD]);;

(* Isolate a term by subtraction *)
let BEAL_WP_MUX_RUN_HAS_OF_SUM = prove
 (`!(k:K ring) v kappa (Z:beal_sm) W si p (d:C->bool) j f.
        beal_sm_scaled_model k v kappa Z /\
        beal_pc_probe (beal_sm_series Z) si
                      (\z. ring_additive_group (beal_sm_r Z z)) p /\
        FINITE d /\ j IN d /\
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z)) (f j) /\
        beal_pc_world_has W p
          (beal_pc_val_sum (\z. ring_additive_group (beal_sm_r Z z)) d f) /\
        (!i. i IN d /\ ~(i = j) ==> beal_pc_world_has W p (f i))
        ==> beal_pc_world_has W p (f j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `beal_pc_val_sum (\z:beal_sm_iota. ring_additive_group
                         (beal_sm_r (Z:beal_sm) z)) (d:C->bool)
      (f:C->beal_sm_value) =
    beal_pc_val_add (\z:beal_sm_iota. ring_additive_group
                         (beal_sm_r (Z:beal_sm) z)) (f j)
      (beal_pc_val_sum (\z:beal_sm_iota. ring_additive_group
                            (beal_sm_r (Z:beal_sm) z)) (d DELETE j) f)`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[beal_pc_val_sum; beal_pc_val_add; FUN_EQ_THM] THEN
    MAP_EVERY X_GEN_TAC [`z:beal_sm_iota`; `w:beal_sm_samples`] THEN
    ASM_SIMP_TAC[GROUP_SUM_RING_ADDITIVE_GROUP; RING_ADDITIVE_GROUP] THEN
    SUBGOAL_THEN `(d:C->bool) = j INSERT (d DELETE j)`
     (fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [th]) THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[RING_SUM_CLAUSES; FINITE_DELETE; beal_pc_val];
    ASM_SMT_TAC[BEAL_WP_MUX_RUN_HAS_ADD_RIGHT; BEAL_PC_WORLD_HAS_SUM;
      FINITE_DELETE; BEAL_PC_PROBE_NORMAL; beal_pc_world_has]]);;

(* ------------------------------------------------------------------------- *)
(* The signals of the pages as world values.                                 *)
(* ------------------------------------------------------------------------- *)

let beal_wp_mux_run_s_in = new_definition
 `beal_wp_mux_run_s_in (J:idx->bool) (P:beal_wp_mux) (Z:beal_sm)
                       (R:beal_wp_mux_run)
                       (x:beal_sm_value)
                       (i:idx) (j:num) =
    \(z:beal_sm_iota) (w:beal_sm_samples).
       beal_wp_mux_run_sig P Z R i z
         (ixapp J (x z w) (beal_wp_mux_page P i j))`;;

let beal_wp_mux_run_s_out = new_definition
 `beal_wp_mux_run_s_out (J:idx->bool) (P:beal_wp_mux) (S:beal_wp_mux_sched)
                        (tt:real) (Z:beal_sm) (R:beal_wp_mux_run)
                        (x:beal_sm_value)
                        (i:idx) (j:num) =
    \(z:beal_sm_iota) (w:beal_sm_samples).
       ring_mul (beal_sm_r Z z)
         (beal_wp_mux_run_sig_coeff P S tt Z R i j z)
         (beal_wp_mux_run_s_in J P Z R x i j z w)`;;

let beal_wp_mux_run_s_mix = new_definition
 `beal_wp_mux_run_s_mix (J:idx->bool) (N:num) (P:beal_wp_mux)
                        (S:beal_wp_mux_sched) (tt:real) (Z:beal_sm)
                        (R:beal_wp_mux_run)
                        (x:beal_sm_value)
                        (i:idx) =
    \(z:beal_sm_iota) (w:beal_sm_samples).
       beal_wp_mux_run_sig_mix J N P S tt Z R i z (x z w)`;;

(* The three values are values in the stage rings *)
let BEAL_WP_MUX_RUN_S_IN = prove
 (`!(k:K ring) v kappa A J D (N:num) P (Z:beal_sm) (R:beal_wp_mux_run) x i
    (j:num).
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        FINITE J /\ i IN D /\ j < N /\
        beal_pc_val (\z:beal_sm_iota. ixpi J (\s:idx. beal_cone_env_carrier A))
                    x
        ==> beal_pc_val (\z. ring_carrier (beal_sm_r Z z))
                        (beal_wp_mux_run_s_in J P Z R x i j)`,
  ASM_SMT_TAC[beal_pc_val; beal_wp_mux_run_s_in; BEAL_WP_MUX_RUN_SIG;
    TR_BASIC_IXAPP_IN_IXPI; BEAL_WP_MUX_PAGE]);;

let BEAL_WP_MUX_RUN_S_OUT = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    x i (j:num).
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        FINITE J /\ i IN D /\ j < N /\
        beal_pc_val (\z:beal_sm_iota. ixpi J (\s:idx. beal_cone_env_carrier A))
                    x
        ==> beal_pc_val (\z. ring_carrier (beal_sm_r Z z))
                        (beal_wp_mux_run_s_out J P S tt Z R x i j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_S_IN) THEN
  ASM_SMT_TAC[beal_pc_val; beal_wp_mux_run_s_out; RING_MUL;
    BEAL_WP_MUX_RUN_SIG_COEFF]);;

let BEAL_WP_MUX_RUN_S_MIX = prove
 (`!J (N:num) (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run) x i.
        beal_pc_val (\z. ring_carrier (beal_sm_r Z z))
                    (beal_wp_mux_run_s_mix J N P S tt Z R x i)`,
  REWRITE_TAC[beal_pc_val; beal_wp_mux_run_s_mix; BEAL_WP_MUX_RUN_SIG_MIX]);;

let BEAL_WP_MUX_RUN_S_MIX_EQ = prove
 (`!J (N:num) (P:beal_wp_mux) S tt (Z:beal_sm) (R:beal_wp_mux_run) x i.
        beal_wp_mux_run_s_mix J N P S tt Z R x i =
        beal_pc_val_sum (\z. ring_additive_group (beal_sm_r Z z))
                        {j:num | j < N}
                        (\j. beal_wp_mux_run_s_out J P S tt Z R x i j)`,
  ASM_SIMP_TAC[beal_wp_mux_run_s_mix; beal_pc_val_sum;
    beal_wp_mux_run_s_out; beal_wp_mux_run_s_in; beal_wp_mux_run_sig_mix;
    GROUP_SUM_RING_ADDITIVE_GROUP]);;

let BEAL_WP_MUX_RUN_SEES_PAGE_BASE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z:beal_sm_iota. ixpi J (\s:idx. beal_cone_env_carrier A))
                    x
        ==> (beal_pc_world_sees W
               (beal_wp_mux_run_page_base A J P S tt Z R) x <=>
             !s. s IN J
                 ==> beal_pc_world_sees
                       (beal_pc_world_shift W
                          (--(beal_cone_up
                                (beal_wp_mux_sched_raise_by P S tt s))))
                       (beal_wp_mux_run_bare A P Z R s)
                       (\z w. ixapp J (x z w) s))`,
  ASM_SMT_TAC[BEAL_WP_MUX_RUN_SM; BEAL_WP_MUX_RUN_MUX; BEAL_SM_SERIES;
    BEAL_WP_MUX_RUN_BARE; beal_wp_mux_run_page_base; BEAL_PC_WORLD_SEES_PI;
    BEAL_PC_READ_RAISE; BEAL_PC_WORLD_SEES_RAISE;
    BEAL_WP_MUX_RUN_RAISE_NONNEG]);;

(* What a world that sees the page base knows: it is a world of the series,  *)
(* x is a tuple of sheets, and every sheet is assigned (used in the proofs   *)
(* below)                                                                    *)
let BEAL_WP_MUX_RUN_SEES_PAGE_BASE_FACTS = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\
        beal_pc_world_sees W (beal_wp_mux_run_page_base A J P S tt Z R) x
        ==> beal_pc_series (beal_sm_series Z) /\
            beal_pc_world (beal_sm_series Z) W /\
            beal_pc_val (\z:beal_sm_iota. ixpi J (\s:idx. beal_cone_env_carrier A))
                        x /\
            (!s. s IN J
                 ==> beal_pc_world_assigns (beal_sm_series Z) W (\z. A)
                       (\z w. ixapp J (x z w) s))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_PAGE_BASE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN FIRST_ASSUM(MP_TAC o
    MATCH_MP BEAL_PC_READ_NORMAL_SEES o CONJ th)) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_PAGE_ENV_CARRIER; beal_wp_mux_run_page_env] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_PC_WORLD_ASSIGNS_PI]);;

let BEAL_WP_MUX_RUN_TYPED_S_IN = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x i (j:num).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\
        beal_pc_world_sees W (beal_wp_mux_run_page_base A J P S tt Z R) x /\
        i IN D /\ j < N
        ==> beal_pc_world_typed (beal_sm_series Z) W
              (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
              (beal_wp_mux_run_s_in J P Z R x i j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SEES_PAGE_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_s_in] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_ASSIGNS_TYPED THEN
  ASM_SMT_TAC[BEAL_SM_SERIES_U; BEAL_WP_MUX_PAGE; BEAL_WP_MUX_RUN_SIG_TYPED]);;

let BEAL_WP_MUX_RUN_AT_S_IN = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x i (j:num).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\
        beal_pc_world_sees W (beal_wp_mux_run_page_base A J P S tt Z R) x /\
        i IN D /\ j < N
        ==> beal_pc_world_at (beal_sm_series Z) W
              (beal_cone_up
                 (beal_sens_port_level (beal_wp_mux_sched_port P S tt i) j))
              (beal_wp_mux_run_s_in J P Z R x i j)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SEES_PAGE_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_wp_mux_page (P:beal_wp_mux) i j IN J` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_PAGE]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SEES_PAGE_BASE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `beal_wp_mux_page (P:beal_wp_mux) i j`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM BEAL_WP_MUX_RUN_AT_SLOT] THEN
  ABBREV_TAC
   `t = beal_wp_mux_sched_raise_by (P:beal_wp_mux) S tt
          (beal_wp_mux_page P i j)` THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `beal_pc_world_shift (W:beal_sm_world) (--(beal_cone_up t))`;
    `\z:beal_sm_iota. (A:beal_env)`;
    `beal_wp_mux_run_bare A P (Z:beal_sm) (R:beal_wp_mux_run)
                          (beal_wp_mux_page P i j)`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        ixapp J ((x:beal_sm_value) z w)
              (beal_wp_mux_page (P:beal_wp_mux) i j)`]
   BEAL_PC_WORLD_SEES_ASSIGNS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_BARE];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP BEAL_PC_WORLD_ASSIGNS_ZERO) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `beal_pc_world_shift (W:beal_sm_world) (--(beal_cone_up t))`;
    `vec 0:real^2`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        ixapp J ((x:beal_sm_value) z w)
              (beal_wp_mux_page (P:beal_wp_mux) i j)`;
    `beal_wp_mux_run_sig (P:beal_wp_mux) (Z:beal_sm) (R:beal_wp_mux_run) i`]
   BEAL_PC_WORLD_AT_MAP) THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SHIFT; BEAL_PC_WORLD_SHIFT_AT;
    VECTOR_ARITH `vec 0 - --a:real^2 = a`; beal_wp_mux_run_s_in]);;

(* The channel: the part of the cap of the core piece dedicated to a slot *)
let beal_wp_mux_run_channel = new_definition
 `beal_wp_mux_run_channel (k:K ring) (v:K->bool) (kappa:real) (N:num)
                          (P:beal_wp_mux) (S:beal_wp_mux_sched) (tt:real)
                          (lower:bool) (i:idx) (j:num) =
    beal_sens_port_channel N (beal_wp_mux_sched_port P S tt i)
      (beal_wp_mux_sched_curve k v kappa N P S tt i (beal_wp_mux_core P i))
      lower j`;;

(* The upper channel is the cap of the core piece                            *)
(* (BEAL_SENS_PORT_CHANNEL_UPPER; a rewriting step of                        *)
(* BEAL_WP_MUX_RUN_SIGNAL_UPPER)                                             *)
let BEAL_WP_MUX_RUN_CHANNEL_UPPER = prove
 (`!(k:K ring) v kappa (N:num) P S tt i (j:num).
        beal_wp_mux_run_channel k v kappa N P S tt F i j =
        beal_wp_mux_run_cap k v kappa N P S tt i (beal_wp_mux_core P i)`,
  REWRITE_TAC[beal_wp_mux_run_channel; beal_wp_mux_run_cap;
              BEAL_SENS_PORT_CHANNEL_UPPER]);;

(* Hearing beal_wp_mux_run_s_out through the channel of a slot is hearing    *)
(* beal_wp_mux_run_s_in through its depth in the shifted world               *)
let BEAL_WP_MUX_RUN_CHANNEL_IFF = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x lower i (j:num).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\
        beal_pc_world_sees W (beal_wp_mux_run_page_base A J P S tt Z R) x /\
        i IN D /\ j < N
        ==> (beal_pc_world_has W
               (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                  Beal_shape_id (&0)
                  (beal_wp_mux_run_channel k v kappa N P S tt lower i j))
               (beal_wp_mux_run_s_out J P S tt Z R x i j) <=>
             beal_pc_world_has
               (beal_pc_world_shift W
                  (--(beal_cone_up
                        (beal_wp_mux_sched_raise_by P S tt
                           (beal_wp_mux_page P i j)))))
               (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                  Beal_shape_id (&0)
                  (beal_wp_mux_sched_depth k v kappa N P S tt lower i j))
               (beal_wp_mux_run_s_in J P Z R x i j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_AT_SLOT; beal_wp_mux_sched_depth;
    beal_sens_port_depth; GSYM beal_wp_mux_run_channel] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
    `beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i)`;
    `beal_wp_mux_run_channel (k:K ring) v kappa N (P:beal_wp_mux) S tt
                             lower i j`;
    `beal_sens_port_level (beal_wp_mux_sched_port (P:beal_wp_mux) S tt i) j`;
    `beal_wp_mux_run_sig_coeff (P:beal_wp_mux) S tt (Z:beal_sm)
                               (R:beal_wp_mux_run) i j`;
    `beal_sens_port_slope (beal_wp_mux_sched_port (P:beal_wp_mux) S tt i) j`;
    `beal_wp_mux_run_s_in J (P:beal_wp_mux) (Z:beal_sm) (R:beal_wp_mux_run)
       (x:beal_sm_value) i j`] BEAL_SENS_HAS_MUL_IFF) THEN
  ASM_SMT_TAC[beal_wp_mux_run_channel; BEAL_SENS_PORT_RADIAL_CHANNEL;
    BEAL_WP_MUX_SCHED_OK_CURVE; BEAL_WP_MUX_CORE; BEAL_SENS_PORT_VALID_LEVEL;
    BEAL_WP_MUX_SCHED_OK_PORT; BEAL_WP_MUX_RUN_SIG_COEFF;
    BEAL_WP_MUX_RUN_VAL_SIG_COEFF; BEAL_WP_MUX_RUN_S_IN;
    BEAL_WP_MUX_RUN_TYPED_S_IN; BEAL_WP_MUX_RUN_AT_S_IN; beal_wp_mux_run_s_out;
      BEAL_WP_MUX_RUN_SEES_PAGE_BASE_FACTS]);;

(* What a world of the series sees of the collection on a page, before     *)
(* raising: the bare reading and, for the slots of the sensors that are    *)
(* sent on this page, hearing the signal of the page through the profile   *)
(* (the unfolding of beal_wp_mux_run_page_read by BEAL_PC_WORLD_SEES_SUP,  *)
(* _SEES_FINSET_SUP, _SEES_READ, _SEES_BOT)                                *)
let BEAL_SENS_SIGNALS_SEES_PAGE_READ = prove
 (`!(k:K ring) v kappa A J D (N:num) P (Z:beal_sm) (R:beal_wp_mux_run) W f s y.
        beal_sm_scaled_model k v kappa Z /\ beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ s IN J /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z:beal_sm_iota. beal_cone_env_carrier A) y
        ==> (beal_pc_world_sees W
               (beal_wp_mux_run_page_read A D N P Z R f s) y <=>
             beal_pc_world_sees W (beal_wp_mux_run_bare A P Z R s) y /\
             !i (j:num).
                i IN D /\ j < N /\ beal_wp_mux_page P i j = s
                ==> beal_pc_world_has W
                      (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                         Beal_shape_id (&0) (f i j))
                      (\z w. beal_wp_mux_run_sig P Z R i z (y z w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  REWRITE_TAC[beal_wp_mux_run_page_read; BEAL_PC_WORLD_SEES_SUP] THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `beal_pc_world_assigns (beal_sm_series (Z:beal_sm)) W
      (\z:beal_sm_iota. (A:beal_env))
      (y:beal_sm_value)` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_WORLD_SEES_ASSIGNS; BEAL_WP_MUX_RUN_BARE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_FINSET_SUP; IN_ELIM_THM; IMP_CONJ;
    RIGHT_FORALL_IMP_THM] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `i:idx` THEN
  REWRITE_TAC[] THEN ASM_CASES_TAC `(i:idx) IN D` THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN
  REWRITE_TAC[] THEN ASM_CASES_TAC `(j:num) < N` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[BEAL_PC_WORLD_SEES_BOT; BEAL_PC_WORLD_SEES_READ;
    RING_ADDITIVE_GROUP; BEAL_SM_SERIES_U; beal_pc_envs; BEAL_SM_VIEW_ID;
    BEAL_WP_MUX_RUN_SIG; BEAL_WP_MUX_RUN_SIG_TYPED]);;

(* What a world of the series sees of the pages of a tuple of sheets: page *)
(* by page, the shifted bare reading and the shifted slot readings         *)
(* (BEAL_PC_WORLD_SEES_PI, _SEES_RAISE and the lemma above)                *)
let BEAL_SENS_SIGNALS_SEES_PAGES_UNFOLD = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x lower.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        beal_pc_world (beal_sm_series Z) W /\
        beal_pc_val (\z:beal_sm_iota. ixpi J (\s:idx. beal_cone_env_carrier A))
                    x
        ==> (beal_pc_world_sees W
               (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R lower) x <=>
             !s. s IN J
                 ==> beal_pc_world_sees
                       (beal_pc_world_shift W
                          (--(beal_cone_up
                                (beal_wp_mux_sched_raise_by P S tt s))))
                       (beal_wp_mux_run_bare A P Z R s)
                       (\z w. ixapp J (x z w) s) /\
                     !i (j:num).
                        i IN D /\ j < N /\ beal_wp_mux_page P i j = s
                        ==> beal_pc_world_has
                              (beal_pc_world_shift W
                                 (--(beal_cone_up
                                       (beal_wp_mux_sched_raise_by P S tt
                                                                   s))))
                              (beal_sm_view Z
                                 (beal_wp_win_cut (beal_wp_mux_win P i))
                                 Beal_shape_id (&0)
                                 (beal_wp_mux_sched_depth k v kappa N P S tt
                                                          lower i j))
                              (\z w. beal_wp_mux_run_sig P Z R i z
                                       (ixapp J (x z w) s)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `!s. s IN J
        ==> beal_pc_read (beal_sm_series (Z:beal_sm)) (\z. A)
              (beal_wp_mux_run_page_read A D N P Z (R:beal_wp_mux_run)
                 (beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt lower)
                 s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_MUX_RUN_PAGE_READ];
    ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_pages] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `J:idx->bool`; `\s:idx. \z:beal_sm_iota. (A:beal_env)`;
    `\s. beal_pc_read_raise (beal_sm_series (Z:beal_sm))
           (\z:beal_sm_iota. (A:beal_env))
           (beal_wp_mux_run_page_read A D N P Z (R:beal_wp_mux_run)
              (beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt lower) s)
           (beal_wp_mux_sched_raise_by P S tt s)`; `x:beal_sm_value`]
   BEAL_PC_WORLD_SEES_PI) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_RAISE];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
  X_GEN_TAC `s:idx` THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `(s:idx) IN J` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `\z:beal_sm_iota. (A:beal_env)`;
    `beal_wp_mux_run_page_read A D N P (Z:beal_sm) (R:beal_wp_mux_run)
       (beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt lower) s`;
    `beal_wp_mux_sched_raise_by (P:beal_wp_mux) S tt s`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        ixapp J ((x:beal_sm_value) z w)
              (s:idx)`]
   BEAL_PC_WORLD_SEES_RAISE) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_RAISE_NONNEG];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
    `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `Z:beal_sm`;
    `R:beal_wp_mux_run`;
    `beal_pc_world_shift (W:beal_sm_world)
       (--(beal_cone_up (beal_wp_mux_sched_raise_by (P:beal_wp_mux) S tt s)))`;
    `beal_wp_mux_sched_depth (k:K ring) v kappa N (P:beal_wp_mux) S tt lower`;
    `s:idx`;
    `\(z:beal_sm_iota) (w:beal_sm_samples).
        ixapp J ((x:beal_sm_value) z w)
              (s:idx)`]
   BEAL_SENS_SIGNALS_SEES_PAGE_READ) THEN
  ASM_SMT_TAC[BEAL_PC_WORLD_SHIFT; beal_pc_val; TR_BASIC_IXAPP_IN_IXPI]);;

(* Seeing the pages is seeing the page base and hearing                      *)
(* beal_wp_mux_run_s_out of every slot through its channel                   *)
let BEAL_WP_MUX_RUN_SEES_PAGES = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x lower.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> (beal_pc_world_sees W
               (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R lower) x <=>
             beal_pc_world_sees W
               (beal_wp_mux_run_page_base A J P S tt Z R) x /\
             !i (j:num).
                i IN D /\ j < N
                ==> beal_pc_world_has W
                      (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                         Beal_shape_id (&0)
                         (beal_wp_mux_run_channel k v kappa N P S tt lower
                                                  i j))
                      (beal_wp_mux_run_s_out J P S tt Z R x i j))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MATCH_MP_TAC(TAUT
   `!c. (a ==> c) /\ (b ==> c) /\ (c ==> (a <=> b /\ d))
        ==> (a <=> b /\ d)`) THEN
  EXISTS_TAC
   `beal_pc_world (beal_sm_series (Z:beal_sm)) W /\
    beal_pc_val (\z:beal_sm_iota. ixpi J (\s:idx. beal_cone_env_carrier A))
      (x:beal_sm_value)` THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `beal_pc_read (beal_sm_series (Z:beal_sm)) (beal_wp_mux_run_page_env A J)
        (beal_wp_mux_run_pages (k:K ring) v kappa A J D N P S tt Z
                               (R:beal_wp_mux_run) lower)`
     (fun th -> FIRST_ASSUM(MP_TAC o
        MATCH_MP BEAL_PC_READ_NORMAL_SEES o CONJ th))
    THENL
     [ASM_SMT_TAC[BEAL_WP_MUX_RUN_PAGES];
      ASM_SIMP_TAC[BEAL_WP_MUX_RUN_PAGE_ENV_CARRIER]];
    ASM_SMT_TAC[BEAL_WP_MUX_RUN_SEES_PAGE_BASE_FACTS];
    ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[BEAL_SENS_SIGNALS_SEES_PAGES_UNFOLD] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN
     `beal_pc_world_sees W
        (beal_wp_mux_run_page_base A J P S tt (Z:beal_sm) (R:beal_wp_mux_run))
        (x:beal_sm_value)` ASSUME_TAC THENL
     [ASM_SMT_TAC[BEAL_WP_MUX_RUN_SEES_PAGE_BASE];
      ALL_TAC] THEN
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_CHANNEL_IFF; beal_wp_mux_run_s_in;
      BEAL_WP_MUX_PAGE];
    STRIP_TAC THEN X_GEN_TAC `s:idx` THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_WP_MUX_RUN_SEES_PAGE_BASE];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:idx`; `j:num`]) THEN
      ASM_SIMP_TAC[BEAL_WP_MUX_RUN_CHANNEL_IFF; beal_wp_mux_run_s_in]]]);;

(* The focus of the core piece is the cut of the window (BEAL_CUT_EXT;     *)
(* used in BEAL_WP_MUX_RUN_SIGNAL_UPPER and _SIGNAL_LOWER)                 *)
let BEAL_SENS_SIGNALS_FOCUS_CORE = prove
 (`!(P:beal_wp_mux) i.
        beal_wp_mux_run_focus P i (beal_wp_mux_core P i) =
        beal_wp_win_cut (beal_wp_mux_win P i)`,
  ASM_SMT_TAC[BEAL_CUT_EXT; BEAL_WP_MUX_RUN_FOCUS; BEAL_WP_MUX_CORE;
    BEAL_WP_MUX_CORE_VAL; beal_wp_mux_sector]);;

(* Separate slot readings suffice to hear through the cap *)
let BEAL_WP_MUX_RUN_SIGNAL_UPPER = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x i a.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        beal_pc_world_sees W
          (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R F) x /\
        i IN D /\ a IN beal_wp_mux_piece P i
        ==> beal_pc_world_has W
              (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id
                 (&0) (beal_wp_mux_run_cap k v kappa N P S tt i a))
              (beal_wp_mux_run_s_mix J N P S tt Z R x i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in
   `beal_wp_mux_run_pages (k:K ring) v kappa A J D N P S tt (Z:beal_sm)
                          (R:beal_wp_mux_run) F` o concl)) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_SEES_PAGES] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SEES_PAGE_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_FOCUS) THEN
  ASM_REWRITE_TAC[beal_wp_mux_sector] THEN STRIP_TAC THEN
  REWRITE_TAC[BEAL_WP_MUX_RUN_S_MIX_EQ] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_SUM THEN
  MAP_EVERY EXISTS_TAC
   [`beal_sm_series (Z:beal_sm)`;
    `beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a)`] THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_VIEW_ID];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `a = beal_wp_mux_core (P:beal_wp_mux) i` THENL
   [ASM_SMT_TAC[BEAL_SENS_SIGNALS_FOCUS_CORE; BEAL_WP_MUX_RUN_CHANNEL_UPPER];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
    `beal_wp_mux_run_focus (P:beal_wp_mux) i a`;
    `beal_wp_mux_run_cap (k:K ring) v kappa N (P:beal_wp_mux) S tt i a`;
    `beal_sens_port_level (beal_wp_mux_sched_port (P:beal_wp_mux) S tt i) j`;
    `beal_wp_mux_run_sig_coeff (P:beal_wp_mux) S tt (Z:beal_sm)
                               (R:beal_wp_mux_run) i j`;
    `beal_sens_port_slope (beal_wp_mux_sched_port (P:beal_wp_mux) S tt i) j`;
    `beal_wp_mux_run_s_in J (P:beal_wp_mux) (Z:beal_sm) (R:beal_wp_mux_run)
       (x:beal_sm_value) i j`] BEAL_SENS_HAS_MUL_AUTO) THEN
  ASM_REWRITE_TAC[GSYM beal_wp_mux_run_s_out] THEN
  ASM_SMT_TAC[BEAL_WP_MUX_RUN_RADIAL_CAP; BEAL_SENS_PORT_VALID_LEVEL;
    BEAL_WP_MUX_SCHED_OK_PORT; BEAL_WP_MUX_RUN_SIG_COEFF;
    BEAL_WP_MUX_RUN_VAL_SIG_COEFF; BEAL_WP_MUX_RUN_S_IN;
    BEAL_WP_MUX_RUN_TYPED_S_IN; BEAL_WP_MUX_RUN_AT_S_IN; BEAL_SENS_LISTEN_EQ_ZERO;
    beal_sens_port_line; beal_wp_mux_run_cap; BEAL_WP_MUX_SCHED_OK_EXTERIOR]);;

(* The cap suffices for the lower slot readings *)
let BEAL_WP_MUX_RUN_SIGNAL_LOWER = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    W x.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        beal_pc_world_sees W (beal_wp_mux_run_page_base A J P S tt Z R) x /\
        (!i a. i IN D /\ a IN beal_wp_mux_piece P i
               ==> beal_pc_world_has W
                     (beal_sm_view Z (beal_wp_mux_run_focus P i a)
                        Beal_shape_id (&0)
                        (beal_wp_mux_run_cap k v kappa N P S tt i a))
                     (beal_wp_mux_run_s_mix J N P S tt Z R x i))
        ==> beal_pc_world_sees W
              (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R T) x`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  ASM_SIMP_TAC[BEAL_WP_MUX_RUN_SEES_PAGES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SEES_PAGE_BASE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
    `beal_cut_i (beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i))`;
    `beal_sm_view (Z:beal_sm)
       (beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i)) Beal_shape_id
       (&0) (beal_wp_mux_run_channel (k:K ring) v kappa N P S tt T i j)`;
    `{j:num | j < N}`; `j:num`;
    `\j:num. beal_wp_mux_run_s_out J (P:beal_wp_mux) S tt (Z:beal_sm)
               (R:beal_wp_mux_run)
               (x:beal_sm_value) i j`] BEAL_WP_MUX_RUN_HAS_OF_SUM) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; beal_wp_mux_run_channel] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[BEAL_SM_VIEW_ID];
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_S_OUT];
    ASM_SMT_TAC[BEAL_PC_WORLD_HAS_MONO; BEAL_WP_MUX_RUN_S_MIX_EQ;
      BEAL_SENS_SIGNALS_FOCUS_CORE; BEAL_WP_MUX_CORE; BEAL_SM_VIEW_MONO;
      beal_wp_mux_run_cap; BEAL_SENS_CURVE_VALID_RADIAL_CAP;
      BEAL_SENS_PORT_CHANNEL_LE;
        BEAL_WP_MUX_SCHED_OK_CURVE; BEAL_SENS_PORT_RADIAL_CHANNEL];
    X_GEN_TAC `j':num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`; `W:beal_sm_world`;
      `beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i)`;
      `beal_wp_mux_run_channel (k:K ring) v kappa N (P:beal_wp_mux) S tt
                               T i j`;
      `beal_sens_port_level (beal_wp_mux_sched_port (P:beal_wp_mux) S tt i)
                            j'`;
      `beal_wp_mux_run_sig_coeff (P:beal_wp_mux) S tt (Z:beal_sm)
                                 (R:beal_wp_mux_run) i j'`;
      `beal_sens_port_slope (beal_wp_mux_sched_port (P:beal_wp_mux) S tt i)
                            j'`;
      `beal_wp_mux_run_s_in J (P:beal_wp_mux) (Z:beal_sm)
         (R:beal_wp_mux_run)
         (x:beal_sm_value) i j'`] BEAL_SENS_HAS_MUL_AUTO) THEN
    ASM_SMT_TAC[beal_wp_mux_run_s_out; BEAL_SENS_PORT_VALID_LEVEL;
      BEAL_WP_MUX_RUN_SIG_COEFF; BEAL_WP_MUX_RUN_VAL_SIG_COEFF;
      BEAL_WP_MUX_RUN_S_IN; BEAL_WP_MUX_RUN_TYPED_S_IN; BEAL_WP_MUX_RUN_AT_S_IN;
      beal_wp_mux_run_channel; BEAL_SENS_PORT_VALID_LISTEN_OTHER;
        BEAL_WP_MUX_SCHED_OK_CURVE; BEAL_WP_MUX_CORE;
        BEAL_WP_MUX_SCHED_OK_PORT; BEAL_SENS_PORT_RADIAL_CHANNEL]]);;

type_invention_error := false;;
