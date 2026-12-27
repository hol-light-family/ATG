(* ========================================================================= *)
(* Realizing the base reading by the taps in the rig: the body of a tap      *)
(* list, the tap reading of a list realizes that body, raising a list raises *)
(* its reading, and the base reading of a run realizes the body of the view  *)
(* of the taps of its rig.                                                   *)
(*                                                                           *)
(*   beal_wp_tap_list_body M X t : beal_body                                 *)
(*                                 the body of the tap list t                *)
(*   BEAL_WP_TAP_LIST_BODY         it is a body over M on X                  *)
(*   BEAL_WP_TAP_LIST_BODY_ZERO, _BODY_ADD, _BODY_SUM                        *)
(*                                 the body is additive                      *)
(*   BEAL_WP_TAP_LIST_BODY_ASK     the body of an ask is a tap body          *)
(*   BEAL_WP_TAP_LIST_BODY_PULL    the body of a pulled list is the comap of *)
(*                                 the body                                  *)
(*   BEAL_WP_TAP_LIST_REALIZES     the reading of a list realizes its body   *)
(*   BEAL_WP_TAP_LIST_READ_RAISE   raising a list raises its reading         *)
(*   BEAL_WP_MUX_RUN_REALIZE_PI    tuples of realized readings               *)
(*   BEAL_WP_MUX_RUN_REALIZE_PROD  products of realized readings             *)
(*   beal_wp_mux_run_hardware k A J D N P S tt R y : beal_prig               *)
(*                                 the rig of the run at the outer index y   *)
(*   BEAL_WP_MUX_RUN_HARDWARE_TAP  the taps of the hardware                  *)
(*   BEAL_WP_MUX_RUN_REALIZES_BASE the base reading of a run realizes the    *)
(*                                 body of the view of the taps of its rig   *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - A price model is M:beal_pm with beal_cone_price_model M; the carrier is *)
(*   X:idx->bool with FINITE X; a tap list on X is t:beal_wp_tap_list with   *)
(*   beal_wp_tap_list X t (Beal/beal_sensor_multiplexing.ml). The body of a  *)
(*   list is beal_cone_body_view of the view of the list                     *)
(*   (Beal/beal_sensor_tap_list.ml); that it is additive is the three        *)
(*   statements BEAL_WP_TAP_LIST_BODY_ZERO, _BODY_ADD, _BODY_SUM.            *)
(* - A series is L:beal_series; an environment is A:beal_env with X its      *)
(*   carrier, and the readings of a list are on the constant family \i. A    *)
(*   (Beal/beal_sensor_tap_read.ml). That a reading R realizes b is          *)
(*   beal_pc_read_realizes L A R b with b:I->beal_body, a family of bodies   *)
(*   of the laboratories SND L i on the carriers of A i (as in the public    *)
(*   laws BEAL_PC_READ_REALIZES_... of                                       *)
(*   Beal/beal_probe_calculus_tensor_action.ml, whose forms                  *)
(*   BEAL_WP_MUX_RUN_REALIZE_PI and _REALIZE_PROD follow: the carrier of a   *)
(*   tuple or product environment is written beal_cone_env_carrier (..)).    *)
(* - BEAL_WP_MUX_RUN_REALIZE_PI: the index set is a FINITE set J of idx; the *)
(*   sum of the bodies is beal_cone_body_sum over J; the projection to the   *)
(*   component j is \x. ixapp J x j; the projections of a product are ixfst, *)
(*   ixsnd.                                                                  *)
(* - beal_wp_mux_run_hardware is the rig of the protocol at the components   *)
(*   of the run, at the outer index y:I; its taps are beal_pp_rig_tap of it  *)
(*   (BEAL_WP_MUX_RIG_CLAUSES: the view of beal_wp_mux_rig_tap). In          *)
(*   BEAL_WP_MUX_RUN_REALIZES_BASE the laboratory at the total index z is    *)
(*   beal_lm_pm (beal_sm_lab Z (FST z)) (BEAL_SM_SERIES_LAB) and the body    *)
(*   is on the carrier of beal_wp_mux_run_env .. z                           *)
(*   (BEAL_WP_MUX_RUN_ENV_CARRIER).                                          *)
(* Proofs. BEAL_WP_TAP_LIST_BODY_PULL, _REALIZES, _READ_RAISE: induction on  *)
(* the list (BEAL_WP_TAP_LIST_INDUCT) with BEAL_WP_TAP_LIST_BODY_ASK,        *)
(* BEAL_WP_TAP_LIST_READ_ZERO, _READ_ASK, _READ_ADD,                         *)
(* BEAL_PC_READ_REALIZES_BOT, _REALIZES_TAP, _REALIZES_SUP and the raise     *)
(* laws of readings BEAL_PC_READ_RAISE_BOT, _RAISE_TAP, _RAISE_SUP;          *)
(* BEAL_WP_TAP_LIST_BODY_SUM by induction on the finite index set.           *)
(* BEAL_WP_MUX_RUN_REALIZE_PI: BEAL_PC_READ_REALIZES_FINSET_SUP and          *)
(* _REALIZES_COMAP with BEAL_PC_READ_PI_LOCAL. BEAL_WP_MUX_RUN_REALIZE_PROD: *)
(* BEAL_PC_READ_REALIZES_COMAP twice (BEAL_CONE_ENV_LOCAL_FST, _LOCAL_SND)   *)
(* and _REALIZES_SUP. BEAL_WP_MUX_RUN_REALIZES_BASE:                         *)
(* BEAL_WP_TAP_LIST_READ_RAISE and _REALIZES for the sheets,                 *)
(* BEAL_PC_READ_RAISE_BOT and BEAL_PC_READ_REALIZES_TAP for the noise        *)
(* symbols; the chain BEAL_WP_MUX_RUN_REALIZE_PI twice, _REALIZE_PROD,       *)
(* BEAL_PC_READ_REALIZES_ADD_TAP_ZERO is the lemma BEAL_SENS_BASE_REALIZE;   *)
(* the body of beal_wp_mux_rig_tap is the lemma BEAL_SENS_BASE_RIG_BODY,     *)
(* stated for arbitrary sheets and levels (by BEAL_WP_TAP_LIST_BODY_ADD,     *)
(* _BODY_SUM, _BODY_PULL, _BODY_ASK and the comap laws of bodies); the       *)
(* statement follows by BEAL_PC_READ_REALIZES_CONGR after the carriers of    *)
(* the environments of the run are rewritten to the assignments.             *)
(* Lemmas: BEAL_SENS_BASE_BODY_SUM_EQ, _PI_BODY, _PROD_BODY, _RIG_BODY,      *)
(* _REALIZE.                                                                 *)
(* Inputs: Beal/beal_sensor_phase.ml (BEAL_WP_MUX_RUN_RAISE_NONNEG,          *)
(* _LEVEL_NONNEG; through it the readings of a run),                         *)
(* Beal/beal_sensor_raise.ml (through it the raise laws of                   *)
(* Beal/beal_probe_calculus_raise.ml).                                       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_phase.ml";;
needs "Beal/beal_sensor_raise.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The body of a tap list.                                                   *)
(* ------------------------------------------------------------------------- *)

let beal_wp_tap_list_body = new_definition
 `beal_wp_tap_list_body (M:beal_pm) (X:idx->bool) (t:beal_wp_tap_list) =
    beal_cone_body_view M X (beal_wp_tap_list_view X t)`;;

(* The body of a tap list is a body over M on X *)
let BEAL_WP_TAP_LIST_BODY = prove
 (`!(M:beal_pm) X t.
        beal_cone_price_model M /\ FINITE X /\ beal_wp_tap_list X t
        ==> beal_cone_body M X (beal_wp_tap_list_body M X t)`,
  ASM_SMT_TAC[beal_wp_tap_list_body; BEAL_CONE_BODY_VIEW;
    BEAL_WP_TAP_LIST_VIEW_REL; BEAL_WP_TAP_LIST_MULTISET]);;

(* The body is additive: the zero list *)
let BEAL_WP_TAP_LIST_BODY_ZERO = prove
 (`!(M:beal_pm) X.
        beal_cone_price_model M /\ FINITE X
        ==> beal_wp_tap_list_body M X beal_wp_tap_list_zero =
            beal_cone_body_zero M X`,
  SIMP_TAC[beal_wp_tap_list_body; BEAL_WP_TAP_LIST_VIEW_ZERO;
           BEAL_CONE_BODY_VIEW_BOT]);;

(* The body is additive: the sum of two lists *)
let BEAL_WP_TAP_LIST_BODY_ADD = prove
 (`!(M:beal_pm) X s t.
        beal_cone_price_model M /\ FINITE X /\
        beal_wp_tap_list X s /\ beal_wp_tap_list X t
        ==> beal_wp_tap_list_body M X (beal_wp_tap_list_add s t) =
            beal_cone_body_add M X (beal_wp_tap_list_body M X s)
                                   (beal_wp_tap_list_body M X t)`,
  ASM_SMT_TAC[beal_wp_tap_list_body; BEAL_WP_TAP_LIST_MULTISET;
    BEAL_WP_TAP_LIST_VIEW_ADD; BEAL_CONE_BODY_VIEW_SUP;
    BEAL_WP_TAP_LIST_VIEW_REL]);;

(* The body is additive: finite sums *)
let BEAL_WP_TAP_LIST_BODY_SUM = prove
 (`!(M:beal_pm) X (J:Y->bool) f.
        beal_cone_price_model M /\ FINITE X /\ FINITE J /\
        (!j. j IN J ==> beal_wp_tap_list X (f j))
        ==> beal_wp_tap_list_body M X (beal_wp_tap_list_sum X J f) =
            beal_cone_body_sum M X J (\j. beal_wp_tap_list_body M X (f j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`J:Y->bool`,`J:Y->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[BEAL_WP_TAP_LIST_SUM_CLAUSES; BEAL_CONE_BODY_SUM_CLAUSES;
    BEAL_WP_TAP_LIST_BODY_ZERO; FORALL_IN_INSERT; BEAL_WP_TAP_LIST_BODY;
    BEAL_WP_TAP_LIST_BODY_ADD; BEAL_WP_TAP_LIST_SUM]);;

let BEAL_WP_TAP_LIST_BODY_ASK = prove
 (`!(M:beal_pm) X (f:idx->Y) h.
        beal_wp_tap_list_body M X (beal_wp_tap_list_ask X f h) =
        beal_cone_body_tap M X (beal_cone_up h) f`,
  REWRITE_TAC[beal_wp_tap_list_body; BEAL_WP_TAP_LIST_VIEW_ASK;
              beal_cone_body_tap]);;

let BEAL_WP_TAP_LIST_BODY_PULL = prove
 (`!(M:beal_pm) X Y t f.
        beal_cone_price_model M /\ FINITE X /\ FINITE Y /\
        beal_wp_tap_list X t /\ (!y. y IN Y ==> f y IN X)
        ==> beal_wp_tap_list_body M Y (beal_wp_tap_list_pull Y f t) =
            beal_cone_body_comap M X Y (beal_wp_tap_list_body M X t) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `beal_wp_tap_list X t` THEN
  SPEC_TAC(`t:beal_wp_tap_list`,`t:beal_wp_tap_list`) THEN
  MATCH_MP_TAC BEAL_WP_TAP_LIST_INDUCT THEN
  ASM_SMT_TAC[BEAL_WP_TAP_LIST_PULL_ZERO; BEAL_WP_TAP_LIST_BODY_ZERO;
    BEAL_CONE_BODY_COMAP_ZERO; BEAL_WP_TAP_LIST_PULL_ASK;
    BEAL_WP_TAP_LIST_BODY_ASK; BEAL_CONE_BODY_COMAP_TAP;
    BEAL_WP_TAP_LIST_MULTISET; BEAL_WP_TAP_LIST_PULL_ADD;
    BEAL_WP_TAP_LIST_BODY_ADD; BEAL_WP_TAP_LIST_PULL; BEAL_CONE_BODY_COMAP_ADD;
    BEAL_WP_TAP_LIST_BODY]);;

let BEAL_WP_TAP_LIST_REALIZES = prove
 (`!(L:beal_series) A t.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap_list (beal_cone_env_carrier A) t
        ==> beal_pc_read_realizes L (\i. A) (beal_wp_tap_list_read L A t)
              (\i. beal_wp_tap_list_body (SND L i) (beal_cone_env_carrier A)
                                         t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i:I. beal_cone_price_model (SND (L:beal_series) i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[beal_pc_series]; ALL_TAC] THEN
  UNDISCH_TAC `beal_wp_tap_list (beal_cone_env_carrier A) t` THEN
  SPEC_TAC(`t:beal_wp_tap_list`,`t:beal_wp_tap_list`) THEN
  MATCH_MP_TAC BEAL_WP_TAP_LIST_INDUCT THEN
  ASM_SIMP_TAC[BEAL_WP_TAP_LIST_READ_ZERO; BEAL_WP_TAP_LIST_BODY_ZERO;
    BEAL_PC_READ_REALIZES_BOT; BEAL_WP_TAP_LIST_READ_ASK;
    BEAL_WP_TAP_LIST_BODY_ASK; BEAL_PC_READ_REALIZES_TAP;
    BEAL_WP_TAP_LIST_READ_ADD; BEAL_WP_TAP_LIST_BODY_ADD;
    BEAL_PC_READ_REALIZES_SUP; BEAL_WP_TAP_LIST_BODY; BEAL_WP_TAP_LIST_READ;
    BEAL_WP_TAP_LIST_MULTISET; beal_pc_envs]);;

let BEAL_WP_TAP_LIST_READ_RAISE = prove
 (`!(L:beal_series) A t a.
        beal_pc_series L /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap_list (beal_cone_env_carrier A) t /\ &0 <= a
        ==> beal_wp_tap_list_read L A
              (beal_wp_tap_list_raise (beal_cone_env_carrier A) t a) =
            beal_pc_read_raise L (\i. A) (beal_wp_tap_list_read L A t) a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[beal_wp_tap_list_raise; BEAL_WP_TAP_LIST_READ_ADD;
    BEAL_WP_TAP_LIST_READ_ASK; GSYM BEAL_PC_READ_RAISE_BOT; beal_pc_envs] THEN
  UNDISCH_TAC `beal_wp_tap_list (beal_cone_env_carrier A) t` THEN
  SPEC_TAC(`t:beal_wp_tap_list`,`t:beal_wp_tap_list`) THEN
  MATCH_MP_TAC BEAL_WP_TAP_LIST_INDUCT THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TAP_LIST_SHIFT_ZERO; BEAL_WP_TAP_LIST_READ_ZERO;
     BEAL_PC_READ_RAISE_BOT; BEAL_PC_READ_SUP_BOT; BEAL_PC_READ_TAP;
       beal_pc_envs];
    ASM_SMT_TAC[BEAL_WP_TAP_LIST_SHIFT_ASK; BEAL_WP_TAP_LIST_READ_ASK;
      BEAL_PC_READ_RAISE_TAP; BEAL_CONE_UP_ADD; beal_pc_envs];
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    ASM_SIMP_TAC[BEAL_WP_TAP_LIST_SHIFT_ADD; BEAL_WP_TAP_LIST_READ_ADD;
      BEAL_WP_TAP_LIST_MULTISET; BEAL_PC_READ_RAISE_SUP;
      BEAL_WP_TAP_LIST_READ] THEN
    REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[beal_pc_read_sup; FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
    CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* Tuples and products of realized readings.                                 *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_MUX_RUN_REALIZE_PI = prove
 (`!(L:beal_series) J (A:idx->I->beal_env) R (b:idx->I->beal_body).
        beal_pc_series L /\ FINITE J /\
        (!j. j IN J ==> beal_pc_read L (A j) (R j)) /\
        (!j i. j IN J
               ==> beal_cone_body (SND L i) (beal_cone_env_carrier (A j i))
                                  (b j i)) /\
        (!j. j IN J ==> beal_pc_read_realizes L (A j) (R j) (b j))
        ==> beal_pc_read_realizes L (\i. beal_cone_env_pi J (\j. A j i))
              (beal_pc_read_pi L J A R)
              (\i. beal_cone_body_sum (SND L i)
                     (beal_cone_env_carrier (beal_cone_env_pi J (\j. A j i)))
                     J
                     (\j. beal_cone_body_comap (SND L i)
                            (beal_cone_env_carrier (A j i))
                            (beal_cone_env_carrier
                               (beal_cone_env_pi J (\j. A j i)))
                            (b j i) (\x. ixapp J x j)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_pc_read_pi] THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_PCI_READ_PRODUCT_ENVS_PI THEN
    ASM_MESON_TAC[BEAL_PC_READ_ENVS];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_REALIZES_FINSET_SUP THEN
  ASM_SIMP_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_COMAP; BEAL_PC_READ_PI_APP];
    ASM_SMT_TAC[BEAL_CONE_BODY_COMAP; BEAL_PC_READ_PI_APP; beal_pc_series];
    X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`L:beal_series`; `(A:idx->I->beal_env) j`;
      `\i:I. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i)`;
      `(R:idx->beal_probe) j`; `(b:idx->I->beal_body) j`;
      `\(i:I) (x:idx). ixapp (J:idx->bool) x (j:idx)`]
     BEAL_PC_READ_REALIZES_COMAP) THEN
    ASM_SMT_TAC[BEAL_PC_READ_PI_LOCAL; BEAL_PC_READ_PI_APP]]);;

let BEAL_WP_MUX_RUN_REALIZE_PROD = prove
 (`!(L:beal_series) A B R S b d.
        beal_pc_series L /\ beal_pc_read L A R /\ beal_pc_read L B S /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (A i)) (b i)) /\
        (!i. beal_cone_body (SND L i) (beal_cone_env_carrier (B i)) (d i)) /\
        beal_pc_read_realizes L A R b /\ beal_pc_read_realizes L B S d
        ==> beal_pc_read_realizes L (\i. beal_cone_env_prod (A i) (B i))
              (beal_pc_read_prod L A B R S)
              (\i. beal_cone_body_add (SND L i)
                     (beal_cone_env_carrier (beal_cone_env_prod (A i) (B i)))
                     (beal_cone_body_comap (SND L i)
                        (beal_cone_env_carrier (A i))
                        (beal_cone_env_carrier
                           (beal_cone_env_prod (A i) (B i)))
                        (b i) ixfst)
                     (beal_cone_body_comap (SND L i)
                        (beal_cone_env_carrier (B i))
                        (beal_cone_env_carrier
                           (beal_cone_env_prod (A i) (B i)))
                        (d i) ixsnd))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[beal_pc_read_prod; beal_pc_read_left; beal_pc_read_right] THEN
  SUBGOAL_THEN
   `beal_pc_envs (A:I->beal_env) /\ beal_pc_envs (B:I->beal_env)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[BEAL_PC_READ_ENVS]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:I. beal_cone_price_model (SND (L:beal_series) i)`
  ASSUME_TAC THENL [ASM_SMT_TAC[beal_pc_series]; ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_CONE_ENV_PROD; TR_BASIC_IXPROD_FST_SND;
    BEAL_PC_READ_REALIZES_SUP; BEAL_PC_READ_COMAP; BEAL_CONE_BODY_COMAP;
    BEAL_PC_READ_REALIZES_COMAP; BEAL_CONE_ENV_LOCAL_FST; ALWAYS_EVENTUALLY;
    BEAL_CONE_ENV_LOCAL_SND; BEAL_PCI_READ_PRODUCT_ENVS_PROD]);;

(* ------------------------------------------------------------------------- *)
(* The hardware of a run and the base reading.                               *)
(* ------------------------------------------------------------------------- *)

(* The hardware of a run: the rig of the run at the outer index *)
let beal_wp_mux_run_hardware = new_definition
 `beal_wp_mux_run_hardware (k:K ring) (A:beal_env) (J:idx->bool)
                           (D:idx->bool) (N:num) (P:beal_wp_mux)
                           (S:beal_wp_mux_sched) (tt:real)
                           (R:beal_wp_mux_run) (y:I) =
    beal_wp_mux_rig k (beal_wp_mux_run_f R) A J D N P (beal_wp_mux_run_e R)
      (beal_wp_mux_sched_h S) tt (beal_wp_mux_run_live R)
      (beal_wp_mux_run_b R y)`;;

(* The taps of the hardware *)
let BEAL_WP_MUX_RUN_HARDWARE_TAP = prove
 (`!(k:K ring) A J D (N:num) P S tt (R:beal_wp_mux_run) y.
        beal_pp_rig_tap (beal_wp_mux_run_hardware k A J D N P S tt R y) =
        beal_wp_tap_list_view
          (beal_wp_mux_assign A J D N P (beal_wp_mux_run_b R y))
          (beal_wp_mux_rig_tap A J D N P (beal_wp_mux_sched_h S) tt
             (beal_wp_mux_run_live R) (beal_wp_mux_run_b R y))`,
  REWRITE_TAC[beal_wp_mux_run_hardware; BEAL_WP_MUX_RIG_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas for BEAL_WP_MUX_RUN_REALIZES_BASE (prefix BEAL_SENS_BASE_).        *)
(* ------------------------------------------------------------------------- *)

(* Congruence of the finite sum of bodies on its index set *)
let BEAL_SENS_BASE_BODY_SUM_EQ = prove
 (`!(M:beal_pm) X (J:idx->bool) b c.
        beal_cone_price_model M /\ (!j. j IN J ==> b j = c j)
        ==> beal_cone_body_sum M X J b = beal_cone_body_sum M X J c`,
  ASM_SMT_TAC[beal_cone_body_sum; beal_cone_body_monoid; BEAL_CONE_CSUM_EQ;
    BEAL_CONE_BODY_MONOID]);;

(* The body of BEAL_WP_MUX_RUN_REALIZE_PI is a body on the tuple environment *)
let BEAL_SENS_BASE_PI_BODY = prove
 (`!(M:beal_pm) J (A:idx->beal_env) (b:idx->beal_body).
        beal_cone_price_model M /\ FINITE J /\
        (!j. j IN J ==> beal_cone_body M (beal_cone_env_carrier (A j)) (b j))
        ==> beal_cone_body M (beal_cone_env_carrier (beal_cone_env_pi J A))
              (beal_cone_body_sum M
                 (beal_cone_env_carrier (beal_cone_env_pi J A)) J
                 (\j. beal_cone_body_comap M (beal_cone_env_carrier (A j))
                        (beal_cone_env_carrier (beal_cone_env_pi J A))
                        (b j) (\x. ixapp J x j)))`,
  ASM_SMT_TAC[BEAL_CONE_BODY_SUM; BEAL_CONE_BODY_COMAP; BEAL_CONE_ENV_PI;
    TR_BASIC_IXAPP_IN_IXPI]);;

(* The body of BEAL_WP_MUX_RUN_REALIZE_PROD is a body on the product *)
let BEAL_SENS_BASE_PROD_BODY = prove
 (`!(M:beal_pm) A B b d.
        beal_cone_price_model M /\
        beal_cone_body M (beal_cone_env_carrier A) b /\
        beal_cone_body M (beal_cone_env_carrier B) d
        ==> beal_cone_body M (beal_cone_env_carrier (beal_cone_env_prod A B))
              (beal_cone_body_add M
                 (beal_cone_env_carrier (beal_cone_env_prod A B))
                 (beal_cone_body_comap M (beal_cone_env_carrier A)
                    (beal_cone_env_carrier (beal_cone_env_prod A B)) b ixfst)
                 (beal_cone_body_comap M (beal_cone_env_carrier B)
                    (beal_cone_env_carrier (beal_cone_env_prod A B)) d
                    ixsnd))`,
  ASM_SMT_TAC[BEAL_CONE_BODY_ADD; BEAL_CONE_BODY_COMAP; BEAL_CONE_ENV_PROD;
    TR_BASIC_IXPROD_FST_SND]);;

(* The body of the tap list of a rig, for arbitrary sheets tr s on XA and    *)
(* levels lev u on the letters sd: the sum of the full tap at 0, of the      *)
(* pulled-back bodies of the sheets and of the taps of the noise symbols     *)
(* (by BEAL_WP_TAP_LIST_BODY_ADD, _BODY_SUM, _BODY_PULL, _BODY_ASK,          *)
(* BEAL_CONE_UP_ZERO, BEAL_CONE_BODY_COMAP_SUM, _COMAP_COMAP, _COMAP_TAP)    *)
let BEAL_SENS_BASE_RIG_BODY = prove
 (`!(M:beal_pm) XA (J:idx->bool) (NN:idx->bool) sd tr lev.
        beal_cone_price_model M /\ FINITE XA /\ FINITE J /\ FINITE NN /\
        FINITE sd /\
        (!s. s IN J ==> beal_wp_tap_list XA (tr s))
        ==> beal_cone_body_add M
              (ixprod (ixpi J (\s:idx. XA)) (ixpi NN (\u:idx. sd)))
              (beal_cone_body_tap M
                 (ixprod (ixpi J (\s:idx. XA)) (ixpi NN (\u:idx. sd)))
                 (vec 0) (\x:idx. x))
              (beal_cone_body_add M
                 (ixprod (ixpi J (\s:idx. XA)) (ixpi NN (\u:idx. sd)))
                 (beal_cone_body_comap M (ixpi J (\s:idx. XA))
                    (ixprod (ixpi J (\s:idx. XA)) (ixpi NN (\u:idx. sd)))
                    (beal_cone_body_sum M (ixpi J (\s:idx. XA)) J
                       (\s. beal_cone_body_comap M XA (ixpi J (\s:idx. XA))
                              (beal_wp_tap_list_body M XA (tr s))
                              (\x. ixapp J x s)))
                    ixfst)
                 (beal_cone_body_comap M (ixpi NN (\u:idx. sd))
                    (ixprod (ixpi J (\s:idx. XA)) (ixpi NN (\u:idx. sd)))
                    (beal_cone_body_sum M (ixpi NN (\u:idx. sd)) NN
                       (\u. beal_cone_body_comap M sd (ixpi NN (\u:idx. sd))
                              (beal_cone_body_tap M sd (beal_cone_up (lev u))
                                                  (\x:idx. x))
                              (\x. ixapp NN x u)))
                    ixsnd)) =
            beal_wp_tap_list_body M
              (ixprod (ixpi J (\s:idx. XA)) (ixpi NN (\u:idx. sd)))
              (beal_wp_tap_list_add
                 (beal_wp_tap_list_ask
                    (ixprod (ixpi J (\s:idx. XA)) (ixpi NN (\u:idx. sd)))
                    (\x:idx. x) (&0))
                 (beal_wp_tap_list_add
                    (beal_wp_tap_list_sum
                       (ixprod (ixpi J (\s:idx. XA)) (ixpi NN (\u:idx. sd)))
                       J
                       (\s. beal_wp_tap_list_pull
                              (ixprod (ixpi J (\s:idx. XA))
                                      (ixpi NN (\u:idx. sd)))
                              (\x. ixapp J (ixfst x) s) (tr s)))
                    (beal_wp_tap_list_sum
                       (ixprod (ixpi J (\s:idx. XA)) (ixpi NN (\u:idx. sd)))
                       NN
                       (\u. beal_wp_tap_list_ask
                              (ixprod (ixpi J (\s:idx. XA))
                                      (ixpi NN (\u:idx. sd)))
                              (\x. ixapp NN (ixsnd x) u) (lev u)))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `XJ = ixpi (J:idx->bool) (\s:idx. (XA:idx->bool))` THEN
  ABBREV_TAC `XN = ixpi (NN:idx->bool) (\u:idx. (sd:idx->bool))` THEN
  ABBREV_TAC `X = ixprod (XJ:idx->bool) XN` THEN
  SUBGOAL_THEN `FINITE (XJ:idx->bool) /\ FINITE (XN:idx->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (X:idx->bool)` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_FINITE_IXPROD];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x:idx. x IN X ==> ixfst x IN XJ) /\ (!x:idx. x IN X ==> ixsnd x IN XN)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "X" THEN SIMP_TAC[TR_BASIC_IXPROD_FST_SND]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!(s:idx) (x:idx). s IN J /\ x IN XJ ==> ixapp J x s IN XA) /\
    (!(u:idx) (x:idx). u IN NN /\ x IN XN ==> ixapp NN x u IN sd)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_BASIC_IXAPP_IN_IXPI];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_comap M XJ X
      (beal_cone_body_sum M XJ (J:idx->bool)
         (\s. beal_cone_body_comap M XA XJ
                (beal_wp_tap_list_body (M:beal_pm) XA (tr s))
                (\x. ixapp J x s)))
      ixfst =
    beal_cone_body_sum M X J
      (\s. beal_cone_body_comap M XA X (beal_wp_tap_list_body M XA (tr s))
             (\x. ixapp J (ixfst x) s))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_SUM; BEAL_CONE_BODY_COMAP;
     BEAL_SENS_BASE_BODY_SUM_EQ; BEAL_CONE_BODY_COMAP_COMAP;
       BEAL_WP_TAP_LIST_BODY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_body_comap M XN X
      (beal_cone_body_sum M XN (NN:idx->bool)
         (\u. beal_cone_body_comap M sd XN
                (beal_cone_body_tap (M:beal_pm) sd (beal_cone_up (lev u))
                                    (\x:idx. x))
                (\x. ixapp NN x u)))
      ixsnd =
    beal_cone_body_sum M X NN
      (\u. beal_cone_body_tap M X (beal_cone_up (lev u))
                              (\x. ixapp NN (ixsnd x) u))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_BODY_COMAP_SUM; BEAL_CONE_BODY_TAP;
     BEAL_SENS_BASE_BODY_SUM_EQ; BEAL_CONE_BODY_COMAP_TAP];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TAP_LIST_BODY_ADD; BEAL_WP_TAP_LIST_ASK;
               BEAL_WP_TAP_LIST_SUM; BEAL_WP_TAP_LIST_ADD;
               BEAL_WP_TAP_LIST_BODY_ASK; BEAL_CONE_UP_ZERO] THEN
  MP_TAC(ISPECL
   [`M:beal_pm`; `X:idx->bool`; `J:idx->bool`;
    `\s:idx. beal_wp_tap_list_pull X (\x. ixapp (J:idx->bool) (ixfst x) s)
                                   (tr s)`] BEAL_WP_TAP_LIST_BODY_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TAP_LIST_PULL; BEAL_WP_TAP_LIST_MULTISET];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TAP_LIST_BODY_SUM; BEAL_WP_TAP_LIST_ASK;
    BEAL_WP_TAP_LIST_BODY_ASK] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_SENS_BASE_BODY_SUM_EQ; BEAL_WP_TAP_LIST_BODY_PULL]);;

(* BEAL_WP_MUX_RUN_REALIZE_PI twice, _REALIZE_PROD and                       *)
(* BEAL_PC_READ_REALIZES_ADD_TAP_ZERO in one step, with the typing of the    *)
(* realized body (bb is given by its equation, so that the long term is      *)
(* written once)                                                             *)
let BEAL_SENS_BASE_REALIZE = prove
 (`!(L:beal_series) J NN (A:idx->I->beal_env) (B:idx->I->beal_env) R S
    (b:idx->I->beal_body) (d:idx->I->beal_body).
        beal_pc_series L /\ FINITE J /\ FINITE NN /\
        (!j. j IN J ==> beal_pc_read L (A j) (R j)) /\
        (!j i. j IN J
               ==> beal_cone_body (SND L i) (beal_cone_env_carrier (A j i))
                                  (b j i)) /\
        (!j. j IN J ==> beal_pc_read_realizes L (A j) (R j) (b j)) /\
        (!u. u IN NN ==> beal_pc_read L (B u) (S u)) /\
        (!u i. u IN NN
               ==> beal_cone_body (SND L i) (beal_cone_env_carrier (B u i))
                                  (d u i)) /\
        (!u. u IN NN ==> beal_pc_read_realizes L (B u) (S u) (d u))
        ==> ?bb. bb =
                 (\i. beal_cone_body_add (SND L i)
                        (beal_cone_env_carrier
                          (beal_cone_env_prod
                            (beal_cone_env_pi J (\j. A j i))
                            (beal_cone_env_pi NN (\u. B u i))))
                        (beal_cone_body_tap (SND L i)
                           (beal_cone_env_carrier
                             (beal_cone_env_prod
                               (beal_cone_env_pi J (\j. A j i))
                               (beal_cone_env_pi NN (\u. B u i))))
                           (vec 0) (\x:idx. x))
                        (beal_cone_body_add (SND L i)
                           (beal_cone_env_carrier
                             (beal_cone_env_prod
                               (beal_cone_env_pi J (\j. A j i))
                               (beal_cone_env_pi NN (\u. B u i))))
                           (beal_cone_body_comap (SND L i)
                              (beal_cone_env_carrier
                                 (beal_cone_env_pi J (\j. A j i)))
                              (beal_cone_env_carrier
                                (beal_cone_env_prod
                                  (beal_cone_env_pi J (\j. A j i))
                                  (beal_cone_env_pi NN (\u. B u i))))
                              (beal_cone_body_sum (SND L i)
                                 (beal_cone_env_carrier
                                    (beal_cone_env_pi J (\j. A j i)))
                                 J
                                 (\j. beal_cone_body_comap (SND L i)
                                        (beal_cone_env_carrier (A j i))
                                        (beal_cone_env_carrier
                                           (beal_cone_env_pi J (\j. A j i)))
                                        (b j i) (\x. ixapp J x j)))
                              ixfst)
                           (beal_cone_body_comap (SND L i)
                              (beal_cone_env_carrier
                                 (beal_cone_env_pi NN (\u. B u i)))
                              (beal_cone_env_carrier
                                (beal_cone_env_prod
                                  (beal_cone_env_pi J (\j. A j i))
                                  (beal_cone_env_pi NN (\u. B u i))))
                              (beal_cone_body_sum (SND L i)
                                 (beal_cone_env_carrier
                                    (beal_cone_env_pi NN (\u. B u i)))
                                 NN
                                 (\u. beal_cone_body_comap (SND L i)
                                        (beal_cone_env_carrier (B u i))
                                        (beal_cone_env_carrier
                                           (beal_cone_env_pi NN (\u. B u i)))
                                        (d u i) (\x. ixapp NN x u)))
                              ixsnd))) /\
                 beal_pc_read_realizes L
                   (\i. beal_cone_env_prod (beal_cone_env_pi J (\j. A j i))
                                           (beal_cone_env_pi NN (\u. B u i)))
                   (beal_pc_read_prod L
                      (\i. beal_cone_env_pi J (\j. A j i))
                      (\i. beal_cone_env_pi NN (\u. B u i))
                      (beal_pc_read_pi L J A R) (beal_pc_read_pi L NN B S))
                   bb /\
                 (!i. beal_cone_body (SND L i)
                        (beal_cone_env_carrier
                          (beal_cone_env_prod
                            (beal_cone_env_pi J (\j. A j i))
                            (beal_cone_env_pi NN (\u. B u i))))
                        (bb i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[UNWIND_THM2] THEN
  SUBGOAL_THEN `!i:I. beal_cone_price_model (SND (L:beal_series) i)`
  ASSUME_TAC THENL [ASM_SMT_TAC[beal_pc_series]; ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read (L:beal_series)
      (\i. beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i))
      (beal_pc_read_pi L J A R) /\
    beal_pc_read (L:beal_series)
      (\i. beal_cone_env_pi NN (\u. (B:idx->I->beal_env) u i))
      (beal_pc_read_pi L NN B S)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC BEAL_PC_READ_PI THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i:I. beal_cone_body (SND (L:beal_series) i)
            (beal_cone_env_carrier
               (beal_cone_env_pi J (\j. (A:idx->I->beal_env) j i)))
            (beal_cone_body_sum (SND L i)
               (beal_cone_env_carrier (beal_cone_env_pi J (\j. A j i))) J
               (\j. beal_cone_body_comap (SND L i)
                      (beal_cone_env_carrier (A j i))
                      (beal_cone_env_carrier
                         (beal_cone_env_pi J (\j. A j i)))
                      ((b:idx->I->beal_body) j i) (\x. ixapp J x j)))) /\
    (!i:I. beal_cone_body (SND (L:beal_series) i)
            (beal_cone_env_carrier
               (beal_cone_env_pi NN (\u. (B:idx->I->beal_env) u i)))
            (beal_cone_body_sum (SND L i)
               (beal_cone_env_carrier (beal_cone_env_pi NN (\u. B u i))) NN
               (\u. beal_cone_body_comap (SND L i)
                      (beal_cone_env_carrier (B u i))
                      (beal_cone_env_carrier
                         (beal_cone_env_pi NN (\u. B u i)))
                      ((d:idx->I->beal_body) u i) (\x. ixapp NN x u))))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_SENS_BASE_PI_BODY];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_REALIZES_ADD_TAP_ZERO THEN
    ASM_SIMP_TAC[BEAL_PC_READ_PROD; BEAL_SENS_BASE_PROD_BODY;
      BEAL_WP_MUX_RUN_REALIZE_PROD; BEAL_WP_MUX_RUN_REALIZE_PI];
    X_GEN_TAC `i:I` THEN
  MATCH_MP_TAC BEAL_CONE_BODY_ADD THEN ASM_SMT_TAC[BEAL_CONE_BODY_TAP;
    BEAL_PCI_READ_PRODUCT_ENVS_PROD; BEAL_PC_READ_ENVS; beal_pc_envs;
    BEAL_SENS_BASE_PROD_BODY]]);;

let BEAL_WP_MUX_RUN_REALIZES_BASE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read_realizes (beal_sm_series Z)
              (beal_wp_mux_run_env A J D N P R)
              (beal_wp_mux_run_base A J D N P S tt Z R)
              (\z. beal_cone_body_view (beal_lm_pm (beal_sm_lab Z (FST z)))
                     (beal_cone_env_carrier
                        (beal_wp_mux_run_env A J D N P R z))
                     (beal_pp_rig_tap
                        (beal_wp_mux_run_hardware k A J D N P S tt R
                                                  (FST z))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `!z:beal_sm_iota.
        beal_cone_price_model (SND (beal_sm_series (Z:beal_sm)) z)`
  ASSUME_TAC THENL [ASM_SMT_TAC[beal_pc_series]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (beal_wp_mux_noise D N (P:beal_wp_mux))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[BEAL_WP_MUX_NOISE_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN J
        ==> beal_wp_tap_list (beal_cone_env_carrier A)
              (beal_wp_tap_list_raise (beal_cone_env_carrier A)
                 (if beal_wp_mux_run_live (R:beal_wp_mux_run)
                  then beal_wp_mux_tap (P:beal_wp_mux) s
                  else beal_wp_tap_list_zero)
                 (beal_wp_mux_sched_raise_by P S tt s))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TAP_LIST_RAISE; BEAL_WP_TAP_LIST_ZERO;
     BEAL_WP_MUX_TAP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN J
        ==> beal_pc_read_raise (beal_sm_series (Z:beal_sm))
              (\z:beal_sm_iota. (A:beal_env))
              (beal_wp_mux_run_bare A P Z (R:beal_wp_mux_run) s)
              (beal_wp_mux_sched_raise_by P S tt s) =
            beal_wp_tap_list_read (beal_sm_series Z) A
              (beal_wp_tap_list_raise (beal_cone_env_carrier A)
                 (if beal_wp_mux_run_live R
                  then beal_wp_mux_tap P s else beal_wp_tap_list_zero)
                 (beal_wp_mux_sched_raise_by P S tt s))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_run_bare; BEAL_WP_TAP_LIST_READ_RAISE;
     BEAL_WP_TAP_LIST_ZERO; BEAL_WP_MUX_TAP; BEAL_WP_MUX_RUN_RAISE_NONNEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `J:idx->bool`;
    `beal_wp_mux_noise D N (P:beal_wp_mux)`;
    `\(s:idx) (z:beal_sm_iota). (A:beal_env)`;
    `\u:idx. beal_wp_mux_run_atom (R:beal_wp_mux_run) u`;
    `\s:idx. beal_pc_read_raise (beal_sm_series (Z:beal_sm))
               (\z:beal_sm_iota. (A:beal_env))
               (beal_wp_mux_run_bare A P Z (R:beal_wp_mux_run) s)
               (beal_wp_mux_sched_raise_by P S tt s)`;
    `\u:idx. beal_pc_read_raise (beal_sm_series (Z:beal_sm))
               (beal_wp_mux_run_atom (R:beal_wp_mux_run) u)
               (beal_pc_read_bot (beal_sm_series Z)
                                 (beal_wp_mux_run_atom R u))
               (beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S)
                                  tt u)`;
    `\(s:idx) (z:beal_sm_iota).
        beal_wp_tap_list_body (SND (beal_sm_series (Z:beal_sm)) z)
          (beal_cone_env_carrier A)
          (beal_wp_tap_list_raise (beal_cone_env_carrier A)
             (if beal_wp_mux_run_live (R:beal_wp_mux_run)
              then beal_wp_mux_tap (P:beal_wp_mux) s
              else beal_wp_tap_list_zero)
             (beal_wp_mux_sched_raise_by P S tt s))`;
    `\(u:idx) (z:beal_sm_iota).
        beal_cone_body_tap (SND (beal_sm_series (Z:beal_sm)) z)
          (beal_cone_env_carrier
             (beal_wp_mux_run_atom (R:beal_wp_mux_run) u z))
          (beal_cone_up
             (beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S)
                                tt u))
          (\x:idx. x)`]
   BEAL_SENS_BASE_REALIZE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_WP_TAP_LIST_READ; BEAL_WP_TAP_LIST_MULTISET];
      ASM_SMT_TAC[BEAL_WP_TAP_LIST_BODY];
      ASM_SMT_TAC[BEAL_WP_TAP_LIST_REALIZES];
      ASM_SMT_TAC[BEAL_PC_READ_RAISE; BEAL_PC_READ_BOT;
        BEAL_WP_MUX_RUN_ATOM_ENVS];
      ASM_SMT_TAC[BEAL_CONE_BODY_TAP; BEAL_WP_MUX_RUN_ATOM_APPLY;
        BEAL_CONE_ENV_ATOM; BEAL_BOSE_SEED_FINITE];
      ASM_SMT_TAC[BEAL_PC_READ_RAISE_BOT; BEAL_WP_MUX_RUN_ATOM_ENVS;
        BEAL_WP_MUX_RUN_LEVEL_NONNEG; BEAL_PC_READ_REALIZES_TAP]];
    ALL_TAC] THEN
  DISCH_THEN(CHOOSE_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_BASE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_base; beal_wp_mux_run_page_base;
              beal_wp_mux_run_noise_base; beal_wp_mux_run_env;
              beal_wp_mux_run_page_env; beal_wp_mux_run_seed_env] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(let tm = `a /\ b /\ c /\ d /\ e /\ f ==> g <=> e ==> a /\ b /\
    c /\ d /\ f ==> g` in fun th -> MATCH_MP_TAC(MATCH_MP (ONCE_REWRITE_RULE
   [TAUT tm]
   BEAL_PC_READ_REALIZES_CONGR) th)) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `z:beal_sm_iota` THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_LAB; BEAL_WP_MUX_RUN_HARDWARE_TAP;
    BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_PI; BEAL_WP_MUX_RUN_ATOM_APPLY;
    BEAL_CONE_ENV_ATOM; GSYM beal_wp_mux_assign;
    GSYM beal_wp_tap_list_body] THEN
  ASM_SMT_TAC[BEAL_WP_TAP_LIST_BODY; BEAL_WP_MUX_RIG_TAP;
    BEAL_WP_MUX_ASSIGN_FINITE; BEAL_SM_LAB; BEAL_LM_PM];
    ALL_TAC] THEN
  MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `z:beal_sm_iota` THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_LAB; BEAL_WP_MUX_RUN_HARDWARE_TAP;
    BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_PI; BEAL_WP_MUX_RUN_ATOM_APPLY;
    BEAL_CONE_ENV_ATOM; beal_wp_mux_assign; GSYM beal_wp_tap_list_body;
    beal_wp_mux_rig_tap; beal_wp_mux_sched_raise_by] THEN
  MATCH_MP_TAC BEAL_SENS_BASE_RIG_BODY THEN
  ASM_SMT_TAC[BEAL_BOSE_SEED_FINITE; beal_wp_mux_sched_raise_by; BEAL_SM_LAB;
    BEAL_LM_PM]);;

type_invention_error := false;;
