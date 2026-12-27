(* ========================================================================= *)
(* The boundedness of the price of the protocol reading: every sheet is      *)
(* read below one full tap at a height that does not depend on the scaled    *)
(* model, so its cost is bounded uniformly; hence the protocol price is the  *)
(* sum of the costs of the sheets, and it is bounded (the second half of the *)
(* sensor formula).                                                          *)
(*                                                                           *)
(* Theorems (prefix BEAL_WP_MUX_; no definition):                            *)
(*   _TAP_LE_ID            a tap at the height a through any map is below    *)
(*                         the full tap at a height t >= a                   *)
(*   _EVENTUALLY_LIST      for all large t the reading of a tap list is      *)
(*                         below the full tap at the height t, for all       *)
(*                         scaled models                                     *)
(*   _EVENTUALLY_SLOT      the same for the reading of a slot                *)
(*   _READ_BOUNDED         the cost of the reading of a sheet is bounded by  *)
(*                         a constant that is the same for all scaled models *)
(*   _COST_EQ              the protocol price is the sum of the costs of the *)
(*                         readings of the sheets                            *)
(*   _BOUNDED              the protocol price is bounded: its conclusion is  *)
(*                         beal_wp_mux_bounded (:B) (:I) k A J D N P, the    *)
(*                         constant of Beal/beal_sensor_formula.ml           *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_read.ml, Beal/beal_sensor_formula.ml).         *)
(* - A quantifier over the scaled models inside a statement is               *)
(*   !Z:beal_sm. beal_sm_scaled_model k v kappa Z ==> ..: the statement is   *)
(*   polymorphic in the types B, I of the scaled models. For v not a place   *)
(*   there is no scaled model and the statements are void: no hypothesis on  *)
(*   v.                                                                      *)
(* - The readings are on the constant family \z. A; the order of readings    *)
(*   is beal_pc_read_le; the full tap at the height t is                     *)
(*   beal_pc_read_tap (beal_sm_series Z) (\z. A) (beal_cone_up t) (\z x. x); *)
(*   a tap at the height a through a map f:idx->Y of any type is             *)
(*   beal_pc_read_tap .. (beal_cone_up a) (\z. f).                           *)
(* - For all large t is eventually .. at_posinfinity; a cost bounded by the  *)
(*   constant M is beal_asym_le (beal_sm_uu Z) (cost) (\z. M); the sum of    *)
(*   the costs over J is the pointwise sum of the representatives, and the   *)
(*   equation of BEAL_WP_MUX_COST_EQ is beal_asym_eq.                        *)
(* - A tap list b has beal_wp_tap_list (beal_cone_env_carrier A) b; the      *)
(*   indices are i IN D, j < N, s IN J.                                      *)
(* The laws.                                                                 *)
(* - The profile laws: the statements have the typing only. In the proofs    *)
(*   the window laws of a scaled model Z are MATCH_MP BEAL_PROFILES_LAWS     *)
(*   (its typing) of Beal/beal_profile_existence.ml; only                    *)
(*   BEAL_WP_MUX_EVENTUALLY_SLOT cites it.                                   *)
(* - The cost laws: Beal/beal_cone.ml is needed                              *)
(*   (BEAL_PC_READ_COST_TAP_DRIFT of Beal/beal_sensor_raise.ml uses them).   *)
(* Proofs. BEAL_WP_MUX_TAP_LE_ID: BEAL_PC_WORLD_SEES_TAP on both sides,      *)
(* BEAL_PC_WORLD_AT_MAP and BEAL_PC_WORLD_AT_COOL.                           *)
(* BEAL_WP_MUX_EVENTUALLY_LIST: BEAL_WP_TAP_LIST_INDUCT with                 *)
(* BEAL_WP_TAP_LIST_READ_ZERO, _READ_ASK, _READ_ADD (the heights above a).   *)
(* BEAL_WP_MUX_EVENTUALLY_SLOT: the lid of the band is bounded               *)
(* (BEAL_BAND_WINDOW_LID, the bound of a window),                            *)
(* BEAL_WP_WIN_READ_LE_TAP_TOP, BEAL_WP_MUX_TAP_LE_ID.                       *)
(* BEAL_WP_MUX_READ_BOUNDED: one t for the taps of the sheet and for all     *)
(* slots (D and the slots are finite:                                        *)
(* RH_PRICE_LIMIT_FORALL of Tensor/rh_price_limit.ml; t is max b 0 for the   *)
(* threshold b                                                               *)
(* of the eventual statements), M = the drift of A at the height t,          *)
(* BEAL_PC_READ_COST_TAP_DRIFT, BEAL_PC_READ_COST_MONO,                      *)
(* BEAL_PC_READ_FSUP_LE. BEAL_WP_MUX_COST_EQ: BEAL_ASYM_CONST_ST_OF_NONNEG   *)
(* (the standard part of a bounded nonnegative element),                     *)
(* BEAL_PC_READ_COST_NONNEG, BEAL_WP_MUX_READ_BOUNDED. BEAL_WP_MUX_BOUNDED:  *)
(* the sum of the bounds of the sheets, which are chosen by SKOLEM_THM.      *)
(* Lemma: BEAL_SENS_BOUNDED_CONST (a constant asymptotically equal to a      *)
(* nonnegative element below the constant m is at most m in absolute         *)
(* value).                                                                   *)
(* Inputs: Beal/beal_sensor_formula.ml (beal_wp_mux_bounded; through it      *)
(* Beal/beal_sensor_read.ml: beal_wp_mux_read, beal_wp_mux_cost),            *)
(* Beal/beal_sensor_raise.ml (BEAL_PC_READ_COST_TAP_DRIFT),                  *)
(* Beal/beal_profile_rules.ml, Beal/beal_window_price_local.ml               *)
(* (BEAL_WP_WIN_READ_LE_TAP_TOP), Beal/beal_cone.ml (the cost laws),         *)
(* Beal/beal_profile_existence.ml (the profile laws).                        *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_formula.ml";;
needs "Beal/beal_sensor_raise.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_window_price_local.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_profile_existence.ml";;     (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let BEAL_WP_MUX_TAP_LE_ID = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A (f:idx->Y) a t.
        beal_sm_scaled_model k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        a <= t
        ==> beal_pc_read_le
              (beal_pc_read_tap (beal_sm_series Z) (\z. A) (beal_cone_up a)
                                (\z:beal_sm_iota. f))
              (beal_pc_read_tap (beal_sm_series Z) (\z. A) (beal_cone_up t)
                                (\(z:beal_sm_iota) (x:idx). x))`,
  ASM_SMT_TAC[BEAL_SM_SERIES; beal_pc_envs; BEAL_PC_READ_LE_IFF;
    beal_pc_world_sees; BEAL_PC_READ_NORMAL; BEAL_PC_READ_TAP;
    BEAL_PC_WORLD_SEES_TAP; BEAL_PC_WORLD_AT_COOL; BEAL_CONE_TEMP_UP;
    BEAL_PC_WORLD_AT_MAP]);;

let BEAL_WP_MUX_EVENTUALLY_LIST = prove
 (`!(k:K ring) v kappa A b.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_tap_list (beal_cone_env_carrier A) b
        ==> eventually
              (\t. !(Z:beal_sm).
                     beal_sm_scaled_model k v kappa Z
                     ==> beal_pc_read_le
                           (beal_wp_tap_list_read (beal_sm_series Z) A b)
                           (beal_pc_read_tap (beal_sm_series Z) (\z. A)
                              (beal_cone_up t)
                              (\(z:beal_sm_iota) (x:idx). x)))
              at_posinfinity`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `beal_wp_tap_list (beal_cone_env_carrier A) b` THEN
  SPEC_TAC(`b:beal_wp_tap_list`,`b:beal_wp_tap_list`) THEN
  MATCH_MP_TAC BEAL_WP_TAP_LIST_INDUCT THEN
  REWRITE_TAC[BEAL_WP_TAP_LIST_READ_ZERO; BEAL_WP_TAP_LIST_READ_ADD] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_PC_READ_BOT_LE; BEAL_PC_READ_TAP;
     beal_pc_envs; BEAL_SM_SERIES];
    REPEAT GEN_TAC THEN
    REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `h:real` THEN
    ASM_SMT_TAC[BEAL_SM_SERIES; BEAL_WP_TAP_LIST_READ_ASK;
      BEAL_WP_MUX_TAP_LE_ID];
    MAP_EVERY X_GEN_TAC [`s:beal_wp_tap_list`; `t:beal_wp_tap_list`] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[GSYM EVENTUALLY_AND] THEN
    ASM_SMT_TAC[EVENTUALLY_MONO; BEAL_PC_READ_SUP_LE]]);;

(* the reading of a slot is eventually below the full tap *)
let BEAL_WP_MUX_EVENTUALLY_SLOT = prove
 (`!(k:K ring) v kappa A J D (N:num) P de i (j:num).
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        i IN D /\ j < N
        ==> eventually
              (\t. !(Z:beal_sm).
                     beal_sm_scaled_model k v kappa Z
                     ==> beal_pc_read_le
                           (beal_wp_mux_slot k v kappa A P Z de i j)
                           (beal_pc_read_tap (beal_sm_series Z) (\z. A)
                              (beal_cone_up t)
                              (\(z:beal_sm_iota) (x:idx). x)))
              at_posinfinity`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`&0`;
    `beal_band_lid (beal_wp_mux_band (P:beal_wp_mux) i j) (&0)
       (beal_wp_mux_top P i j)
       (de i + beal_wp_win_slope (k:K ring) (beal_wp_mux_win P i) v kappa)`]
   BEAL_PROF_RADIAL_BDD) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_PROF_WINDOW_TO_RADIAL; BEAL_BAND_WINDOW_LID];
    DISCH_THEN(X_CHOOSE_TAC `M:real`)] THEN
  REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `M:real` THEN
  X_GEN_TAC `t:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
  X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_wp_mux_slot] THEN
  TRANS_TAC BEAL_PC_READ_LE_TRANS `beal_pc_read_tap (beal_sm_series (Z:beal_sm))
    (\z:beal_sm_iota. (A:beal_env)) (beal_cone_up M) (\z:beal_sm_iota.
    beal_wp_win_x (beal_wp_mux_win (P:beal_wp_mux) i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_WP_WIN_READ_LE_TAP_TOP THEN
    ASM_SMT_TAC[BEAL_PROFILES_LAWS; BEAL_WP_MUX_WIN; BEAL_BAND_LID_OF_MEM;
      BEAL_BAND_MEM_POS];
    ASM_SIMP_TAC[BEAL_WP_MUX_TAP_LE_ID]]);;

(* the cost of the reading of a sheet is bounded uniformly *)
let BEAL_WP_MUX_READ_BOUNDED = prove
 (`!(k:K ring) v kappa A J D (N:num) P de s.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ s IN J
        ==> ?M. !(Z:beal_sm).
                  beal_sm_scaled_model k v kappa Z
                  ==> beal_asym_le (beal_sm_uu Z)
                        (beal_pc_read_cost (beal_sm_series Z) (\z. A)
                           (beal_wp_mux_read k v kappa A D N P Z de s))
                        (\z. M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`;
    `beal_wp_mux_tap (P:beal_wp_mux) s`] BEAL_WP_MUX_EVENTUALLY_LIST) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_TAP];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`at_posinfinity`;
    `\(i:idx) (t:real).
        !j. j IN {j:num | j < N}
            ==> !(Z:beal_sm).
                  beal_sm_scaled_model (k:K ring) v kappa Z
                  ==> beal_pc_read_le
                        (beal_wp_mux_slot k v kappa A P Z de i j)
                        (beal_pc_read_tap (beal_sm_series Z) (\z. A)
                           (beal_cone_up t)
                           (\(z:beal_sm_iota) (x:idx). x))`;
    `D:idx->bool`] RH_PRICE_LIMIT_FORALL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[RH_PRICE_LIMIT_FORALL; FINITE_NUMSEG_LT; IN_ELIM_THM;
      BEAL_WP_MUX_EVENTUALLY_SLOT];
    ALL_TAC] THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND; EVENTUALLY_AT_POSINFINITY;
    IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` (MP_TAC o SPEC `max b (&0)`)) THEN
  REWRITE_TAC[real_ge; REAL_ARITH `b <= max b (&0)`] THEN
  MP_TAC(REAL_ARITH `&0 <= max b (&0)`) THEN
  SPEC_TAC(`max b (&0)`,`t:real`) THEN X_GEN_TAC `t:real` THEN
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `beal_cone_env_drift A (beal_cone_up t)` THEN
  X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`; `t:real`]
   BEAL_PC_READ_COST_TAP_DRIFT) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`;
    `beal_wp_mux_read (k:K ring) v kappa A D N P (Z:beal_sm) de s`;
    `beal_pc_read_tap (beal_sm_series (Z:beal_sm))
       (\z:beal_sm_iota. (A:beal_env)) (beal_cone_up t)
       (\(z:beal_sm_iota) (x:idx). x)`] BEAL_PC_READ_COST_MONO) THEN
  ASM_SMT_TAC[BEAL_SM_SERIES_U; BEAL_WP_MUX_READ; beal_wp_mux_read;
    BEAL_PC_READ_SUP_LE; BEAL_PC_READ_FSUP_LE; BEAL_PC_READ_BOT_LE;
    beal_asym_eq; BEAL_ASYM_LE_TRANS; BEAL_PC_READ_TAP; beal_pc_envs]);;

(* the protocol price is the sum of the costs of the sheets *)
let BEAL_WP_MUX_COST_EQ = prove
 (`!(k:K ring) v kappa A J D (N:num) P de (Z:beal_sm).
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        beal_sm_scaled_model k v kappa Z
        ==> beal_asym_eq (beal_sm_uu Z)
              (\z. beal_wp_mux_cost k v kappa A J D N P Z de)
              (\z. sum J
                     (\s. beal_pc_read_cost (beal_sm_series Z) (\z. A)
                            (beal_wp_mux_read k v kappa A D N P Z de s) z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_cost] THEN
  MATCH_MP_TAC BEAL_ASYM_EQ_SUM THEN ASM_REWRITE_TAC[ETA_AX] THEN
  X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_READ_BOUNDED) THEN
  ASM_SMT_TAC[BEAL_ASYM_CONST_ST_OF_NONNEG; BEAL_SM_UU;
    BEAL_PC_READ_COST_NONNEG; BEAL_SM_SERIES_U; BEAL_SM_SERIES;
    BEAL_WP_MUX_READ]);;

(* A constant that is asymptotically equal to a nonnegative element below    *)
(* the constant m has absolute value at most m                               *)
let BEAL_SENS_BOUNDED_CONST = prove
 (`!(u:(I)net) c x m.
        lib_ultrafilter u /\
        beal_asym_eq u (\z. c) x /\
        beal_asym_le u (\z. &0) x /\
        beal_asym_le u x (\z. m)
        ==> abs c <= m`,
  ASM_SMT_TAC[beal_asym_eq; BEAL_ASYM_CONST_LE; BEAL_ASYM_LE_TRANS]);;

(* the protocol price is bounded: the second half of the sensor formula *)
let BEAL_WP_MUX_BOUNDED = prove
 (`!(k:K ring) A J D (N:num) P.
        beal_wp_mux k A J D N P /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_wp_mux_bounded (:B) (:I) k A J D N P`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_wp_mux_bounded] THEN
  REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `?M. !s. s IN J
            ==> !(Z:beal_sm).
                  beal_sm_scaled_model (k:K ring) v kappa Z
                  ==> beal_asym_le (beal_sm_uu Z)
                        (beal_pc_read_cost (beal_sm_series Z) (\z. A)
                           (beal_wp_mux_read k v kappa A D N P Z de s))
                        (\z. M s)`
  (X_CHOOSE_TAC `M:idx->real`) THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; GSYM RIGHT_IMP_EXISTS_THM] THEN
    ASM_SMT_TAC[BEAL_WP_MUX_READ_BOUNDED];
    ALL_TAC] THEN
  EXISTS_TAC `sum J (M:idx->real)` THEN X_GEN_TAC `Z:beal_sm` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MATCH_MP_TAC(ISPEC `beal_sm_uu (Z:beal_sm)` BEAL_SENS_BOUNDED_CONST) THEN
  EXISTS_TAC
   `\z. sum J
          (\s. beal_pc_read_cost (beal_sm_series (Z:beal_sm)) (\z. A)
                 (beal_wp_mux_read (k:K ring) v kappa A D N P Z de s) z)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_UU];
    MATCH_MP_TAC BEAL_WP_MUX_COST_EQ THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL
     [`beal_sm_uu (Z:beal_sm)`; `J:idx->bool`;
      `\(s:idx) (z:beal_sm_iota). &0`;
      `\s:idx. beal_pc_read_cost (beal_sm_series (Z:beal_sm)) (\z. A)
                 (beal_wp_mux_read (k:K ring) v kappa A D N P Z de s)`]
     BEAL_ASYM_LE_SUM) THEN
    REWRITE_TAC[SUM_0] THEN ASM_SMT_TAC[BEAL_PC_READ_COST_NONNEG;
      BEAL_SM_SERIES_U; BEAL_WP_MUX_READ];
    MP_TAC(ISPECL
     [`beal_sm_uu (Z:beal_sm)`; `J:idx->bool`;
      `\s:idx. beal_pc_read_cost (beal_sm_series (Z:beal_sm)) (\z. A)
                 (beal_wp_mux_read (k:K ring) v kappa A D N P Z de s)`;
      `\(s:idx) (z:beal_sm_iota). (M:idx->real) s`]
     BEAL_ASYM_LE_SUM) THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]]);;

type_invention_error := false;;
