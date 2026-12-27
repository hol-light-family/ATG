(* ========================================================================= *)
(* Accounting for pages in the sensor transmission: the page readings at the *)
(* target profiles are the readings of the protocol, the costs of the page   *)
(* readings at two families of profiles differ by at most the slot errors,   *)
(* and the cost of the shifted pages is the page floor cost plus the         *)
(* protocol price, up to the error of the schedule.                          *)
(*                                                                           *)
(* Definition: beal_wp_mux_run_page_bill A J P S tt : beal_sm_iota->real     *)
(* (the page floor cost). Theorems: BEAL_WP_MUX_RUN_AT_TARGET,               *)
(* _SUM_PRICE_LE, _SUM_TARGET, _PAGES_COST (arguments as in                  *)
(* Beal/beal_sensor_readings.ml).                                            *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_bracket.ml, Beal/beal_sensor_readings.ml).     *)
(* - A run R is given by the ONE hypothesis                                  *)
(*   beal_wp_mux_run k v kappa A J D N P S tt Z R; the finiteness conditions *)
(*   are FINITE (beal_cone_env_carrier A), its nonemptiness, FINITE D,       *)
(*   FINITE J; the indices are s IN J, i IN D, j < N.                        *)
(* - The family of the target profiles is the partial application            *)
(*   beal_wp_mux_sched_target k v kappa P S; the families of profiles f, g   *)
(*   are f, g:idx->num->real->real (no condition on them).                   *)
(* - An equation of readings is HOL equality (both sides are normalized      *)
(*   readings on the constant family \z. A); the bottom reading is           *)
(*   beal_pc_read_bot (beal_sm_series Z) (\z. A); the reading of the         *)
(*   protocol at s is                                                        *)
(*   beal_wp_mux_read k v kappa A D N P Z (beal_wp_mux_sched_delta S) s.     *)
(* - The asymptotic quantities are sequences on beal_sm_iota: the costs      *)
(*   beal_pc_read_cost of the series, their sums over J pointwise, a         *)
(*   constant a as \z. a; equality and order are beal_asym_eq, beal_asym_le  *)
(*   (beal_sm_uu Z); the absolute value of a quantity is the pointwise       *)
(*   absolute value of the representative (as in the conclusion of           *)
(*   beal_wp_mux_formula, Beal/beal_sensor_formula.ml). The defect is        *)
(*   beal_pc_probe_defect of the series on the family                        *)
(*   \z. ring_additive_group (beal_sm_r Z z).                                *)
(* - beal_wp_mux_run_page_bill A J P S tt is a sum of constants: the         *)
(*   constant sequence \z. sum J (drift of A at the raise of the sheet); the *)
(*   run R is not an argument, and the constant has the type variables of    *)
(*   beal_sm_iota free (they are fixed by the series in every statement, as  *)
(*   for beal_wp_mux_run_page_env).                                          *)
(* Lemmas: BEAL_WP_MUX_RUN_AT_TARGET_LIVE (the live case of                  *)
(* BEAL_WP_MUX_RUN_AT_TARGET, for all arguments),                            *)
(* BEAL_SENS_PCOST_PAGE_UB (one sheet of BEAL_WP_MUX_RUN_SUM_PRICE_LE).      *)
(* Proofs. BEAL_WP_MUX_RUN_AT_TARGET: if live, unfold                        *)
(* beal_wp_mux_run_page_read, beal_wp_mux_run_bare, beal_wp_mux_run_sig,     *)
(* beal_wp_mux_read, beal_wp_mux_slot, beal_wp_win_read,                     *)
(* beal_wp_mux_sched_target: the two sides are the same term. If not live:   *)
(* BEAL_WP_TAP_LIST_READ_ZERO, and every probe reading along the zero signal *)
(* is below the bottom reading (BEAL_PC_WORLD_SEES_READ,                     *)
(* BEAL_PC_WORLD_HAS_ZERO at the zero of the stage rings).                   *)
(* BEAL_WP_MUX_RUN_SUM_PRICE_LE: BEAL_PC_READ_UB_COST for every sheet, with  *)
(* BEAL_SENS_PCOST_PAGE_UB for one sheet (BEAL_PC_READ_UB_SUP_LEFT,          *)
(* BEAL_PC_READ_UB_FINSET_SUP over D and the slots, BEAL_PC_PROBE_READ_UB    *)
(* weakened by the hypothesis, BEAL_PC_READ_UB_REFL for the bottom readings  *)
(* with BEAL_PC_PROBE_DEFECT_NONNEG); the errors add up to                   *)
(* beal_wp_mux_sched_error. BEAL_WP_MUX_RUN_SUM_TARGET:                      *)
(* BEAL_WP_MUX_RUN_AT_TARGET and BEAL_WP_MUX_COST_EQ, or the cost of the     *)
(* bottom reading. BEAL_WP_MUX_RUN_PAGES_COST: BEAL_PC_READ_PI_COST,         *)
(* BEAL_PC_READ_COST_RAISE with BEAL_WP_MUX_RUN_RAISE_NONNEG,                *)
(* BEAL_PC_READ_COST_TAP_DRIFT, BEAL_WP_MUX_RUN_SUM_TARGET, and              *)
(* BEAL_WP_MUX_RUN_SUM_PRICE_LE twice with BEAL_SENS_SLOT_DEFECT (the        *)
(* windows: BEAL_WP_MUX_SCHED_OK_WINDOW and BEAL_BAND_WINDOW_LID for the     *)
(* targets).                                                                 *)
(* Inputs: Beal/beal_sensor_phase.ml (BEAL_WP_MUX_RUN_SIG_TYPED,             *)
(* BEAL_WP_MUX_RUN_RAISE_NONNEG; through it the readings),                   *)
(* Beal/beal_sensor_bounded.ml (BEAL_WP_MUX_COST_EQ),                        *)
(* Beal/beal_sensor_toll.ml (BEAL_SENS_SLOT_DEFECT), Beal/beal_cone.ml (the  *)
(* cost laws: BEAL_PC_READ_COST_TAP_DRIFT of Beal/beal_sensor_raise.ml and   *)
(* BEAL_WP_MUX_COST_EQ use them), Beal/beal_profile_existence.ml (the        *)
(* profile laws: BEAL_PROFILES_LAWS, in the proof of                         *)
(* BEAL_WP_MUX_RUN_PAGES_COST; no load cycle: its needs closure does not     *)
(* contain this file).                                                       *)
(* Arithmetic priority: real. Every index binder is annotated (j:num).       *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 8 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_phase.ml";;
needs "Beal/beal_sensor_bounded.ml";;
needs "Beal/beal_sensor_toll.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_profile_existence.ml";;      (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Recognizer of the asymptotic relations among the assumptions (for the     *)
(* calls of BEAL_ASYM_LINARITH_TAC below)                                    *)
let beal_sens_pcost_is_asym th =
  let h = fst(strip_comb(concl th)) in
  is_const h &&
  (let n = fst(dest_const h) in n = "beal_asym_le" || n = "beal_asym_eq");;

(* A conversion that renames every bound variable to a name fixed by its     *)
(* depth, so that alpha-equivalent terms become identical (the arithmetic    *)
(* tactic for asymptotic values compares atoms syntactically)                *)
let beal_sens_pcost_alpha_conv : conv =
  let rec conv d tm =
    match tm with
      Abs(v,b) ->
        let v' = mk_var("b_" ^ string_of_int d,type_of v) in
        let th1 = if v' = v then REFL tm else ALPHA_CONV v' tm in
        let b' = snd(dest_abs(rand(concl th1))) in
        TRANS th1 (ABS v' (conv (d + 1) b'))
    | Comb(f,x) -> MK_COMB(conv d f,conv d x)
    | _ -> REFL tm in
  conv 0;;

(* The live case of BEAL_WP_MUX_RUN_AT_TARGET: the two readings are the same *)
(* term after unfolding                                                      *)
let BEAL_WP_MUX_RUN_AT_TARGET_LIVE = prove
 (`!(k:K ring) v kappa A D (N:num) P S (Z:beal_sm) (R:beal_wp_mux_run) s.
        beal_wp_mux_run_live R
        ==> beal_wp_mux_run_page_read A D N P Z R
              (beal_wp_mux_sched_target k v kappa P S) s =
            beal_wp_mux_read k v kappa A D N P Z
                             (beal_wp_mux_sched_delta S) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. beal_wp_mux_run_sig (P:beal_wp_mux) (Z:beal_sm) (R:beal_wp_mux_run) i =
        (\z x. beal_sm_glob Z z (beal_wp_win_x (beal_wp_mux_win P i) x))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; beal_wp_mux_run_sig]; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_wp_mux_run_page_read; beal_wp_mux_run_bare;
                  beal_wp_mux_read; beal_wp_mux_slot; beal_wp_win_read;
                  beal_wp_mux_sched_target]);;

let BEAL_WP_MUX_RUN_AT_TARGET = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    s.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ s IN J
        ==> beal_wp_mux_run_page_read A D N P Z R
              (beal_wp_mux_sched_target k v kappa P S) s =
            if beal_wp_mux_run_live R
            then beal_wp_mux_read k v kappa A D N P Z
                                  (beal_wp_mux_sched_delta S) s
            else beal_pc_read_bot (beal_sm_series Z) (\z. A)`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC BEAL_WP_MUX_RUN_AT_TARGET_LIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `!i. beal_wp_mux_run_sig (P:beal_wp_mux) (Z:beal_sm) (R:beal_wp_mux_run) i =
        (\z (x:idx). ring_0 (beal_sm_r Z z))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; beal_wp_mux_run_sig]; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_wp_mux_run_page_read; beal_wp_mux_run_bare;
    BEAL_WP_TAP_LIST_READ_ZERO; FUN_EQ_THM; beal_pc_read_sup; beal_pc_read_fsup] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_sm_world`; `x:beal_sm_value`] THEN
  ASM_CASES_TAC
   `beal_pc_read_bot (beal_sm_series (Z:beal_sm)) (\z:beal_sm_iota. (A:beal_env))
                     W x` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_pc_read_bot]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `\z:beal_sm_iota. (A:beal_env)`;
    `beal_cut_i (beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i))`;
    `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_view (Z:beal_sm) (beal_wp_win_cut (beal_wp_mux_win P i))
       Beal_shape_id (&0)
       (beal_wp_mux_sched_target (k:K ring) v kappa P S i j)`;
    `\(z:beal_sm_iota) (x:idx). ring_0 (beal_sm_r (Z:beal_sm) z)`;
    `x:beal_sm_value`] BEAL_PC_WORLD_SEES_READ) THEN
  ASM_REWRITE_TAC[beal_pc_world_sees; beal_pc_envs; RING_ADDITIVE_GROUP;
                  RING_0; beal_cone_env_typed; EVENTUALLY_TRUE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_SM_VIEW_ID];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `W:beal_sm_world`;
    `beal_cut_i (beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i))`;
    `\z:beal_sm_iota. ring_additive_group (beal_sm_r (Z:beal_sm) z)`;
    `beal_sm_view (Z:beal_sm) (beal_wp_win_cut (beal_wp_mux_win P i))
       Beal_shape_id (&0)
       (beal_wp_mux_sched_target (k:K ring) v kappa P S i j)`]
   BEAL_PC_WORLD_HAS_ZERO) THEN
  ASM_REWRITE_TAC[beal_pc_val_zero; RING_ADDITIVE_GROUP] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[BEAL_SM_VIEW_ID]);;

(* ------------------------------------------------------------------------- *)
(* One sheet: the page reading at f against the page reading at g, with the  *)
(* slot errors summed (for the proof of BEAL_WP_MUX_RUN_SUM_PRICE_LE).       *)
(* ------------------------------------------------------------------------- *)

let BEAL_SENS_PCOST_PAGE_UB = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    lower f g s.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ s IN J /\
        (!i (j:num).
            i IN D /\ j < N
            ==> beal_asym_le (beal_sm_uu Z)
                  (beal_pc_probe_defect (beal_sm_series Z)
                     (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                     (\z. ring_additive_group (beal_sm_r Z z))
                     (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                                   Beal_shape_id (&0) (f i j))
                     (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                                   Beal_shape_id (&0) (g i j)))
                  (\z. beal_wp_mux_sched_slot_err k v kappa N P S tt lower
                                                  i j))
        ==> beal_pc_read_ub (beal_sm_series Z) (\z. A)
              (beal_wp_mux_run_page_read A D N P Z R f s)
              (beal_wp_mux_run_page_read A D N P Z R g s)
              (\z. sum D (\i. sum {j:num | j < N}
                     (\j. beal_wp_mux_sched_slot_err k v kappa N P S tt
                                                     lower i j)))`,
  let df =
   `beal_pc_probe_defect (beal_sm_series (Z:beal_sm))
      (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win (P:beal_wp_mux) i)))
      (\z. ring_additive_group (beal_sm_r Z z))
      (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                    Beal_shape_id (&0) ((f:idx->num->real->real) i j))
      (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                    Beal_shape_id (&0) ((g:idx->num->real->real) i j))` in
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `beal_pc_envs (\z:beal_sm_iota. (A:beal_env))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!h i (j:num).
        i IN D
        ==> beal_pc_read (beal_sm_series (Z:beal_sm)) (\z:beal_sm_iota. A)
              (if beal_wp_mux_page P i j = s
               then beal_pc_probe_read (beal_sm_series Z)
                      (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                      (\z. ring_additive_group (beal_sm_r Z z))
                      (\z:beal_sm_iota. A)
                      (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                                    Beal_shape_id (&0) (h i j))
                      (beal_wp_mux_run_sig P Z (R:beal_wp_mux_run) i)
               else beal_pc_read_bot (beal_sm_series Z) (\z:beal_sm_iota. A))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP; BEAL_SM_VIEW_ID;
     BEAL_WP_MUX_RUN_SIG; BEAL_PC_READ_BOT];
    ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_page_read] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_SUP_LEFT THEN
  ASM_SIMP_TAC[BEAL_PC_READ_FSUP; FINITE_NUMSEG_LT; BEAL_WP_MUX_RUN_BARE] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_SIMP_TAC[BEAL_PC_READ_FSUP; FINITE_NUMSEG_LT] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_SIMP_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:idx`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN EXISTS_TAC df THEN
    ASM_SIMP_TAC[BEAL_SM_SERIES_U; BEAL_SM_VIEW_ID; BEAL_PC_PROBE_READ_UB;
      RING_ADDITIVE_GROUP; BEAL_WP_MUX_RUN_SIG; BEAL_WP_MUX_RUN_SIG_TYPED];
    MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
    ASM_SMT_TAC[BEAL_PC_READ_UB_REFL; BEAL_SM_SERIES_U; BEAL_ASYM_LE_TRANS;
      BEAL_PC_PROBE_DEFECT_NONNEG; BEAL_SM_VIEW_ID]]);;

let BEAL_WP_MUX_RUN_SUM_PRICE_LE = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    lower f g.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ FINITE J /\
        (!i (j:num).
            i IN D /\ j < N
            ==> beal_asym_le (beal_sm_uu Z)
                  (beal_pc_probe_defect (beal_sm_series Z)
                     (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                     (\z. ring_additive_group (beal_sm_r Z z))
                     (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                                   Beal_shape_id (&0) (f i j))
                     (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                                   Beal_shape_id (&0) (g i j)))
                  (\z. beal_wp_mux_sched_slot_err k v kappa N P S tt lower
                                                  i j))
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. sum J
                     (\s. beal_pc_read_cost (beal_sm_series Z) (\z. A)
                            (beal_wp_mux_run_page_read A D N P Z R f s) z))
              (\z. sum J
                     (\s. beal_pc_read_cost (beal_sm_series Z) (\z. A)
                            (beal_wp_mux_run_page_read A D N P Z R g s) z) +
                   beal_wp_mux_sched_error k v kappa J D N P S tt lower)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(ISPECL
   [`beal_sm_uu (Z:beal_sm)`; `J:idx->bool`;
    `\s. beal_pc_read_cost (beal_sm_series (Z:beal_sm)) (\z:beal_sm_iota. A)
           (beal_wp_mux_run_page_read A D N P Z (R:beal_wp_mux_run) f s)`;
    `\s (z:beal_sm_iota).
        beal_pc_read_cost (beal_sm_series (Z:beal_sm)) (\z:beal_sm_iota. A)
          (beal_wp_mux_run_page_read A D N P Z (R:beal_wp_mux_run) g s) z +
        sum D (\i. sum {j:num | j < N}
                 (\j. beal_wp_mux_sched_slot_err (k:K ring) v kappa N P S tt
                                                 lower i j))`]
   BEAL_ASYM_LE_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`;
      `beal_wp_mux_run_page_read A D N P (Z:beal_sm) (R:beal_wp_mux_run) f s`;
      `beal_wp_mux_run_page_read A D N P (Z:beal_sm) (R:beal_wp_mux_run) g s`;
      `\z:beal_sm_iota.
          sum D (\i. sum {j:num | j < N}
                 (\j. beal_wp_mux_sched_slot_err (k:K ring) v kappa N P S tt
                                                 lower i j))`]
     BEAL_PC_READ_UB_COST) THEN
    ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[BEAL_WP_MUX_RUN_PAGE_READ; BEAL_SENS_PCOST_PAGE_UB];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; beal_wp_mux_sched_error]);;

(* The page floor cost *)
let beal_wp_mux_run_page_bill = new_definition
 `beal_wp_mux_run_page_bill (A:beal_env) (J:idx->bool) (P:beal_wp_mux)
                            (S:beal_wp_mux_sched) (tt:real) =
    \z:beal_sm_iota.
       sum J (\s. beal_cone_env_drift A
                    (beal_cone_up (beal_wp_mux_sched_raise_by P S tt s)))`;;

(* The page readings at the target profiles cost the protocol price *)
let BEAL_WP_MUX_RUN_SUM_TARGET = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ FINITE J
        ==> beal_asym_eq (beal_sm_uu Z)
              (\z. sum J
                     (\s. beal_pc_read_cost (beal_sm_series Z) (\z. A)
                            (beal_wp_mux_run_page_read A D N P Z R
                               (beal_wp_mux_sched_target k v kappa P S) s)
                            z))
              (\z. beal_wp_mux_run_protocol k v kappa A J D N P S Z R)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  REWRITE_TAC[beal_wp_mux_run_protocol] THEN
  ASM_CASES_TAC `beal_wp_mux_run_live (R:beal_wp_mux_run)` THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_AT_TARGET_LIVE] THEN
    ASM_SMT_TAC[BEAL_ASYM_EQ_SYM; BEAL_WP_MUX_COST_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_CONST; BEAL_WP_MUX_RUN_AT_TARGET] THEN
  MP_TAC(ISPECL [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`]
    BEAL_PC_READ_COST_BOT) THEN
  ASM_REWRITE_TAC[beal_pc_envs; BEAL_SM_SERIES_U] THEN
  DISCH_THEN(MP_TAC o SPEC `&(CARD(J:idx->bool))` o
    MATCH_MP BEAL_ASYM_EQ_LMUL) THEN
  REWRITE_TAC[REAL_MUL_RZERO]);;

(* The cost of the shifted pages, with error *)
let BEAL_WP_MUX_RUN_PAGES_COST = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run)
    lower.
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE D /\ FINITE J
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. abs(beal_pc_read_cost (beal_sm_series Z)
                         (beal_wp_mux_run_page_env A J)
                         (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R
                                                lower) z -
                       beal_wp_mux_run_page_bill A J P S tt z -
                       beal_wp_mux_run_protocol k v kappa A J D N P S Z R))
              (\z. beal_wp_mux_sched_error k v kappa J D N P S tt lower)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  SUBGOAL_THEN `beal_pc_envs (\z:beal_sm_iota. (A:beal_env))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC] THEN
  (* the two families of defects are bounded by the slot errors *)
  SUBGOAL_THEN
   `(!i (j:num).
        i IN D /\ j < N
        ==> beal_asym_le (beal_sm_uu (Z:beal_sm))
              (beal_pc_probe_defect (beal_sm_series Z)
                 (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                    Beal_shape_id (&0)
                    (beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt
                                             lower i j))
                 (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                    Beal_shape_id (&0)
                    (beal_wp_mux_sched_target k v kappa P S i j)))
              (\z. beal_wp_mux_sched_slot_err k v kappa N P S tt lower i j)) /\
    (!i (j:num).
        i IN D /\ j < N
        ==> beal_asym_le (beal_sm_uu Z)
              (beal_pc_probe_defect (beal_sm_series Z)
                 (beal_cut_i (beal_wp_win_cut (beal_wp_mux_win P i)))
                 (\z. ring_additive_group (beal_sm_r Z z))
                 (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                    Beal_shape_id (&0)
                    (beal_wp_mux_sched_target k v kappa P S i j))
                 (beal_sm_view Z (beal_wp_win_cut (beal_wp_mux_win P i))
                    Beal_shape_id (&0)
                    (beal_wp_mux_sched_depth k v kappa N P S tt lower i j)))
              (\z. beal_wp_mux_sched_slot_err k v kappa N P S tt lower i j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[beal_wp_mux_sched_slot_err] THENL
     [ALL_TAC;
      SUBGOAL_THEN
       `(\r. abs(beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt lower
                                         i j r -
                 beal_wp_mux_sched_target k v kappa P S i j r)) =
        (\r. abs(beal_wp_mux_sched_target k v kappa P S i j r -
                 beal_wp_mux_sched_depth k v kappa N P S tt lower i j r))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC]] THEN
    ASM_SIMP_TAC[BEAL_SENS_SLOT_DEFECT; beal_wp_mux_sched_target;
      BEAL_BAND_WINDOW_LID; BEAL_WP_MUX_SCHED_OK_WINDOW];
    ALL_TAC] THEN
  MAP_EVERY (fun fg -> MP_TAC(ISPECL
   ([`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
     `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`; `tt:real`;
     `Z:beal_sm`; `R:beal_wp_mux_run`; `lower:bool`] @ fg)
   BEAL_WP_MUX_RUN_SUM_PRICE_LE))
   (let dp = `beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt lower`
    and tg = `beal_wp_mux_sched_target (k:K ring) v kappa P S` in
    [[dp; tg]; [tg; dp]]) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_SUM_TARGET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. s IN J
        ==> beal_pc_read (beal_sm_series (Z:beal_sm)) (\z:beal_sm_iota. A)
              (beal_wp_mux_run_page_read A D N P Z (R:beal_wp_mux_run)
                 (beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt lower)
                 s) /\
            &0 <= beal_wp_mux_sched_raise_by P S tt s`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_PAGE_READ; BEAL_WP_MUX_RUN_RAISE_NONNEG];
    ALL_TAC] THEN
  (* the cost of the tuple of raised page readings *)
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `J:idx->bool`;
    `\(s:idx) (z:beal_sm_iota). (A:beal_env)`;
    `\s. beal_pc_read_raise (beal_sm_series (Z:beal_sm))
           (\z:beal_sm_iota. A)
           (beal_wp_mux_run_page_read A D N P Z (R:beal_wp_mux_run)
              (beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt lower) s)
           (beal_wp_mux_sched_raise_by P S tt s)`]
   BEAL_PC_READ_PI_COST) THEN
  ASM_SIMP_TAC[BEAL_PC_READ_RAISE; BEAL_SM_SERIES_U; GSYM beal_wp_mux_run_pages;
    GSYM beal_wp_mux_run_page_env] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_uu (Z:beal_sm)`; `J:idx->bool`;
    `\s. beal_pc_read_cost (beal_sm_series (Z:beal_sm)) (\z:beal_sm_iota. A)
           (beal_pc_read_raise (beal_sm_series Z) (\z:beal_sm_iota. A)
              (beal_wp_mux_run_page_read A D N P Z (R:beal_wp_mux_run)
                 (beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt lower)
                 s)
              (beal_wp_mux_sched_raise_by P S tt s))`;
    `\s (z:beal_sm_iota).
        beal_pc_read_cost (beal_sm_series (Z:beal_sm)) (\z:beal_sm_iota. A)
          (beal_wp_mux_run_page_read A D N P Z (R:beal_wp_mux_run)
             (beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt lower) s)
          z +
        beal_cone_env_drift A
          (beal_cone_up (beal_wp_mux_sched_raise_by P S tt s))`]
   BEAL_ASYM_EQ_SUM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `s:idx` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP (ASSUME `(s:idx) IN J`)) THEN
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`;
      `beal_wp_mux_sched_raise_by (P:beal_wp_mux) S tt s`]
     BEAL_PC_READ_COST_TAP_DRIFT) THEN
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`;
      `beal_wp_mux_run_page_read A D N P (Z:beal_sm) (R:beal_wp_mux_run)
         (beal_wp_mux_sched_depth (k:K ring) v kappa N P S tt lower) s`;
      `beal_wp_mux_sched_raise_by (P:beal_wp_mux) S tt s`]
     BEAL_PC_READ_COST_RAISE) THEN
    ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN REPEAT DISCH_TAC THEN
    POP_ASSUM_LIST(fun ths ->
      BEAL_ASYM_LINARITH_TAC (filter beal_sens_pcost_is_asym ths));
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_page_bill] THEN
  RULE_ASSUM_TAC(CONV_RULE beal_sens_pcost_alpha_conv) THEN
  CONV_TAC beal_sens_pcost_alpha_conv THEN
  POP_ASSUM_LIST(fun ths ->
    BEAL_ASYM_LINARITH_TAC (filter beal_sens_pcost_is_asym ths)));;

type_invention_error := false;;
