(* ========================================================================= *)
(* The bracket inequality from recovery and accounting: the backing of a run *)
(* is the page floor cost plus the cost of the noise base plus the residual  *)
(* space; the cost of the full transcript lies between the costs of the      *)
(* lower and of the upper pages plus these; hence, if the cost of the full   *)
(* transcript is the raw cost of the rig, the raw cost is bracketed by the   *)
(* slot errors.                                                              *)
(*                                                                           *)
(* Theorems (no definition): BEAL_WP_MUX_RUN_OUTER_BACKING, _PADDING,        *)
(* _RESIDUAL_UB, _COST_UPPER, _COST_LOWER, _BRACKET_OF_COST.                 *)
(*                                                                           *)
(* Encoding (Beal/beal_sensor_bracket.ml, Beal/beal_sensor_readings.ml,      *)
(* Beal/beal_sensor_noise_cost.ml, Beal/beal_sensor_page_cost.ml).           *)
(* - A run R is given by the ONE hypothesis                                  *)
(*   beal_wp_mux_run k v kappa A J D N P S tt Z R; the finiteness conditions *)
(*   are FINITE J, FINITE D, FINITE (beal_cone_env_carrier A) and its        *)
(*   nonemptiness.                                                           *)
(* - The asymptotic quantities of the stages are sequences on beal_sm_iota,  *)
(*   those of the outer index are sequences on the outer index type I; the   *)
(*   embedding of the second into the first is beal_asym_outer x (the        *)
(*   sequence \z. x (FST z): Beal/beal_asymptotic_iteration.ml); equality    *)
(*   and order of the first are beal_asym_eq, beal_asym_le (beal_sm_uu Z);   *)
(*   sums are pointwise. The costs are beal_pc_read_cost of the series on    *)
(*   the family of the reading (beal_wp_mux_run_env A J D N P R for the      *)
(*   transcripts, .._page_env A J for the pages, .._seed_env D N P R for the *)
(*   noise readings); the upper bounds are beal_pc_read_ub.                  *)
(* - The bracket is beal_wp_mux_run_bracket k v kappa A J D N P S tt Z R     *)
(*   (two inequalities of sequences on I).                                   *)
(* Proofs. BEAL_WP_MUX_RUN_OUTER_BACKING: the three summands of              *)
(* beal_wp_mux_run_backing; BEAL_PC_READ_PI_COST for the noise base with     *)
(* BEAL_PC_READ_RAISE_BOT (BEAL_WP_MUX_RUN_LEVEL_NONNEG) and                 *)
(* BEAL_PC_READ_COST_TAP_DRIFT; the third summand is the excess at FST z by  *)
(* the definition of beal_sens_toll. BEAL_WP_MUX_RUN_PADDING:                *)
(* BEAL_PC_READ_UB_COST of BEAL_WP_MUX_RUN_NOISES_UB (with                   *)
(* BEAL_WP_MUX_RUN_RADIAL_EXTRA) comapped along the second projection        *)
(* (BEAL_PC_READ_UB_COMAP, BEAL_CONE_ENV_LOCAL_SND), with                    *)
(* BEAL_PC_READ_UB_SUP_LEFT and _UB_MONO (the noise base on the right is     *)
(* below the transcript). BEAL_WP_MUX_RUN_RESIDUAL_UB:                       *)
(* BEAL_PC_READ_UB_SUP_LEFT, BEAL_PC_READ_UB_FINSET_SUP over D and the       *)
(* pieces, BEAL_PC_PROBE_READ_UB (BEAL_WP_MUX_RUN_MIX_TYPED) weakened by     *)
(* BEAL_SENS_TOLL_RESID at the focus of the piece.                           *)
(* BEAL_WP_MUX_RUN_COST_UPPER: BEAL_PC_READ_PROD_COST, the cost of           *)
(* BEAL_WP_MUX_RUN_RESIDUAL_UB, BEAL_PC_READ_COST_MONO with                  *)
(* BEAL_WP_MUX_RUN_CAP_UPPER. BEAL_WP_MUX_RUN_COST_LOWER:                    *)
(* BEAL_WP_MUX_RUN_PADDED_LOWER, _PADDING, _NOISE_FULL and _SPACE_SUB.       *)
(* BEAL_WP_MUX_RUN_BRACKET_OF_COST: BEAL_ASYM_OUTER_LE, the hypothesis,      *)
(* BEAL_WP_MUX_RUN_OUTER_BACKING, then _COST_LOWER with                      *)
(* BEAL_WP_MUX_RUN_PAGES_COST at T for the lower bound and _COST_UPPER with  *)
(* BEAL_WP_MUX_RUN_PAGES_COST at F for the upper one.                        *)
(* The profile laws (BEAL_PROFILES_LAWS of Beal/beal_profile_existence.ml)   *)
(* are used in the proof of BEAL_WP_MUX_RUN_RESIDUAL_UB; the Bose laws enter *)
(* through BEAL_SENS_TOLL_RESID and the statements of                        *)
(* Beal/beal_sensor_noise_cost.ml only.                                      *)
(* Inputs: Beal/beal_sensor_combine.ml (BEAL_WP_MUX_RUN_CAP_UPPER,           *)
(* _PADDED_LOWER), Beal/beal_sensor_page_cost.ml                             *)
(* (BEAL_WP_MUX_RUN_PAGES_COST), Beal/beal_sensor_noise_cost.ml              *)
(* (BEAL_WP_MUX_RUN_SPACE_SUB, _NOISES_UB, _NOISE_FULL), Beal/beal_cone.ml   *)
(* (the cost laws; it comes with Beal/beal_sensor_page_cost.ml, the needs    *)
(* line is repeated below), Beal/beal_profile_existence.ml (the profile      *)
(* laws; no load cycle: its needs closure does not contain this file).       *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 7 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sensor_combine.ml";;
needs "Beal/beal_sensor_page_cost.ml";;
needs "Beal/beal_sensor_noise_cost.ml";;
needs "Beal/beal_cone.ml";;
needs "Beal/beal_profile_existence.ml";;      (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* Recognizer of the asymptotic relations among the assumptions (for the     *)
(* calls of BEAL_ASYM_LINARITH_TAC below)                                    *)
let beal_sens_acct_is_asym th =
  let h = fst(strip_comb(concl th)) in
  is_const h &&
  (let n = fst(dest_const h) in n = "beal_asym_le" || n = "beal_asym_eq");;

(* A conversion that renames every bound variable to a name fixed by its     *)
(* depth, so that alpha-equivalent terms become identical (the arithmetic    *)
(* tactic for asymptotic values compares atoms syntactically)                *)
let beal_sens_acct_alpha_conv : conv =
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

(* The variables of a run, for the instantiations in the proofs below *)
let beal_wp_mux_run_vars =
  [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
   `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`; `tt:real`;
   `Z:beal_sm`; `R:beal_wp_mux_run`];;

(* The backing of a run is the page floor cost plus the cost of the noise    *)
(* base plus the residual space                                              *)
let BEAL_WP_MUX_RUN_OUTER_BACKING = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE J /\ FINITE D
        ==> beal_asym_eq (beal_sm_uu Z)
              (beal_asym_outer
                 (beal_wp_mux_run_backing k v kappa A J D N P S tt Z R))
              (\z. beal_wp_mux_run_page_bill A J P S tt z +
                   beal_pc_read_cost (beal_sm_series Z)
                     (beal_wp_mux_run_seed_env D N P R)
                     (beal_wp_mux_run_noise_base D N P S tt Z R) z +
                   beal_wp_mux_run_excess k v kappa D N P S tt Z z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN `FINITE (beal_wp_mux_noise D N (P:beal_wp_mux))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_noise; TR_BASIC_FINITE_IXSIGMA;
     TR_BASIC_FINITE_IXPROD; TR_BASIC_FINITE_IXNUMS; BEAL_WP_MUX_PIECE_FINITE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j IN beal_wp_mux_noise D N (P:beal_wp_mux)
        ==> beal_pc_read (beal_sm_series (Z:beal_sm))
              (beal_wp_mux_run_atom (R:beal_wp_mux_run) j)
              (beal_pc_read_raise (beal_sm_series Z) (beal_wp_mux_run_atom R j)
                 (beal_pc_read_bot (beal_sm_series Z)
                                   (beal_wp_mux_run_atom R j))
                 (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt j)) /\
            beal_asym_eq (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (beal_wp_mux_run_atom R j)
                 (beal_pc_read_raise (beal_sm_series Z)
                    (beal_wp_mux_run_atom R j)
                    (beal_pc_read_bot (beal_sm_series Z)
                                      (beal_wp_mux_run_atom R j))
                    (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt j)))
              (\z. beal_cone_env_drift
                     (beal_cone_env_atom
                        (beal_wp_mux_piece_val (ixsnd (ixsnd j)))
                        (beal_bose_seed (beal_wp_mux_run_b R (FST z))))
                     (beal_cone_up
                        (beal_wp_mux_level N P (beal_wp_mux_sched_h S) tt j)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[BEAL_PC_READ_RAISE; BEAL_PC_READ_BOT;
       BEAL_WP_MUX_RUN_ATOM_ENVS];
      ASM_SIMP_TAC[BEAL_PC_READ_RAISE_BOT; BEAL_WP_MUX_RUN_ATOM_ENVS;
        BEAL_WP_MUX_RUN_LEVEL_NONNEG] THEN
      MP_TAC(ISPECL
       [`beal_sm_series (Z:beal_sm)`;
        `beal_wp_mux_run_atom (R:beal_wp_mux_run) j`;
        `beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt j`]
       BEAL_PC_READ_COST_TAP_DRIFT) THEN
      ASM_SIMP_TAC[BEAL_WP_MUX_RUN_ATOM_ENVS; BEAL_SM_SERIES_U;
                      BEAL_WP_MUX_RUN_ATOM_APPLY; BEAL_WP_MUX_RUN_LEVEL_NONNEG]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `beal_wp_mux_noise D N (P:beal_wp_mux)`;
    `\j. beal_wp_mux_run_atom (R:beal_wp_mux_run) j`;
    `\j. beal_pc_read_raise (beal_sm_series (Z:beal_sm))
           (beal_wp_mux_run_atom (R:beal_wp_mux_run) j)
           (beal_pc_read_bot (beal_sm_series Z) (beal_wp_mux_run_atom R j))
           (beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S) tt j)`]
   BEAL_PC_READ_PI_COST) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; GSYM beal_wp_mux_run_seed_env;
    GSYM beal_wp_mux_run_noise_base] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_uu (Z:beal_sm)`; `beal_wp_mux_noise D N (P:beal_wp_mux)`;
    `\j. beal_pc_read_cost (beal_sm_series (Z:beal_sm))
           (beal_wp_mux_run_atom (R:beal_wp_mux_run) j)
           (beal_pc_read_raise (beal_sm_series Z) (beal_wp_mux_run_atom R j)
              (beal_pc_read_bot (beal_sm_series Z) (beal_wp_mux_run_atom R j))
              (beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S)
                                 tt j))`;
    `\j (z:beal_sm_iota).
        beal_cone_env_drift
          (beal_cone_env_atom (beal_wp_mux_piece_val (ixsnd (ixsnd j)))
             (beal_bose_seed (beal_wp_mux_run_b (R:beal_wp_mux_run) (FST z))))
          (beal_cone_up
             (beal_wp_mux_level N (P:beal_wp_mux) (beal_wp_mux_sched_h S)
                                tt j))`]
   BEAL_ASYM_EQ_SUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[beal_asym_outer; beal_wp_mux_run_backing;
              beal_wp_mux_run_page_bill; beal_wp_mux_run_excess;
              beal_sens_toll] THEN
  RULE_ASSUM_TAC(CONV_RULE beal_sens_acct_alpha_conv) THEN
  CONV_TAC beal_sens_acct_alpha_conv THEN
  POP_ASSUM_LIST(fun ths ->
    BEAL_ASYM_LINARITH_TAC (filter beal_sens_acct_is_asym ths)));;

(* The cost of padding with complementary profiles *)
let BEAL_WP_MUX_RUN_PADDING = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_asym_le (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (beal_wp_mux_run_env A J D N P R)
                 (beal_wp_mux_run_padded k v kappa A J D N P S tt Z R))
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (beal_wp_mux_run_env A J D N P R)
                     (beal_wp_mux_run_transcript A J D N P S tt Z R
                        (beal_wp_mux_run_full k v kappa N P S tt)) z +
                   beal_wp_mux_run_space k v kappa D N P S tt Z
                     (beal_wp_mux_run_extra_mode k v kappa N P S tt) z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `beal_pc_envs (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run):
                  beal_sm_iota->beal_env) /\
    beal_pc_envs (beal_wp_mux_run_page_env A J:beal_sm_iota->beal_env) /\
    beal_pc_read (beal_sm_series (Z:beal_sm))
      (beal_wp_mux_run_seed_env D N P R)
      (beal_wp_mux_run_noises (k:K ring) v kappa D N P S tt Z R
         (beal_wp_mux_run_extra_mode k v kappa N P S tt)) /\
    beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_seed_env D N P R)
      (beal_wp_mux_run_noise_base D N P S tt Z R) /\
    beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
      (beal_wp_mux_run_transcript A J D N P S tt Z R
         (beal_wp_mux_run_full k v kappa N P S tt)) /\
    beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
      (beal_wp_mux_run_padded k v kappa A J D N P S tt Z R)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_ENV_ENVS; BEAL_WP_MUX_RUN_PAGE_ENV_ENVS;
      BEAL_WP_MUX_RUN_NOISES; BEAL_WP_MUX_RUN_NOISE_BASE;
      BEAL_WP_MUX_RUN_TRANSCRIPT; BEAL_WP_MUX_RUN_PADDED];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
    `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`; `tt:real`;
    `Z:beal_sm`; `R:beal_wp_mux_run`;
    `beal_wp_mux_run_extra_mode (k:K ring) v kappa N P S tt`]
   BEAL_WP_MUX_RUN_NOISES_UB) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[BEAL_WP_MUX_RUN_RADIAL_EXTRA];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `beal_wp_mux_run_env A J D N (P:beal_wp_mux) (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_padded (k:K ring) v kappa A J D N P S tt (Z:beal_sm)
                            (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_transcript A J D N P S tt (Z:beal_sm) (R:beal_wp_mux_run)
       (beal_wp_mux_run_full (k:K ring) v kappa N P S tt)`;
    `beal_wp_mux_run_space (k:K ring) v kappa D N P S tt (Z:beal_sm)
       (beal_wp_mux_run_extra_mode k v kappa N P S tt)`]
   BEAL_PC_READ_UB_COST) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`beal_wp_mux_run_padded (k:K ring) v kappa A J D N P S tt (Z:beal_sm)
                            (R:beal_wp_mux_run)`;
    `beal_pc_read_sup
       (beal_wp_mux_run_transcript A J D N P S tt (Z:beal_sm)
          (R:beal_wp_mux_run)
          (beal_wp_mux_run_full (k:K ring) v kappa N P S tt))
       (beal_pc_read_right (beal_sm_series Z) (beal_wp_mux_run_page_env A J)
          (beal_wp_mux_run_seed_env D N P R)
          (beal_wp_mux_run_noise_base D N P S tt Z R))`] THEN
  ASM_SIMP_TAC[BEAL_PC_READ_SUP; beal_wp_mux_run_env; BEAL_PC_READ_RIGHT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_run_padded; BEAL_PC_READ_UB_SUP_LEFT;
     beal_pc_read_right; beal_wp_mux_run_env; BEAL_PC_READ_UB_COMAP;
     BEAL_CONE_ENV_PROD; TR_BASIC_IN_IXPROD; TR_BASIC_IXPAIR;
     ALWAYS_EVENTUALLY; BEAL_CONE_ENV_LOCAL_SND; BEAL_PC_READ_RIGHT];
    REWRITE_TAC[beal_pc_read_le];
    ASM_SMT_TAC[beal_pc_read_le; beal_pc_read_sup; beal_wp_mux_run_transcript;
      beal_wp_mux_run_base; beal_pc_read_prod]]);;

(* The part above the noise cap costs at most the residual capacities *)
let BEAL_WP_MUX_RUN_RESIDUAL_UB = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_pc_read_ub (beal_sm_series Z)
              (beal_wp_mux_run_env A J D N P R)
              (beal_wp_mux_run_transcript A J D N P S tt Z R
                 (beal_wp_mux_run_full k v kappa N P S tt))
              (beal_wp_mux_run_transcript A J D N P S tt Z R
                 (beal_wp_mux_run_cap k v kappa N P S tt))
              (beal_wp_mux_run_excess k v kappa D N P S tt Z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_OK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  SUBGOAL_THEN
   `beal_pc_envs (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run):
                  beal_sm_iota->beal_env) /\
    beal_pc_read (beal_sm_series (Z:beal_sm))
      (beal_wp_mux_run_env A J D N P R)
      (beal_wp_mux_run_base A J D N P S tt Z R) /\
    (!f i. beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_env A J D N P R)
             (beal_wp_mux_run_send A J D N P S tt Z R i f))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_ENV_ENVS; BEAL_WP_MUX_RUN_BASE;
     BEAL_WP_MUX_RUN_SEND];
    ALL_TAC] THEN
  REWRITE_TAC[beal_wp_mux_run_transcript; beal_wp_mux_run_excess] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_SUP_LEFT THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_PC_READ_FSUP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC BEAL_PC_READ_FSUP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:idx` THEN DISCH_TAC THEN
  REWRITE_TAC[beal_wp_mux_run_send] THEN
  SUBGOAL_THEN
   `!a h. a IN beal_wp_mux_piece P i
          ==> beal_pc_probe (beal_sm_series (Z:beal_sm))
                (beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a))
                (\z. ring_additive_group (beal_sm_r Z z))
                (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id
                              (&0) h) /\
              (!z c. c IN beal_cone_env_carrier
                            (beal_wp_mux_run_env A J D N P
                               (R:beal_wp_mux_run) z)
                     ==> beal_wp_mux_run_mix J D N P S tt Z R i z c IN
                         ring_carrier (beal_sm_r Z z)) /\
              eventually
                (\z. beal_cone_env_typed (beal_wp_mux_run_env A J D N P R z)
                       (beal_cut_i (beal_wp_mux_run_focus P i a))
                       (beal_wp_mux_run_mix J D N P S tt Z R i z))
                (beal_sm_uu Z)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_MUX_RUN_MIX; BEAL_SM_VIEW_ID; BEAL_WP_MUX_RUN_FOCUS;
      beal_wp_mux_sector; BEAL_WP_MUX_RUN_MIX_TYPED];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_FINSET_SUP THEN
  ASM_REWRITE_TAC[BEAL_WP_MUX_PIECE_FINITE] THEN CONJ_TAC THEN
  X_GEN_TAC `a:idx` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `a:idx`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP];
    ALL_TAC] THEN
  REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC BEAL_PC_READ_UB_WEAKEN THEN
  EXISTS_TAC
   `beal_pc_probe_defect (beal_sm_series (Z:beal_sm))
      (beal_cut_i (beal_wp_mux_run_focus (P:beal_wp_mux) i a))
      (\z. ring_additive_group (beal_sm_r Z z))
      (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id (&0)
         (beal_wp_mux_run_full (k:K ring) v kappa N P S tt i a))
      (beal_sm_view Z (beal_wp_mux_run_focus P i a) Beal_shape_id (&0)
         (beal_wp_mux_run_cap k v kappa N P S tt i a))` THEN
  ASM_SMT_TAC[BEAL_PC_PROBE_READ_UB; RING_ADDITIVE_GROUP; BEAL_SM_SERIES_U;
    beal_wp_mux_run_full; beal_wp_mux_run_cap; BEAL_SENS_TOLL_RESID;
    BEAL_WP_MUX_SCHED_OK_CURVE; BEAL_WP_MUX_RUN_FOCUS; BEAL_ASYM_LE_ANTISYM]);;

(* The upper bound for the cost of the full transcript *)
let BEAL_WP_MUX_RUN_COST_UPPER = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_asym_le (beal_sm_uu Z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (beal_wp_mux_run_env A J D N P R)
                 (beal_wp_mux_run_transcript A J D N P S tt Z R
                    (beal_wp_mux_run_full k v kappa N P S tt)))
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (beal_wp_mux_run_page_env A J)
                     (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R F)
                     z +
                   beal_pc_read_cost (beal_sm_series Z)
                     (beal_wp_mux_run_seed_env D N P R)
                     (beal_wp_mux_run_noise_base D N P S tt Z R) z +
                   beal_wp_mux_run_excess k v kappa D N P S tt Z z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_MUX) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  SUBGOAL_THEN
   `(!f. beal_pc_read (beal_sm_series (Z:beal_sm))
           (beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run))
           (beal_wp_mux_run_transcript A J D N P S tt Z R f)) /\
    beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_page_env A J)
      (beal_wp_mux_run_pages (k:K ring) v kappa A J D N P S tt Z R F) /\
    beal_pc_read (beal_sm_series Z) (beal_wp_mux_run_seed_env D N P R)
      (beal_wp_mux_run_noise_base D N P S tt Z R)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_MUX_RUN_TRANSCRIPT; BEAL_WP_MUX_RUN_PAGES;
      BEAL_WP_MUX_RUN_NOISE_BASE];
    ALL_TAC] THEN
  MP_TAC(ISPECL beal_wp_mux_run_vars BEAL_WP_MUX_RUN_RESIDUAL_UB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ; RIGHT_IMP_FORALL_THM]
    (ONCE_REWRITE_RULE[TAUT `a /\ b /\ c /\ d <=> d /\ a /\ b /\ c`]
       BEAL_PC_READ_UB_COST))) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_TAC THEN
  MP_TAC(ISPECL beal_wp_mux_run_vars BEAL_WP_MUX_RUN_CAP_UPPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `beal_wp_mux_run_env A J D N P (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_transcript A J D N P S tt (Z:beal_sm)
       (R:beal_wp_mux_run) (beal_wp_mux_run_cap (k:K ring) v kappa N P S tt)`;
    `beal_pc_read_prod (beal_sm_series (Z:beal_sm))
       (beal_wp_mux_run_page_env A J)
       (beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run))
       (beal_wp_mux_run_pages (k:K ring) v kappa A J D N P S tt Z R F)
       (beal_wp_mux_run_noise_base D N P S tt Z R)`]
   BEAL_PC_READ_COST_MONO) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[beal_wp_mux_run_env; BEAL_PC_READ_PROD];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`;
    `beal_wp_mux_run_page_env A J:beal_sm_iota->beal_env`;
    `beal_wp_mux_run_seed_env D N P (R:beal_wp_mux_run)`;
    `beal_wp_mux_run_pages (k:K ring) v kappa A J D N P S tt (Z:beal_sm)
                           (R:beal_wp_mux_run) F`;
    `beal_wp_mux_run_noise_base D N P S tt (Z:beal_sm) (R:beal_wp_mux_run)`]
   BEAL_PC_READ_PROD_COST) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U; GSYM beal_wp_mux_run_env] THEN
  DISCH_TAC THEN
  POP_ASSUM_LIST(fun ths -> BEAL_ASYM_LINARITH_TAC ths));;

(* The lower bound for the cost of the full transcript *)
let BEAL_WP_MUX_RUN_COST_LOWER = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D
        ==> beal_asym_le (beal_sm_uu Z)
              (\z. beal_pc_read_cost (beal_sm_series Z)
                     (beal_wp_mux_run_page_env A J)
                     (beal_wp_mux_run_pages k v kappa A J D N P S tt Z R T)
                     z +
                   beal_pc_read_cost (beal_sm_series Z)
                     (beal_wp_mux_run_seed_env D N P R)
                     (beal_wp_mux_run_noise_base D N P S tt Z R) z +
                   beal_wp_mux_run_excess k v kappa D N P S tt Z z)
              (beal_pc_read_cost (beal_sm_series Z)
                 (beal_wp_mux_run_env A J D N P R)
                 (beal_wp_mux_run_transcript A J D N P S tt Z R
                    (beal_wp_mux_run_full k v kappa N P S tt)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL beal_wp_mux_run_vars BEAL_WP_MUX_RUN_PADDED_LOWER) THEN
  MP_TAC(ISPECL beal_wp_mux_run_vars BEAL_WP_MUX_RUN_PADDING) THEN
  MP_TAC(ISPECL beal_wp_mux_run_vars BEAL_WP_MUX_RUN_NOISE_FULL) THEN
  MP_TAC(ISPECL beal_wp_mux_run_vars BEAL_WP_MUX_RUN_SPACE_SUB) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  POP_ASSUM_LIST(fun ths -> BEAL_ASYM_LINARITH_TAC ths));;

(* If the cost of the full transcript is the raw cost of the rig, the raw    *)
(* cost is bracketed by the slot errors                                      *)
let BEAL_WP_MUX_RUN_BRACKET_OF_COST = prove
 (`!(k:K ring) v kappa A J D (N:num) P S tt (Z:beal_sm) (R:beal_wp_mux_run).
        beal_wp_mux_run k v kappa A J D N P S tt Z R /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\ FINITE D /\
        beal_asym_eq (beal_sm_uu Z)
          (beal_pc_read_cost (beal_sm_series Z)
             (beal_wp_mux_run_env A J D N P R)
             (beal_wp_mux_run_transcript A J D N P S tt Z R
                (beal_wp_mux_run_full k v kappa N P S tt)))
          (beal_asym_outer (beal_wp_mux_run_raw k A J D N P S tt Z R))
        ==> beal_wp_mux_run_bracket k v kappa A J D N P S tt Z R`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_OUTER_BACKING) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_COST_LOWER) THEN
  MP_TAC(SPEC_ALL BEAL_WP_MUX_RUN_COST_UPPER) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
    `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`; `tt:real`;
    `Z:beal_sm`; `R:beal_wp_mux_run`; `T`] BEAL_WP_MUX_RUN_PAGES_COST) THEN
  MP_TAC(ISPECL
   [`k:K ring`; `v:K->bool`; `kappa:real`; `A:beal_env`; `J:idx->bool`;
    `D:idx->bool`; `N:num`; `P:beal_wp_mux`; `S:beal_wp_mux_sched`; `tt:real`;
    `Z:beal_sm`; `R:beal_wp_mux_run`; `F`] BEAL_WP_MUX_RUN_PAGES_COST) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_WP_MUX_RUN_SM) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  REWRITE_TAC[beal_wp_mux_run_bracket] THEN
  MP_TAC(ISPECL [`beal_sm_u (Z:beal_sm)`; `beal_lm_u:((B)beal_lm_iota)net`]
    BEAL_ASYM_OUTER_LE) THEN
  REWRITE_TAC[BEAL_LM_U; GSYM beal_sm_uu] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[beal_asym_outer]) THEN
  REWRITE_TAC[beal_asym_outer] THEN CONJ_TAC THEN
  POP_ASSUM_LIST(fun ths -> BEAL_ASYM_LINARITH_TAC ths));;

type_invention_error := false;;
