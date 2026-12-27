(* ========================================================================= *)
(* The exchange at a small place of a prepared scene, in a scaled model:     *)
(* the flag test together with the upgraded archive costs no more than the   *)
(* mix test together with the archive, up to the reserve cost and the gain   *)
(* of the scene (the decoupling of the two halves of a spliced pair of       *)
(* assignments).                                                             *)
(*                                                                           *)
(*   BEAL_SB_DECOUPLE              the decoupling: the costs of the flag     *)
(*                                 test and of the reserve reading against   *)
(*                                 those of the mix test and of the archive  *)
(*   BEAL_SB_EXCHANGE_LAB          the exchange                              *)
(*   BEAL_SB_EXCHANGE_DIV          the division by the denominator (real     *)
(*                                 arithmetic)                               *)
(*                                                                           *)
(* Encoding: that of Beal/beal_spectral_bound_reserve.ml (the state, the     *)
(* scaled model Z at the temperature beal_cal_state_kappa st, the doors P,   *)
(* the constant family of the packet environment of the state).              *)
(* - BEAL_SB_DECOUPLE: the inequality between the two sums of costs is       *)
(*   beal_asym_le (beal_sm_uu Z) between the pointwise sums of the           *)
(*   representatives beal_pc_read_cost.                                      *)
(* - BEAL_SB_EXCHANGE_LAB: the test price is                                 *)
(*   beal_sm_test_price k v (beal_cal_state_kappa st) Z; the window laws     *)
(*   are the hypothesis beal_sm_window_laws k v (..) Z; that the scene is    *)
(*   prepared is beal_sb_prepared (:B) (:I) k s z at the types of Z. The     *)
(*   hypothesis ~(m = 0) of BEAL_SB_DECOUPLE comes from BEAL_SB_READY_M_POS. *)
(*   The conclusion is literally the condition of beal_sb_record that        *)
(*   BEAL_SB_RECORD_EXCHANGE gives, at the test price of the scaled model.   *)
(* - The typing is explicit: the field, the input, the scaled model,         *)
(*   FINITE A, ~(A = {}), the state, the validity of the scene.              *)
(* Inputs: Beal/beal_spectral_bound_setup.ml (beal_sb_prepared,              *)
(* BEAL_SB_PREPARED_FLAG_OVERLAP, BEAL_SB_HAS_OVERLAP),                      *)
(* Beal/beal_profile_rules.ml (beal_sm_window_laws),                         *)
(* Beal/beal_window_price_read.ml (beal_wp_test_read),                       *)
(* Beal/beal_spectral_bound_reserve.ml (beal_sb_eval_doors,                  *)
(* beal_sb_eval_reserve_reading, BEAL_SB_EVAL_UPGRADE,                       *)
(* BEAL_SB_EVAL_RESERVE_READING_UNSWAP; through it BEAL_SB_EVAL_FLAG_UNSWAP  *)
(* of Beal/beal_spectral_bound_evaluation.ml),                               *)
(* Beal/beal_probe_calculus_tuples.ml (BEAL_PC_READ_PROD_COST,               *)
(* BEAL_PC_WORLD_SEES_PROD).                                                 *)
(* Proofs. BEAL_SB_EXCHANGE_LAB: the doors by SKOLEM_THM from                *)
(* BEAL_SB_PREPARED_FLAG_OVERLAP and BEAL_SB_HAS_OVERLAP (modulus m by       *)
(* BEAL_SB_READY_DVD, depth by BEAL_SB_READY_BASAL);                         *)
(* BEAL_SM_CONST_TEST_PRICE for the four tests, BEAL_PC_READ_UB_COST of      *)
(* BEAL_SB_EVAL_UPGRADE, BEAL_SB_DECOUPLE, BEAL_ASYM_ASM_ARITH_TAC,          *)
(* BEAL_ASYM_CONST_LE.                                                       *)
(* BEAL_SB_DECOUPLE: the lemma BEAL_SB_EXCHANGE_DECOUPLE (for readings of    *)
(* any environment with a swap of its pairs of assignments:                  *)
(* BEAL_PC_READ_COST_DECOUPLE at the comap of the product reading of R1 and  *)
(* R2 along the iso, by BEAL_PC_READ_COST_COMAP, BEAL_PC_READ_PROD_COST,     *)
(* with the identity tap at a as the reading D; BEAL_PC_WORLD_SEES_COMAP,    *)
(* _SEES_PROD, _SEES_RIGHT, _SEES_LEFT, _SEES_TAP, _ASSIGNS_PROD) at the mix *)
(* test, the archive and the iso beal_cal_state_swap_z s A                   *)
(* (BEAL_CAL_STATE_SWAP_Z_IS_ISO, _BIJ); then                                *)
(* BEAL_SB_EVAL_RESERVE_READING_UNSWAP and BEAL_SB_EVAL_FLAG_UNSWAP at the   *)
(* two components; the context of the snapshot by BEAL_SB_RESERVE_CTX_TAC    *)
(* of Beal/beal_spectral_bound_reserve.ml.                                   *)
(* Arithmetic priority: real. Natural-number binders (q, m) annotated.       *)
(* ========================================================================= *)
(* Pruned for this repository: 17 of the 19 phrases of this file are kept.   *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_spectral_bound_setup.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_window_price_read.ml";;
needs "Beal/beal_spectral_bound_reserve.ml";;
needs "Beal/beal_probe_calculus_tuples.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The exchange at a small place: the flag test with the reserve against the *)
(* mix test with the archive.                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* A tactic, a function and two lemmas of the proofs.                        *)
(* ------------------------------------------------------------------------- *)

(* The two halves of a value in a product of two families *)
let BEAL_PC_VAL_IXPROD = prove
 (`!X Y (z:I->W->idx).
        beal_pc_val (\i. ixprod (X i) (Y i)) z
        ==> beal_pc_val X (\i w. ixfst (z i w)) /\
            beal_pc_val Y (\i w. ixsnd (z i w))`,
  REWRITE_TAC[beal_pc_val] THEN MESON_TAC[TR_BASIC_IXPROD_FST_SND]);;

(* The decoupling for readings R1, R2 of an environment whose pairs of       *)
(* assignments are swapped by an iso f that splices the two halves by g:     *)
(* the readings S and tt together cost no more than R1 and R2, if a world    *)
(* that sees R1 and R2 at the two splices of x and y sees tt at y, and S at  *)
(* x when it is at a in y. The reading in the middle is the comap of the     *)
(* product of R1 and R2 along f; the reading D of                            *)
(* BEAL_PC_READ_COST_DECOUPLE is the identity tap at a.                      *)
let BEAL_SB_EXCHANGE_DECOUPLE = prove
 (`!(L:beal_series) A S tt R1 R2 a f g.
        beal_pc_series L /\ beal_pc_envs A /\
        beal_pc_read L A S /\ beal_pc_read L A tt /\
        beal_pc_read L A R1 /\ beal_pc_read L A R2 /\
        (!i. BIJ (f i)
               (ixprod (beal_cone_env_carrier (A i)) (beal_cone_env_carrier (A i)))
               (ixprod (beal_cone_env_carrier (A i)) (beal_cone_env_carrier (A i)))) /\
        (!i. beal_cone_env_is_iso (beal_cone_env_prod (A i) (A i))
               (beal_cone_env_prod (A i) (A i)) (f i)) /\
        (!i p. ixfst (f i p) = g i (ixfst p) (ixsnd p) /\
               ixsnd (f i p) = g i (ixsnd p) (ixfst p)) /\
        (!W x y.
             beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
             beal_pc_val (\i. beal_cone_env_carrier (A i)) y /\
             beal_pc_world_assigns L W A y /\
             R1 W (\i w. g i (x i w) (y i w)) /\
             R2 W (\i w. g i (y i w) (x i w))
             ==> tt W y) /\
        (!W x y.
             beal_pc_val (\i. beal_cone_env_carrier (A i)) x /\
             beal_pc_val (\i. beal_cone_env_carrier (A i)) y /\
             beal_pc_world_assigns L W A x /\
             beal_pc_world_assigns L W A y /\
             R1 W (\i w. g i (x i w) (y i w)) /\
             R2 W (\i w. g i (y i w) (x i w)) /\
             beal_pc_world_at L W a y
             ==> S W x)
        ==> beal_asym_le (FST L)
              (\i. beal_pc_read_cost L A S i + beal_pc_read_cost L A tt i)
              (\i. beal_pc_read_cost L A R1 i + beal_pc_read_cost L A R2 i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `beal_pc_envs (\i:I. beal_cone_env_prod (A i) (A i)) /\
    beal_pc_read (L:beal_series) (\i. beal_cone_env_prod (A i) (A i))
      (beal_pc_read_prod L A A R1 R2) /\
    (!i. beal_cone_env_local (beal_cone_env_prod (A i) (A i))
           (beal_cone_env_prod (A i) (A i)) (f i)) /\
    (!i c. c IN ixprod (beal_cone_env_carrier (A i)) (beal_cone_env_carrier (A i))
           ==> f i c IN
               ixprod (beal_cone_env_carrier (A i)) (beal_cone_env_carrier (A i)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_PCI_READ_PRODUCT_ENVS_PROD; BEAL_PC_READ_PROD;
                 BEAL_CONE_ENV_IS_ISO_LOCAL] THEN
    ASM_MESON_TAC[BIJ; INJ];
    ALL_TAC] THEN
  (* the reading in the middle, its cost, and what a world sees in it *)
  SUBGOAL_THEN
   `?R. beal_pc_read (L:beal_series) (\i. beal_cone_env_prod (A i) (A i)) R /\
        beal_asym_le (FST L)
          (beal_pc_read_cost L (\i. beal_cone_env_prod (A i) (A i)) R)
          (\i. beal_pc_read_cost L A R1 i + beal_pc_read_cost L A R2 i) /\
        (!W x. R W x
               ==> beal_pc_world L W /\
                   beal_pc_val (\i. ixprod (beal_cone_env_carrier (A i))
                                           (beal_cone_env_carrier (A i))) x /\
                   beal_pc_world_assigns L W (\i. beal_cone_env_prod (A i) (A i)) x /\
                   beal_pc_val (\i. beal_cone_env_carrier (A i)) (\i w. ixfst (x i w)) /\
                   beal_pc_val (\i. beal_cone_env_carrier (A i)) (\i w. ixsnd (x i w)) /\
                   beal_pc_world_assigns L W A (\i w. ixfst (x i w)) /\
                   beal_pc_world_assigns L W A (\i w. ixsnd (x i w)) /\
                   R1 W (\i w. g i (ixfst (x i w)) (ixsnd (x i w))) /\
                   R2 W (\i w. g i (ixsnd (x i w)) (ixfst (x i w))))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `beal_pc_read_comap (L:beal_series) (\i. beal_cone_env_prod (A i) (A i))
        (\i. beal_cone_env_prod (A i) (A i)) (beal_pc_read_prod L A A R1 R2) f` THEN
    MATCH_MP_TAC(TAUT `a /\ (a ==> b /\ c) ==> a /\ b /\ c`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_PC_READ_COMAP; BEAL_CONE_ENV_PROD]; DISCH_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`L:beal_series`; `A:I->beal_env`; `A:I->beal_env`;
                     `R1:beal_probe`; `R2:beal_probe`] BEAL_PC_READ_PROD_COST) THEN
      MP_TAC(ISPECL [`L:beal_series`; `\i:I. beal_cone_env_prod (A i) (A i)`;
                     `\i:I. beal_cone_env_prod (A i) (A i)`;
                     `beal_pc_read_prod (L:beal_series) A A R1 R2`;
                     `f:I->idx->idx`] BEAL_PC_READ_COST_COMAP) THEN
      ASM_SIMP_TAC[BEAL_CONE_ENV_PROD; EVENTUALLY_TRUE] THEN
      DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
        BEAL_ASYM_LINARITH_TAC[th1; th2]));
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MP_TAC th THEN FIRST_ASSUM(fun rd ->
      MP_TAC(MATCH_MP BEAL_PC_READ_NORMAL (CONJ rd th)))) THEN
    REWRITE_TAC[BEAL_CONE_ENV_PROD] THEN STRIP_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP BEAL_PC_VAL_IXPROD) THEN
    MP_TAC(ISPECL [`L:beal_series`; `W:beal_pc_world`; `A:I->beal_env`;
                   `A:I->beal_env`; `x:beal_val`] BEAL_PC_WORLD_ASSIGNS_PROD) THEN
    ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_sees] BEAL_PC_WORLD_SEES_COMAP;
                 BEAL_CONE_ENV_PROD; EVENTUALLY_TRUE] THEN
    DISCH_TAC THEN
    DISCH_THEN(fun th -> MP_TAC th THEN FIRST_ASSUM(fun rd ->
      MP_TAC(MATCH_MP BEAL_PC_READ_NORMAL (CONJ rd th)))) THEN
    REWRITE_TAC[BEAL_CONE_ENV_PROD] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_sees] BEAL_PC_WORLD_SEES_PROD];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
    (REWRITE_RULE[IMP_CONJ_ALT] BEAL_ASYM_LE_TRANS)) THEN
  MATCH_MP_TAC BEAL_PC_READ_COST_DECOUPLE THEN
  EXISTS_TAC `beal_pc_read_tap (L:beal_series) A a (\(i:I) (c:idx). c)` THEN
  ASM_SIMP_TAC[BEAL_PC_READ_TAP; beal_pc_read_le; beal_pc_read_sup] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THENL
   [DISCH_THEN(fun th -> FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP th)) THEN
    ASM_SIMP_TAC[REWRITE_RULE[beal_pc_world_sees] BEAL_PC_WORLD_SEES_RIGHT] THEN
    ASM_SMT_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2
     (fun th -> FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MATCH_MP th)) MP_TAC) THEN
    ASM_SIMP_TAC(BEAL_PC_READ_TAP::map (REWRITE_RULE[beal_pc_world_sees])
     [BEAL_PC_WORLD_SEES_RIGHT; BEAL_PC_WORLD_SEES_LEFT;
      BEAL_PC_WORLD_SEES_TAP]) THEN
    ASM_SMT_TAC[]]);;

let BEAL_SB_DECOUPLE = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H P.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ beal_cal_state k s q A st /\ ~(m = 0) /\
        beal_sb_scene k s z /\
        beal_sb_eval_doors k v s q A st Z z m P /\
        beal_sb_ready s q A z st m H
        ==> beal_asym_le (beal_sm_uu Z)
              (\z'. beal_pc_read_cost (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix
                    s A) (beal_cal_state_p st)))
                      (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                            (beal_cal_state_ix s A) (beal_cal_state_p st))
                         (beal_cal_state_flag_test k s q A st (beal_sb_scene_u z) (beal_sb_scene_t
                               z) v)) z' +
                    beal_pc_read_cost (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix
                          s A) (beal_cal_state_p st)))
                      (beal_sb_eval_reserve_reading k v s q A st Z m P) z')
              (\z'. beal_pc_read_cost (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix
                    s A) (beal_cal_state_p st)))
                      (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                            (beal_cal_state_ix s A) (beal_cal_state_p st))
                         (beal_cal_state_mix_test k s q A st (beal_sb_scene_u z) (beal_sb_scene_t
                               z) v)) z' +
                    beal_pc_read_cost (beal_sm_series Z) (\z'. (beal_packet_env (beal_cal_state_ix
                          s A) (beal_cal_state_p st)))
                      (beal_wp_test_read k v (beal_cal_state_kappa st) Z (beal_packet_env
                            (beal_cal_state_ix s A) (beal_cal_state_p st))
                         (beal_cal_state_archive k s q A st)) z')`,
  REPEAT STRIP_TAC THEN BEAL_SB_RESERVE_CTX_TAC THEN
  REWRITE_TAC[GSYM BEAL_SM_SERIES_U] THEN
  MATCH_MP_TAC BEAL_SB_EXCHANGE_DECOUPLE THEN
  MAP_EVERY EXISTS_TAC
   [`beal_cone_up H`; `\z':I#(B)beal_lm_iota. beal_cal_state_swap_z s A`;
    `\z':I#(B)beal_lm_iota. beal_cal_state_splice s A`] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ; BEAL_CAL_STATE_FLAG_TEST;
               BEAL_CAL_STATE_MIX_TEST; BEAL_CAL_STATE_ARCHIVE;
               BEAL_SB_EVAL_RESERVE_READING; BEAL_PACKET_ENV_CARRIER;
               BEAL_CAL_STATE_SWAP_Z_BIJ; BEAL_CAL_STATE_SWAP_Z_IS_ISO;
               beal_cal_state_swap_z; TR_BASIC_IXPAIR] THEN
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC(map (REWRITE_RULE[beal_pc_world_sees])
   [BEAL_SB_EVAL_RESERVE_READING_UNSWAP; BEAL_SB_EVAL_FLAG_UNSWAP]));;

(* The division by the denominator in BEAL_SB_EXCHANGE_LAB *)
let BEAL_SB_EXCHANGE_DIV = prove
 (`!a b c e r g d.
        &0 < d /\ a + b - d * (r - g) <= c + e
        ==> a / d + b / d - r + g <= c / d + e / d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `a / d + b / d - r + g = (a + b - d * (r - g)) / d /\
    c / d + e / d = (c + e) / d`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ]]);;

let BEAL_SB_EXCHANGE_LAB = prove
 (`!k emb v (Z:beal_sm_cx) s (q:num) A z st (m:num) H.
        beal_spectral_field k /\ beal_spectral_input k emb s /\
        beal_sm_scaled_model k v (beal_cal_state_kappa st) Z /\
        beal_sm_window_laws k v (beal_cal_state_kappa st) Z /\
        FINITE A /\ ~(A = {}) /\ beal_cal_state k s q A st /\
        beal_sb_scene k s z /\
        beal_sb_prepared (:B) (:I) k s z /\
        v IN beal_sb_scene_small z /\
        beal_sb_ready s q A z st m H
        ==> beal_cal_state_cost s q A st (beal_sm_test_price k v (beal_cal_state_kappa st) Z)
              (beal_cal_state_flag_test k s q A st (beal_sb_scene_u z) (beal_sb_scene_t z) v) +
            beal_cal_state_cost s q A st (beal_sm_test_price k v (beal_cal_state_kappa st) Z)
              (beal_cal_state_archive_plus k s q A st m H) -
            beal_cal_state_res_cost k s A st (beal_cal_act_idle k) m H +
            beal_sb_scene_gain k s z v <=
            beal_cal_state_cost s q A st (beal_sm_test_price k v (beal_cal_state_kappa st) Z)
              (beal_cal_state_mix_test k s q A st (beal_sb_scene_u z) (beal_sb_scene_t z) v) +
            beal_cal_state_cost s q A st (beal_sm_test_price k v (beal_cal_state_kappa st) Z)
              (beal_cal_state_archive k s q A st)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun th -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP th))
   [BEAL_SM_FIN_PLACE; BEAL_SM_SERIES; BEAL_SM_UU; BEAL_CAL_STATE_KAPPA_POS;
    BEAL_SB_READY_M_POS; BEAL_SB_READY_DVD; BEAL_SB_READY_BASAL] THEN
  MAP_EVERY (fun th -> MP_TAC(SPEC_ALL th) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC)
   [BEAL_CAL_STATE_ENV_FINITE; BEAL_SB_READY_DENOM_POS] THEN
  SUBGOAL_THEN `~(m = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  (* the doors: one flag overlap for every row, from the prepared scene *)
  SUBGOAL_THEN `?P. beal_sb_eval_doors k v s q A st (Z:beal_sm_cx) z m P`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[beal_sb_eval_doors; GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_SB_HAS_OVERLAP THEN
    EXISTS_TAC `beal_sb_scene_m z` THEN
    ASM_SMT_TAC[BEAL_SB_PREPARED_FLAG_OVERLAP];
    ALL_TAC] THEN
  (* the inequality between the test prices, as an asymptotic inequality *)
  REWRITE_TAC[beal_cal_state_cost] THEN MATCH_MP_TAC BEAL_SB_EXCHANGE_DIV THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC I [GSYM(MATCH_MP BEAL_ASYM_CONST_LE th)]) THEN
  MAP_EVERY (fun t -> MP_TAC(ISPECL
     [`k:complex ring`; `v:complex->bool`; `beal_cal_state_kappa st`; `Z:beal_sm_cx`;
      `beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)`; t]
     BEAL_SM_CONST_TEST_PRICE))
   [`beal_cal_state_flag_test k s q A st (beal_sb_scene_u z)
       (beal_sb_scene_t z) v`;
    `beal_cal_state_archive_plus k s q A st m H`;
    `beal_cal_state_mix_test k s q A st (beal_sb_scene_u z)
       (beal_sb_scene_t z) v`;
    `beal_cal_state_archive k s q A st`] THEN
  ASM_REWRITE_TAC[BEAL_CAL_STATE_FLAG_TEST; BEAL_CAL_STATE_ARCHIVE_PLUS;
                  BEAL_CAL_STATE_MIX_TEST; BEAL_CAL_STATE_ARCHIVE] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SB_DECOUPLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL BEAL_SB_EVAL_UPGRADE) THEN
  ASM_REWRITE_TAC[beal_sb_afford] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
    (ONCE_REWRITE_RULE[CONJ_ASSOC] (ONCE_REWRITE_RULE[CONJ_ASSOC]
       BEAL_PC_READ_UB_COST)))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_SB_EVAL_RESERVE_READING];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_READ; BEAL_CAL_STATE_ARCHIVE_PLUS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U] THEN DISCH_TAC THEN
  ABBREV_TAC
   `ee = \z':I#(B)beal_lm_iota.
            beal_packet_env (beal_cal_state_ix s A) (beal_cal_state_p st)` THEN
  BEAL_ASYM_ASM_ARITH_TAC[]);;

type_invention_error := false;;
