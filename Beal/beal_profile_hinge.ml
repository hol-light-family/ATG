(* ========================================================================= *)
(* The hinge reading (BEAL_SM_REALIZES_HINGE): the reading of lifted         *)
(* observations through the hinge window max 0 (t - s / r) realizes the      *)
(* power leg of the observations rescaled by a scalar u of absolute value    *)
(* exp(-s / b) in each laboratory, at the site up t.                         *)
(*                                                                           *)
(* Encoding (as in the laws BEAL_LM_QUERY_LAWS_REALIZES_READ_ASK of          *)
(* Beal/beal_bose.ml and BEAL_SM_WINDOW_LAWS_INTERP_VIEW of                  *)
(* Beal/beal_profile_rules.ml).                                              *)
(* - The window laws are the hypothesis beal_sm_window_laws k v kappa Z,     *)
(*   next to the typing beal_sm_scaled_model k v kappa Z (the first kind in  *)
(*   the head of Beal/beal_profile_rules.ml). The Bose laws are no           *)
(*   hypothesis: the proof uses the law BEAL_BOSE_LAWS for the laboratories  *)
(*   of Z.                                                                   *)
(* - u:I->B has values in the arena field, !i. u i IN ring_carrier           *)
(*   (beal_sm_ring Z); its hypothesis holds eventually along beal_sm_u Z,    *)
(*   the hypothesis on x eventually along beal_sm_uu Z, with z the total     *)
(*   index.                                                                  *)
(* - The environments are A with beal_pc_envs A (finite nonempty carriers);  *)
(*   the observations are x:beal_sm_iota->idx->B without typing (the         *)
(*   hypothesis gives x z y IN beal_lm_s (beal_sm_lab Z (FST z)) (SND z)     *)
(*   eventually; the power leg of an observation that is not integral is     *)
(*   the zero leg, so the family of bodies is typed at every z); the map of  *)
(*   the reading, \z y. beal_sm_red Z z (x z y), has values in the stage     *)
(*   ring at every index (BEAL_SM_RED).                                      *)
(* - The window is at the shape Beal_shape_id and the floor 0: the family of *)
(*   groups of the reading is \z. ring_additive_group (beal_sm_r Z z)        *)
(*   (Beal/beal_profile_definitions.ml).                                     *)
(* - The laboratory of the series at z is written                            *)
(*   beal_lm_pm (beal_sm_lab Z (FST z)) (it is SND (beal_sm_series Z) z:     *)
(*   BEAL_SM_SERIES_LAB); the rescaled observation is the product of         *)
(*   beal_sm_ring Z; the power leg and the leg at a site are                 *)
(*   beal_cone_leg_power and beal_cone_leg_at_site on the carrier of A z;    *)
(*   the site is beal_cone_up t.                                             *)
(* Inputs: Beal/beal_profile_rules.ml (beal_sm_window_laws: the rule         *)
(* BEAL_SM_WINDOW_LAWS_WIN_HINGE; through it beal_sm_win, the series, the    *)
(* pack laws BEAL_PC_READ_PACK_READ and BEAL_PC_READ_REALIZES_PACK,          *)
(* Beal/beal_bose.ml with the law BEAL_LM_QUERY_LAWS_REALIZES_READ_ASK,      *)
(* Beal/beal_degree_power.ml and Beal/beal_cone_at_site.ml). Uses the Bose   *)
(* laws: Beal/beal_bose_existence.ml is among the needs lines (the needs     *)
(* closure of that file does not contain this one).                          *)
(* Proof: rewrite the window by the rule BEAL_SM_WINDOW_LAWS_WIN_HINGE, the  *)
(* reading of a pack by BEAL_PC_READ_PACK_READ (the map is typed at every    *)
(* index, and eventually beal_cone_env_typed), then                          *)
(* BEAL_PC_READ_REALIZES_PACK with BEAL_LM_QUERY_LAWS_REALIZES_READ_ASK      *)
(* (from BEAL_BOSE_LAWS) in eventually every laboratory at                   *)
(* s / beal_sm_b Z i >= 0 (BEAL_SM_B_POS); BEAL_SM_EVENTUALLY_IFF splits     *)
(* the total index; beal_cone_up (&0) = vec 0 (BEAL_CONE_UP_ZERO); the       *)
(* query at Beal_shape_id is the ask (beal_lm_ask).                          *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_profile_rules.ml";;
needs "Beal/beal_bose_existence.ml";;        (* the Bose laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The hinge reading.                                                        *)
(* ------------------------------------------------------------------------- *)

let BEAL_SM_REALIZES_HINGE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) si t s u A x.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        &0 < s /\
        (!i. u i IN ring_carrier (beal_sm_ring Z)) /\
        eventually
         (\i. beal_cone_pm_av (beal_lm_pm (beal_sm_lab Z i)) (u i) =
              exp(--(s / beal_sm_b Z i)))
         (beal_sm_u Z) /\
        beal_pc_envs A /\
        eventually
         (\z. beal_cone_env_typed (A z) si (x z) /\
              (!y. y IN beal_cone_env_carrier (A z)
                   ==> x z y IN beal_lm_s (beal_sm_lab Z (FST z)) (SND z)))
         (beal_sm_uu Z)
        ==> beal_pc_read_realizes (beal_sm_series Z) A
              (beal_pc_probe_read (beal_sm_series Z) si
                 (\z. ring_additive_group (beal_sm_r Z z)) A
                 (beal_sm_win Z si Beal_shape_id (&0)
                    (\r. max (&0) (t - s / r)))
                 (\z y. beal_sm_red Z z (x z y)))
              (\z. beal_cone_leg_at_site (beal_lm_pm (beal_sm_lab Z (FST z)))
                     (beal_cone_env_carrier (A z))
                     (beal_cone_leg_power (beal_lm_pm (beal_sm_lab Z (FST z)))
                        (beal_cone_env_carrier (A z))
                        (\y. ring_mul (beal_sm_ring Z) (u (FST z)) (x z y)))
                     (beal_cone_up t))`,
  INTRO_TAC "!k v kappa Z si t s u A x; sm laws spos utyped hu envs hx" THEN
  USE_THEN "laws" (fun th ->
    ASM_SIMP_TAC[MATCH_MP BEAL_SM_WINDOW_LAWS_WIN_HINGE th]) THEN
  REWRITE_TAC[BEAL_PROF_SHAPE_ID_X; BEAL_CONE_UP_ZERO; GSYM beal_lm_ask;
              BEAL_SM_SERIES_PACK; beal_sm_r; beal_sm_red] THEN
  SUBGOAL_THEN
   `lib_ultrafilter (beal_sm_u (Z:beal_sm)) /\
    (!i. beal_lm_local_model (tr_arith_fin_place_res_prime (k:K ring) v)
           (beal_sm_lab Z i)) /\
    (!i. beal_cone_pm_ring (beal_lm_pm (beal_sm_lab Z i)) = beal_sm_ring Z) /\
    (!i. &0 < beal_sm_b Z i)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_SM_U; BEAL_SM_LAB; BEAL_SM_LAB_RING; BEAL_SM_B_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j b. beal_lm_red (beal_sm_lab (Z:beal_sm) i) j b IN
            ring_carrier (beal_lm_r (beal_sm_lab Z i) j)`
  ASSUME_TAC THENL [ASM_SMT_TAC[BEAL_LM_RED]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. beal_pc_series
           ((beal_lm_u:((B)beal_lm_iota)net),
            (\j. beal_lm_pm (beal_sm_lab (Z:beal_sm) i)))) /\
    (!i. beal_pc_envs (\j. (A:beal_sm_iota->beal_env) (i,j))) /\
    (!i. beal_pc_probe
           ((beal_lm_u:((B)beal_lm_iota)net),
            (\j. beal_lm_pm (beal_sm_lab (Z:beal_sm) i))) si
           (\j. ring_additive_group (beal_lm_r (beal_sm_lab Z i) j))
           (beal_lm_ask (beal_sm_lab Z i) si (vec 0) (beal_cone_up t)
              (s / beal_sm_b Z i)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[beal_lm_series; beal_pc_envs; BEAL_LM_SERIES; BEAL_LM_ASK];
    ALL_TAC] THEN
  REMOVE_THEN "hx" (MP_TAC o GEN_REWRITE_RULE I [BEAL_SM_EVENTUALLY_IFF]) THEN
  REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "hx") THEN
  MP_TAC(ISPECL
   [`beal_sm_u (Z:beal_sm)`; `beal_lm_u:((B)beal_lm_iota)net`;
    `\(i:I) (j:(B)beal_lm_iota). beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`;
    `si:beal_sector`;
    `\(i:I) (j:(B)beal_lm_iota).
        ring_additive_group (beal_lm_r (beal_sm_lab (Z:beal_sm) i) j)`;
    `\(i:I) (j:(B)beal_lm_iota). (A:beal_sm_iota->beal_env) (i,j)`;
    `\i:I. beal_lm_ask (beal_sm_lab (Z:beal_sm) i) si (vec 0)
             (beal_cone_up t) (s / beal_sm_b Z i)`;
    `\(i:I) (j:(B)beal_lm_iota) (y:idx).
        beal_lm_red (beal_sm_lab (Z:beal_sm) i) j
          ((x:beal_sm_iota->idx->B) (i,j) y)`]
   BEAL_PC_READ_PACK_READ) THEN
  ASM_REWRITE_TAC[RING_ADDITIVE_GROUP; ETA_AX] THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[EVENTUALLY_MONO; beal_cone_env_typed];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MP_TAC(ISPECL
   [`beal_sm_u (Z:beal_sm)`; `beal_lm_u:((B)beal_lm_iota)net`;
    `\(i:I) (j:(B)beal_lm_iota). beal_lm_pm (beal_sm_lab (Z:beal_sm) i)`;
    `\(i:I) (j:(B)beal_lm_iota). (A:beal_sm_iota->beal_env) (i,j)`;
    `\i:I. beal_pc_probe_read
            ((beal_lm_u:((B)beal_lm_iota)net),
             (\j. beal_lm_pm (beal_sm_lab (Z:beal_sm) i))) si
            (\j. ring_additive_group (beal_lm_r (beal_sm_lab Z i) j))
            (\j. (A:beal_sm_iota->beal_env) (i,j))
            (beal_lm_ask (beal_sm_lab Z i) si (vec 0) (beal_cone_up t)
               (s / beal_sm_b Z i))
            (\j y. beal_lm_red (beal_sm_lab Z i) j
                     ((x:beal_sm_iota->idx->B) (i,j) y))`;
    `\(i:I) (j:(B)beal_lm_iota).
        beal_cone_leg_at_site (beal_lm_pm (beal_sm_lab (Z:beal_sm) i))
          (beal_cone_env_carrier ((A:beal_sm_iota->beal_env) (i,j)))
          (beal_cone_leg_power (beal_lm_pm (beal_sm_lab Z i))
             (beal_cone_env_carrier (A (i,j)))
             (\y. ring_mul (beal_sm_ring Z) ((u:I->B) i)
                           ((x:beal_sm_iota->idx->B) (i,j) y)))
          (beal_cone_up t)`]
   BEAL_PC_READ_REALIZES_PACK) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_PROBE_READ; RING_ADDITIVE_GROUP];
    ASM_SMT_TAC[BEAL_CONE_LEG_AT_SITE; BEAL_LM_PM; BEAL_CONE_LEG_POWER;
      beal_pc_envs];
    ALL_TAC] THEN
  REMOVE_THEN "hx" MP_TAC THEN REMOVE_THEN "hu" MP_TAC THEN
  REWRITE_TAC[IMP_IMP; GSYM EVENTUALLY_AND] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:I` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`tr_arith_fin_place_res_prime (k:K ring) v`; `beal_sm_lab (Z:beal_sm) i`]
   BEAL_LM_QUERY_LAWS_REALIZES_READ_ASK) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[BEAL_LM_BOSE_LAWS_TO_QUERY_LAWS; BEAL_BOSE_LAWS];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`si:beal_sector`; `beal_cone_up t`; `s / beal_sm_b (Z:beal_sm) i`;
    `(u:I->B) i`; `\j:(B)beal_lm_iota. (A:beal_sm_iota->beal_env) (i,j)`;
    `\j:(B)beal_lm_iota. (x:beal_sm_iota->idx->B) (i,j)`]) THEN
  ASM_REWRITE_TAC[beal_lm_series] THEN
  ASM_SMT_TAC[REAL_LT_DIV]);;

type_invention_error := false;;
