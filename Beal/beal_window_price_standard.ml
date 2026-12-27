(* ========================================================================= *)
(* The cost of the reading of a test is standard. It is bounded uniformly    *)
(* over the scaled models at a place and temperature, so the test price of   *)
(* a scaled model (the standard part of the cost) IS the cost, and           *)
(* inequalities between readings become inequalities of prices.              *)
(*                                                                           *)
(*   BEAL_WP_TEST_EXISTS_UB          a uniform bound over all scaled models  *)
(*                                   at a given place and temperature        *)
(*   BEAL_SM_CONST_TEST_PRICE        test prices really are the cost of the  *)
(*                                   reading                                 *)
(*   BEAL_SM_TEST_PRICE_LE           beal_pc_read_le between two readings    *)
(*                                   gives <= between the prices             *)
(*   BEAL_SM_TEST_PRICE_CONGR        the price is a function of the reading  *)
(*   BEAL_SM_TEST_PRICE_LE_OF_UB     beal_pc_read_ub between two readings    *)
(*                                   with a constant c gives <= between the  *)
(*                                   prices up to c                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - Z is the scaled model; the window laws are the hypothesis               *)
(*   beal_sm_window_laws k v kappa Z (Beal/beal_profile_rules.ml). In        *)
(*   BEAL_WP_TEST_EXISTS_UB the quantifier over the scaled models is the     *)
(*   quantifier over Z:beal_sm with both predicates as antecedents.          *)
(* - A constant c is \z. c; the equation of the price and the cost is        *)
(*   beal_asym_eq (beal_sm_uu Z); the price of the test t is                 *)
(*   beal_sm_test_price k v kappa Z A t.                                     *)
(* - BEAL_WP_TEST_EXISTS_UB: the bound c is uniform over the scaled models   *)
(*   Z:beal_sm of ONE pair of types B, I (the type variables of the          *)
(*   theorem). The witness depends on t, v, kappa only, so every instance of *)
(*   the theorem has the same witness; the uses (BEAL_SM_CONST_TEST_PRICE;   *)
(*   Beal/beal_window_price_candidate.ml, where the oracles are              *)
(*   beal_wp_test_price_at with the same phantom types) need no more.        *)
(* - BEAL_WP_TEST_EXISTS_UB has no number_field k and no typing of v:        *)
(*   without a scaled model at (v, kappa) it is vacuous.                     *)
(* - BEAL_SM_TEST_PRICE_CONGR has no hypothesis but the equation of the      *)
(*   readings (no window laws; the price is a function of the reading).      *)
(* Inputs: Beal/beal_window_price_local.ml (BEAL_WP_TAP_READ_LE_TAP,         *)
(* BEAL_WP_WIN_READ_UB_BOT, BEAL_WP_WIN_READ_MONO for the proof of           *)
(* BEAL_WP_TEST_EXISTS_UB; through it everything below).                     *)
(* Used in Beal/beal_window_price_cost_reduction.ml                          *)
(* (BEAL_SM_CONST_TEST_PRICE is the certificate of its tactic).              *)
(* Proof note for BEAL_WP_TEST_EXISTS_UB: BEAL_WP_TEST_INDUCT2 (zero, add,   *)
(* tap, win) with the witnesses 0, c + d,                                    *)
(* beal_cone_sector_width (beal_cut_i cut) (\r. max h (&0)) *                *)
(* lib_rlog (&(CARD (IMAGE x (carrier A)))) and                              *)
(* mass * (len D * max h (&0) + max slope (&0) * width D);                   *)
(* BEAL_WP_TEST_READ_ZERO, _READ_ADD, _READ_TAP, _READ_WIN,                  *)
(* BEAL_PC_READ_UB_REFL, _UB_SUP, _UB_MONO, BEAL_PC_READ_TAP_UB,             *)
(* BEAL_WP_TAP_READ_LE_TAP, BEAL_WP_WIN_READ_UB_BOT, BEAL_WP_WIN_READ_MONO.  *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_local.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* A uniform bound over all labs at a given place and temperature. (For      *)
(* junk k, v, kappa there is no scaled model and the statement is vacuous:   *)
(* no number_field k.)                                                       *)
let BEAL_WP_TEST_EXISTS_UB = prove
 (`!(k:K ring) A t v kappa.
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t
        ==> ?c. !(Z:beal_sm).
                   beal_sm_scaled_model k v kappa Z /\
                   beal_sm_window_laws k v kappa Z
                   ==> beal_pc_read_ub (beal_sm_series Z) (\z. A)
                         (beal_wp_test_read k v kappa Z A t)
                         (beal_pc_read_bot (beal_sm_series Z) (\z. A))
                         (\z. c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `beal_pc_envs (\z:beal_sm_iota. (A:beal_env))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC] THEN
  UNDISCH_TAC `beal_wp_test (k:K ring) A t` THEN
  SPEC_TAC(`t:beal_wp_test`,`t:beal_wp_test`) THEN
  MATCH_MP_TAC BEAL_WP_TEST_INDUCT2 THEN
  REPEAT CONJ_TAC THENL
   [(* zero *)
    EXISTS_TAC `&0` THEN
    REWRITE_TAC[BEAL_WP_TEST_READ_ZERO; BEAL_PC_READ_UB_REFL];
    (* tap *)
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    EXISTS_TAC
     `beal_cone_sector_width (beal_cut_i (beal_wp_tap_cut (x:beal_wp_tap)))
        (\r. max h (&0)) *
      lib_rlog (&(CARD (IMAGE (beal_wp_tap_x x) (beal_cone_env_carrier A))))` THEN
    X_GEN_TAC `Z:beal_sm` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_READ_TAP] THEN
    MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`beal_pc_read_tap (beal_sm_series (Z:beal_sm))
         (\z:beal_sm_iota. (A:beal_env)) (beal_cone_up h)
         (\z:beal_sm_iota. beal_wp_tap_x (x:beal_wp_tap))`;
      `beal_pc_read_bot (beal_sm_series (Z:beal_sm))
         (\z:beal_sm_iota. (A:beal_env))`] THEN
    ASM_SIMP_TAC[BEAL_PC_READ_LE_REFL; BEAL_PC_READ_TAP; BEAL_PC_READ_BOT] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[BEAL_WP_TAP_READ];
      MP_TAC(ISPECL
       [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`;
        `beal_cut_i (beal_wp_tap_cut (x:beal_wp_tap))`; `beal_cone_up h`;
        `(vec 0):real^2`;
        `\z:beal_sm_iota. beal_wp_tap_x (x:beal_wp_tap)`]
       BEAL_PC_READ_TAP_UB) THEN
      ASM_SIMP_TAC[BEAL_PC_READ_TAP_ZERO; BEAL_CONE_TEMP_UP; BEAL_CONE_TEMP_ZERO;
        REAL_SUB_RZERO; ALWAYS_EVENTUALLY; BEAL_WP_TAP_TYPED];
      ASM_SIMP_TAC[BEAL_WP_TAP_READ_LE_TAP]];
    (* win *)
    MAP_EVERY X_GEN_TAC [`w:beal_wp_win`; `D:beal_band`; `h:real`] THEN
    DISCH_TAC THEN
    EXISTS_TAC
     `beal_cone_sector_mass (beal_cut_j (beal_wp_win_cut (w:beal_wp_win))) *
      (beal_band_len D * max h (&0) +
       max (beal_wp_win_slope (k:K ring) w v kappa) (&0) *
       beal_band_width D)` THEN
    X_GEN_TAC `Z:beal_sm` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
    ASM_SIMP_TAC[BEAL_WP_TEST_READ_WIN] THEN
    MATCH_MP_TAC BEAL_PC_READ_UB_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`beal_wp_win_read (Z:beal_sm) A (w:beal_wp_win) D (max h (&0))
         (max (beal_wp_win_slope (k:K ring) w v kappa) (&0))`;
      `beal_pc_read_bot (beal_sm_series (Z:beal_sm))
         (\z:beal_sm_iota. (A:beal_env))`] THEN
    ASM_SMT_TAC[BEAL_PC_READ_LE_REFL; BEAL_PC_READ_BOT; BEAL_WP_WIN_READ;
      BEAL_WP_WIN_READ_UB_BOT; BEAL_WP_WIN_READ_MONO];
    (* add *)
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (X_CHOOSE_TAC `c:real`) (X_CHOOSE_TAC `d:real`)))) THEN
    EXISTS_TAC `c + d:real` THEN X_GEN_TAC `Z:beal_sm` THEN STRIP_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
    REWRITE_TAC[BEAL_WP_TEST_READ_ADD] THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM BEAL_PC_READ_SUP_IDEM] THEN
    ASM_SIMP_TAC[BEAL_PC_READ_UB_SUP; BEAL_PC_READ_BOT; BEAL_WP_TEST_READ]]);;

(* Test prices really are the cost of the reading *)
let BEAL_SM_CONST_TEST_PRICE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t
        ==> beal_asym_eq (beal_sm_uu Z)
              (\z. beal_sm_test_price k v kappa Z A t)
              (beal_pc_read_cost (beal_sm_series Z) (\z. A)
                 (beal_wp_test_read k v kappa Z A t))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  MP_TAC(SPEC_ALL BEAL_WP_TEST_EXISTS_UB) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:real` (MP_TAC o SPEC `Z:beal_sm`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[BEAL_SM_TEST_PRICE_COST] THEN
  MATCH_MP_TAC BEAL_ASYM_CONST_ST_OF_NONNEG THEN
  EXISTS_TAC `c:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_COST_NONNEG; BEAL_SM_SERIES_U; BEAL_WP_TEST_READ];
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`;
      `beal_wp_test_read (k:K ring) v kappa (Z:beal_sm) A t`;
      `beal_pc_read_bot (beal_sm_series (Z:beal_sm)) (\z. (A:beal_env))`;
      `\z:beal_sm_iota. (c:real)`]
     BEAL_PC_READ_UB_COST) THEN
    MP_TAC(ISPECL
     [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`]
     BEAL_PC_READ_COST_BOT) THEN
    ASM_SIMP_TAC[BEAL_SM_SERIES_U; beal_pc_envs; BEAL_WP_TEST_READ;
                 BEAL_PC_READ_BOT] THEN
    DISCH_THEN(fun a -> DISCH_THEN(fun b -> BEAL_ASYM_LINARITH_TAC[a; b]))]);;

(* No window law; it holds for all arguments: the price is a function of     *)
(* the reading                                                               *)
let BEAL_SM_TEST_PRICE_CONGR = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t t'.
        beal_wp_test_read k v kappa Z A t = beal_wp_test_read k v kappa Z A t'
        ==> beal_sm_test_price k v kappa Z A t =
            beal_sm_test_price k v kappa Z A t'`,
  SIMP_TAC[BEAL_SM_TEST_PRICE_COST]);;

let BEAL_SM_TEST_PRICE_LE_OF_UB = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t t' c.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\ beal_wp_test k A t' /\
        beal_pc_read_ub (beal_sm_series Z) (\z. A)
          (beal_wp_test_read k v kappa Z A t)
          (beal_wp_test_read k v kappa Z A t') (\z. c)
        ==> beal_sm_test_price k v kappa Z A t <=
            beal_sm_test_price k v kappa Z A t' + c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(fun th ->
    GEN_REWRITE_TAC I [GSYM(MATCH_MP BEAL_ASYM_CONST_LE th)]) THEN
  MP_TAC(SPEC_ALL BEAL_SM_CONST_TEST_PRICE) THEN
  MP_TAC(ISPECL [`k:K ring`; `v:K->bool`; `kappa:real`; `Z:beal_sm`;
                 `A:beal_env`; `t':beal_wp_test`] BEAL_SM_CONST_TEST_PRICE) THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`;
    `beal_wp_test_read (k:K ring) v kappa (Z:beal_sm) A t`;
    `beal_wp_test_read (k:K ring) v kappa (Z:beal_sm) A t'`;
    `\z:beal_sm_iota. (c:real)`]
   BEAL_PC_READ_UB_COST) THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ; BEAL_SM_SERIES_U] THEN
  DISCH_THEN(fun a -> DISCH_THEN(fun b -> DISCH_THEN(fun c ->
    BEAL_ASYM_LINARITH_TAC[a; b; c]))));;

let BEAL_SM_TEST_PRICE_LE = prove
 (`!(k:K ring) v kappa (Z:beal_sm) A t t'.
        beal_sm_scaled_model k v kappa Z /\
        beal_sm_window_laws k v kappa Z /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\ beal_wp_test k A t' /\
        beal_pc_read_le (beal_wp_test_read k v kappa Z A t)
                        (beal_wp_test_read k v kappa Z A t')
        ==> beal_sm_test_price k v kappa Z A t <=
            beal_sm_test_price k v kappa Z A t'`,
  ASM_SMT_TAC[BEAL_SM_SERIES; BEAL_SM_TEST_PRICE_LE_OF_UB; BEAL_PC_READ_UB_ZERO;
    BEAL_WP_TEST_READ; REAL_ADD_RID]);;

type_invention_error := false;;
