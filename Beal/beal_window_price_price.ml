(* ========================================================================= *)
(* The laws of a test price that is simulated by the laboratories at a place *)
(* and temperature (beal_wp_test_price_at). What holds for the reading costs *)
(* in every scaled model holds for the price: congruence, monotonicity,      *)
(* capacity bounds, zero, interpolation, additivity over products and        *)
(* independence of the presentation of the environment.                      *)
(*                                                                           *)
(* The theorems (the file has no definition):                                *)
(*   BEAL_WP_TEST_PRICE_AT_COST_CONGR, _COST_LE, _COST_LE_OF_UB, _COST_ZERO, *)
(*   _COST_NONNEG, _COST_MONO, _COST_INTERP, _COST_PI, _COST_ISO.            *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - That b is simulated at (v, kappa) is the hypothesis                     *)
(*   beal_wp_test_price_at (:B) (:I) k b v kappa                             *)
(*   (Beal/beal_window_price_system.ml; phantom types of the scaled models). *)
(*   It implies that a scaled model at (v, kappa) exists, hence              *)
(*   number_field k and the typing of v: no separate hypotheses. The cost of *)
(*   the test t on the environment A is b A t.                               *)
(* - The profile laws (from _COST_LE on): the statements have the typing     *)
(*   only. In the proofs the window laws of a scaled model Z are             *)
(*   MATCH_MP BEAL_PROFILES_LAWS (typing of Z), from                         *)
(*   Beal/beal_profile_existence.ml, which this file needs (that file        *)
(*   needs no file Beal/beal_window_price_*.ml: no load cycle), as the head  *)
(*   of Beal/beal_profile_rules.ml says. BEAL_WP_TEST_PRICE_AT_COST_CONGR    *)
(*   does not use them.                                                      *)
(* - A hypothesis for all scaled models at (v, kappa) is                     *)
(*   !Z:beal_sm. beal_sm_scaled_model k v kappa Z ==> .. (the scaled models  *)
(*   of the phantom types).                                                  *)
(* - t <= t' on tests is !p. t p <= t' p; s in [0,1] is                      *)
(*   &0 <= s /\ s <= &1.                                                     *)
(* - _COST_PI: the index set is a finite set J of idx, A:idx->beal_env, the  *)
(*   product environment is beal_cone_env_pi J A, the projection to i is     *)
(*   \x. ixapp J x i (the form of BEAL_PC_READ_COST_PI), the sum of tests    *)
(*   beal_wp_test_sum k (beal_cone_env_pi J A) J .., the sum of prices       *)
(*   sum J ...                                                               *)
(* - _COST_ISO: the isomorphism is f with beal_cone_env_is_iso E A f (it     *)
(*   contains BIJ f on the carriers).                                        *)
(* - The statements have the typing hypotheses (finite nonempty carriers,    *)
(*   validity of the tests).                                                 *)
(* Lemmas, at the head of the file: BEAL_WP_PRICE_FSUP_EQ, _PI_ENV.          *)
(* Inputs: Beal/beal_window_price_cost_reduction.ml (the tactic              *)
(* BEAL_WP_REDUCE_TEST_COST_TAC; through it                                  *)
(* Beal/beal_window_price_standard.ml: BEAL_SM_TEST_PRICE_LE,                *)
(* BEAL_SM_TEST_PRICE_CONGR, BEAL_SM_TEST_PRICE_LE_OF_UB),                   *)
(* Beal/beal_window_price_system.ml (beal_wp_test_price_at; through it the   *)
(* transfer tactic BEAL_WP_TRANSFER_PRICE_TAC of                             *)
(* Beal/beal_window_price_transfer.ml), the profile laws of                  *)
(* Beal/beal_profile_existence.ml.                                           *)
(* Proofs. _COST_NONNEG and _COST_MONO are derived from the others. Each of  *)
(* the other proofs is one step after                                        *)
(* BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at] hb THEN                *)
(* X_GEN_TAC Z THEN DISCH_TAC (hb the hypothesis on b; as in the proof of    *)
(* BEAL_WP_TEST_PRICE_AT_COST_CONGR below): BEAL_SM_TEST_PRICE_CONGR,        *)
(* BEAL_SM_TEST_PRICE_LE, BEAL_SM_TEST_PRICE_LE_OF_UB (_COST_CONGR,          *)
(* _COST_LE, _COST_LE_OF_UB); BEAL_WP_REDUCE_TEST_COST_TAC Z with            *)
(* BEAL_PC_READ_COST_BOT (_COST_ZERO) and BEAL_PC_READ_COST_COMAP            *)
(* (_COST_ISO); BEAL_WP_UNBILL_INTERP (_COST_INTERP); BEAL_PC_READ_COST_PI   *)
(* with BEAL_WP_TEST_READ_SUM, BEAL_WP_TEST_READ_PULL, the sum by            *)
(* BEAL_WP_UNBILL_SUM (_COST_PI).                                            *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 14 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_window_price_cost_reduction.ml";;
needs "Beal/beal_window_price_system.ml";;
needs "Beal/beal_profile_existence.ml";;     (* the profile laws *)
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Lemmas (names BEAL_WP_PRICE_...) for BEAL_WP_TEST_PRICE_AT_COST_PI: the   *)
(* finite sup of readings depends on the family on the index set only, and   *)
(* the carrier of a finite product of finite nonempty environments is finite *)
(* and nonempty.                                                             *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_PRICE_FSUP_EQ = prove
 (`!(L:beal_series) A (d:J->bool) R R'.
        (!j. j IN d ==> R j = R' j)
        ==> beal_pc_read_fsup L A d R = beal_pc_read_fsup L A d R'`,
  ASM_SMT_TAC[beal_pc_read_fsup; FUN_EQ_THM]);;

let BEAL_WP_PRICE_PI_ENV = prove
 (`!J (A:idx->beal_env).
        FINITE J /\
        (!i. i IN J ==> FINITE (beal_cone_env_carrier (A i)) /\
                        ~(beal_cone_env_carrier (A i) = {}))
        ==> FINITE (beal_cone_env_carrier (beal_cone_env_pi J A)) /\
            ~(beal_cone_env_carrier (beal_cone_env_pi J A) = {})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`J:idx->bool`; `\(j:idx) (i:bool). (A:idx->beal_env) j`]
    BEAL_PCI_READ_PRODUCT_ENVS_PI) THEN
  ASM_SIMP_TAC[beal_pc_envs; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Congruence (without the profile laws).                                    *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TEST_PRICE_AT_COST_CONGR = prove
 (`!(k:K ring) b v kappa A t t'.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\ beal_wp_test k A t' /\
        (!Z:beal_sm.
            beal_sm_scaled_model k v kappa Z
            ==> beal_wp_test_read k v kappa Z A t =
                beal_wp_test_read k v kappa Z A t')
        ==> b A t = b A t'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]) THEN
  ASM_SMT_TAC[BEAL_SM_TEST_PRICE_CONGR]);;

(* ------------------------------------------------------------------------- *)
(* The laws that use the profile laws: every scaled model has the window     *)
(* laws by BEAL_PROFILES_LAWS of Beal/beal_profile_existence.ml.             *)
(* ------------------------------------------------------------------------- *)

let BEAL_WP_TEST_PRICE_AT_COST_LE = prove
 (`!(k:K ring) b v kappa A t t'.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\ beal_wp_test k A t' /\
        (!Z:beal_sm.
            beal_sm_scaled_model k v kappa Z
            ==> beal_pc_read_le (beal_wp_test_read k v kappa Z A t)
                                (beal_wp_test_read k v kappa Z A t'))
        ==> b A t <= b A t'`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]) THEN
  ASM_SMT_TAC[BEAL_SM_TEST_PRICE_LE; BEAL_PROFILES_LAWS]);;

let BEAL_WP_TEST_PRICE_AT_COST_LE_OF_UB = prove
 (`!(k:K ring) b v kappa A t t' c.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\ beal_wp_test k A t' /\
        (!Z:beal_sm.
            beal_sm_scaled_model k v kappa Z
            ==> beal_pc_read_ub (beal_sm_series Z) (\z. A)
                  (beal_wp_test_read k v kappa Z A t)
                  (beal_wp_test_read k v kappa Z A t') (\z. c))
        ==> b A t <= b A t' + c`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]) THEN
  ASM_SMT_TAC[BEAL_SM_TEST_PRICE_LE_OF_UB; BEAL_PROFILES_LAWS]);;

let BEAL_WP_TEST_PRICE_AT_COST_ZERO = prove
 (`!(k:K ring) b v kappa A.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {})
        ==> b A beal_wp_test_zero = &0`,
  REPEAT STRIP_TAC THEN
  ASSUME_TAC(SPEC_ALL BEAL_WP_TEST_ZERO) THEN
  FIRST_ASSUM(BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]) THEN
  X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  BEAL_WP_REDUCE_TEST_COST_TAC `Z:beal_sm` THEN
  ASM_SMT_TAC[BEAL_WP_TEST_READ_ZERO; BEAL_PC_READ_COST_BOT; BEAL_SM_SERIES_U;
    beal_pc_envs]);;

let BEAL_WP_TEST_PRICE_AT_COST_NONNEG = prove
 (`!(k:K ring) b v kappa A t.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t
        ==> &0 <= b A t`,
  ASM_SMT_TAC[BEAL_WP_TEST_PRICE_AT_COST_ZERO; BEAL_WP_TEST_PRICE_AT_COST_LE;
    BEAL_WP_TEST_ZERO; BEAL_WP_TEST_READ_ZERO; BEAL_PC_READ_BOT_LE;
    BEAL_WP_TEST_READ]);;

(* Monotonicity (t <= t' on tests is the pointwise order of the              *)
(* multiplicities)                                                           *)
let BEAL_WP_TEST_PRICE_AT_COST_MONO = prove
 (`!(k:K ring) b v kappa A t t'.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t /\ beal_wp_test k A t' /\
        (!p. t p <= t' p)
        ==> b A t <= b A t'`,
  ASM_SMT_TAC[BEAL_WP_TEST_PRICE_AT_COST_LE; beal_wp_test_read;
    beal_pc_read_le; beal_pc_read_fsup]);;

let BEAL_WP_TEST_PRICE_AT_COST_INTERP = prove
 (`!(k:K ring) b v kappa A t0 t1 t s.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        beal_wp_test k A t0 /\ beal_wp_test k A t1 /\ beal_wp_test k A t /\
        &0 <= s /\ s <= &1 /\
        (!Z:beal_sm.
            beal_sm_scaled_model k v kappa Z
            ==> beal_pc_read_interp (beal_sm_series Z) (\z. A) s
                  (beal_wp_test_read k v kappa Z A t0)
                  (beal_wp_test_read k v kappa Z A t1)
                  (beal_wp_test_read k v kappa Z A t))
        ==> b A t <= (&1 - s) * b A t0 + s * b A t1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]) THEN
  ASM_SMT_TAC[BEAL_WP_UNBILL_INTERP; BEAL_PROFILES_LAWS]);;

(* Additivity over finite products (the index set is a finite set J of idx,  *)
(* the product environment beal_cone_env_pi J A, the i-th projection         *)
(* \x. ixapp J x i)                                                          *)
let BEAL_WP_TEST_PRICE_AT_COST_PI = prove
 (`!(k:K ring) b v kappa J (A:idx->beal_env) (t:idx->beal_wp_test).
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE J /\
        (!i. i IN J ==> FINITE (beal_cone_env_carrier (A i)) /\
                        ~(beal_cone_env_carrier (A i) = {}) /\
                        beal_wp_test k (A i) (t i))
        ==> b (beal_cone_env_pi J A)
              (beal_wp_test_sum k (beal_cone_env_pi J A) J
                 (\i. beal_wp_test_pull (beal_cone_env_pi J A)
                                        (\x. ixapp J x i) (t i))) =
            sum J (\i. b (A i) (t i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE (beal_cone_env_carrier (beal_cone_env_pi J (A:idx->beal_env))) /\
    ~(beal_cone_env_carrier (beal_cone_env_pi J A) = {})`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC BEAL_WP_PRICE_PI_ENV THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i IN J
        ==> beal_wp_test (k:K ring) (beal_cone_env_pi J (A:idx->beal_env))
              (beal_wp_test_pull (beal_cone_env_pi J A) (\x. ixapp J x i)
                                 (t i))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_WP_TEST_PULL; BEAL_PCI_READ_PRODUCT_LOCAL_APP];
    ALL_TAC] THEN
  ASSUME_TAC(ISPECL
   [`k:K ring`; `beal_cone_env_pi J (A:idx->beal_env)`; `J:idx->bool`;
    `\i. beal_wp_test_pull (beal_cone_env_pi J (A:idx->beal_env))
           (\x. ixapp J x i) ((t:idx->beal_wp_test) i)`] BEAL_WP_TEST_SUM) THEN
  FIRST_ASSUM(BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]) THEN
  ASM_SIMP_TAC[]
  THEN X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_UU) THEN
  (* the certificates of the two sides (the tactic does not traverse sums) *)
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP; GSYM CONJ_ASSOC]
   (ISPEC `beal_sm_uu (Z:beal_sm)` BEAL_WP_UNBILL_EQ)) THEN
  MAP_EVERY EXISTS_TAC
   [`beal_pc_read_cost (beal_sm_series (Z:beal_sm))
       (\z:beal_sm_iota. beal_cone_env_pi J (A:idx->beal_env))
       (beal_wp_test_read (k:K ring) v kappa Z (beal_cone_env_pi J A)
          (beal_wp_test_sum k (beal_cone_env_pi J A) J
             (\i. beal_wp_test_pull (beal_cone_env_pi J A) (\x. ixapp J x i)
                                    ((t:idx->beal_wp_test) i))))`;
    `\z:beal_sm_iota.
        sum J (\j. beal_pc_read_cost (beal_sm_series (Z:beal_sm))
                     (\z:beal_sm_iota. (A:idx->beal_env) j)
                     (beal_wp_test_read (k:K ring) v kappa Z (A j)
                        ((t:idx->beal_wp_test) j)) z)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BEAL_SM_CONST_TEST_PRICE THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[BEAL_WP_UNBILL_SUM; ETA_AX; BEAL_SM_CONST_TEST_PRICE];
    ALL_TAC] THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_SUM] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `J:idx->bool`;
    `\(j:idx) (z:beal_sm_iota). (A:idx->beal_env) j`;
    `\j. beal_wp_test_read (k:K ring) v kappa (Z:beal_sm)
           ((A:idx->beal_env) j) ((t:idx->beal_wp_test) j)`]
   BEAL_PC_READ_COST_PI) THEN
  ASM_SIMP_TAC[BEAL_SM_SERIES_U; ETA_AX; BEAL_WP_TEST_READ] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SMT_TAC[BEAL_WP_PRICE_FSUP_EQ; BEAL_WP_TEST_READ_PULL;
    BEAL_PCI_READ_PRODUCT_LOCAL_APP]);;

(* Independence of the presentation of the environment (the isomorphism is   *)
(* a map f with beal_cone_env_is_iso E A f, which contains the bijection of  *)
(* the carriers)                                                             *)
let BEAL_WP_TEST_PRICE_AT_COST_ISO = prove
 (`!(k:K ring) b v kappa A E f t.
        beal_wp_test_price_at (:B) (:I) k b v kappa /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE (beal_cone_env_carrier E) /\
        ~(beal_cone_env_carrier E = {}) /\
        beal_cone_env_is_iso E A f /\
        beal_wp_test k A t
        ==> b E (beal_wp_test_pull E f t) = b A t`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_CONE_ENV_IS_ISO_LOCAL) THEN
  SUBGOAL_THEN `beal_wp_test (k:K ring) E (beal_wp_test_pull E f t)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[BEAL_WP_TEST_PULL];
    ALL_TAC] THEN
  FIRST_ASSUM(BEAL_WP_TRANSFER_PRICE_TAC [beal_wp_test_price_at]) THEN
  X_GEN_TAC `Z:beal_sm` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_PROFILES_LAWS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_SM_SERIES) THEN
  BEAL_WP_REDUCE_TEST_COST_TAC `Z:beal_sm` THEN
  ASM_SIMP_TAC[BEAL_WP_TEST_READ_PULL] THEN
  MP_TAC(ISPECL
   [`beal_sm_series (Z:beal_sm)`; `\z:beal_sm_iota. (A:beal_env)`;
    `\z:beal_sm_iota. (E:beal_env)`;
    `beal_wp_test_read (k:K ring) v kappa (Z:beal_sm) A t`;
    `\z:beal_sm_iota. (f:idx->idx)`] BEAL_PC_READ_COST_COMAP) THEN
  ASM_REWRITE_TAC[BEAL_SM_SERIES_U; beal_pc_envs; EVENTUALLY_TRUE] THEN
  ASM_SMT_TAC[BEAL_WP_TEST_READ; beal_cone_env_is_iso]);;

type_invention_error := false;;
